+++
title = "Verified Compilation to Dataflow Circuits"
date = 2026-12-24

[taxonomies]
areas = ["Programming Languages"]
tags = ["Compiler Verification", "Theorem Proving", "Lean", "Dataflow", "HLS", "CGRA"]

[extra]
author = {name = "Zhengyao Lin", url = "https://zhengyao.page/" }
committee = [
  {name = "Stephanie Balzer", url = "https://www.cs.cmu.edu/~balzers/"},
  {name = "Limin Jia", url = "https://www.andrew.cmu.edu/user/liminjia/"},
  {name = "Zhihao Zhang", url = "https://jackfram.github.io/"}
]
+++

Most processors today follow the *von Neumann* model: a program is a list of instructions,
and the processor executes them one at a time, in the order given by a *program counter*[^ooo].
After each instruction, the program counter moves to the next one, or jumps elsewhere for a branch or a loop.
This order is fixed by the program text, even when two instructions do not depend on each other's results.

*Dataflow architectures* take a different approach. There is no program counter, and execution is *data-driven*: each operation runs as soon as its inputs arrive.
Programs are represented as *dataflow circuits*: graphs of *operators* (e.g., an addition, branching, or a memory
load) connected by message queues in between them.
For example, in a circuit computing `(a + b) * (c - d)`, the `+` and `-` operators do not depend on
each other, so they can run in either order or at the same time, while `*` waits for both results.
Unlike explicit parallel programming models, dataflow exposes parallelism *implicitly* from data dependencies, requiring no special parallel constructs (such as `fork`) in the program [^arvind].

Representing programs as dataflow circuits exposes more parallelism that is inherent in the underlying hardware, while reducing overhead in control (fetching/decoding instructions) and data movement.
Recent work in computer architecture adopts the dataflow paradigm for better energy efficiency, performance, or both.
For example, *reconfigurable dataflow architectures* (RDAs) [^riptide] [^pipestitch] [^ripple] [^tyr] [^plasticine]
exploit this by mapping a program's dataflow circuit directly onto a grid of simple processing elements,
achieving over 100\\(\times\\) better energy efficiency than low-power CPUs [^riptide].

Dataflow can improve performance as well.
*High-level synthesis* (HLS) compiles C-like programs into custom hardware,
and traditional HLS compilers usually fix
when each operation runs at compile time (i.e., a static execution schedule).
*Dynamically-scheduled* HLS [^dynamatic] instead compiles programs into dataflow circuits, letting each
operator run as soon as its inputs arrive. This can achieve up to 6\\(\times\\) speedup on irregular workloads (programs with more complex control flow).

However, these benefits in energy efficiency and performance come with challenges in *compiler correctness*.
When programming RDAs or using dynamic HLS, programmers usually write an ordinary sequential program (e.g., in C) and rely on a compiler to turn it into a dataflow circuit, where every instruction becomes an operator running in parallel with the others.
To enable realistic applications, these operators also access *shared memory*.
As a result, even a simple sequential source program becomes a highly distributed system with both
message passing and shared memory, along with potential deadlocks and data races.

In this blog post adapted from our PLDI paper [^wavelet], we tackle the problem of *formally verifying*
dataflow compilation, which provably rules out compilation issues and guarantees that the compiled
dataflow circuit is equivalent to the source program.

## Examples and Challenges

Let us consider a simple example of dataflow compilation to get a sense of how it works and what the
challenges are.

**A Dataflow Compilation Example.**
Our example source program is a single relaxation step in the
[Bellman-Ford algorithm](https://en.wikipedia.org/wiki/Bellman%E2%80%93Ford_algorithm).
The input is a graph represented as an edge list, where each edge index `e` (from `0` to `E - 1`) has source vertex
`Src[e]`, destination vertex `Dst[e]`, and weight `W[e]`.
The current distance to each vertex is stored in the array `Dist`, and the loop below iterates through
all edges and updates the distance to a vertex if a shorter path is found.
```
for 0 <= e < E
  u = Src[e]
  v = Dst[e]
  d = Dist[u] + W[e]
  if d < Dist[v]
    Dist[v] = d
```

We first compile the loop body to the dataflow circuit below.

<center>
<img src="/2026/verified-dataflow-compilation/loop-body.svg" style="height: 18em" />

Figure 1. Dataflow circuit compiled from the loop body of the example.
</center>

Here, the `LD` operators stand for memory loads. For example, among the three `LD` operators at the top, the `LD Src` node corresponds to `u = Src[e]`, `LD W` corresponds to `W[e]`, and `LD Dst` corresponds to `v = Dst[e]`.
The loaded values are forwarded to their consumers through the edges (which are FIFO queues[^untagged]).
For instance, another `LD Dist` on the left takes the result of `u = Src[e]` and fetches `Dist[u]`.

The blue triangle gates marked with `T` are called *steer* operators, and they are used for encoding branching.
Each steer operator takes an input value and a branch condition (in this case computed by the comparison operator `<`), forwards the value to the output if the condition is true, and otherwise discards the input.

Finally, if the condition `d < Dist[v]` is satisfied, the steer operators above would pass the value of `v` and `d` to the final `ST Dist` gate, which performs a memory store `Dist[v] = d` after receiving these two values.

It's important to note that these operators are data-driven: they run as soon as there's input data available in their input queues.
As a result, operators without dependencies/queues between them can potentially run in parallel, modulo
hardware timing.
For instance, the three loads for `Src`, `Dst`, `W` can be executed simultaneously, and then in the
next step, the two loads for `Dist` and the addition `+` can also run in parallel.

**Memory Ordering.**
While such parallelism is great for performance, it also leads to correctness issues in memory ordering.
To see this, we compile the loop header `for 0 <= e < E` from the same example in the following extended circuit, where the additional
part of the circuit annotated with `LH` (for loop header) will emit a sequence of edge indices
`0 .. E - 1` to the loop body circuit.
Here, the carry operator (`C`) will forward its first input (`0`) as the initial value for the loop
variable `e`, and then proceed to merge the two inputs at the top depending on the loop condition that
it receives on the third input on the right.

<center>
<img src="/2026/verified-dataflow-compilation/loop-header.svg" style="height: 18em" />

Figure 2. Full dataflow circuit of the example without memory ordering.
</center>

However, now we have an issue with memory ordering.
The loads and stores to `Dist` have various dependencies that are *originally* enforced by the sequential
control flow; e.g., loads in the next iteration may overlap with the store in the previous iteration with
a read-after-write dependency.
These dependencies are now lost due to the parallel semantics of dataflow circuits, since it is possible
that on certain execution schedules, the `LD` of `Dist` in the second iteration runs in parallel with the
`ST` of `Dist` in the first iteration, resulting in a potential *data race*.

For example, suppose edges 0 and 1 share a destination node (`Dst[0] = Dst[1]`).
In the first iteration, `e = 0` is sent to the loop body.
Before the loop body finishes executing `e = 0`, the loop header `LH` can already start the next iteration by sending `e = 1` to the loop body (i.e., the two iterations are executed in a pipelined fashion).
As a result, before `Dist[Dst[0]]` is correctly updated by the final store `ST`, the next iteration may race with it and read a stale value of `Dist[Dst[1]]`.

There are in general two solutions to the memory ordering issue.
The first is to use a *load-store queue* [^dynamatic], which is an additional hardware unit that dynamically
commits memory operations in a safe order.
Out-of-order execution in CPUs (which is also dataflow in a sense) sometimes uses load-store queues for
correct memory ordering.

However, we are focusing on a second pure-dataflow approach to avoid the additional hardware complexity,
which is to add an additional data dependency as a back-edge from the `ST` to the `LD` of `Dist` to
send a *memory synchronization* signal.
This way, we can make sure that `LD`s of `Dist` will always wait for the `ST` in the previous iteration
to finish, avoiding any data races.
These additional data dependencies are denoted by green edges below in our final dataflow circuit.

<center>
<img src="/2026/verified-dataflow-compilation/full.svg" style="height: 18em" />

Figure 3. Full dataflow circuit of the example with memory ordering.
</center>

In tension with adding synchronization to prevent such data races, the dataflow compiler still needs to extract as much parallelism
as possible and avoid overly synchronizing the dataflow circuit, since otherwise it would lose the
parallelism benefits of the hardware.

**Other Correctness Issues.**
Besides data races, *deadlocks* can also occur because these dataflow circuits are *asynchronous*: operators run independently without a global schedule, coordinating only with their neighbors through queues.
In practice, the queues between operators have a finite buffer size, and a sender has to wait if its output queue
is full, blocking its own execution and potentially the execution of any upstream operators.

In general, a correct dataflow compiler must make sure that over *all possible execution schedules*,
the parallel dataflow circuit behaves equivalently to the source program.
Larger applications may scale to hundreds of operators, such as the following dataflow circuit for computing
SHA-256, compiled by the RipTide [^riptide] dataflow compiler.
Debugging a large dataflow circuit with data races and deadlocks would be a nightmare.

<center>
<img src="/2026/verified-dataflow-compilation/sha256.svg" />

Figure 4. Dataflow circuit for SHA-256.
</center>

## Wavelet: A Formally Verified Dataflow Compiler

The goal of our research is to *formally verify* that the dataflow compiler produces correct dataflow circuits without any concurrency issues mentioned in the previous section.
Since these issues may only show up under rare execution schedules, testing gives little assurance, whereas a formal proof covers all schedules.

We have recently built a prototype dataflow compiler called Wavelet [^wavelet], with its core passes verified
in the [Lean](https://lean-lang.org/) theorem prover, guaranteeing that it always generates correct dataflow circuits.
At a high level, Wavelet first makes memory ordering explicit in the sequential source program, where it is easier to
reason about, and then compiles the program into a dataflow circuit, where memory ordering becomes ordinary data dependencies.
We briefly summarize our approach in this section with examples, and refer the reader to our full paper [^wavelet]
for details.

**Source Language and Type System.**
The input language of Wavelet is a simple imperative language called \\(\mathbb{L}\_{let}\\), which is equipped
with a *capability type system* that tracks which parts of memory are permitted to be accessed, and a construct
called *fence* to soundly mark synchronization points.
Intuitively, in this type system, any memory operation must hold a suitable capability to be well-typed: an operation can only read `A[k]` if it holds a read capability for `A[k]`,
and a unique (write) capability cannot be held by two operations at once.
This tells the compiler which memory operations may conflict and therefore need synchronization.

\\(\mathbb{L}\_{let}\\) currently uses a Rust-like syntax with custom annotations (e.g., `#[cap(...)]` and `fence!()`),
and a lightly abridged example is shown below, where `f`
maps each element of the array `A` from `i` to `n` through another function `g`, whose body is omitted.
```Rust
 1  #[cap(A: uniq @ i..n)]
 2  fn f(i: u32, n: u32) {
 3    if i < n {
 4      let x = load_A(i);
 5      let y = g(x);
 6      fence!();
 7      let () = store_A(i, y);
 8      f(i + 1, n)
 9    } else { () }
10  }
11
12  #[cap()]
13  fn g(x: u32) -> u32 { ... }
```

We only support tail recursion and branching as the two primitive control-flow constructs for a clearer
correspondence to dataflow circuits, but most loops can be easily reduced to this form.
Each function needs to be annotated with an initial *capability*, in this case `A: uniq @ i..n` (line 1), which means
that the function requires a unique (or write) capability for the array `A` from indices `i` to `n`.
In the body, the user adds `fence!()` annotations to insert synchronization points so the type checker can
soundly reclaim used capabilities for future memory operations (omitting a needed fence fails type checking, while extra fences only reduce parallelism).
Here in the example, `load_A(i)` (line 4) consumes the capability for `A[i]`.
In order to type-check `store_A(i, y)` (line 7), which may conflict with `load_A(i)` if run in parallel, we have to add a
`fence!()` (line 6) for synchronization.

**Elaboration.**
Capabilities and fences only exist in the type checker, but a dataflow circuit has no sequential order: an operator can only be made to wait through additional data dependencies.
Therefore, using these capabilities and fence annotations, Wavelet then elaborates the source \\(\mathbb{L}\_{let}\\)
program into an \\(\mathbb{L}^*\_{let}\\) program, which replaces the capability types and fences with data dependencies of explicit permission variables, which intuitively represent necessary memory orderings.
```Rust
1  fn f(i: u32, n: u32, p: uniq A[i..n]) {
2    if i < n {
3      let (p1, p2) = join_split(p);     // p1: uniq A[i], p2: uniq A[i+1..n]
4      let (x, p3) = load_A(i, p1);      // p3: uniq A[i]
5      let y = g(x);
6      let ((), p4) = store_A(i, y, p3); // p4: uniq A[i]
7      f(i + 1, n, p2)
8    } else { () }
9  }
```
Each permission variable denotes a unique or shared permission to a slice of an array and can only be used
at most once (i.e., they are affine).
The permission variables can be manipulated with a special ghost function `join_split(...)`, which combines
the input permissions and splits them in a way that satisfies the subsequent usage of the output permissions.
For example, the store on line 6 needs `p3`, which is only produced by the load on line 4, so the store must
wait for the load, which is exactly what the `fence!()` stood for.

In essence, this elaboration step converts *implicit* memory ordering enforced by sequential control flow
into *explicit* data dependencies, in order to facilitate further compilation to dataflow circuits.
At this point, any two adjacent operations in the program can reorder without affecting the final result,
as long as no data dependency is violated.
In particular, the call to `store_A` (line 6) and the tail recursive call to `f` (line 7) can run in parallel,
since they do not have any data dependencies between them.

This step for converting implicit memory dependencies into explicit data dependencies is inspired by RipTide
[^riptide], except that we formulate it in a more compositional and formal setting.

**Dataflow Compilation.**
In the core passes of Wavelet, we translate this \\(\mathbb{L}^*\_{let}\\) program into a dataflow circuit,
formalized in a dataflow calculus called \\(\mathbb{L}\_{flow}\\).
The compiled example looks like the following.

<center>
<img src="/2026/verified-dataflow-compilation/wavelet-circuit.svg" style="height: 18em" />

Figure 5. Dataflow circuit of `f`.
</center>

In Wavelet, each function is individually compiled to a dataflow circuit, potentially with references to
other functions (like `g` in this circuit), and we have a separate linking pass to syntactically "stitch"
the circuits into one final circuit.
This dataflow circuit can then be optimized and mapped to RDAs like RipTide [^riptide] or further lowered
to hardware designs for dynamically-scheduled HLS.

**Formal Verification.**
In total, Wavelet consists of two front-end passes for type checking and elaboration, two core passes for
translating sequential functions into a single dataflow circuit, and a final pass for optimization and
lowering to backends.
The two core passes are *formalized and verified* in the Lean theorem prover, proving two important properties
about the compiler:

- *Forward Simulation*: The input program is (weakly) simulated by the output dataflow circuit, essentially
  meaning that the dataflow circuit has at least one schedule that provably behaves the same as the input program.
- *Determinacy*: The dataflow circuit has a deterministic result, no matter which execution schedule we choose.

Together, these two properties cover *all* schedules: since *at least one* schedule matches the source program (forward simulation) and *all* schedules produce the exact same result without deadlocking or racing (determinacy), every schedule of the dataflow circuit is guaranteed to match the source program.

Concurrency is what makes it difficult to reason about dataflow circuits, as shown in the previous examples, and determinacy is the important property that we need to show to rule out concurrency issues.
A key novelty of Wavelet's proof methodology is how we reduce the proof effort by showing
determinacy modularly through *permission tokens*, which are ghost values in our proof semantics corresponding to the elaborated permission variables (such as `p1` and `p3`, derived from the source capabilities).
At runtime, synchronization edges simply carry control signals, while in our proof semantics, we view them as carrying ghost permission tokens that travel through the circuit alongside data: an operator can only access memory when it holds the right token, and tokens can be passed along but never copied.
For example, in Figure 5, a single token for `A[i]` flows into `LD A` and then into `ST A`, so the two can never access `A[i]` at the same time, no matter how the circuit is scheduled.
Because compilation and forward simulation are parametric over data values, forward simulation treats permission tokens just like ordinary values and carries the type checker's guarantee of well-formed token usage down to the circuit without inspecting permissions.
Finally, at the circuit level, we prove that every schedule gives the same result whenever this token-usage guarantee holds, after which the permission token payloads are erased to become control signals in hardware.

## Comparison with RipTide and LLVM CIRCT

We compared Wavelet with two existing, unverified dataflow compilers in RipTide [^riptide] and
[LLVM CIRCT](https://circt.llvm.org/), in terms of the performance and resource usage of dataflow circuits
compiled from a collection of 10 benchmark programs from RipTide.
The results are shown below.

<center>
<img src="/2026/verified-dataflow-compilation/eval.svg" />

Figure 6. Evaluation results comparing Wavelet against RipTide (first row) and LLVM CIRCT (second row) on 10 benchmark programs (x-axis). We show the relative performance and area compared to the baseline (RipTide or CIRCT).
</center>

RipTide is an RDA focusing on energy efficiency and general-purpose programmability, and we used dataflow-level
simulators for both RipTide and Wavelet, collecting the number of simulation steps and operators in the compiled
dataflow circuit.
In the comparison, we also include results for the RipTide compiler without the *streamification* optimization,
which replaces a set of operators that compute the loop variable and condition with a single `Stream` operator.
Since Wavelet does not have this dataflow graph rewrite, excluding it yields a fairer comparison of the base
compilation strategies.
Overall, without the stream operator, Wavelet is 1.69\\(\times\\) slower and produces 2.26\\(\times\\) larger
dataflow circuits than RipTide.
We attribute this gap to the different memory ordering strategy in Wavelet, which induces more synchronization
signals than RipTide.

[CIRCT](https://circt.llvm.org/) is a collection of MLIR-based IRs and compilers for hardware design, and we are
specifically using a compilation pipeline in CIRCT for dynamically-scheduled HLS.
We compile the source programs using both Wavelet and CIRCT to an intermediate MLIR dialect called
[`handshake`](https://circt.llvm.org/docs/Dialects/Handshake/), and then further lower it to RTL designs in
SystemVerilog using CIRCT itself.

Wavelet-compiled dataflow circuits are 1.2\\(\times\\) slower than CIRCT-compiled circuits, but use only about
70% of CIRCT's resources.
The difference in resource usage is mostly due to different control-flow primitives used in CIRCT, which uses
a [`control_merge` operator](https://circt.llvm.org/docs/Dialects/Handshake/#handshakecontrol_merge-circthandshakecontrolmergeop)
for handling jumps between basic blocks.

In general, our results are comparable to hand-optimized unverified dataflow compilers, but the formal verification
of Wavelet does lead to some compromises in performance to trade for more modular proofs and much stronger
formal guarantees.

## Conclusion and Related Work

Wavelet shows that modularly verified compilation to asynchronous dataflow circuits is feasible, while staying
competitive with hand-optimized, unverified compilers.
We hope that our approach provides useful insights for building and verifying future dataflow compilers,
and ultimately helps the wider adoption of asynchronous dataflow architectures.

Dataflow as a general idea has seen wide applications such as in dataflow architectures, stream processing,
and functional reactive programming.
If you are interested in reading more, here are some references to recent papers on programming languages
and formal verification for these topics:

- Languages and formal verification for asynchronous dataflow
  + Graphiti: Formally Verified Out-of-Order Execution in Dataflow Circuits, Herklotz et al., ASPLOS 2026.
  + Ripple: Asynchronous Programming for Spatial Dataflow Architectures, Ghosh et al., PLDI 2025.
  + A Mechanized Semantics for Dataflow Circuits, Law et al., OOPSLA 2025.
- Types and semantics for stream processing
  + Flo: A Semantic Foundation for Progressive Stream Processing, Laddad et al., POPL 2025.
  + Stream Types, Cutler et al., PLDI 2024.

## Acknowledgements

This work would not be possible without my awesome collaborators [Yi Cai](https://tracycy.com/),
[Milijana Surbatovich](https://msurbatovich.github.io/), [Joshua Gancher](https://gancher.dev/),
and [Bryan Parno](https://www.andrew.cmu.edu/user/bparno/).
I would like to thank [Stephanie Balzer](https://www.cs.cmu.edu/~balzers/),
[Limin Jia](https://www.andrew.cmu.edu/user/liminjia/), and [Zhihao Zhang](https://jackfram.github.io/),
for their helpful feedback and suggestions on this blog post.

## References and Footnotes

[^ooo]: Out-of-order CPUs still appear sequential, but under the hood, extra hardware looks ahead as the program runs to execute independent instructions at the same time.
<br></br>

[^untagged]: Throughout this post, we focus on untagged and ordered dataflow rather than *tagged-token* dataflow (e.g., Arvind and Nikhil's architecture), where values carry dynamic tags and may reorder.
<br></br>

[^arvind]: Arvind and Rishiyur S. Nikhil. 1990. Executing a Program on the MIT Tagged-Token Dataflow Architecture. IEEE Transactions on Computers 39, 3 (March 1990), 300–318. <https://doi.org/10.1109/12.48862>
<br></br>

[^riptide]: Graham Gobieski, Souradip Ghosh, Marijn Heule, Todd Mowry, Tony Nowatzki, Nathan Beckmann, and Brandon Lucia. 2022. RipTide: A Programmable, Energy-Minimal Dataflow Compiler and Architecture. In Proceedings of the 55th Annual IEEE/ACM International Symposium on Microarchitecture (MICRO ’22), IEEE Press, Chicago, Illinois, USA, 546–564. <https://doi.org/10.1109/MICRO56248.2022.00046>
<br></br>

[^pipestitch]: Nathan Serafin, Souradip Ghosh, Harsh Desai, Nathan Beckmann, and Brandon Lucia. 2023. Pipestitch: An energy-minimal dataflow architecture with lightweight threads. In Proceedings of the 56th Annual IEEE/ACM International Symposium on Microarchitecture (MICRO ’23), Association for Computing Machinery, Toronto, ON, Canada, 1409–1422. <https://doi.org/10.1145/3613424.3614283>
<br></br>

[^ripple]: Souradip Ghosh, Yufei Shi, Brandon Lucia, and Nathan Beckmann. 2025. Ripple: Asynchronous Programming for Spatial Dataflow Architectures. Proc. ACM Program. Lang. 9, PLDI (June 2025). <https://doi.org/10.1145/3729256>
<br></br>

[^tyr]: Nikhil Agarwal, Mitchell Fream, Souradip Ghosh, Brian C. Schwedock, and Nathan Beckmann. 2024. The TYR Dataflow Architecture: Improving Locality by Taming Parallelism. In Proceedings of the 2024 57th IEEE/ACM International Symposium on Microarchitecture (MICRO ’24), IEEE Press, Austin, TX, USA, 1184–1200. <https://doi.org/10.1109/MICRO61859.2024.00089>
<br></br>

[^plasticine]: Raghu Prabhakar, Yaqi Zhang, David Koeplinger, Matt Feldman, Tian Zhao, Stefan Hadjis, Ardavan Pedram, Christos Kozyrakis, and Kunle Olukotun. 2017. Plasticine: A Reconfigurable Architecture For Parallel Patterns. In Proceedings of the 44th Annual International Symposium on Computer Architecture (ISCA ’17), Association for Computing Machinery, Toronto, ON, Canada, 389–402. <https://doi.org/10.1145/3079856.3080256>
<br></br>

[^dynamatic]: Lana Josipović, Radhika Ghosal, and Paolo Ienne. 2018. Dynamically Scheduled High-level Synthesis. In Proceedings of the 2018 ACM/SIGDA International Symposium on Field-Programmable Gate Arrays (FPGA ’18), Association for Computing Machinery, Monterey, CA, USA, 127–136. <https://doi.org/10.1145/3174243.3174264>
<br></br>

[^wavelet]: Zhengyao Lin, Yi Cai, and Milijana Surbatovich. 2026. Let It Flow: A Formally Verified Compilation Framework for Asynchronous Dataflow. Proc. ACM Program. Lang. 10, PLDI (June 2026). <https://doi.org/10.1145/3808263>. [GitHub Repo](https://github.com/plum-umd/wavelet)
