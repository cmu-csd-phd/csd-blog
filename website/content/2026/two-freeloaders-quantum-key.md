+++
# The title of your blogpost. No sub-titles are allowed, nor are line-breaks.
title = "Why Two Freeloaders Cannot Share One Quantum Key"
# Date must be written in YYYY-MM-DD format. This should be updated right before the final PR is made.
date = 2026-12-29

[taxonomies]
# Keep any areas that apply, removing ones that don't. Do not add new areas!
areas = ["Theory"]
# Tags can be set to a collection of a few keywords specific to your blogpost.
# Consider these similar to keywords specified for a research paper.
tags = ["quantum cryptography", "copy-protection", "unclonable encryption", "monogamy of entanglement"]

[extra]
author = {name = "Alper Çakan", url = "https://alpercakan.com" }
# The committee specification is  a list of objects similar to the author.
committee = [
    {name = "Bernardo Subercaseaux", url = "https://bsubercaseaux.github.io/"},
    {name = "Ryan O'Donnell", url = "https://www.cs.cmu.edu/~odonnell/"},
    {name = "Jason Li", url = "https://q3r.github.io/"}
]
+++

Suppose you work at a TV broadcasting company that broadcasts its content over satellite. To prevent people from watching without a subscription, you use a cryptographic encryption scheme to encrypt the broadcast. Of course, for the subscribers to be able to watch the content, you need to give them a decryption key. However, if you directly hand them the key, one of them could post it on a website like Reddit, and millions of people would be able to watch the content for free. In fact, the same issue also applies to video games, office programs, and, more recently, AI models — more generally, any computer program. In this post, I will describe recent [joint work](https://eprint.iacr.org/2026/1736) with Amit Behera and Vipul Goyal about protecting software against such leaks, using **quantum computers**.

# Solution attempts with classical computation

Before moving on to our solution that uses quantum computers, let us discuss the prior solution attempts using classical computers. Indeed, companies have been trying to solve this _piracy problem_ for decades, since such leaks threaten their whole business model. Researchers have come up with various approaches to combat this problem. For example, some TV broadcasting companies put the decryption key inside a hardware device (called a _decoder box_), so that the users can use it without being able to extract the key (hopefully). Unfortunately, secure hardware boxes have repeatedly been broken in practice ([Anderson and Kuhn](https://www.usenix.org/conference/2nd-usenix-workshop-electronic-commerce/tamper-resistance-cautionary-note)), for example by measuring their power consumption, or even physically probing the chip inside the box with lab equipment to retrieve the hidden key.

Another approach is called _traitor tracing_ ([Chor, Fiat, and Naor](https://doi.org/10.1007/3-540-48658-5_25)), where each user receives a slightly different key or program with an embedded mark, allowing the company to trace the user who leaked the key. Unfortunately, this is not really a solution either, because finding the person who leaked it does not change the fact that millions of people can now access the program for free.

Yet another approach, common especially for AI models, is to keep the program on the company's servers, let the users send inputs, and only send them the outputs of the program on those inputs. However, this can be quite costly for the company, and the user has to be connected to the Internet to use the program. Further, for some software (such as video games), the latency can make this solution infeasible.

# Information that cannot be cloned

Due to this state of affairs, an area of cryptography called _copy-protection_ has recently gained interest; it aims to solve the piracy problem using mathematical guarantees. In copy-protection, the goal is to find a solution where we can give users a key or a program that they can use on their own device, while provably preventing them from producing two (or more) working copies. However, when the key or the program is just a string of bits, one can always simply copy it. Thus, following [Aaronson](https://arxiv.org/abs/1110.5353), cryptographers have turned their attention to a different computational model, namely quantum computers. Quantum information behaves quite differently from classical strings, and indeed the famous _no-cloning principle_ tells us that quantum states cannot be copied in general.

While the no-cloning principle is promising, note that no-cloning alone does not fully solve our problem, since a pirate _adversary_ does not need to make exact copies of a key, but rather just needs to produce two working copies. Thus, various works in the copy-protection literature had to use advanced cryptographic techniques and complicated proofs to achieve quantum copy-protection for various classes of computer programs. Even worse, the existing security proofs in the literature are for weaker security models that do not capture some realistic attack scenarios (such as our TV broadcasting example, where everyone receives the same broadcast).[^weaker]

In our work, we give a new approach that significantly simplifies the existing proofs, and also proves security guarantees for realistic security models (which were not covered by previous works). In this post, I discuss our new proof approach.

# What it means to copy-protect a key and what we prove

As mentioned above, merely preventing the adversary from producing exact copies of the key is not meaningful. In cryptography, we usually formalize our goal using a _security experiment_ that spells out the details, such as what the adversary can do and what counts as a security break, using theoretical computer science language.

In the security experiment for copy-protection of decryption keys (Figure 1), we consider a _challenger_ who runs the experiment. The adversary (called a _pirate_) is an _efficient_ algorithm (i.e. polynomial time) that receives a quantum decryption key from the challenger. Then, it tries to split the key by processing it however it wants, and prepares two _quantum registers_ (pieces of quantum memory) to be given to two efficient _freeloaders_, Bob and Charlie.

After the split, the challenger encrypts a random bit \\(b\\), and the resulting ciphertext is given to both Bob and Charlie, who are not allowed to communicate. The pirate is said to win if both Bob and Charlie guess \\(b\\) correctly, and we want no efficient pirate to win with probability noticeably better than \\(1/2\\).

![A pirate receives one quantum key and prepares two registers for the freeloaders Bob and Charlie, who cannot communicate. Both receive the same ciphertext, and each outputs a guess for b.](./fig1-experiment.svg)

_Figure 1: Bob and Charlie receive the same ciphertext and try to guess the encrypted bit \\(b\\), without communicating._

While this definition might seem technical and disconnected from realistic scenarios, we note that previous work ([Georgiou and Zhandry](https://eprint.iacr.org/2020/877)) has shown that this is a really strong definition that essentially implies anything we could ask for from a copy-protection scheme. For example, it implies that essentially the best thing the pirate can do is to give the decryption key to one of the freeloaders, say Bob, in which case Charlie will be unable to learn even a single pixel of a movie that is being broadcast without communicating with Bob.

Now, let us discuss why we do not allow Bob and Charlie to communicate. First, note that this restriction only applies after the split, so the pirate can give them anything it wants before that. However, if Bob and Charlie can also communicate after they receive the ciphertext, then Bob can simply decrypt it himself and send the result to Charlie, and no classical or quantum scheme can prevent this. Fortunately, this attack is much less harmful than leaking a key, since Charlie needs to contact Bob every time, similar to the approach where the program is kept on a server. For example, for a video game, the delay of sending every input to Bob would make the game unplayable, and for an office program, Charlie would have to be online and send all of his documents to Bob. Further, Bob has to stay online and serve millions of freeloaders, which is quite costly, and it also makes it much easier for the company to find him and shut him down. In contrast, when a classical key or program is leaked, millions of people can use it for free on their own.

In [our paper](https://eprint.iacr.org/2026/1736), we achieve security under this definition, assuming the cryptographic assumptions of _one-way functions_, which are functions that are easy to compute but hard to invert, and _indistinguishability obfuscation_, which is a tool that allows us to mangle the code of a program into a hard-to-understand format while keeping its functionality. Very recently, Anthropic released a [construction](https://github.com/anthropics/crypto-notes/tree/main/notes/000022-io-from-lpn) of indistinguishability obfuscation under the subexponential hardness of the well-studied Learning Parity with Noise (LPN) problem, and this assumption gives us one-way functions as well. However, we should note that this construction of indistinguishability obfuscation is not practical.

# An informal overview of quantum basics

Before we discuss the new approach, let us quickly go over the basics of quantum information. The simplest quantum informational unit is a _qubit_, which is the quantum analogue of a bit. However, while a classical bit is either \\(0\\) or \\(1\\), the _state_ of a qubit can be any nonzero vector in a two-dimensional vector space, and such vectors are written using the notation \\(|\cdot\rangle\\). Here, while the coordinates of these vectors can be complex numbers in general, real numbers will be sufficient for this post. The standard basis of this space consists of two vectors written as \\(|0\rangle\\) and \\(|1\rangle\\), and is called the _computational basis_. Another commonly used basis is the so-called _Hadamard basis_, which consists of the two vectors

$$
|+\rangle=|0\rangle+|1\rangle, \qquad |-\rangle=|0\rangle-|1\rangle.
$$

Thus, a qubit can be \\(|0\rangle\\) or \\(|1\rangle\\) like a classical bit, but it can also be in a state between the two (like \\(|+\rangle\\)), called a _superposition state_.

More generally, the state of an \\(n\\)-qubit system is a nonzero vector in a \\(2^n\\)-dimensional vector space, whose _computational basis_ consists of the vectors \\(|x\rangle\\) for all \\(n\\)-bit strings \\(x\in\lbrace 0,1\rbrace ^n\\). Thus, \\(n\\) qubits can be in a state \\(|x\rangle\\) like \\(n\\) classical bits, but they can also be in a superposition \\(\sum_{x\in\lbrace 0,1\rbrace ^n}\alpha_x|x\rangle\\) of many strings, where the \\(\alpha_x\\) are real numbers. For example, two qubits can be in the state \\(|00\rangle+|11\rangle\\), which is a superposition of the strings \\(00\\) and \\(11\\).

## Measurements

Physically, we cannot access a qubit's state vector directly, and the only way to extract classical information from a qubit is to _measure_ it. For a single qubit, a measurement is defined by a basis that consists of two orthogonal vectors, say \\(|w_1\rangle\\) and \\(|w_2\rangle\\), and applying it gives us **at random** one of the two outcomes \\(w_1\\) and \\(w_2\\). In more detail, if the state of the qubit is \\(|z\rangle\\), then we get the outcome \\(w_1\\) with probability \\(\cos^2\theta\\), where \\(\theta\\) is the angle between \\(|z\rangle\\) and \\(|w_1\rangle\\), and similarly for \\(w_2\\). For example, \\(|+\rangle\\) is at an angle of \\(45^\circ\\) from both \\(|0\rangle\\) and \\(|1\rangle\\), so measuring it in the computational basis gives us \\(0\\) or \\(1\\) with probability \\(\cos^2 45^\circ=1/2\\) each, while measuring it in the Hadamard basis gives us \\(+\\) with certainty (Figure 2).

More importantly, after the measurement, the state of the qubit becomes the basis vector of the outcome we obtained (it is said to _collapse_ to this state). For example, when we measure \\(|+\rangle\\) in the computational basis and obtain the outcome \\(0\\), the state of the qubit collapses to \\(|0\rangle\\). Note that measuring \\(|+\rangle\\) or \\(|-\rangle\\) in the computational basis gives the same outcome distribution, and also in either case, the resulting state is simply the basis vector of the outcome. Thus, measuring \\(|+\rangle\\) in the computational basis **irreversibly** destroys the information that distinguished it from \\(|-\rangle\\). This also provides some intuition for why an unknown qubit cannot simply be copied.

Of course, we can also measure in other bases. For example, consider the basis that is halfway between the computational and Hadamard bases (i.e. the computational basis rotated by \\(22.5^\circ\\)). Here, both \\(|0\rangle\\) and \\(|+\rangle\\) are at an angle of \\(22.5^\circ\\) from the first basis vector, while both \\(|1\rangle\\) and \\(|-\rangle\\) are at an angle of \\(22.5^\circ\\) from the second one. Thus, measuring \\(|0\rangle\\) or \\(|+\rangle\\) in this basis gives us the first outcome with probability \\(\cos^2 22.5^\circ\approx 0.854\\), and measuring \\(|1\rangle\\) or \\(|-\rangle\\) gives us the second outcome with the same probability (Figure 2).

![Three rows of small drawings of vectors, each showing the state ket plus measured in a different basis. In the computational basis, the state is at 45 degrees from both basis vectors, so the outcome is 0 or 1 with probability one half each, and the state collapses to ket 0 or ket 1. In the halfway basis, the state is at 22.5 degrees from one of the basis vectors, so it collapses to that vector with probability about 0.854. In the Hadamard basis, the state is itself a basis vector, so the outcome is always plus and the state does not change.](./fig2-two-bases.svg)

_Figure 2: Measuring \\(|+\rangle\\) in three different bases._

When we have more than one qubit, measurements are a bit more complicated, although we can still measure in a basis in the same way. In more detail, a basis for \\(n\\) qubits consists of \\(2^n\\) orthogonal vectors of the same length, which we write as \\(|w\rangle\\) for \\(w\in S\\) (e.g. \\(S=\lbrace 0,1\rbrace ^n\\) for the computational basis, and \\(S=\lbrace {+},{-}\rbrace ^n\\) for the Hadamard basis). If we write the state in this basis as \\(\sum_{w\in S}\beta_w|w\rangle\\), then we get the outcome \\(w\\) with probability proportional to \\(\beta_w^2\\) (which is again \\(\cos^2\theta\\), where \\(\theta\\) is the angle between the state and \\(|w\rangle\\)), and the state collapses to \\(|w\rangle\\). For example, the state \\(|00\rangle+|11\rangle\\) can also be written as \\(|{+}{+}\rangle+|{-}{-}\rangle\\). Thus, measuring it in the computational basis gives us \\(00\\) or \\(11\\) with probability \\(1/2\\) each, while measuring it in the Hadamard basis gives us \\({+}{+}\\) or \\({-}{-}\\) with probability \\(1/2\\) each.

Aside from this, there is also a notion of _partial measurement_, which is defined by a basis together with a function \\(f:S\to\lbrace 0,1\rbrace \\). Here, we measure only the value \\(f(w)\\), rather than the outcome \\(w\\) itself. In more detail, let \\(S_0\\) be the set of all \\(w\in S\\) with \\(f(w)=0\\), and let \\(S_1\\) be the set of all \\(w\in S\\) with \\(f(w)=1\\). Then, we get the outcome \\(0\\) with probability proportional to \\(\sum_{w\in S_0}\beta_w^2\\), in which case the state collapses to \\(\sum_{w\in S_0}\beta_w|w\rangle\\), and similarly for the outcome \\(1\\).

For example, consider the state \\(|00\rangle+|11\rangle\\) again, and let us measure in the computational basis, so that \\(f\\) takes a string \\(x_1x_2\in\lbrace 0,1\rbrace ^2\\). If we measure \\(f(x_1x_2)=x_1\\) (i.e. only the first qubit), we get \\(0\\) or \\(1\\) with probability \\(1/2\\) each, and the state collapses to \\(|00\rangle\\) or \\(|11\rangle\\). However, if we measure \\(f(x_1x_2)=x_1\oplus x_2\\), then since \\(f(00)=f(11)=0\\), the outcome is \\(0\\) with certainty, and the state does not change.

In general, observe that if the outcome of a measurement is certain, then the state does not change, and such a measurement is called _gentle_. For example, measuring \\(f(x_1x_2)=x_1\oplus x_2\\) on the state \\(|00\rangle+|11\rangle\\) in the computational basis is gentle, and so is measuring \\(|+\rangle\\) in the Hadamard basis (since the state collapses to \\(|+\rangle\\) itself). This will be important for us later, since a gentle measurement can be repeated as many times as we want (which will allow us to use the same key many times).

# A warm-up with unclonable ciphertexts

To gain some further intuition as to how quantum information can help us create unclonable information, let us start with a different but related question, where we try to make the broadcast/ciphertexts themselves unclonable. More precisely, we consider the security experiment where the challenger encrypts a random bit \\(b\\) and gives the ciphertext to the adversary, who processes it to prepare two quantum registers for Bob and Charlie. After the split, both of them receive the decryption key from the challenger, and the adversary is said to win if both guess \\(b\\) correctly without communicating. This notion is called _unclonable encryption_ ([Broadbent and Lord](https://eprint.iacr.org/2019/257)), and similar to other copy-protection questions, it is impossible with fully classical information. However, it is indeed possible using quantum ciphertexts and classical decryption keys, as we discuss below.

## A one-qubit scheme

Based on an encoding scheme of [Wiesner](https://doi.org/10.1145/1008908.1008920), we can achieve unclonable ciphertexts as follows. To encrypt a bit \\(b\\), we choose one of the two bases (computational or Hadamard) at random, and this basis choice is our secret decryption key. Then, the ciphertext is a single qubit, whose state is given in the table below.

| bit \\(b\\) | computational basis | Hadamard basis |
|:-:|:-:|:-:|
| \\(0\\) | \\(\vert 0\rangle\\) | \\(\vert +\rangle\\) |
| \\(1\\) | \\(\vert 1\rangle\\) | \\(\vert -\rangle\\) |

Now, let us see why this simple scheme already gives us some unclonability. First, note that with the decryption key, we can simply measure the ciphertext state in the correct basis to obtain \\(b\\). However, the adversary does not know the basis, which is only revealed to Bob and Charlie after the split. Thus, if it wants to measure the ciphertext in some basis and copy the measurement outcome, it will have to guess the basis. However, as we discussed above, if it measures in the wrong basis (e.g. if it measures the ciphertext \\(|+\rangle\\) or \\(|-\rangle\\) in the computational basis), the information about \\(b\\) is destroyed irreversibly, which means that Bob and Charlie cannot recover \\(b\\) even after they receive the decryption key. Of course, the adversary is not limited to this simple attack. For example, it can measure in the halfway basis that we saw above, and give the outcome to both Bob and Charlie, in which case both can guess \\(b\\) correctly with probability about \\(0.854\\). Fortunately, this is known to be the best possible attack ([Tomamichel, Fehr, Kaniewski, and Wehner](https://arxiv.org/abs/1210.4359)). Note that this is already meaningful, since with a classical ciphertext, the adversary can simply copy it and win with probability \\(1\\). Of course, \\(0.854\\) is still much larger than \\(1/2\\), so this attack would be considered successful. However, we can reduce the winning probability down to \\(1/2\\) using many independent qubits together with a so-called _randomness extractor_ (which turns a string that is hard to guess into a bit that looks random).

# Back to copy-protection of decryption keys

Let us now return to our original goal, where we want the decryption key (rather than the ciphertext) to be unclonable. Recall from the warm-up that we cannot fully measure a state in both the computational basis and the Hadamard basis, since measuring in one basis destroys the information in the other. Thus, the idea is to use the same principle here, and design a scheme where learning the message requires measuring the decryption key in both bases. Of course, we cannot directly use the qubit above as the key, since it is unclonable only while the basis is hidden. However, a subscriber needs to decrypt the broadcast every day, so they would have to know the basis from the first day, and then they can simply measure the qubit and copy the outcome. Thus, we need a quantum state that can be used to decrypt again and again (which means that decryption should only use gentle measurements, so that the key is not destroyed), but still cannot be copied.

# Coset states

To get such a state, we use the so-called _coset states_ ([Coladangelo, Liu, Liu, and Zhandry](https://arxiv.org/abs/2107.05692)), which consist of \\(n\\) qubits for an even number \\(n\\). Informally, a coset state is a way of hiding two \\(n\\)-bit strings. To define it, we think of \\(n\\)-bit strings as vectors where addition is bitwise XOR, and we choose a random subspace \\(A\\) of dimension \\(n/2\\) along with two random strings \\(s\\) and \\(t\\), although the details of \\(A\\) will not be too important for us. Then, the coset state is defined as

$$
|A_{s,t}\rangle =\sum_{a\in A}(-1)^{a\cdot t}|a+s\rangle,
$$

where \\(a\cdot t\\) denotes the inner product modulo \\(2\\) (i.e. the XOR of the bits of \\(t\\) at the positions where \\(a\\) has a \\(1\\)). In other words, this state is a superposition of all the strings in \\(A+s\\) (i.e. the vector subspace \\(A\\) shifted by \\(s\\), which is called a _coset_), where \\(t\\) only determines the signs. Further, if we write the same state in the Hadamard basis, it becomes a superposition of all the strings in a different coset \\(A^\perp+t\\) (associating \\(+\\) with \\(0\\) and \\(-\\) with \\(1\\)), where now \\(s\\) only determines the signs. Here, \\(A^\perp\\) is the _dual subspace_ (the set of strings whose inner product with every string in \\(A\\) is \\(0\\)). Thus, a coset state hides information in both bases, namely \\(s\\) in the computational basis and \\(t\\) in the Hadamard basis, as in our idea above.

Now, let us see what we can do with a coset state (Figure 3).

- First, we can measure the function \\(f_v(x)=v\cdot x\\) in the computational basis, for any string \\(v\\) of our choice. If \\(v\\) happens to be in \\(A^\perp\\), then for every string \\(a+s\\) in our superposition, we have \\(v\cdot(a+s)=v\cdot s\\), since \\(v\cdot a=0\\). Thus, the outcome is always \\(v\cdot s\\), and this measurement is gentle.
- Similarly, we can measure the function \\(f_u(x)=u\cdot x\\) in the Hadamard basis (again associating \\(+\\) with \\(0\\) and \\(-\\) with \\(1\\)). If \\(u\\) happens to be in \\(A\\), then for every string \\(a+t\\) in \\(A^\perp+t\\), we have \\(u\cdot(a+t)=u\cdot t\\), since \\(u\cdot a=0\\). Thus, the outcome is always \\(u\cdot t\\), and this measurement is also gentle.
- We can also measure all the qubits in the computational basis, which gives us a uniformly random string from \\(A+s\\). However, the state then collapses to this string, so all the information about \\(t\\) is destroyed.
- Similarly, measuring all the qubits in the Hadamard basis gives us a uniformly random string from \\(A^\perp+t\\), but it destroys all the information about \\(s\\).

Note that we do not need to know \\(A\\) (or \\(s\\) and \\(t\\)) to apply any of these measurements. However, if we do not know \\(A\\), then we do not know for which strings \\(v\\) and \\(u\\) the measurements of \\(f_v\\) and \\(f_u\\) are gentle. Now, if someone gives us a string \\(v\in A^\perp\\), then we can measure \\(f_v\\) in the computational basis to compute the bit \\(v\cdot s\\) as many times as we want (and similarly, given a string \\(u\in A\\), we can measure \\(f_u\\) in the Hadamard basis to compute the bit \\(u\cdot t\\)).

![A coset state drawn as a shifted line of strings. In the computational basis it is spread over the line A shifted by s, and every string on it has the same inner product with v, which is orthogonal to A. In the Hadamard basis it is spread over the orthogonal line shifted by t, and every string has the same inner product with u.](./fig3-coset-state.svg)

_Figure 3: A coset state in both bases, with cosets drawn as lines._

# Our new monogamy game

Now, the main question is whether an adversary with a single coset state can split it so that two parties can both compute \\(v\cdot s\\) and \\(u\cdot t\\). To formalize this, we introduce a new security experiment, which we call the _decisional coset monogamy game_ ("decisional" means that the guess is a single bit). In this experiment, the adversary receives a coset state from the challenger (without knowing \\(A\\), \\(s\\), and \\(t\\)), and prepares two quantum registers for Bob and Charlie. After the split, the challenger gives random strings \\(u\in A\\) and \\(v\in A^\perp\\) to both Bob and Charlie, and the adversary is said to win if both of them guess the bit \\(b=(v\cdot s)\oplus(u\cdot t)\\) correctly without communicating. Note that this is similar to our security experiment for decryption keys, where the adversary plays the role of the pirate, the coset state plays the role of the key, and \\(u\\) and \\(v\\) play the role of the ciphertext.

## Our main theorem

Of course, the adversary can win this game with probability \\(1/2\\) by simply letting Bob and Charlie both guess \\(0\\). For some intuition, let us consider some other natural strategies for the adversary. First, it can measure all the qubits of the coset state in the computational basis, and give the outcome \\(x\in A+s\\) to both Bob and Charlie. Then, both of them can compute \\(v\cdot x=v\cdot s\\). However, recall that this measurement destroys all the information about \\(t\\), so \\(u\cdot t\\) (and hence \\(b\\)) is a uniformly random bit for both of them. Second, the adversary can give the whole coset state to Bob, who can then compute \\(b\\) as above, but then Charlie has nothing and can only guess \\(b\\) randomly. Finally, the adversary can try the attack from the warm-up, where it measures every qubit in the halfway basis and gives the outcomes to both Bob and Charlie. Recall that for a single qubit, this outcome gives the right bit with probability about \\(0.854\\). However, to compute \\(v\cdot s\\), Bob and Charlie need to XOR the outcomes at all the positions where \\(v\\) has a \\(1\\), and each of these outcomes can be wrong. As a result, if \\(v\\) has \\(k\\) ones, then their value for \\(v\cdot s\\) is typically correct with probability only \\(1/2+0.707^k/2\\), which is very close to \\(1/2\\) since a random \\(v\\) has about \\(n/2\\) ones (and the same holds for \\(u\cdot t\\)). Note that in all of these cases, the adversary wins with probability essentially \\(1/2\\).

In our main theorem, we show that this is essentially the best it can do. More precisely, we show that for any adversary,

$$
\Pr[\text{Bob and Charlie both guess }b]\leq\frac{1}{2}+2^{-\Omega(n)},
$$

where \\(2^{-\Omega(n)}\\) is exponentially small in \\(n\\).

# From the game to decryption keys

Let us now see how we get copy-protected decryption keys from our game. Recall that our idea was to design a scheme where learning the message requires measuring the decryption key in both bases. For this, we use the scheme of [Kitagawa and Yamakawa](https://eprint.iacr.org/2025/1219) (with a new security proof), where the decryption key is simply a coset state. More precisely, to encrypt a bit \\(m\\), we first choose a random bit \\(r\\) and compute two _shares_ of \\(m\\), namely \\(m\oplus r\\) and \\(r\\) (each share alone looks random, but their XOR is \\(m\\)). Then, the ciphertext is a computer program that outputs the first share if its input is from \\(A+s\\), and the second share if it is from \\(A^\perp+t\\). Thus, to learn \\(m\\), we need both shares, where the first one requires the computational basis and the second one requires the Hadamard basis. Of course, if we publish this program as is, anyone can read the shares from its code, so we obfuscate it using indistinguishability obfuscation.

Now to decrypt, we measure a function \\(f\\) on our coset state in the computational basis, where \\(f\\) is the ciphertext program. Note that the program gives the same output \\(m\oplus r\\) for every string in \\(A+s\\), so this measurement is gentle, and the state does not change. This is exactly what allows us to use both bases: since the state is unchanged, we can then do the same in the Hadamard basis, which gives the second share \\(r\\) (again with a gentle measurement). In contrast, if we measured all the qubits of the key in the computational basis, the information in the Hadamard basis would be destroyed, as we discussed above. Finally, we XOR the two shares to get \\(m\\), and since the key is still unchanged, it can be used again and again.

## Why this is secure

Let us now sketch why this scheme is secure. We will give a _reduction_ to our monogamy game, which means that any pirate that breaks our scheme can be used to win the game. In more detail, assume for a contradiction that our scheme is not secure. This means that there is an efficient pirate \\(\mathcal{P}\\) whose two freeloaders \\(\mathcal{B}\\) and \\(\mathcal{C}\\) both guess the encrypted bit \\(b\\) correctly with probability noticeably better than \\(1/2\\), say \\(1/2+\epsilon\\). Using these, we will construct an adversary \\(\mathcal{P}^\prime\\) for our monogamy game, together with \\(\mathcal{B}^\prime\\) and \\(\mathcal{C}^\prime\\) (who play the roles of Bob and Charlie in the game), that wins the game with essentially the same probability \\(1/2+\epsilon\\), which contradicts our main theorem.

The adversary \\(\mathcal{P}^\prime\\) works as follows. First, it receives the coset state \\(|A_{s,t}\rangle\\) from the challenger of our game. Since the decryption key in our scheme is simply a coset state, \\(\mathcal{P}^\prime\\) runs \\(\mathcal{P}\\) on this state, and gives the two registers that \\(\mathcal{P}\\) prepares to \\(\mathcal{B}^\prime\\) and \\(\mathcal{C}^\prime\\). Then, \\(\mathcal{B}^\prime\\) receives \\(u\\) and \\(v\\) from the challenger, and it wants to run \\(\mathcal{B}\\) on its register. However, \\(\mathcal{B}\\) expects a ciphertext that encrypts \\(b\\), and \\(\mathcal{B}^\prime\\) does not know \\(b\\). Thus, \\(\mathcal{B}^\prime\\) instead uses \\(u\\) and \\(v\\) to create the program \\(Q\\), where

$$
Q(x)=v\cdot x\ \text{ if }x\in A+s,\qquad Q(x)=u\cdot x\ \text{ if }x\in A^\perp+t.
$$

Then \\(\mathcal{B}^\prime\\) obfuscates \\(Q\\), runs \\(\mathcal{B}\\) on its register with the obfuscated \\(Q\\) as the ciphertext, and outputs the guess of \\(\mathcal{B}\\). Similarly, \\(\mathcal{C}^\prime\\) creates the same program \\(Q\\), and outputs the guess of \\(\mathcal{C}\\).

Now observe that \\(Q\\) computes the same function as a real ciphertext that encrypts \\(b\\) (Figure 4). Indeed, as we saw above, we have \\(v\cdot x=v\cdot s\\) for every \\(x\in A+s\\), and \\(u\cdot x=u\cdot t\\) for every \\(x\in A^\perp+t\\). Thus, \\(Q\\) outputs \\(v\cdot s\\) on \\(A+s\\) and \\(u\cdot t\\) on \\(A^\perp+t\\). On the other hand, a real ciphertext with \\(r=u\cdot t\\) outputs \\(b\oplus r\\) on \\(A+s\\) and \\(r\\) on \\(A^\perp+t\\), and these are the same values, since \\(b\oplus r=(v\cdot s)\oplus(u\cdot t)\oplus(u\cdot t)=v\cdot s\\). In other words, \\(\mathcal{B}^\prime\\) and \\(\mathcal{C}^\prime\\) create a ciphertext that encrypts \\(b\\), even though they do not know \\(b\\).

![Two programs drawn as boxes. A real ciphertext of the bit b outputs b XOR r on strings from A plus s and r on strings from A-perp plus t, and the XOR of the outputs is b. The program Q, built from u and v, outputs v dot s and u dot t, and the XOR of the outputs is b. After obfuscation, the two cannot be told apart.](./fig4-reduction.svg)

_Figure 4: The program \\(Q\\) computes the same function as a ciphertext that encrypts \\(b\\)._

Now, the security of indistinguishability obfuscation ([Barak et al.](https://doi.org/10.1007/3-540-44647-8_1)) guarantees that if two programs compute the same function, then no efficient algorithm can distinguish their obfuscated versions. Thus, \\(\mathcal{B}\\) and \\(\mathcal{C}\\) cannot distinguish the obfuscated \\(Q\\) from a real ciphertext that encrypts \\(b\\), which means that both of them still guess \\(b\\) correctly with probability essentially \\(1/2+\epsilon\\). Since \\(\mathcal{B}^\prime\\) and \\(\mathcal{C}^\prime\\) output these guesses, \\(\mathcal{P}^\prime\\) wins our monogamy game with probability essentially \\(1/2+\epsilon\\). However, our main theorem says that no adversary can win with probability more than \\(1/2+2^{-\Omega(n)}\\), which is a contradiction, since \\(2^{-\Omega(n)}\\) is exponentially small. (Here, we skipped some details, such as how \\(\mathcal{B}^\prime\\) and \\(\mathcal{C}^\prime\\) test membership in the cosets without knowing \\(A\\), \\(s\\), and \\(t\\), and this is where one-way functions are needed.)

Finally, note that in our game, Bob and Charlie receive the same \\(u\\) and \\(v\\) and only guess a single bit, which is why our proof works when both freeloaders receive the same ciphertext (as in our TV broadcasting example). In contrast, previous proofs ([Coladangelo, Liu, Liu, and Zhandry](https://arxiv.org/abs/2107.05692), [Culf and Vidick](https://quantum-journal.org/papers/q-2022-09-01-791/)) needed each freeloader to produce a whole string from one of the cosets, which requires complicated techniques that only work in the weaker security model where the freeloaders receive independently generated ciphertexts.

# Conclusion

In this post, we saw how quantum information can help us with the software piracy problem. In particular, our main tool was a new monogamy game for coset states, where two parties only need to guess a single bit. This leads to simpler security proofs, and it also handles the realistic scenario where everyone receives the same ciphertext.

While we focused on decryption keys in this post, in [our paper](https://eprint.iacr.org/2026/1736), we use the same approach to achieve copy-protection for a general class of computer programs called _puncturable programs_. An interesting question for future work is which other classes of computer programs can be copy-protected. Finally, we note that these schemes are still far from practical, since they require quantum computers and indistinguishability obfuscation (which is quite slow). Thus, another important direction is to achieve copy-protection using weaker assumptions and more efficient tools.

# Acknowledgments

The figures in this post were prepared with assistance from Claude.

# Footnotes

[^weaker]: Previous works such as [Coladangelo, Liu, Liu, and Zhandry](https://arxiv.org/abs/2107.05692) only prove a weaker notion called _independent challenge security_, where the two copies are tested using two independently generated ciphertexts. In contrast, _identical challenge security_ tests both copies using the same ciphertext (as in a TV broadcast), and the previous proofs do not work in this case. In our work, we prove identical challenge security, and more generally, security for ciphertexts and inputs that are correlated in any way.

# References

-   Scott Aaronson. [Quantum Copy-Protection and Quantum Money](https://arxiv.org/abs/1110.5353). _IEEE Conference on Computational Complexity (CCC)_, 2009.
-   Ross Anderson and Markus Kuhn. [Tamper Resistance - a Cautionary Note](https://www.usenix.org/conference/2nd-usenix-workshop-electronic-commerce/tamper-resistance-cautionary-note). _USENIX Workshop on Electronic Commerce_, 1996.
-   Boaz Barak, Oded Goldreich, Russell Impagliazzo, Steven Rudich, Amit Sahai, Salil Vadhan, and Ke Yang. [On the (Im)possibility of Obfuscating Programs](https://doi.org/10.1007/3-540-44647-8_1). _CRYPTO_, 2001.
-   Amit Behera, Alper Çakan, and Vipul Goyal. [Copy-Protection with Correlated Challenges: Point Functions and More via Decisional Coset Monogamy](https://eprint.iacr.org/2026/1736). _Cryptology ePrint Archive_, Paper 2026/1736.
-   Anne Broadbent and Sébastien Lord. [Uncloneable Quantum Encryption via Oracles](https://eprint.iacr.org/2019/257). _Theory of Quantum Computation, Communication and Cryptography (TQC)_, 2020.
-   Benny Chor, Amos Fiat, and Moni Naor. [Tracing Traitors](https://doi.org/10.1007/3-540-48658-5_25). _CRYPTO_, 1994.
-   Claude. [Obfuscation from LPN alone](https://github.com/anthropics/crypto-notes/tree/main/notes/000022-io-from-lpn). Note 000022 in _crypto-notes_, Anthropic, 2026.
-   Andrea Coladangelo, Jiahui Liu, Qipeng Liu, and Mark Zhandry. [Hidden Cosets and Applications to Unclonable Cryptography](https://arxiv.org/abs/2107.05692). _CRYPTO_, 2021.
-   Eric Culf and Thomas Vidick. [A monogamy-of-entanglement game for subspace coset states](https://quantum-journal.org/papers/q-2022-09-01-791/). _Quantum_, 6:791, 2022.
-   Marios Georgiou and Mark Zhandry. [Unclonable Decryption Keys](https://eprint.iacr.org/2020/877). _Cryptology ePrint Archive_, Paper 2020/877.
-   Fuyuki Kitagawa and Takashi Yamakawa. [Foundations of Single-Decryptor Encryption](https://eprint.iacr.org/2025/1219). _TCC_, 2025.
-   Marco Tomamichel, Serge Fehr, Jędrzej Kaniewski, and Stephanie Wehner. [A monogamy-of-entanglement game with applications to device-independent quantum cryptography](https://arxiv.org/abs/1210.4359). _New Journal of Physics_, 15, 2013.
-   Stephen Wiesner. [Conjugate Coding](https://doi.org/10.1145/1008908.1008920). _ACM SIGACT News_, 15(1):78-88, 1983.
