+++
# The title of your blogpost. No sub-titles are allowed, nor are line-breaks.
title = "Want Optimal Tail Latency? Show Some Sympathy for Large Jobs"
# Date must be written in YYYY-MM-DD format. This should be updated right before the final PR is made.
date = 2026-12-10

[taxonomies]
# Keep any areas that apply, removing ones that don't. Do not add new areas!
areas = ["Theory", "Systems"]
# Tags can be set to a collection of a few keywords specific to your blogpost.
# Consider these similar to keywords specified for a research paper.
tags = ["queueing theory", "scheduling", "tail latency", "heavy-tailed workloads", "multi-server systems"]

[extra]
author = {name = "Zhouzi Li", url = "https://li-zhouzi.github.io" }
# The committee specification is  a list of objects similar to the author.
committee = [
    {name = "Weina Wang", url = "https://www.cs.cmu.edu/~weinaw/"},
    {name = "George Amvrosiadis", url = "https://users.ece.cmu.edu/~gamvrosi/"},
    {name = "Zikun Li", url = "https://zikun-li.github.io/"}
]
+++

![A queueing diagram. Jobs arrive at rate lambda into one central queue, drawn as blue bars of different heights with one tall hatched brown bar labeled "a huge job" and shorter bars labeled "small jobs". Arrows lead from the queue to n circles labeled "n servers (cores)", each holding a small blue job. A brace along the bottom reads "response time T: from arrival until done".](./model.png)
*Figure 1: A multi-server system: jobs wait in one central queue and are served by \\(n\\) servers. The height of a job is its size (runtime).*

Figure 1 shows a system of \\(n\\) servers with one central queue.
Jobs arrive over time and wait in the queue.
Whenever a server becomes free, the scheduler picks a waiting job to run on it.
The scheduler may also pause a running job and resume it later without losing work.
Each job, depicted by a rectangle, runs on one server at a time. The size of a job, drawn as its height, is the time it needs to run.
Queueing theorists call this model the M/G/n queue, which indicates that jobs arrive according to a Poisson process and job sizes are independent.

This picture describes many systems that computer scientists use every day.
On a multicore machine, the operating system schedules processes and threads on the cores.
In a compute cluster, a workload manager such as Slurm, or a cluster manager such as Google's Borg, places jobs on machines.
A web server or a database server hands requests and queries to a pool of worker threads.
A GPU cluster runs training jobs and inference requests on its GPUs.
In each of these systems, the servers of Figure 1 are the cores, machines, workers, or GPUs.

In all of these systems, what a user experiences is the *response time* of a job: the time from its arrival until it is done, marked by the brace in Figure 1.
The response time of a job is the time it waits in the queue plus the time it runs.

# Tail latency

Users and operators of these systems care about response time, and the first metric they usually look at is the mean response time.
The mean, however, hides the bad experiences. 
The mean averages over all jobs, so even if the mean latency is low, there could still be quite a few jobs that wait for a very long time: Those jobs lead to very bad experiences of users.
To capture such bad experiences, people look at the *response time tail*, also called *tail latency*: a high percentile of the response time \\(T\\), such as the 99th percentile or above, or equivalently, the probability \\(\mathbb{P}[T > t]\\) that \\(T\\) exceeds a large threshold \\(t\\).
Large online services track exactly such metrics \[[Dean and Barroso 2013](#references)\].

But which percentile, or which threshold \\(t\\), should we look at? In fact, no single tail metric \\(\mathbb{P}[T > t]\\) is enough to capture the performance of the system. For example, one may think the metric \\(\mathbb{P}[T > 0.5\text{ s}]\\) could be a reasonable metric to evaluate the latency of opening a webpage. However, a real system evaluation not only cares about the threshold 0.5 second, but also cares about \\(\mathbb{P}[T > 1\text{ s}]\\), \\(\mathbb{P}[T > 2\text{ s}]\\), etc. All of these tail metrics matter, and simply optimizing any of these could lead to bad performance of others. 

Because of this, people design a metric called the *asymptotic tail*.
Rather than picking any threshold, we look at the whole tail at once, namely how fast \\(\mathbb{P}[T > t]\\) decays as \\(t \to \infty\\).
The asymptotic tail has two advantages.
First, it indicates the behavior of all tail metrics at once, especially of the highest percentiles.
In practice, this lets us compare scheduling policies by one criterion instead of one threshold at a time: A policy with a better asymptotic tail tends to have smaller high percentiles as well, as Figure 3 will illustrate.
Second, it is theoretically tractable, and there is a long line of work on it \[[Boxma and Zwart 2007](#references); [Nuyens, Wierman, and Zwart 2008](#references); [Wierman and Zwart 2012](#references); [Yu and Scully 2024](#references)\].
This lets us prove which policies are tail optimal, rather than test policies one workload at a time, and the theory can even point us to new policies: This is how we found SPLIT, the policy that we will present in this blog.

We call a policy *weakly tail optimal* if it is asymptotically optimal up to a constant factor: As \\(t \to \infty\\), no other policy makes \\(\mathbb{P}[T > t]\\) smaller by more than a constant factor.
We call a policy *strongly tail optimal* if this constant factor is 1.


# Heavy tails and head-of-line blocking

What makes the response time tail hard to control is that job sizes in real computer systems are *heavy-tailed*: Most jobs are small, but a few jobs are huge, and the huge jobs consume most of the compute resources.
For example, Harchol-Balter and Downey \[[1997](#references)\] measured the CPU lifetimes of over one million UNIX processes on academic machines, and showed that the top 1% of jobs could make more than half the load.
More than two decades later, Tirmazi et al. \[[2020](#references)\] analyzed a month-long trace of eight Google Borg clusters and found that the top 1% of jobs consume over 99% of the resources.


We can therefore picture such a workload as a stream of mostly small jobs, with a huge job arriving every now and then.
How a scheduler handles the huge jobs matters a lot, because the huge jobs bring most of the work.
Consider First-Come-First-Served (FCFS) on a single server.
Under FCFS, once a huge job starts, it holds the server until it is done, and every job that arrives in the meantime waits behind it.
Even though most of these jobs are small, they all suffer very large response times: A small job that needs five seconds can end up waiting for an hour.
This phenomenon is called *head-of-line blocking*, and, under heavy-tailed job sizes, it is the main threat to the response time tail.
Indeed, Boxma and Zwart \[[2007](#references)\] show that FCFS is not even weakly tail optimal.
In fact, its response time tail is nearly the most pessimistic one possible.

# One server: avoiding head-of-line blocking is all you need

The cure for head-of-line blocking is to let small jobs go first.
Shortest Remaining Processing Time (SRPT) does exactly this: It always runs the job with the least remaining work.
Under SRPT, a small job that arrives while a huge job is running preempts the huge job right away, so SRPT follows a simple rule: Don't let a huge job block the small jobs.
It turns out that this rule is also all one needs for the response time tail: Nuyens, Wierman, and Zwart \[[2008](#references)\] show that SRPT is strongly tail optimal on a single server under heavy-tailed job sizes.
For a long time, avoiding head-of-line blocking was therefore seen as the final answer for scheduling under heavy-tailed job sizes -- until our recent paper SPLIT \[[Li, Harchol-Balter, and Scheller-Wolf 2027](#references)\].

# Multiple servers: avoiding head-of-line blocking is not enough

Unfortunately, most systems are not single-server systems. 
Most systems in practice have multiple servers, say \\(n\\) servers.
A natural idea is to extend SRPT to SRPT-\\(n\\), which always runs the \\(n\\) jobs with the smallest remaining sizes.
SRPT-\\(n\\) is easy to understand, and it avoids head-of-line blocking just like SRPT: A huge job runs only when fewer than \\(n\\) other jobs are present, so it never blocks the small jobs.
It is therefore natural to believe that SRPT-\\(n\\) is also the best policy for the response time tail.

In our paper \[[Li, Harchol-Balter, and Scheller-Wolf 2027](#references)\], we show that SRPT-\\(n\\) is indeed not a bad idea: It is weakly tail optimal for heavy-tailed job sizes.
However, we also prove that SRPT-\\(n\\) is not strongly tail optimal for any \\(n \ge 2\\).
In other words, some policy has a response time tail that is smaller by a constant factor, so SRPT-\\(n\\) still leaves room for improvement.
On multiple servers, avoiding head-of-line blocking is therefore not enough, and we need a new idea.

# SPLIT: SymPathy for Large jobs Improves Tail latency

The new idea, surprisingly, is to show some sympathy for the largest job.
We propose a policy that we call SymPathy for Large jobs Improves Tail latency, or SPLIT for short.
SPLIT gives the largest job a server of its own, while the other jobs are still run in SRPT order on the remaining servers.

![A queueing diagram of SPLIT. Jobs arrive at rate lambda into one central queue of blue small jobs and one hatched brown huge job. Black arrows lead to n minus 1 servers, bracketed in blue and labeled "n − 1 servers: SRPT". A red arrow leads to one red server holding the hatched huge job, labeled "1 dedicated server: the largest job, run to completion".](./split-policy.png)
*Figure 2: SPLIT in an M/G/n.*

Figure 2 shows how SPLIT works. The \\(n\\) servers are split into two groups: a dedicated server (red) that runs the largest job in the system, and the remaining \\(n-1\\) servers that run SRPT. More precisely,
whenever the dedicated server becomes free, it starts the job with the largest original size in the system and serves that job to completion.
If this job is currently running on one of the other servers, it moves to the dedicated server.
Meanwhile, the other \\(n-1\\) servers (blue) always run the \\(n-1\\) remaining jobs with the smallest remaining sizes, as in SRPT.
If several large jobs are present, all but the largest wait on the SRPT side, where small jobs overtake them.
SPLIT needs no cutoff between small and large jobs: It simply compares the sizes of the jobs currently in the system.

We prove that, for heavy-tailed job sizes, SPLIT is strongly tail optimal whenever the load is not too high, namely whenever \\(n-1\\) of the \\(n\\) servers are enough to stabilize the system.


![A sketch of the normalized tail, Pr[T > t] divided by the best possible tail (y-axis), against the threshold t (x-axis). A dashed line at height 1 is labeled best possible. A gray FCFS line shoots up, labeled not tail optimal. A blue SRPT-n curve rises and levels off above 1, labeled weakly. A red SPLIT curve rises and comes back down to 1, labeled strongly. Circle, square, and triangle markers for the 99th, 99.9th, and 99.99th percentiles drop to the time axis.](./central-figure.png)
*Figure 3: The normalized response time tail, \\(\mathbb{P}[T > t]\\) divided by the best possible tail, against \\(t\\), for a policy that is not tail optimal (FCFS), a weakly tail optimal policy (SRPT-\\(n\\)), and a strongly tail optimal policy (SPLIT).*

Figure 3 shows the simulation result. It confirms that SRPT-\\(n\\) is only weakly tail optimal, and our policy SPLIT is strongly tail optimal.
It also shows that a better asymptotic tail pays off at the finite \\(t\\) that users care about.
The circle, square, and triangle markers show the 99th, 99.9th, and 99.99th percentiles of the response time, and each red marker sits to the left of the blue one, so the strongly tail optimal policy (SPLIT) also has smaller high percentiles.

# Why sympathy helps: It improves the lives of large jobs without blocking small jobs

Recall why SRPT is the right policy on a single server.
On a single server, the huge job and the small jobs share one server, so any time the server spends on the huge job is taken away from the small jobs.
If the scheduler runs the huge job, every small job arriving in the meantime will wait, inheriting the huge job's size as waiting time: This is exactly head-of-line blocking.
SRPT avoids this by giving every small job priority over the huge job. The huge job pays the price: It runs only in the gaps that the small jobs leave over.

Multiple servers change this picture.
While a huge job runs on one server, the other servers can keep serving the small jobs, so a small job that arrives during this time does not have to wait for the huge job.
To keep a huge job from blocking the small jobs, it is therefore no longer necessary to give every small job priority over it.
Even while a few large jobs are running, the small jobs can still flow through the other servers, as long as the load is not too high for these servers to keep up.

SPLIT takes this opportunity.
It gives the largest job a server of its own, so the largest job runs without interruption instead of waiting for the gaps between small jobs.
Meanwhile, the small jobs still get SRPT service on the other \\(n-1\\) servers, so no small job waits behind a huge job.
Roughly speaking, once head-of-line blocking is avoided, the jobs with very large response times are mostly the huge jobs themselves.
By improving the lives of the large jobs without blocking the small jobs, SPLIT improves the response time tail of the whole system.

# The deeper reason: packing

This intuition sounds reasonable, and SPLIT may now seem like the obvious thing to do.
However, it does not fully explain why SPLIT does better.
Imagine a single server that deploys a SPLIT-like policy by giving the huge job a fraction of its capacity and the small jobs the rest.
By the same logic, the small jobs are not blocked, and since the huge jobs dominate the response time tail, improving their experience should help.
Yet on a single server, SRPT is already strongly tail optimal, so no SPLIT-like policy does better.
What is different about multiple servers?

![Two timelines of two servers, both starting at time 0 with the same jobs. Top, SRPT-n: both servers first run blue small jobs; then server 1 runs the hatched huge job alone while server 2 sits idle in gray, labeled "server 2 sits idle for a long time", until a blue dashed line labeled "huge job done". Bottom, SPLIT: server 1, labeled "largest job", runs the hatched huge job from time 0, while server 2 runs all the blue small jobs side by side, labeled "both servers stay busy"; a green dashed line labeled "huge job done" comes much earlier.](./packing.png)
*Figure 4: Two servers that start with one huge job and a batch of small jobs, under SRPT-\\(n\\) (top) and SPLIT (bottom).*

The answer is *packing*, namely how well a policy keeps all servers busy.
Figure 4 shows two servers that start with one huge job and a batch of small jobs.
Under SRPT-\\(n\\) (top), the small jobs go first and occupy both servers.
Then the huge job runs alone on server 1, while server 2 sits idle (gray) for a long time.
Under SPLIT (bottom), the huge job runs on server 1 from the start, and the small jobs run side by side with it on server 2.
In this way, both servers in the system are utilized, and the system "efficiency" is largely improved.
Packing is the more fundamental reason why SPLIT improves the response time tail, and it has no counterpart on a single server.
We refer to the SPLIT paper \[[Li, Harchol-Balter, and Scheller-Wolf 2027](#references)\] for a quantitative version of this argument.

# Takeaway

Looking back, the asymptotic tail is what guided us to SPLIT.
Every high percentile of the response time matters, so optimizing any single percentile directly is not enough.
The asymptotic tail captures all percentiles at once and turns the search into a question: Which policies are asymptotically strongly tail optimal?


![A table. Single server: Don't let a huge job block the small jobs, implies strongly tail optimal, that's all you need. Multiple servers: Don't let a huge job block the small jobs, implies weakly tail optimal; plus a yellow box reading "Sympathy for the largest job", implies strongly tail optimal.](./lesson-2.png)
*Figure 5: The lesson of this post, for heavy-tailed job sizes.*

Figure 5 summarizes the lesson of this post.
On a single server, preventing a huge job from blocking the small jobs is all a scheduler needs for an optimal response time tail.
On multiple servers, avoiding head-of-line blocking is still necessary, but it only gives weak tail optimality.
To be strongly tail optimal, a scheduler also needs sympathy for the largest job.

In a nutshell, if your systems care about tail latency, try SPLIT!

# References

- Boxma, O. and Zwart, B. (2007). Tails in scheduling. *ACM SIGMETRICS Performance Evaluation Review*.
- Dean, J. and Barroso, L. A. (2013). The tail at scale. *Communications of the ACM*.
- Harchol-Balter, M. and Downey, A. B. (1997). Exploiting process lifetime distributions for dynamic load balancing. *ACM Transactions on Computer Systems*.
- Li, Z., Harchol-Balter, M., and Scheller-Wolf, A. (2027). SPLIT: SymPathy for Large jobs Improves Tail latency. *ACM SIGMETRICS*. <https://arxiv.org/abs/2605.13749>
- Nuyens, M., Wierman, A., and Zwart, B. (2008). Preventing large sojourn times using SMART scheduling. *Operations Research*.
- Tirmazi, M., Barker, A., Deng, N., Haque, M. E., Qin, Z. G., Hand, S., Harchol-Balter, M., and Wilkes, J. (2020). Borg: The next generation. *EuroSys*.
- Wierman, A. and Zwart, B. (2012). Is tail-optimal scheduling possible? *Operations Research*.
- Yu, G. and Scully, Z. (2024). Strongly tail-optimal scheduling in the light-tailed M/G/1. *Proceedings of the ACM on Measurement and Analysis of Computing Systems*.
