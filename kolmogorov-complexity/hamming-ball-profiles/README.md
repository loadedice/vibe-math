# Q20 · How much complexity can a few bit flips add?

Start with a binary string. Flip up to $r$ bits and keep the most complex string you can reach. Repeat for each possible budget $r$. **Which curves can you get?**

Four natural monotonicity and ball-growth bounds constrain these complexity profiles [[1]](#source-and-next-question). This note shows that those four conditions do not characterize the possible curves: an additional restriction limits how fast excess complexity above log ball volume can rise, separating a valid four-condition curve from every true profile by at least $n/16 - O(\log n)$. A complete characterization remains open.

**Research status** — AI-assisted draft for independent review. Lean checks the candidate's inequalities unconditionally for exact Hamming ball volumes. The argument about Kolmogorov complexity is a written proof.

[Read the proof (PDF)](note.pdf) · [LaTeX source](note.tex) · [Lean proofs](Profile.lean) · [Finite checks](check.py)

## A four-bit example

From `0000`, one flip or fewer reaches `0000`, `1000`, `0100`, `0010` and `0001`. This set is a **Hamming ball**. Its size is five. The plain Kolmogorov complexity $C(y)$ of a string $y$ is the length in bits of its shortest program on a fixed optimal machine. Counting the five strings is easy. Computing their complexities in general is impossible.

For an $n$-bit starting string $x$, write $d_H(x,y)$ for the number of differing positions. The curve and the logarithm of the ball size are

$$
g_x(r)=\max_{d_H(x,y)\le r} C(y),\qquad
L(r)=\log_2 V(r),\qquad V(r)=\sum_{i=0}^{\min(r,n)}\binom ni.
$$

Every complexity profile satisfies four basic necessary conditions [[1]](#source-and-next-question). Roughly, the curve is nondecreasing (P1), starts at $C(x)$ and stays below $n+O(1)$ (P2), gains at most $L(a)+O(\log n)$ over $a$ more flips (P3), and grows at least as fast as a suitable expanding ball (P4). The question is whether every curve passing these tests can be approximated by some $g_x$.

## Why the same string gets counted many times

Consider `0000` and `1110`. There are three ways to get one step along a shortest path between them. Each of `1000`, `0100` and `0010` can reach `1110` in two more flips.

More generally, a target at distance $t$ has $\binom tr$ intermediate strings at distance $r$ along shortest paths. Each has complexity at most $g_x(r)$. Enumerate all strings of at most that complexity and let each vote for every target within $t-r$ flips. A target with many votes can be described by its index in a shorter list of popular targets. The decoder needs no knowledge of $x$.

[Section 2 of the note](note.pdf) extends this count to the whole ball and obtains

$$
g_x(t)-g_x(r)\le L(t-r)-\log_2\binom tr+O(\log n).
$$

That subtraction is enough for the counterexample. A second argument using random orders of bit flips gives a useful general rule for $r\le t$.

$$
g_x(t)-L(t)\le g_x(r)-L(r)+O(\log n).
$$

In words, the excess above log ball size can rise by at most a logarithmic number of bits. Double-counting neighbors between $B_r(x)$ and $B_t(x)$ shows $V(t)\binom{t}{r}\le V(r)V(t-r)$ for $0\le r\le t\le n$, giving the hierarchy

$$
L(t)-L(r)\ \le\ L(t-r)-\log_2\binom tr\ \le\ L(t-r),
$$

with equality at $r=0,t$ and strict inequalities for $0<r<t\le n$. Excess monotonicity is therefore uniformly at least as strong as both the voting bound and (P3) up to $O(\log n)$ error, and asymptotically strictly stronger in suitable regimes—making (P3) redundant.

## A curve that passes the four tests

Take $n=16s$. Define $F$ by the following table, capping every value at $n$. The formulas agree where the ranges meet.

| Radius | Value before the cap |
| --- | --- |
| $0\le r\le s$ | $L(s+r)$ |
| $s\le r\le 2s$ | $L(2s)+L(r-s)$ |
| $2s\le r\le n$ | $L(s)+L(r)$ |

![At length 256 the excess drops to 52.5 bits at radius 16, then climbs to 83.2 bits at radius 32.](profile.png)

The plot shows the first 64 radii for the **constructed function** at $n=256$. A single finite rise cannot settle a claim with an unspecified logarithmic error. The key is what happens as $n$ grows.

Between $s$ and $2s$, the candidate gains exactly $L(s)$ bits. The voting bound limits a true profile’s gain to $L(s)-\log_2\binom{2s}{s}+O(\log n)$ bits. The central binomial coefficient satisfies $\binom{2s}{s}\ge 2^{2s}/(2s+1)$, so the shortfall grows linearly with $n$. One of the two endpoints must therefore be wrong by at least half that difference. For every $x$ of length $n=16s$,

$$
\max_{0\le r\le n}|g_x(r)-F(r)|\ge n/16-O(\log n).
$$

Even allowing errors that are a vanishing fraction of $n$ would leave a gap. Section 3 verifies all four conditions, including intervals crossing the joins, and explains how to round $F$ to an integer curve with an attainable initial complexity for all sufficiently large $n=16s$.

## Reproduce the checks

Run these commands **inside this directory**. Each check is independent.

- **Python 3.8+** — `python3 check.py` uses only the standard library. It checks every radius pair for lengths 16, 32, …, 256 with integer arithmetic. The output reports the rise in $F-L$ from $s$ to $2s$ and the rise divided by $n$. The last row should read `256  30.6771  0.119832`.
- **Lean 4.36.0** — With [elan](https://github.com/leanprover/elan) installed, run `lean Profile.lean`. The local `lean-toolchain` pins the version. Successful checking produces no output. Only Lean's standard library is required.
- **Optional figure** — Run `python3 plot.py` with Matplotlib 3.6+ installed to regenerate [profile.png](profile.png).
- **Optional PDF** — Run `pdflatex note.tex` twice with a standard TeX Live installation to resolve cross-references.

### What Lean proves

[Profile.lean](Profile.lean) avoids real logarithms by working with $W(r)=2^{F(r)}$ and $N=2^n$. Using only Lean's standard library, it proves the abstract `Volume` theorems `P1` through `P4`, defines binomial coefficients and Hamming ball volumes `ball n r` ($V(r)=\sum_{i=0}^{\min(r,n)}\binom{n}{i}$), proves `hammingVolume : Volume (ball n) (2^n)` (including positivity, normalization, monotonicity, the $2^n$ cube bound, and log-concavity / decreasing successive volume ratios), and instantiates the concrete theorems `hammingP1` through `hammingP4` unconditionally. For example, `hammingP4` proves

$$
V(m)\le W(r)\quad\Longrightarrow\quad V(m+a)\le W(r+a).
$$

Rounding, program enumeration, and asymptotic separation remain outside the formalization. The finite tests provide reproducible examples only.

## Source and next question

[1] A. Kozachinskiy and N. Vereshchagin, *Maximal Kolmogorov Complexity in a Hamming Ball*, [arXiv:2609.11362v1](https://arxiv.org/abs/2609.11362v1) (2026), Lemma 2, Proposition 3, and §6.

Do (P1), (P2), (P4), and approximate monotonicity of $g_x(r)-L(r)$ characterize all attainable complexity profiles up to uniform $O(\log n)$ error?
