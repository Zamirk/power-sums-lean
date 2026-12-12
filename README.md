# Fourth and eighth powers of power sums

[![Lean verification](https://github.com/Zamirk/power-sums-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/power-sums-lean/actions/workflows/verify.yml)

**For $b=4$ and $b=8$, there is no solution** to

$$
S_a(n)^b=S_c(n),\qquad S_r(n)=\sum_{k=1}^n k^r,
$$

for any integers $a,c\ge1$ and $n\ge2$. The upper limit is the same on both sides. Lean verifies both results for all such $n$, including the finite calculation for $b=8$.

[The proof](Proof.md) · [Fourth powers](Exponents.lean) · [Eighth powers](Eighth.lean) · [Sources](ATTRIBUTION.md)

## Why this question arises

The familiar identity $(1+2+\cdots+n)^2=1^3+2^3+\cdots+n^3$ holds at every $n$. [MathOverflow 144208](https://mathoverflow.net/questions/144208) asks if the exponent triple $(1,2,3)$ is the only one that works even at a single $n\ge2$, with $b\ge2$. The full conjecture remains open here.

## A finite search for every fixed multiple of four

Suppose $4\mid b$ and $b>0$. A solution would have to meet all these conditions.

| Quantity | Necessary condition | Lean proof |
|---|---|---|
| Gap $\delta=c-ab$ | $b/2<\delta\le b-2$ | [gap_window](Exponents.lean) |
| Even $c$ | $3\delta>2(b-1)$ | [gap_window](Exponents.lean) |
| Upper limit | $n\equiv 2$ or $5\pmod 8$ | [thresholds](Exponents.lean) |
| Exponent $a$ | $a<4(b-1)^2$ | [finite_bounds](Finiteness.lean) |
| Size of $n$ | $2^{a+2}-3\le n\le(a+1)^{b-1}$ | [exponential_threshold and finite_bounds](Finiteness.lean) |

For $b=4$, the gap must be greater than two and at most two. This contradiction proves the fourth-power case.

![Exponent gaps from 1 to b minus 2. None survive for b equal to 4, and only 5 and 6 survive for b equal to 8.](figures/exponent-gaps.svg)

## Why the eighth power takes another step

The two possible gaps are $5$ and $6$, with $1\le a\le195$. Integral estimates give intervals for $n$. Congruences restrict the integers in each interval to one or two arithmetic progressions. Only **15 triples** remain across all 390 intervals.

For example, at $a=7$, $c=62$ the interval is $266237\le n\le266368$. The only allowed integer is $266242$. At that value, the two sides have remainders **37 and 6** on division by 41. The same test distinguishes every pair in the table.

![All fifteen candidate rows, with different remainders modulo 41 for the two sides.](figures/remainders.svg)

[Interval data](figures/intervals.csv) · [Candidate remainders](figures/residues.csv) · [Exponent gaps](figures/gaps.csv)

## Reproduce the checks

Use [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. From the repository root run

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

The [workflow](.github/workflows/verify.yml) compiles nine modules with Lean 4.33.1 and pinned Mathlib. It checks the axiom lists of 79 declarations and replays all nine modules through the kernel. The finite calculation uses `decide +kernel`. Python independently rebuilds the candidate list, checks each remainder by direct summation and regenerates the figures.

[Local Lean log](verification/lean.txt) · [Axiom checks](Audit.lean) · [Checksums](SHA256SUMS)

## Provenance

[PR #268116](https://github.com/lefttosolve2/open-math-agents/pull/268116) submits only the fourth-power step with $n\equiv2\pmod4$ and $n\ge5$. In [PR #169230](https://github.com/lefttosolve2/open-math-agents/pull/169230), @vikrant1998 previously announced a local proof of that step. This repository develops a separate argument, covers all $n\ge2$ and includes the eighth-power case. No priority, human peer review or platform credit is claimed.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)), assisted by OpenAI Codex (GPT-6). Includes upstream Lean results by @futurum-dev and @wispiANt. [Attribution and changes](ATTRIBUTION.md) · [Apache 2.0](LICENSE) · [NOTICE](NOTICE)
