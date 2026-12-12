# Sources and contribution boundaries

## The question and earlier mathematics

1. [mathlove’s question on MathOverflow](https://mathoverflow.net/questions/144208) asks when a power of one sum of consecutive powers can equal another sum at the same upper limit. See also the [original question on Mathematics Stack Exchange](https://math.stackexchange.com/questions/508780).
2. The [partial result on MathOverflow](https://mathoverflow.net/a/144652) and [proof on Mathematics Stack Exchange](https://math.stackexchange.com/a/523491) by mathlove treat two residue classes of the upper limit.
3. Kieren MacMillan and Jonathan Sondow, [Divisibility of Power Sums and the Generalized Erdős–Moser Equation](https://arxiv.org/abs/1010.2275), give the underlying 2-adic valuation of consecutive power sums.

## Connection with Schäffer’s problem

The broader equation asks if a sum of powers can equal an arbitrary perfect power. Here the base of that perfect power must itself be a power sum at the same upper limit. Several individual exclusions in the eighth-power table already follow from prior results.

- The nine entries with odd c have c below 170. They fall within the range of Pintér’s [On the power values of power sums](https://doi.org/10.1016/j.jnt.2006.12.009) for even outer powers above four. See also the [survey of power values](https://research-portal.uu.nl/ws/portalfiles/portal/238796293/978-3-031-52163-8_6.pdf#page=27).
- Five entries have even c at most 42. These fall in the scope of the [Chen, Choi and Houle preprint](https://arxiv.org/abs/2610.28768). Since an eighth power is also a square, the earlier [Jacobson, Pintér and Walsh classification](https://doi.org/10.1090/S0025-5718-03-01465-0) through even c equal to 58 also covers these five. The remaining entry has c equal to 62, beyond their unconditional range.
- [Pintér’s work on finite congruence certificates](https://arxiv.org/abs/2610.33567) also treats perfect powers in sums of powers, including a classification at bounded upper limits in other residue classes.

The proof here reduces the unrestricted range for b equal to eight to a finite table and checks all entries directly. The Lean proof does not depend on these external classifications.

## Left To Solve

The statement is [formalized by @pyaf](https://github.com/lefttosolve2/open-math-agents/pull/12202). This repository states and proves its own partial results. The full conjecture is never used as a hypothesis.

[Earlier.lean](Earlier.lean) contains selected Lean declarations from the Apache 2.0 project [open-math-agents at e8d78d4](https://github.com/lefttosolve2/open-math-agents/tree/e8d78d4a3dd7b81b33d0f7718a2fd4bf22ea08c1). The file retains upstream namespaces and attribution. It uses targeted imports, drops unrelated declarations, removes unused simplification arguments and renames an unused parameter.

| Contributor | Reused result |
|---|---|
| [@futurum-dev](https://github.com/futurum-dev) | [Two-term identity and strict lower bound on c](https://github.com/lefttosolve2/open-math-agents/blob/e8d78d4a3dd7b81b33d0f7718a2fd4bf22ea08c1/reductions/mo-144208.R1.lean) |
| [@wispiANt](https://github.com/wispiANt) | [Congruences, valuation lemmas, integral estimates, the upper bound on the gap and earlier residue exclusions](https://github.com/lefttosolve2/open-math-agents/blob/e8d78d4a3dd7b81b33d0f7718a2fd4bf22ea08c1/reductions/mo-144208.R1.H4.R1.lean) |

Two further contributions are especially relevant.

- [@vikrant1998 in PR #169230](https://github.com/lefttosolve2/open-math-agents/pull/169230) stated the fourth-power step for upper limits at least five and congruent to two modulo four. The PR reports a local proof predating this project. The announcement deserves credit. I did not have that proof to compare with this one.
- [@wispiANt’s additional reduction](https://github.com/lefttosolve2/open-math-agents/blob/e8d78d4a3dd7b81b33d0f7718a2fd4bf22ea08c1/reductions/mo-144208.R1.H4.R1.H2.R1.lean) treats the case of upper limits congruent to five modulo eight, with a large power of two dividing n+3 and a at least two.

## This development

The project combines a comparison after cancelling a power sum, congruences in the remaining residue classes and a finite interval calculation. The generic bounds, the fourth-power proof and the eighth-power certificate are organized in separate modules. The [Left To Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/268116) uses a direct fourth-power estimate for the narrower step. In this repository the fourth-power case follows immediately from the general gap bounds.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) used OpenAI Codex (GPT-6) for the reasoning, Lean formalization, numerical checks, figures and exposition. Additional AI-assisted checks reproduced the candidate list independently. Lean and its kernel checker verify the formal results. These checks do not establish priority, independent human peer review or acceptance by Left To Solve.

Source files, scripts, figures and notes are available under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for upstream credits. External papers and discussion threads retain their own terms.
