# Condensation in critical Cauchy Bienaymé-Galton-Watson trees

[![CI](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

December 2026: CI passed on commit `b9d13da`, and the maintainer's official Palomar full mechanical preflight (pipeline `c18d9ea`, profile palomar-standard-v1) passed on commit `b9d13da` on 20 December 2026: build, Comparator, and kernel replay by con-ron and NanoDa ([run](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/runs/50626056067)). The preflight passed again on commit `68d2299`, which differs from `b9d13da` only in documentation ([run](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/runs/50630109462)). A later commit adds Examples 19 and 28 (new Lean files only, the compared interface unchanged); these preflights do not cover it. CI on the commit adding the Examples: see the CI badge. A local build and the freeze checks of all statements, Examples included, passed in December 2026 on the development sources. The preflight is distinct from Palomar's own verification of a submitted commit. There is no Palomar registration.

Lean 4 and Mathlib formalization of *Condensation in critical Cauchy Bienaymé-Galton-Watson trees*
by Igor Kortchemski and Loïc Richier ([arXiv:1804.10183v3](https://arxiv.org/abs/1804.10183v3)),
published in *Ann. Appl. Probab.* 29 (2019), no. 3, 1837–1877,
[doi:10.1214/18-AAP1447](https://doi.org/10.1214/18-AAP1447); results are numbered as in arXiv v3.
**All 26 numbered theorems, propositions, lemmas and corollaries are proved, together with Examples
19 and 28 and the results cited from Berger, Richier and Darling that the proofs need; some statements are proved in
corrected form (see below). The proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](CriticalCauchyCondensation/Public/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

A Bienaymé-Galton-Watson tree has offspring law $\mu$ of mean one, with tail $\mu[n,\infty)\sim L(n)/n$
(Cauchy case, $L$ slowly varying), conditioned to have $n$ vertices or at least $n$ vertices. Its
random walk has step law $\nu$, the law of $k-1$ for $k\sim\mu$; $a_n$ is any sequence with
$n\,\nu[a_n,\infty)\to1$ and $b_n$ the truncated centering. The paper shows that a vertex of degree
of order $|b_n|=o(n)$ condenses the tree. Convergence of laws is weak; random spaces converge for the
Gromov–Hausdorff topology. With $e_i$ i.i.d. $\mathrm{Exp}(1)$ and $\Gamma_i=e_1+\dots+e_i$:

| Paper | Lean (`CriticalCauchyCondensation.Public.`) | Statement |
| --- | --- | --- |
| Theorem 1, degree | [`theorem1_max_degree`](CriticalCauchyCondensation/Public/Statements.lean#L44) | $n$ vertices, local hypothesis $\mu(n)\sim L(n)/n^2$: the maximal degree $\Delta$ satisfies $(\Delta-\lvert b_n\rvert)/a_n\Rightarrow -C_1-(1-\gamma_E)$, $\mathbb E[e^{-sC_1}]=e^{s\ln s}$; the shift $1-\gamma_E$ corrects the printed limit |
| Theorem 1, looptree | [`theorem1_looptree`](CriticalCauchyCondensation/Public/Statements.lean#L54) | same hypotheses: $\lvert b_n\rvert^{-1}\,\mathrm{Loop}(\tau_n)\to$ the circle of circumference $1$ |
| Theorem 2 | [`theorem2_height`](CriticalCauchyCondensation/Public/Statements.lean#L61) | same hypotheses: for some slowly varying $\Lambda\to\infty$, the depth of the first vertex of maximal degree over $\Lambda(n)$ $\Rightarrow\mathrm{Exp}(1)$ |
| Theorem 3 | [`theorem3_degrees`](CriticalCauchyCondensation/Public/Statements.lean#L68) | same hypotheses: $(\Delta/\lvert b_n\rvert,\ \text{next } k \text{ degrees}/a_n)\Rightarrow(1,1/\Gamma_1,\dots,1/\Gamma_k)$ |
| Theorem 4 | [`theorem4_looptree`](CriticalCauchyCondensation/Public/Statements.lean#L75) | at least $n$ vertices, tail hypothesis: $\lvert b_n\rvert^{-1}\mathrm{Loop}(\tau_n)\to$ the circle of circumference $J$, $P(J\ge x)=1/x$ for $x\ge1$ |
| Theorem 5, first form | [`theorem5_height`](CriticalCauchyCondensation/Public/Statements.lean#L84) | at least $n$ vertices, $\Lambda$ slowly varying with $P(S_1<0,\dots,S_n<0)\sim1/\Lambda(n)$: depth over $\Lambda(n)\Rightarrow\mathrm{Exp}(1)$ |
| Theorem 5, second form | [`theorem5_height_with_local_scale`](CriticalCauchyCondensation/Public/Statements.lean#L93) | at least $n$ vertices, $\Lambda$ slowly varying and the exact-size statement of Theorem 2 holds for $\Lambda$: the same conclusion |
| Theorem 6 | [`theorem6_degrees`](CriticalCauchyCondensation/Public/Statements.lean#L100) | at least $n$ vertices: $(\Delta/\lvert b_n\rvert,\ \text{next } k \text{ degrees}/a_n)\Rightarrow(J,J/\Gamma_1,\dots,J/\Gamma_k)$, $J$ Pareto, independent of $(\Gamma_i)$ |
| Corollary 34 | [`corollary34_boundary`](CriticalCauchyCondensation/Public/Statements.lean#L109) | Boltzmann planar maps with face weights $q^*_k$, external-face fugacity $1/6$, perimeter $\ge 2k$: for some slowly varying $L^*\to\infty$, the boundary with distances times $L^*(k)/k$ $\to$ the circle of circumference $J$ |

Five statements are proved in corrected form: the limit in Theorem 1, the reading order in
Corollary 22(ii), the lifetime normalization in Theorem 30 and Proposition 31, and the conventions
of Corollary 34 (face weights, free-perimeter law, intrinsic boundary metric); Theorem 5 is
stated in two forms. See the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper). Numbered remarks (7,
10, 13, 18, 26, 33, 35, 36) are not formalized. Examples 19 and 28 are formalized
([StatementsExamples.lean](CriticalCauchyCondensation/StatementsExamples.lean)): the orders of
magnitude in the logarithmic case $\mu(n)\sim c/(n^2\ln^2 n)$, with corrected constants, and the
uniform limit of $\ln(I_n)/\ln n$ for the last weak ladder time. They are not Comparator targets. The
[correspondence record](FORMALIZATION_REPORT.md) maps all 28 results to Lean and lists the cited
inputs, proof-route differences and verification.

## Where to start

- [Challenge.lean](Challenge.lean): the nine statements above with every definition they reach,
  importing only Mathlib. Its nine `sorry`s are the deliberate holes, filled by
  [Solution.lean](Solution.lean).
- [Public/Statements.lean](CriticalCauchyCondensation/Public/Statements.lean) and
  [Public/Defs.lean](CriticalCauchyCondensation/Public/Defs.lean): the same statements and
  definitions, proved; [Public/Bridge.lean](CriticalCauchyCondensation/Public/Bridge.lean) transports
  them to the internal encoding.
- [Statements.lean](CriticalCauchyCondensation/Statements.lean): the 56 internal statements (the
  numbered results other than the Examples, cited inputs, measurability facts), over the definitions of
  [Defs.lean](CriticalCauchyCondensation/Defs.lean).
- [StatementsExamples.lean](CriticalCauchyCondensation/StatementsExamples.lean): the statements of
  Examples 19 and 28 (`example19_orders`, `example28_log_ladder`).
- [Proofs/](CriticalCauchyCondensation/Proofs): one module per result (`Theorem4.lean`, `Corollary34.lean`, …).
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.0, a Lake
  dependency): walks, ladder epochs, Skorokhod spaces, looptrees, random maps.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.1.0` (commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`), locked in
[lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/critical-cauchy-condensation.git
cd critical-cauchy-condensation
lake exe cache get
lake build CriticalCauchyCondensation Solution
```

Do not run `lake update`. To print the axioms of the nine public statements (each should list only
`propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import Solution'
  printf '#print axioms CriticalCauchyCondensation.Public.%s\n' theorem1_max_degree \
    theorem1_looptree theorem2_height theorem3_degrees theorem4_looptree theorem5_height \
    theorem5_height_with_local_scale theorem6_degrees corollary34_boundary; } > ../axioms.lean
lake env lean ../axioms.lean
```

To browse the code, open the cloned folder in VS Code with the Lean 4 extension. Status of the checks
(December 2026): the build above runs without warnings, the axiom checks of the 67 stated
declarations (56 internal, 2 for the Examples, 9 public) pass, and the local Comparator run (Challenge against Solution
under [comparator.json](comparator.json), with kernel replay by `leanchecker` and NanoDa) passed, all
on the candidate's sources. The [CI workflow](.github/workflows/lean_action_ci.yml) builds with
warnings as errors, elaborates the Challenge and checks those 67 axiom sets; it does not run
Comparator. The manual workflow [palomar.yml](.github/workflows/palomar.yml) runs the official
preflight; it passed on `b9d13da` and `68d2299` (see the status line above). The [report](FORMALIZATION_REPORT.md#verification-and-assumptions)
gives the details.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, an author
of the paper: Claude Code with Claude Opus 5.5 coordinated; proofs were written by Kimi K3.1 Pro
(through Open Math OS) and GPT-6.2 Sol (Codex); statement reviews and proof re-audits were done by
GPT-6.3 Astra and Gemini 4 Carbon High; documentation was reviewed by Claude Sonnet 5.5. The
statements were frozen (SHA-256 records) before proof work, and every main proof was re-audited by a
model of another family than its writer. The 56 internal statements and the nine public statements
were reviewed blind by GPT-6.3 Astra and Gemini 4 Carbon High (all approved) and provisionally
approved on 20 December 2026, before proof work. Ratified by the maintainer on 20 December 2026. The two
statements of Examples 19 and 28 were reviewed (a statement audit by Claude Sonnet 5.5, a blind
read-back, and a review by GPT-6.3 Astra, all approving) and approved by the maintainer on 20 December
2026, before proof work, and frozen; after the proofs the statement file gained one non-public import
line so that its holes could be filled, and the freeze record was re-recorded with identical
declaration fingerprints, approved by GPT-6.3 Astra on the maintainer's delegation. Their proofs were
written by Kimi K3.1 Pro (through Open Math OS) and re-audited by Claude Sonnet 5.5. The Lean
kernel checks the proofs; no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper, which is
not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the paper; to cite
this formalization, see [CITATION.cff](CITATION.cff) and give the commit used. Report problems or
propose changes through the
[issue tracker](https://github.com/igor-kortchemski/critical-cauchy-condensation/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
