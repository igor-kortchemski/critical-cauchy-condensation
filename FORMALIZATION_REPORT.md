# Formalization report

Lean 4 formalization of *Condensation in critical Cauchy Bienaymé-Galton-Watson trees* by Igor
Kortchemski and Loïc Richier.

## Purpose and scope

This report records the coverage of the numbered results of the paper, the substantive differences
between the printed and the formal statements, and the verification status. It is the coverage and
correspondence record of the formalization, not a log of Lean edits.

- **Paper and version:** I. Kortchemski and L. Richier, *Condensation in critical Cauchy
  Bienaymé-Galton-Watson trees*, arXiv:1804.10183v3 (the reference version). Results are cited by
  their printed numbers in that version (numbered 1–36).
- **Publication status:** published, Ann. Appl. Probab. 29 (2019), no. 3, 1837–1877,
  doi:10.1214/18-AAP1447.
- **Declared formalization scope:** all 28 numbered results of arXiv v3 that are not remarks: the 26
  numbered theorems, propositions, lemmas and corollaries: Theorems 1–6, 21, 23, 27, 30; Propositions 8, 12, 15, 16, 20, 24, 31;
  Lemmas 9, 11, 17, 29; Corollaries 14, 22, 25, 32, 34; and Examples 19 and 28. Also in scope, because the paper cites them
  and the repository proves them: Lemma 4.3, Theorem 2.4(i), Lemma 7.3 and equation (7.23) of
  Q. Berger (arXiv:1706.07924); Proposition 6.2, the partition function and the identification of
  the boundary of L. Richier (*Limits of the boundary of random planar maps*, arXiv:1704.01950);
  Theorem 4.1 of D. A. Darling (1952); a functional limit theorem for Cauchy random walks and the
  Poisson limit of their large jumps. The numbered remarks (7, 10, 13, 18, 26, 33, 35, 36) are not
  formalized.
- **Compared results (Palomar):** Theorems 1–6 and Corollary 34, as nine declarations (Theorems 1
  and 5 are each split in two), restated in `Challenge.lean` over Mathlib-only definitions.
- **Lean repository:** `igor-kortchemski/critical-cauchy-condensation` (to be created), library
  and namespace `CriticalCauchyCondensation`; public statements in
  `CriticalCauchyCondensation.Public`.
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib `v4.35.0` (commit
  `56a005855ea17e0b0958f73ec801ae140b0a1679`); random-trees-lean `v1.1.0` (Lake package `bgw`,
  namespace `BGW`), see "Dependencies".

Every in-scope result is covered by a proved Lean declaration (tables below): all 67 stated
declarations (56 in `Statements.lean`, 2 in `StatementsExamples.lean`, 9 public) are proved. Five statements are proved in
corrected form (Theorem 1, Corollary 22(ii), Theorem 30, Proposition 31, Corollary 34); see
"Corrections to the paper".

### Layout

- `CriticalCauchyCondensation/Statements.lean`: the 56 internal statements: 35 declarations for the
  26 numbered results (some results have several parts, stated as separate declarations), 13 for the
  cited inputs and 8 measurability and probability facts. Definitions are in
  `CriticalCauchyCondensation/Defs.lean`, over the random-trees library.
- `CriticalCauchyCondensation/StatementsExamples.lean`: the two statements of Examples 19 and 28
  (`example19_orders`, `example28_log_ladder`), with the hypothesis structure `LogSquaredLocal`.
- `CriticalCauchyCondensation/Proofs/<Result>.lean` (and subfolders): the proof of each result. The
  Examples are proved in `Proofs/Examples.lean` and `Proofs/Examples/{Analysis,Ladder}.lean`.
- `CriticalCauchyCondensation/Public/Defs.lean`: the definitions of the compared statements, Mathlib
  only. `Public/Statements.lean`: the nine public statements, proved from the internal ones through
  the transport theorems of `Public/Bridge.lean` (equality of the offspring hypotheses, tree laws,
  observables, looptrees, maps and Boltzmann measures between the two encodings).
- `Challenge.lean` (Mathlib only) and `Solution.lean`: the Comparator pair (see "Comparator targets
  and Challenge").

## Result correspondence

Declarations are in the namespace `CriticalCauchyCondensation` and stated in
`CriticalCauchyCondensation/Statements.lean`; the proof modules are in
`CriticalCauchyCondensation/Proofs/` (the Examples in `StatementsExamples.lean`). For the compared results the public statement
(namespace `CriticalCauchyCondensation.Public`, file `Public/Statements.lean`) is listed too.
"Library" is random-trees-lean `v1.1.0`. Hypotheses: `Hμ` is criticality and
$\mu[n,\infty)\sim L(n)/n$ with $L$ positive, measurable, slowly varying; `HμLoc` is criticality
and $\mu(n)\sim L(n)/n^2$; `HX`, `HXLoc` are their analogues for an increment law $\nu$ on $\mathbb Z$
(mean zero, skip-free); `IsNorming ν a` is $n\,\nu[a_n,\infty)\to1$.

| Paper result | Lean declaration | Proof module | Mathematics |
| --- | --- | --- | --- |
| Theorem 1 (degree) | `theorem1_max_degree`; public `theorem1_max_degree` | `Theorem1`, `Theorem1/Degree` | `HμLoc`, norming, $n$ vertices: $(\Delta-\lvert b_n\rvert)/a_n\Rightarrow-C_1-(1-\gamma_E)$; corrected limit |
| Theorem 1 (looptree) | `theorem1_looptree`; public same name | `Theorem1`, `Theorem1/Geometry`, `Theorem1/Walk`, `Theorem1/Height` | $\lvert b_n\rvert^{-1}\mathrm{Loop}(\tau_n)\to$ circle of circumference 1 |
| Theorem 2 | `theorem2_height`; public same name | `Theorem2` | depth of the first maximal-degree vertex over a slowly varying $\Lambda(n)$ $\Rightarrow\mathrm{Exp}(1)$ |
| Theorem 3 | `theorem3_degrees`; public same name | `Theorem3`, `Theorem3/Ranks`, `Theorem3/Walk`, `Theorem3/Bridge`, `RankedAtoms` | joint limit of the maximal degree and the next $k$ ranked degrees |
| Theorem 4 | `theorem4_looptree`; public same name | `Theorem4`, `Theorem4/Geometry`, `Theorem4/Height` | at least $n$ vertices, `Hμ`: looptree $\to$ circle of circumference $J$ |
| Theorem 5 | `theorem5_height`, `theorem5_height_with_local_scale`; public same names | `Theorem5`, `Theorem5/Probability` | depth over $\Lambda(n)\Rightarrow\mathrm{Exp}(1)$, two forms (see "Conventions") |
| Theorem 6 | `theorem6_degrees`; public same name | `Theorem6`, `Theorem6/*` | at least $n$ vertices: degrees $\Rightarrow(J,J/\Gamma_i)$ |
| Proposition 8 | `proposition8_stopped_walk` | `Proposition8` | the Łukasiewicz word of a critical BGW tree has the law of the walk stopped at its first negative position |
| Lemma 9 | `lemma9_height_tail` | `Lemma9` | `Hμ`: $n\,P(\mathrm{height}\ge n)\to0$ |
| Lemma 11 | `lemma11_last_ladder` | `Lemma11` | law of the last weak ladder epoch $I_n$: product of an entrance probability and `weakLadderTail` |
| Proposition 12 | `proposition12_ladder_asymptotics` | `Proposition12` | a common slowly varying $\Lambda$ governs the entrance tail, the weak ladder tail and its partial sums |
| Corollary 14 | `corollary14_ladder_uniform`, `corollary14_entrance_ratio`, `corollary14_big_jump_factor` | `Corollary14` | uniform ratio of ladder tails; entrance tail negligible against the survival tail; $\nu[\lvert b_n\rvert,\infty)\sim\mathrm{survivalTail}(n)\,\mathrm{weakLadderTail}(n)$ |
| Proposition 15 | `proposition15_ladder_cdf`, `proposition15_ladder_sublinear` | `Proposition15` | $P(\Lambda(I_n)/\Lambda(n)\le x)\to x$; $I_n/n\to0$ in probability |
| Proposition 16 | `proposition16_ladder_count` | `Proposition16` | the number of weak ladder times, times `weakLadderTail`$(n)$, $\Rightarrow\mathrm{Exp}(1)$ |
| Lemma 17 | `lemma17_entrance_asymptotics`, `lemma17_ladder_asymptotics` | `Lemma17`, `Lemma17/*` | local estimates for entrance and ladder tails under `HXLoc` |
| Proposition 20 | `proposition20_deleted_bridge` | `Proposition20` | total variation: bridge with its maximal jump deleted vs the free walk, $\to0$ |
| Theorem 21 | `theorem21_excursion_tv` | `Theorem21` | total variation: excursion vs cyclically shifted free walk, $\to0$ |
| Corollary 22 | `corollary22_forced_jump`, `corollary22_reversed_prefix` | `Corollary22`, `Corollary22/Deterministic` | the forced-jump event has probability $\to1$; deterministic identity of the prefix with the reversed walk (corrected reading) |
| Theorem 23 | `theorem23_excursion_path` | `Theorem23` | rescaled excursion path $\Rightarrow$ a jump of size 1 followed by a unit-speed descent |
| Proposition 24 | `proposition24_tree_path` | `Proposition24` | the same limit for the rescaled path of the tree |
| Corollary 25 | `corollary25_index_cdf`, `corollary25_index_sublinear` | `Corollary25`, `Corollary25/*` | position of the first maximal-degree vertex in depth-first order: ladder-scale cdf $\to$ uniform; $U^*/n\to0$ in probability |
| Theorem 27 | `theorem27_meander_tv` | `Theorem27` | total variation: meander vs the three-block law, $\to0$ |
| Lemma 29 | `lemma29_good_event` | `Lemma29` | the good event of the three-block law has probability $\to1$ |
| Theorem 30 | `theorem30_meander_path_lifetime` | `Theorem30` | meander path and lifetime$/n$ converge jointly to the descent from a Pareto jump $J$ and $J$ (corrected normalization) |
| Proposition 31 | `proposition31_tree_path_lifetime` | `Proposition31` | the same for trees with at least $n$ vertices, size$/n$, stopped descent (corrected normalization) |
| Corollary 32 | `corollary32_index_cdf`, `corollary32_index_sublinear` | `Corollary32`, `Corollary32/*` | analogues of Corollary 25 for at least $n$ vertices |
| Corollary 34 | `corollary34_boundary`; public same name | `Corollary34`, `RichierBoundaryLaw` | boundary of Boltzmann maps with perimeter $\ge2k$ $\to$ circle of circumference $J$ (corrected conventions) |
| Example 19 | `example19_orders`; hypothesis `LogSquaredLocal μ c` | `Examples`, `Examples/Analysis` | `μ` critical, $c>0$, $\mu(n)\sim c/(n^2\ln^2 n)$: for any norming, $a_n\sim cn/\ln^2 n$, $b_n\sim-cn/\ln n$, $P(\lvert X\rvert\ge\lvert b_n\rvert)\sim1/(n\ln n)$, $P(\zeta\ge n)\sim1/(cn)$, $P(T_1>n)\sim c/\ln n$; corrected constants, from Lemma 17 and Corollary 14 |
| Example 28 | `example28_log_ladder` | `Examples`, `Examples/Ladder` | same hypothesis: $\ln(I_n)/\ln n\Rightarrow$ the uniform law on $[0,1]$, $I_n$ the last weak ladder time of the free walk through time $n$ (the time of the big jump of $Z^{(n)}$); from Proposition 15 |
| Berger, Lemma 4.3 | `berger_lemma43_integrated_tail` | `BergerLemma43` | cited input: asymptotic equivalence of integrated tails at $a_n$, $n\ell^*(a_n)$, $\lvert b_n\rvert$ |
| Berger, Theorem 2.4(i) | `berger_theorem24_upper`, `berger_theorem24_local` | `BergerTheorem24`, `BergerTheorem24/Concentration` | cited input: uniform upper bound and local asymptotics for $P(S_n=\lfloor b_n\rfloor+x)$ |
| Berger, Lemma 7.3 | `berger_lemma73_center`, `berger_lemma73_positive` | `BergerLemma73`, `BergerLemma73/Summation` | cited input: $b_n\sim-n\ell^*(a_n)$, $b_n\to-\infty$; asymptotics of $P(S_n>0)$ and its logarithmic sums |
| Berger, (7.23) | `berger_eq723_power_series` | `BergerEq723` | cited input: power-series asymptotics as $s\uparrow1$ |
| Darling, Theorem 4.1 | `darling_theorem41_cauchy_ladder` | `DarlingTheorem41` | cited input: $n\,\mathrm{weakLadderTail}(T_n)$ has a limiting exponential law |
| Functional limit | `cauchy_functional_limit` | `CauchyFunctionalLimit` | cited input: the centered walk converges in the local Skorokhod space to a Cauchy process |
| Poisson limit of large jumps | `cauchy_jumps_poisson`, `ranked_atoms_poisson` | `CauchyJumps/*`, `RankedAtoms/*` | cited input: the jumps of the Cauchy process form a Poisson measure; ranked atoms are $r/\Gamma_i$ |
| Richier, Proposition 6.2 and partition function | `richier_qStar_disk_partition`, `richier_proposition62_qStar` | `RichierPartition/*`, `RichierProposition62/*` | cited input: partition function $\tfrac34 6^k/((k+\tfrac32)(k+\tfrac12))$ and the offspring law identified for the weights $q^*$ |
| Richier, boundary identification | `richier_qStar_boundary_law` | `RichierBoundaryLaw` | cited input: the boundary of the conditioned map has the law of a contracted looptree of a BGW tree with at least $2k+1$ vertices |
| Measurability and probability facts | `measurable_stoppedWord`, `measurable_treeWord`, `measurable_W`, `measurable_deleteMax`, `measurable_Z`, `isProbabilityMeasure_walkLaw`, `isProbabilityMeasure_treeLaw`, `isProbabilityMeasure_νn` | `Measurability` | supporting facts: the pushforward laws in the statements are not trivially zero |

The 56 internal declarations in `Statements.lean` are: 8 for Theorems 1–6, 27 for the other numbered
results (so 35 for the 26 numbered theorems, propositions, lemmas and corollaries), 13 for the cited
inputs and 8 measurability and probability facts. The two statements of Examples 19 and 28 are in
`StatementsExamples.lean`. The proof module restates the hypothesis `LogSquaredLocal` as
`Examples.LogSquaredHyp`, with the same fields, to avoid an import cycle.
The mathematics column is a summary; the statements and their docstrings are authoritative.

## Definitions and encoding

The compared statements are over Mathlib-only definitions (`Public/Defs.lean`, restated in
`Challenge.lean`); the internal statements use the definitions of `Defs.lean` and the library.
The transport theorems of `Public/Bridge.lean` identify the two.

- **Offspring and increments.** `μ : PMF ℕ`; `stepLaw μ` is the law of $k-1$, $k\sim\mu$.
  `Hμ` and `HμLoc` as above. The paper's non-degeneracy assumptions $\mu(0)>0$ and
  $\mu(0)+\mu(1)<1$ are not assumed: they follow from mean one and $L>0$.
- **Normings.** `IsNorming ν a` is $n\,\nu[a_n,\infty)\to1$ (the sequence $a$ is a hypothesis);
  `b ν a n` is $n\int z\mathbf 1_{\lvert z\rvert\le a_n}\,d\nu$; the statements use $\lvert b_n\rvert$.
- **Trees.** `PlaneTree` is a finite set of addresses (lists of child indices); `treeLaw μ` the BGW
  law; `treeExact μ n` the law conditioned on exactly $n$ vertices (the zero measure when that event
  is null, which happens for infinitely many $n$ if $\mu$ has arithmetic support); `treeAtLeast μ n`
  conditioned on at least $n$ vertices (a one-vertex fallback for a null event, unused under `Hμ`).
  Maximal degree $\Delta$, ranked degrees with multiplicity (extended by zeros), first maximal
  vertex in depth-first (lexicographic) order, and its depth.
- **Walk.** `weakLadderTail ν n` is $P(S_1<0,\dots,S_n<0)=P(T>n)$ for the first weak ascending
  ladder epoch $T$; the paper writes $P(T\ge n)$, and the shift is immaterial since $\Lambda$ is
  slowly varying.
- **Looptrees and Gromov–Hausdorff geometry.** `loopGraph t` is the vertex-carrier looptree
  (each vertex forms a cycle with its children, in order), with its shortest-path metric;
  `scaledLoop c t` multiplies distances by $c$ (a point if $c\le0$); `circleGH r` is the circle of
  circumference $r$ (a point if $r\le0$); `scaleGH` rescales a Gromov–Hausdorff class. Convergence is
  `Weakly` (against bounded continuous functions) on `GHSpace` with its Borel σ-algebra.
- **Limit laws.** `IsCauchyOneLaw ρ`: probability measure with $\mathbb E[e^{-sC_1}]=e^{s\ln s}$,
  $s>0$ (unique); `maxFluctuationLaw ρ` the law of $-C_1-(1-\gamma_E)$; `expOne` the rate-one
  exponential; `JLaw` the Pareto law with tail $1/x$ on $[1,\infty)$; `rankedAtoms` gives
  $r/\Gamma_i$; `localDegreeLimit` and `tailDegreeLimit` are the limits of Theorems 3 and 6.
- **Maps.** `RootedMap m` is a rooted connected genus-zero rotation system on $2m$ darts;
  `vertex` rotates clockwise, the external face is the face of the reverse of the root dart (the
  opposite orientation gives mirror images); `BoundaryMap` adds the one-vertex map. `boundaryGraph`
  joins exterior vertices along external-face edges (pinch points identified) and `boundaryGH` is its
  graph metric. `qStar k` is $6^{1-k}/((2k-3)(2k-1))$ for $k\ge2$, else $0$;
  `freePerimeterMeasure q r` weights a map by $r^{\text{perimeter}/2}$ times the weights of its
  internal faces; `mapAtLeast k` is the measure for `qStar` and $r=1/6$ conditioned on perimeter
  at least $2k$.
- **Lean conventions.** Division by zero is $0$; conditioning on an event of zero or infinite
  mass gives the zero measure. All statements are eventual limits, so such values at finitely many
  $n$ do not matter.
- **Public vs internal.** The public Theorem 1 asserts the existence of the law $\rho$ of $C_1$,
  witnessed by the library's stable law; the other public statements have the same shape as the
  internal ones.

## Corrections to the paper

The items below are corrections to the printed paper (arXiv v3). The corrected forms are the ones
proved in Lean.

### Corrections to statements

1. **Theorem 1: the limit of the maximal degree.** The paper prints $C_1$ as the limit of
   $(\Delta-\lvert b_n\rvert)/a_n$; the limit is $-C_1-(1-\gamma_E)$, $\gamma_E$ Euler's constant.
   *Argument.* With the exact truncation of the centering $b_n$ (eq. defanbn), the scalar limit
   theorem gives $(S_n-b_n)/a_n\to C_1+1-\gamma_E$ when $C_1$ has the printed Laplace transform
   $e^{s\ln s}$. On the event of a unique forced jump (probability $\to1$) the maximal out-degree
   is $-S_{n-1}$, and $b_n\to-\infty$, so $(\Delta-\lvert b_n\rvert)/a_n=-(S_{n-1}-b_n)/a_n
   \to-C_1-(1-\gamma_E)$ (the walk read at $n-1$ has the same limit). The same centering adds the linear drift $t(1-\gamma_E)$ to the Cauchy
   process of the functional limit (eq. cvfonctionnelle); a linear drift does not change the jumps,
   which are all that the degree limits use. The looptree statement of Theorem 1 and the other
   theorems are unaffected.
2. **Corollary 22(ii): reading order.** The forced bridge is cut at its first minimum $m$; the
   prefix of the resulting excursion spells the original increments from $m$ to $n-1$ in forward
   order, while the reversed walk spells them backwards. For the increments
   $[-1,-1,-1,-1,-1,-1,2,0]$ and forced jump $3$ the two printed prefixes are $[0,2,2]$ and
   $[0,0,2]$: the second is the first read in reverse. The formal statement fixes the order: the
   length of the prefix is the last weak ladder time of the reversed walk, and the positions of the
   excursion measured backwards from its end are the positions of the reversed walk
   (`corollary22_reversed_prefix`). This is the identity used in the height proof of Theorem 2.
3. **Theorem 30 and Proposition 31: lifetime over $n$.** The lifetime is normalized by $n$, not
   by $\lvert b_n\rvert$. Under the conditioning the lifetime is at least $n$ and $\lvert b_n\rvert=o(n)$,
   so the printed quotient diverges. The three-block path starts its descent near height
   $J\lvert b_n\rvert$ and loses about $\lvert b_n\rvert$ in $n$ steps; the proof of Theorem 6 in the paper
   already derives lifetime$/n$. Theorem 30 concerns the unstopped meander, which follows the
   descending line after its zero; Proposition 31 uses the tree convention after the terminal hit,
   so its limit is the positive part of that line. Both limits are joint with the same Pareto
   variable.
4. **Corollary 34: four corrections of conventions.**
   - *Face weights.* $q^*_k=\tfrac14\,6^{1-k}\,\Gamma(k-\tfrac32)/\Gamma(k+\tfrac12)\,\mathbf 1_{k\ge2}$,
     that is $6^{1-k}/((2k-3)(2k-1))$; the printed $\Gamma(k+\tfrac52)$ is a misprint, as the
     fixed-perimeter partition values of Richier, $\tfrac34\,6^k/((k+\tfrac32)(k+\tfrac12))$
     (`richier_qStar_disk_partition`), show.
   - *Free-perimeter law at fugacity $1/6$.* Conditioning a family of fixed-perimeter Boltzmann
     laws across different perimeters requires a perimeter distribution. With only inner-face weights
     and unit weight on the external face, the counting measure is not normalizable: the partition
     values above, summed over perimeters, diverge, and so does every tail sum. The statement uses
     the canonical free-perimeter law actually invoked by Richier's argument, with external-face
     fugacity $r=1/6$ per half-perimeter, conditioned on perimeter at least $2k$. Each such event has
     positive finite mass (a plane-tree map with no inner faces has any prescribed perimeter; the
     one-vertex map has perimeter zero), so the laws are probability measures
     (`richier_qStar_boundary_law`).
   - *Intrinsic boundary metric.* The boundary carries the graph metric of the external-face edges
     on the exterior vertices (the scoop graph, pinch points identified), not the metric induced
     from the map.
   - *Height estimate.* The comparison between the contracted looptree (the exact boundary
     representation) and the vertex-carrier looptree costs at most twice the tree height. The
     forest-height estimate of Theorem 4 is extended to the whole tree, by bounding the outside
     component and all child components of the hub; the height is then negligible at the
     condensation scale, which transfers the Gromov–Hausdorff limit.

5. **Example 19: constants and reading.** The paper prints $P(\zeta\ge n)\sim1/(c^2n)$ and
   $P(T_1>n)\sim c^2/\ln n$; the correct constants are $1/(cn)$ and $c/\ln n$.
   *Argument.* Here $L(x)=c/\ln(x)^2$ and $\lvert b_n\rvert\sim cn/\ln n$, so Lemma 17 (i) gives
   $P(\zeta\ge n)\sim nL(\lvert b_n\rvert)/b_n^2\sim1/(cn)$, and Lemma 17 (ii) gives
   $P(T_1>n)\sim\ell^*(\lvert b_n\rvert)\sim c/\ln n$, since $\ell^*(x)\sim c/\ln x$. Both are proved
   in Lean. (The relation of Corollary 14 (iii) holds for both pairs and does not decide.) Also, the printed $P(\lvert X\rvert\ge b_n)$ is read as
   $P(\lvert X\rvert\ge\lvert b_n\rvert)$, since $b_n<0$ (an imprecision).
   The statement is `example19_orders`.

### Remark on the text

The introduction, after Theorem 2, says one can take $\Lambda(n)=\ln(n)/c^2$; with the corrected
constants of Example 19 it should be $\ln(n)/c$. This is not a formalized statement.

### Proof-level slips

None of these affects a statement.

- Proof of Lemma 9: the step needs $L/\ell^*\to0$, the reciprocal of the ratio printed.
- Last sentence of the proof of Proposition 12: it needs $P(T_1>n)\sim1/\Lambda(n)$, matching the
  statement.
- Equation (cvhat): the ratio form is meaningful for $c\ne1$; at $c=1$ one uses the normalized
  difference, whose limit is zero.
- Proof of Theorem 1: the forced jump is $-1-S_{n-1}$, so its out-degree is $-S_{n-1}$. Likewise
  the comparison in the proof of Theorem 6 identifies an out-degree with an increment plus one.

### Conventions

- **Theorem 5 in two forms.** The proof under the tail hypothesis only uses a normalization
  equivalent to $1/P(T_1>n)$. The first form assumes $\Lambda$ slowly varying with
  $P(S_1<0,\dots,S_n<0)\sim1/\Lambda(n)$. The second form reads the paper literally: $\Lambda$ is any
  slowly varying function for which the local statement of Theorem 2 holds for `treeExact`; it is
  assumed under `Hμ` only, so if `treeExact μ n` is the zero measure for infinitely many $n$ (for
  example arithmetic support) the hypothesis is false and the statement is vacuous.
- **Corollary 14 and Lemma 29.** Suprema over an empty index set of nonnegative discrepancies are
  zero; real thresholds at integer times are rounded according to the inequality; the good cylinder
  caps its large-jump search at the length of the path prefix (a sublinear window is below that
  length eventually); the event is nonnegative through step $n$ while the meander conditions on
  nonnegativity through step $n-1$, and the difference is controlled by the negligible gap between
  consecutive entrance tails (Proposition 12).
- **Total variation** is the full variation norm; the paper's convention can differ by a factor of
  two, which does not affect convergence to zero.

### Cited works

No error in a work cited by the paper was found within the reviewed scope.

## Proof-route differences worth knowing

- **Architecture.** The proofs follow the paper's: tree to walk (Proposition 8); exact size by a
  local coupling (Proposition 20, Theorem 21, Corollary 22) giving Theorems 1–3; at least $n$
  vertices by the meander and three-block laws (Theorems 27, 30, Proposition 31) giving Theorems
  4–6. Deterministic geometry of looptrees is shared by Theorems 1 and 4.
- **Theorem 5.** The first form is proved through the three-block coupling: the first
  maximal-degree vertex is an inserted forced jump whose depth is the record count of the reversed
  prefix, compared with the number of ladder times (Proposition 16) up to a negligible error. The
  second form is proved by a mixture over exact sizes: the law conditioned on at least $n$ vertices
  is decomposed along the actual size $m$, the exact-size statement is applied at each $m$, and the
  size$/n$ converges to the Pareto variable, with slow variation of $\Lambda$ holding uniformly.
- **Corollary 34.** Through Richier's identification of the boundary of the conditioned
  Boltzmann map with a contracted looptree of a BGW tree conditioned on at least $2k+1$ vertices,
  whose offspring law satisfies `Hμ` with $L(x)=1/(\ln x)^2$ for large $x$
  (`richier_proposition62_qStar`, `richier_qStar_boundary_law`); then Theorem 4 and the height
  comparison above.
- **Cited inputs.** Berger's results, Darling's theorem, the functional limit, the Poisson limit
  of large jumps and Richier's partition function and identification are proved here rather than
  cited, with statements in the form the proofs use (see the table).
- **Library reuse and `import all`.** Many proofs use results of random-trees-lean. Several proof
  modules `import all` modules of random-trees-lean to reach their private helpers (mostly in
  `BGW.StableTrees.IndexOne`, `BGW.Looptrees`, `BGW.RandomMaps`, `BGW.Probability.RandomWalk` and
  `BGW.Skorokhod`); these helpers are candidates to export in a future library release.

## Dependencies

- Lean `v4.35.0` (`lean-toolchain`); Mathlib `v4.35.0`, commit
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- random-trees-lean `v1.1.0` (https://github.com/igor-kortchemski/random-trees-lean), Apache-2.0, by
  Igor Kortchemski, commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`, Lake package `bgw`.
- Everything is locked in `lake-manifest.json`; do not run `lake update`. The Challenge imports
  Mathlib only.

## Verification and assumptions

All checks below were made in December 2026 on the candidate's sources (a development commit).

- **Build:** passed: local build of `CriticalCauchyCondensation` and `Solution` without warnings.
  The Challenge is elaborated in the Comparator run and by the CI workflow.
- **Axioms:** passed: all 67 stated declarations (56 in `Statements.lean`, 2 in `StatementsExamples.lean`, 9 public) depend exactly on
  `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` and no other axiom.
- **Proof holes:** no `sorry` outside `Challenge.lean`. The Challenge contains nine `sorry`s, all of
  them the nine statements; it has no other hole (checked by reading it and by search).
- **Statement preservation:** the statements were frozen (SHA-256 records) before proof work. The
  56 internal statements, including the corrected ones, were reviewed blind by GPT-6.3 Astra and
  Gemini 4 Carbon High (all approved) and provisionally approved on 20 December 2026, before proof
  work; the nine public statements likewise. Ratified by the maintainer on 20 December 2026. The two
  statements of Examples 19 and 28 were reviewed (statement audit by Claude Sonnet 5.5, a blind
  read-back, and a review by GPT-6.3 Astra, all approving) and approved by the maintainer on 20
  December 2026, before proof work, and frozen. After the proofs the statement file gained one
  non-public import line so that its holes could be filled; the freeze record was re-recorded with
  that line, with identical declaration fingerprints, approved by GPT-6.3 Astra on the maintainer's
  delegation, 20 December 2026.
- **Proof re-audit:** every main proof was re-audited by a model of another family than its writer.
  A human line-by-line review of the proofs is not claimed.
- **Comparator:** passed: a local run on the candidate's sources, with the statement comparison under
  `comparator.json` (nine theorems, permitted axioms, NanoDa enabled), the axiom check, and kernel
  replay by `leanchecker` and NanoDa. This is a local run of the same tools, not the official
  Palomar report.
- **CI:** the workflow `lean_action_ci.yml` (build with warnings as errors, Challenge
  elaboration, axiom check of the 65 declarations then stated) passed on commit `b9d13da` on 20 December 2026
  ([run](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/runs/50621029012)).
  The check now covers 67 declarations; CI on the commit adding the Examples: see the CI badge.
  It does not run Comparator.
- **Official Palomar full preflight:** the maintainer's official Palomar full mechanical preflight (pipeline `c18d9ea`, profile palomar-standard-v1) passed on commit `b9d13da` on 20 December 2026: build, Comparator, and kernel replay by con-ron and NanoDa ([run](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/runs/50626056067)), and again on commit `68d2299`, which differs from `b9d13da` only in documentation ([run](https://github.com/igor-kortchemski/critical-cauchy-condensation/actions/runs/50630109462)). It is distinct from Palomar's own verification of a submitted commit. A later commit adds Examples 19 and 28 (new Lean files only, the compared interface unchanged); it is not covered by these preflights. CI on the commit adding the Examples: see the CI badge. A local build and the freeze checks of all statements, Examples included, passed in December 2026 on the development sources. There is
  no Palomar registration.

Building and kernel checking show that the Lean statements are proved from the listed axioms; they
do not show that the statements say what the paper says, and a Challenge and a Solution can share a
misreading of the paper.

## Comparator targets and Challenge

The Comparator targets are Theorems 1–6 and Corollary 34, as nine declarations:

| Paper | Declaration |
| --- | --- |
| Theorem 1 (degree) | `CriticalCauchyCondensation.Public.theorem1_max_degree` |
| Theorem 1 (looptree) | `CriticalCauchyCondensation.Public.theorem1_looptree` |
| Theorem 2 | `CriticalCauchyCondensation.Public.theorem2_height` |
| Theorem 3 | `CriticalCauchyCondensation.Public.theorem3_degrees` |
| Theorem 4 | `CriticalCauchyCondensation.Public.theorem4_looptree` |
| Theorem 5 (first form) | `CriticalCauchyCondensation.Public.theorem5_height` |
| Theorem 5 (second form) | `CriticalCauchyCondensation.Public.theorem5_height_with_local_scale` |
| Theorem 6 | `CriticalCauchyCondensation.Public.theorem6_degrees` |
| Corollary 34 | `CriticalCauchyCondensation.Public.corollary34_boundary` |

`Challenge.lean` imports Mathlib only and restates every definition reached by the nine
statements: plane trees and BGW laws, the looptree and Gromov–Hausdorff scaling, the limit laws,
rooted maps, the boundary metric and the Boltzmann measures. The Comparator checks that these match
the definitions the Solution uses (`Public/Defs.lean`). Two lemmas are proved inside it (`loopGraph_connected`,
`RootedMap.boundaryGraph_connected`), needed to define metrics. Its holes are the nine statements;
there is no hole inside a definition, and `comparator.json` lists the nine theorems and no
definition. `Solution.lean` imports `Public/Statements.lean` and exports the proved declarations;
it does not import the Challenge. The other numbered results are proved in the library
`CriticalCauchyCondensation` and mapped in the table above; they are not Comparator targets.

## How the formalization was produced

The maintainer, Igor Kortchemski, an author of the paper, directed the work; the formalization was
produced with AI assistance. Claude Code with Claude Opus 5.5 coordinated. Proofs were written by
Kimi K3.1 Pro (through Open Math OS) and GPT-6.2 Sol (Codex). Statement reviews and re-audits were
done by GPT-6.3 Astra and Gemini 4 Carbon High, and documentation reviews by Claude Sonnet 5.5.
Statements were frozen before proof work, and every main proof was re-audited by a model of another
family than its writer. The proofs of Examples 19 and 28 were written by Kimi K3.1 Pro (through Open
Math OS) and re-audited by Claude Sonnet 5.5; their statements were reviewed by Claude Sonnet 5.5 (statement
audit and blind read-back) and GPT-6.3 Astra before proof work. The proofs reuse random-trees-lean by Igor Kortchemski. A human
line-by-line review of the proofs is not claimed.

A different Lean proof can verify a result without verifying the written argument it bypasses. The
proofs follow the paper's architecture; the places where the route differs are listed under "Proof-route
differences worth knowing".

## Unresolved coverage or correspondence obligations

No coverage obligation remains: every in-scope result has a proved declaration. Remaining items:

1. **Remarks** 7, 10, 13, 18, 26, 33, 35, 36 are outside the scope.
