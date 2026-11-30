# Fluctuation bounds for first-passage percolation

[![CI](https://github.com/nitromannitol/FPP-variance/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-variance/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/FPP-variance/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-variance/actions/workflows/comparators.yml)

A Lean 4 formalization of the two papers

> Scott Armstrong and Ahmed Bou-Rabee,
> [*Curvature and variance in lattice first-passage percolation*](papers/CurvatureVariance.pdf),
> preprint, version of October 31, 2026 (18 pages), formalized in the library `CurvatureVariance`;
>
> Scott Armstrong and Ahmed Bou-Rabee,
> [*Fluctuation bounds for rotationally invariant first-passage percolation*](papers/IsotropicVariance.pdf),
> preprint, version submitted to arXiv on October 30, 2026 (19 pages), formalized in the library
> `IsotropicVariance`.

In first-passage percolation, random weights on the edges of $\mathbb Z^d$, or a random density on
$\mathbb R^d$, define a random metric, and the passage time $T(0,x)$ is the distance from $0$ to
$x$. The two papers prove that the variance of $T(0,x)$ is at most of order
$\vert x\vert^{1-\varepsilon}$ for some $\varepsilon\gt0$, improving Kesten's bound of order
$\vert x\vert$: on $\mathbb Z^d$ in every direction in which the limit shape satisfies a curvature
condition, and for rotationally invariant models on $\mathbb R^d$ in every dimension. The Lean
proofs of the main results use only the standard axioms. The [formalization notes](docs/FORMALIZATION-NOTES.md)
record the statement choices and the scope of the cited results.

## The papers

In first-passage percolation, random weights on the edges of a lattice, or a random density on
space, define a random metric. The *passage time* $T(x,y)$ is the least total weight of a path from
$x$ to $y$, or the least integral of the density along a curve. By subadditivity, $T(0,x)$ grows
linearly: the *time constant* $\mu(x)=\lim_{n\to\infty}T(0,nx)/n$ exists and is a norm. The
question is how far $T(0,x)$ fluctuates around $\mu(x)$.

Kesten proved that the variance of $T(0,x)$ is at most a constant times $\vert x\vert$, and asked
for a bound of order $\vert x\vert^{1-\varepsilon}$ [Kes93, Remark 1]. For a long time, bounds of
order $\vert x\vert/\log\vert x\vert$ were the best known. Basu, Sidoravicius and Sly broke this
barrier for rotationally invariant first-passage percolation in the plane [BSS23, BSS26]. The two
papers modify their induction on scales. The continuum paper proves a power bound for rotationally
invariant models in every dimension. The lattice paper proves it on $\mathbb Z^d$ in every direction
in which the limit shape is curved. Neither paper uses a result of [BSS23] or [BSS26] as an input.
Statement numbers are those of the versions in [`papers/`](papers/).

### The lattice paper

Let $d\ge2$, and give each edge $e$ of $\mathbb Z^d$ a nonnegative random weight $\tau_e$,
independently with a common law $\nu$. The passage time $T(x,y)$ is the infimum of
$\sum_{e\in\pi}\tau_e$ over the nearest-neighbour paths $\pi$ from $x$ to $y$. Let $p_c(d)$ be the
critical probability of bond percolation on $\mathbb Z^d$.

> **Assumption (W).** The law $\nu$ is supported in $[0,\infty)$, $\nu(\lbrace0\rbrace)\lt p_c(d)$,
> and $\int e^{ax}\,\nu(dx)\lt\infty$ for some $a\gt0$.

Under (W), the time constant $\mu(x)=\lim_{n\to\infty}n^{-1}T(0,nx)$ exists almost surely and
extends to a norm on $\mathbb R^d$ [ADH, Theorems 2.1, 2.5 and 2.6].

> **Assumption (Curv).** The unit vector $\xi$ satisfies (Curv) with the constants
> $\delta\in(0,1]$, $r\gt0$, $\Lambda\ge0$ and $\lambda\gt0$ if there are a linear function
> $\ell_H$ and a quadratic form $q_H$ on $H=\xi^\perp$, with $q_H(h)\ge\lambda\vert h\vert^2$, such
> that $\vert\mu(\xi+h)-\mu(\xi)-\ell_H(h)-q_H(h)\vert\le\Lambda\vert h\vert^{2+\delta}$ for every
> $h\in H$ with $\vert h\vert\le r$.

> **Theorem 1.1.** Let $d\ge2$ and let $\nu$ satisfy (W). For all $\delta\in(0,1]$, $r\gt0$,
> $\Lambda\ge0$ and $\lambda\gt0$, there are $\varepsilon\gt0$ and $C\lt\infty$ such that, for every
> unit vector $\xi$ satisfying (Curv) with these constants and every
> $x\in\mathbb Z^d\setminus\lbrace0\rbrace$ within distance $\vert x\vert^{3/4}$ of the ray
> $\mathbb R_+\xi$,
> $\mathbb E\bigl[\exp\bigl(\vert T(0,x)-\mu(x)\vert/(C\vert x\vert^{(1-\varepsilon)/2})\bigr)\bigr]\le2$.

It follows that $\mathrm{Var}[T(0,x)]\le2C^2\vert x\vert^{1-\varepsilon}$ for every such $x$. The
direction need not be rational, and $\varepsilon$ and $C$ do not depend on it. The paper notes that
no direction is known to satisfy (Curv) for any law of the weights.

### The continuum paper

Let $\omega$ be Gaussian white noise on $\mathbb R^d$, $d\ge2$, let $\chi$ be a smooth radial
function supported in the closed unit ball, and let $\psi$ be a continuous function with values
between two positive constants. The random density is $\rho=\psi(\chi\ast\omega)$. The passage time
$T(u,v)$ is the infimum of $\int_\pi\rho(x)\vert dx\vert$ over the rectifiable curves $\pi$ from $u$
to $v$, and the time constant is $\mu=\lim_{t\to\infty}t^{-1}\mathbb E[T(0,te_1)]$.

> **Theorem 1.1.** For the density $\rho=\psi(\chi\ast\omega)$, there are $\varepsilon\gt0$ and
> $C\lt\infty$ such that, for every $x\in\mathbb R^d$ with $\vert x\vert\ge1$,
> $\mathbb E\bigl[\exp\bigl(\vert T(0,x)-\mu\vert x\vert\vert/(C\vert x\vert^{(1-\varepsilon)/2})\bigr)\bigr]\le2$.

> **Assumption A.** The noise $\omega$ is Gaussian white noise or a homogeneous Poisson process on
> $\mathbb R^d$, $d\ge2$. The density $\rho(\omega,x)$ is jointly Borel measurable and
> (1) depends only on the restriction of $\omega$ to the closed unit ball centered at $x$;
> (2) lies between two positive constants;
> (3) satisfies $\rho(\omega\circ g^{-1},gx)=\rho(\omega,x)$ for every composition $g$ of a rotation
> and a translation.

> **Theorem 1.2.** Under Assumption A, there are $\varepsilon\gt0$ and $C\lt\infty$ such that the
> bound of Theorem 1.1 holds for every $x\in\mathbb R^d$ with $\vert x\vert\ge1$.

Theorem 1.2 contains Theorem 1.1. Both imply $\mathrm{Var}[T(0,x)]\le2C^2\vert x\vert^{1-\varepsilon}$
for $\vert x\vert\ge1$.

## The main theorems in Lean

The main theorems are in [`CurvatureVariance/Statements/Main`](CurvatureVariance/Statements/Main)
and [`IsotropicVariance/Statements/Main`](IsotropicVariance/Statements/Main), with the general
probability-space statements in [`IsotropicVariance/Providers`](IsotropicVariance/Providers).
The table links each comparator challenge and the library theorem that supplies its proof.

| Paper | Challenge | Library theorem |
| --- | --- | --- |
| Lattice paper, Theorem 1.1 | [Lattice variance](Audit/LatticeVariance/Challenge.lean) | [`CurvatureVariance.lintegral_exp_passageTime_le`](CurvatureVariance/Statements/Main/LintegralExpPassageTimeLe.lean) |
| Continuum paper, Theorem 1.1 | [Convolution density](Audit/IsotropicMetric/Challenge.lean) | [`IsotropicVariance.Providers.lintegral_exp_passageTime_le_on_measureSpace`](IsotropicVariance/Providers/WhiteNoiseOnProbabilitySpace.lean) |
| Continuum paper, Theorem 1.2, white noise | [White noise](Audit/WhiteNoiseGeneral/Challenge.lean) | [`IsotropicVariance.Providers.lintegral_exp_passageTime_le_of_isWhiteNoise_on_measureSpace`](IsotropicVariance/Providers/WhiteNoiseOnProbabilitySpace.lean) |
| Continuum paper, Theorem 1.2, Poisson process | [Poisson process](Audit/PoissonGeneral/Challenge.lean) | [`IsotropicVariance.Providers.lintegral_exp_passageTime_le_of_isPoissonProcess_on_measureSpace`](IsotropicVariance/Providers/PoissonOnProbabilitySpace.lean) |

The continuum exponential-moment challenges allow arbitrary probability spaces. The
[white-noise and convolution proofs](IsotropicVariance/Providers/WhiteNoiseOnProbabilitySpace.lean)
transport the estimate from the law of the white-noise configuration. The
[Poisson proof](IsotropicVariance/Providers/PoissonOnProbabilitySpace.lean) transports it from
the canonical Poisson carrier. The separate existence companions construct white noise and
Poisson noise on standard Borel probability spaces.

The variance bounds are proved too.

| Statement | Lean declaration |
| --- | --- |
| Lattice paper, the variance bound after Theorem 1.1 | [`CurvatureVariance.Paper.Closing.variance_passageTime_le`](CurvatureVariance/Paper/Closing/Main.lean) |
| Lattice, $\mathrm{Var}~T(0,\lfloor n\xi\rfloor)\le n^{1-\varepsilon}$ for $n\ge n_0$, uniformly in the direction (a corollary that the paper does not state) | [`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform`](CurvatureVariance/Statements/Main/EvariancePassageTimeFloorVertexLeUniform.lean) |
| Lattice, the same bound at one direction, under an expansion of the form of (Curv) on any complementary hyperplane (not in the paper, and not a corollary of Theorem 1.1) | [`CurvatureVariance.evariance_passageTime_floorVertex_le`](CurvatureVariance/Statements/Main/EvariancePassageTimeFloorVertexLe.lean) |

Each continuum variance declaration below also requires a standard Borel ambient probability
space. The bounds have the form
$\mathrm{Var}~T(0,x)\le\vert x\vert^{1-\varepsilon}$, which follows by decreasing $\varepsilon$. Each
holds at the points $te_1$ for $t\ge t_0$, and at every point $x$ with $\vert x\vert\ge r_0$.

| Hypotheses | At the points $te_1$ | At every point $x$ |
| --- | --- | --- |
| Theorem 1.1 | [`variance_passageTime_le`](IsotropicVariance/Statements/Main/VariancePassageTimeLe.lean) | [`variance_passageTime_le_norm`](IsotropicVariance/Statements/Main/VariancePassageTimeLeNorm.lean) |
| Theorem 1.2, white noise | [`variance_passageTime_le_of_isWhiteNoise`](IsotropicVariance/Statements/Main/VariancePassageTimeLeOfIsWhiteNoise.lean) | [`variance_passageTime_le_norm_of_isWhiteNoise`](IsotropicVariance/Statements/Main/VariancePassageTimeLeNormOfIsWhiteNoise.lean) |
| Theorem 1.2, Poisson process | [`variance_passageTime_le_of_isPoissonProcess`](IsotropicVariance/Statements/Main/VariancePassageTimeLeOfIsPoissonProcess.lean) | [`variance_passageTime_le_norm_of_isPoissonProcess`](IsotropicVariance/Statements/Main/VariancePassageTimeLeNormOfIsPoissonProcess.lean) |

These six are in the namespace `IsotropicVariance`.

The continuum overview's endpoint modulus after (1.5) holds in the original slab for transverse
center separation at most $n$.
[`IsotropicVariance.Paper.Closing.overview_modulus_second_moment`](IsotropicVariance/Paper/Closing/OverviewModulusMoment.lean)

The Lean statement of Theorem 1.1 of the lattice paper is

```lean
theorem lintegral_exp_passageTime_le {m : ℕ} (hm : 1 ≤ m) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW m F) (P : Measure (Config m))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm m) (hμ : IsTimeConstant P μ)
    (δ r M c : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ ξ : Pt m, ‖ξ‖ = 1 → AssumptionCWith μ ξ δ r M c →
      ∀ x : Vertex m, x ≠ 0 →
        (∃ β : ℝ, 0 ≤ β ∧ ‖point x - β • ξ‖ ≤ ‖point x‖ ^ (3 / 4 : ℝ)) →
          AEMeasurable (fun ω => (passageTime ω 0 x : ℝ)) P ∧
            ∫⁻ ω, ENNReal.ofReal (Real.exp
                (|(passageTime ω 0 x : ℝ) - μ.1 (point x)| /
                  (C * ‖point x‖ ^ ((1 - ε) / 2)))) ∂P ≤ 2
```

How to read the statements:

- The dimension is $d=m+1$ with `1 ≤ m`. Space is `Pt m`, the product $\mathbb R\times\mathbb R^m$
  with the Euclidean norm, and the lattice is `Vertex m`; `point x` is a vertex as a point of space.
  In the lattice theorems this product only indexes the coordinates; no direction is preferred.
- Lattice model: `F` is the law $\nu$ of the weights and `P` the law of the configuration, with
  independent weights of law `F` (`IsIIDWeights P F`). The time constant is a norm `μ` with
  $T(0,nx)/n\to\mu(x)$ almost surely (`IsTimeConstant P μ`). Both exist under (W) and are unique.
- (W) is `AssumptionW m F`, and (Curv) with its constants is `AssumptionCWith μ ξ δ r M c`, where
  `M` is $\Lambda$, `c` is $\lambda$ and $\xi^\perp$ is `(Submodule.span ℝ {ξ})ᗮ`.
- Continuum model: white noise is `IsWhiteNoise W P` and the Poisson process of intensity `lam` is
  `IsPoissonProcess lam η P`. The density $\psi(\chi\ast\omega)$ is `convolutionDensity χ ψ`, and
  Assumption A is `IsLocalDensity`. The conclusions begin with `∃ μ` and the limit that defines
  $\mu$, so the time constant is shown to exist rather than assumed.
- $\mathbb E[\exp(\cdot)]$ is the Lebesgue integral `∫⁻` with values in $[0,\infty]$, so the bound
  by 2 also asserts that the exponential moment is finite. The constant `C` is a positive real.
- The exponential-moment theorems and the continuum variance bounds also assert that the passage
  time is almost everywhere measurable. The variance is Mathlib's `evariance`, with values in
  $[0,\infty]$, so a finite bound asserts finite variance.

## Results of other works

Every result of other works that the proofs use is stated in [`CurvatureVariance/Statements/Inputs`](CurvatureVariance/Statements/Inputs)
or [`IsotropicVariance/Statements/Cited`](IsotropicVariance/Statements/Cited), in the form the
papers use it, and proved. The lattice declarations are in the namespace `CurvatureVariance`, the
continuum ones in `IsotropicVariance.Cited`.

| Source | Lean declaration | Content |
| --- | --- | --- |
| [ADH, Theorem 2.1] | [`exists_tendsto_passageTime_div`](CurvatureVariance/Statements/Inputs/ExistsTendstoPassageTimeDiv.lean) | Under (W), $T(0,ne_1)/n$ converges almost surely and in $L^1$. |
| [ADH, Theorem 2.5] | [`timeConstant_pos`](CurvatureVariance/Statements/Inputs/TimeConstantPos.lean) | Under (W), $\mu(e_1)\gt0$. |
| [ADH, Theorem 2.6] | [`pos_iff_forall_pos_of_isLatticeSymmetric`](CurvatureVariance/Statements/Inputs/PosIffForallPosOfIsLatticeSymmetric.lean) | A continuous, subadditive, homogeneous function with the symmetries of $\mathbb Z^d$ is positive away from $0$ if and only if it is positive at $e_1$. |
| [ADH, Theorems 2.1, 2.5, 2.6] | [`exists_isTimeConstant`](CurvatureVariance/Statements/Companions/ExistsIsTimeConstant.lean) | Under (W), the time constant exists and extends to a norm. |
| [ADH, Theorem 3.13] | [`measure_abs_passageTime_sub_integral_le`](CurvatureVariance/Statements/Inputs/MeasureAbsPassageTimeSubIntegralLe.lean) | Gaussian concentration of $T(0,x)$ on the scale $\Vert x\Vert_1^{1/2}$. |
| [ADH, Theorem 3.33] | [`integral_passageTime_le_timeConstant_add`](CurvatureVariance/Statements/Inputs/IntegralPassageTimeLeTimeConstantAdd.lean) | $\mathbb ET(0,x)\le\mu(x)+C(\vert x\vert\log\vert x\vert)^{1/2}$. |
| [ADH, Proposition 4.4] | [`ae_exists_isPath_walkCost_eq_passageTime`](CurvatureVariance/Statements/Inputs/AeExistsIsPathWalkCostEqPassageTime.lean) | Geodesics exist almost surely. |
| [Kes86, Proposition 5.8] | [`measure_exists_isPath_walkCost_lt_le`](CurvatureVariance/Statements/Inputs/MeasureExistsIsPathWalkCostLtLe.lean) | Under (W), long self-avoiding paths from the origin have passage time at least a constant times their number of edges, outside an exponentially small probability. |
| [DCT, Theorem 1.1(1)] | [`measure_reachable_sphere_le`](CurvatureVariance/Statements/Inputs/MeasureReachableSphereLe.lean) | Below $p_c(d)$, the probability that the origin is joined to distance $n$ decays exponentially; with it, Kesten's bound holds under (W). |
| — | [`bondCriticalProb_bounds`](CurvatureVariance/Statements/Inputs/BondCriticalProbBounds.lean) | $1/(2d)\le p_c(d)\le1$, so (W) can be met. |
| [BR, Proposition 2.1] | [`variance_mul_log_le_of_entropy_le`](CurvatureVariance/Statements/Inputs/VarianceMulLogLeOfEntropyLe.lean) | The modified Poincaré inequality, in the instance the paper applies. |
| [BLM, Proposition 1] | [`blm_proposition1`](CurvatureVariance/Statements/Inputs/BlmProposition1.lean) | The Efron–Stein inequality. |
| [AKM, Lemma A.1] | [`IsOs.measure_ge_le`](CurvatureVariance/Statements/Inputs/IsOsMeasureGeLe.lean) | Tail bounds for a variable that is $\mathcal O_s$. |
| [AKM, Lemma A.1] | [`isOs_of_measure_ge_le`](CurvatureVariance/Statements/Inputs/IsOsOfMeasureGeLe.lean) | The converse: tail bounds give $\mathcal O_s$. |
| [AKM, Lemma A.3(ii)] | [`IsOs.mul`](CurvatureVariance/Statements/Inputs/IsOsMul.lean) | The product rule for $\mathcal O_s$. |
| [AKM, Lemma A.4] | [`exists_isOs_integral`](CurvatureVariance/Statements/Inputs/ExistsIsOsIntegral.lean) | The sum rule for $\mathcal O_s$. |
| [AKM, Lemma A.1] | [`IsOs.measure_ge_le`](IsotropicVariance/Statements/Cited/IsOsMeasureGeLe.lean) | Continuum library: tail bounds for $\mathcal O_s$. |
| [AKM, Lemma A.1] | [`isOs_of_measure_ge_le`](IsotropicVariance/Statements/Cited/IsOsOfMeasureGeLe.lean) | Continuum library: tail bounds give $\mathcal O_s$. |
| [AKM, Lemma A.4] | [`isOs_integral_of_one_le`](IsotropicVariance/Statements/Cited/IsOsIntegralOfOneLe.lean) | The sum rule for $s\ge1$. |
| [BLM, Corollary 3] | [`blm_corollary3`](IsotropicVariance/Statements/Cited/BlmCorollary3.lean) | Concentration by the entropy method. |
| [BLM, Theorem 7] | [`blm_theorem7`](IsotropicVariance/Statements/Cited/BlmTheorem7.lean) | Concentration by the entropy method, in the case $K=1$ that the paper uses. |
| [HN, Lemma 4.2] | [`hn_lemma4_2`](IsotropicVariance/Statements/Cited/HnLemma42.lean) | A doubling inequality gives a rate of convergence. |
| [BLM, Proposition 1] | [`blm_proposition1`](IsotropicVariance/Statements/Cited/BlmProposition1.lean) | Continuum library: the Efron–Stein inequality. |
| [BR, Proposition 2.1] | [`variance_mul_log_le_of_entropy_le`](IsotropicVariance/Statements/Cited/VarianceMulLogLeOfEntropyLe.lean) | Continuum library: Proposition 1.3 of the paper, in the instance it applies. |

Kesten's bound assumes $\nu(\lbrace0\rbrace)\lt p_T(d)$, the critical value for a finite expected
cluster size. It holds under (W) because $p_T(d)=p_c(d)$ [DCT, Theorem 1.1].

## Deviations and errata

The Lean statements follow the versions of the papers in [`papers/`](papers/), and differ from the
printed statements only in form. [`docs/FORMALIZATION-NOTES.md`](docs/FORMALIZATION-NOTES.md) lists
these 33 deviations, 19 for the lattice paper and 14 for the continuum paper. They are mostly
conventions, explicit quantifiers in place of "sufficiently large", and cited results stated in the
form the papers use. None changes the main results. The same file records where the formal proofs
take a different route from the printed ones.

The author copy of [BLM, Theorem 7] states the moment bound for $0 \leq \lambda < 1/K$.
Its proof gives $0 \leq \lambda < K$. The formalization of the continuum paper uses $K=1$,
where the two ranges coincide. The publisher's text remains unverified.
[Gábor Lugosi's author copy, pp. 5 and 9](https://www.researchgate.net/profile/Gabor-Lugosi/publication/38351791_Concentration_inequalities_using_the_entropy_method/links/0fcfd5112ddfd16893000000/Concentration-inequalities-using-the-entropy-method.pdf).

[`docs/bss-errata`](docs/bss-errata) contains two checked lists of errors and proof gaps in the
papers of Basu, Sidoravicius and Sly: 73 items for [BSS23] and 78 for [BSS26]. They come from a
written review, not from Lean, and neither list refutes a main theorem. Neither paper formalized here
uses a result of [BSS23] or [BSS26].

## Scope

- **Theorem 1.2 of the continuum paper** is stated as two theorems, one for each noise.
- **Lattice statements at $\lfloor n\xi\rfloor$.** The floor is taken coordinatewise
  (`floorVertex`). The uniform bound is a corollary of the variance bound after Theorem 1.1; the
  one-direction bound has its own hypothesis `AssumptionCAt μ ξ H`, which the paper does not state.
- **Lemmas 6.2 and 6.3 of the continuum paper** are formalized with variables that depend only on
  their block, which is the form the proof of Lemma 6.3 uses.
- **Not formalized.** Background results quoted in the introductions and not used by the proofs,
  such as the results of [BSS23] and [BSS26] and Kesten's question.

## Checking the proofs

- **No `sorry`.** The libraries have none. Each comparator challenge `Audit/<Name>/Challenge.lean`
  leaves the proofs of its theorems as intentional `sorry`, and the build prints one warning for each.
- **Standard axioms only.** [`scripts/Axioms.lean`](scripts/Axioms.lean) prints the axioms of the main
  theorems, the cited results and the comparator theorems.
  [`scripts/check-axioms.py`](scripts/check-axioms.py) fails on any axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- **Independent check of the statements.** Each main theorem is restated using Mathlib alone in a
  `Challenge.lean`, which defines every notion it uses. The matching `Solution.lean` proves the same
  statements from the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks
  that the two agree, that only the standard axioms are used, and replays the proof through Lean's
  kernel and independent kernel checkers.

  | Challenge | Main theorem |
  | --- | --- |
  | [`Audit/LatticeVariance`](Audit/LatticeVariance) | Lattice paper, Theorem 1.1, and the uniform variance bound |
  | [`Audit/IsotropicMetric`](Audit/IsotropicMetric) | Continuum paper, Theorem 1.1, and its variance bounds |
  | [`Audit/WhiteNoiseGeneral`](Audit/WhiteNoiseGeneral) | Continuum paper, Theorem 1.2 for white noise, and its variance bounds |
  | [`Audit/PoissonGeneral`](Audit/PoissonGeneral) | Continuum paper, Theorem 1.2 for the Poisson process, and its variance bounds |

  The challenges also prove that the notions they define are the intended ones. Under the product
  law the weights are independent with the given law, and no other law has this property. The time
  constant, defined as a limit, exists, is a norm and is the almost sure limit of $T(0,nx)/n$. White
  noise and the Poisson process exist, and $\psi(\chi\ast\omega)$ satisfies Assumption A.
- **Continuous integration.** The **CI** workflow ("Build and verify") builds both libraries and the
  comparator files, checks the source requirements, audits the axioms and checks the metadata and
  this README. The **Comparator audit** workflow ("Comparators") runs the four comparators after each
  successful build on `main`.

## Building

Install [elan](https://github.com/leanprover/elan), then, from the repository root:

```sh
lake exe cache get && lake build
```

The toolchain is `leanprover/lean4:v4.35.0-rc2` ([`lean-toolchain`](lean-toolchain)), with Mathlib
pinned at commit `065356127b1dc0016f66b7283ce0ce2c4055aa55` in [`lake-manifest.json`](lake-manifest.json).
The Mathlib cache covers Mathlib only, so the first build compiles both libraries: about one
CPU-hour, and under 2 GB of memory per compile. Keep the committed `lake-manifest.json`, and do not
run `lake update`.

To print and check the axioms, and to check the source requirements and the metadata:

```sh
lake env lean scripts/Axioms.lean    # print the axioms
python3 scripts/check-axioms.py      # print and check them
python3 scripts/check-lean-sources.py
python3 scripts/check-metadata.py
```

### Running the comparators

To run the comparators as the Palomar registry does (requires `bubblewrap`; on Ubuntu 24.04 also
`sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`), after the build:

```sh
scripts/verify-comparators.sh                    # all four
scripts/verify-comparators.sh LatticeVariance    # one of them
```

One comparator run takes about 6 to 13 minutes on a 16-core machine.

## Repository layout

`CurvatureVariance/` and `IsotropicVariance/`, with their root files, contain 976 Lean files with
about 145,000 lines, built on Mathlib alone.

```text
CurvatureVariance/
  Statements/    the lattice statements: Main (the main theorems), Inputs (the cited results),
                 Companions (existence and uniqueness of the notions used), and the definitions
  Paper/, Infra/, Providers/
                 the proofs, by section of the paper, and the supporting library
IsotropicVariance/
  Statements/    the continuum statements: Main, Cited (the cited results), Companions, definitions
  Paper/, Infra/, Providers/
                 the proofs and the supporting library
Audit/           the four comparator challenges and their solutions
docs/            FORMALIZATION-NOTES.md (the deviations) and bss-errata/ (the lists of errors)
papers/          the two papers (PDF)
scripts/         the axiom, source, metadata and comparator checks
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT),
under the direction of the authors. Every proof is checked by the Lean kernel. The models, tools and
review process are recorded in [`formalization.yaml`](formalization.yaml), following the
[mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors and citation

The Lean development is by **Scott Armstrong** and **Ahmed Bou-Rabee**. To cite it, use
[CITATION.cff](CITATION.cff), and please also cite the papers:

```bibtex
@unpublished{ArmstrongBouRabee2026Lattice,
  author = {Armstrong, Scott and Bou-Rabee, Ahmed},
  title  = {Curvature and variance in lattice first-passage percolation},
  year   = {2026},
  note   = {Preprint}
}

@unpublished{ArmstrongBouRabee2026Isotropic,
  author = {Armstrong, Scott and Bou-Rabee, Ahmed},
  title  = {Fluctuation bounds for rotationally invariant first-passage percolation},
  year   = {2026},
  note   = {Preprint}
}

@software{FPPVariance,
  author = {Armstrong, Scott and Bou-Rabee, Ahmed},
  title  = {{FPPVariance}: a {Lean} 4 formalization of fluctuation bounds for lattice and
            rotationally invariant first-passage percolation},
  year   = {2026},
  date   = {2026-10-31},
  url    = {https://github.com/nitromannitol/FPP-variance}
}
```

Funding: Scott Armstrong was supported by the European Research Council (ERC) under the European
Union's Horizon Europe research and innovation programme, grant agreement No. 101200828.

## License

The Lean code, the scripts and the documentation are licensed under Apache 2.0; see
[LICENSE](LICENSE). The papers in `papers/` are © the authors, all rights reserved, and are
included for reference; they are not covered by the Apache 2.0 license.

## References

- [ADH] A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, University
  Lecture Series 68, American Mathematical Society, 2017; numbering as in
  [arXiv:1511.03262v2](https://arxiv.org/abs/1511.03262v2).
- [AKM] S. Armstrong, T. Kuusi and J.-C. Mourrat, *Quantitative Stochastic Homogenization and
  Large-Scale Regularity*, Grundlehren der mathematischen Wissenschaften 352, Springer, 2019;
  numbering as in [arXiv:1705.05300v2](https://arxiv.org/abs/1705.05300v2).
- [BLM] S. Boucheron, G. Lugosi and P. Massart, Concentration inequalities using the entropy
  method, *Annals of Probability* **31** (2003), 1583–1614.
- [BSS23] R. Basu, V. Sidoravicius and A. Sly, Rotationally invariant first passage percolation:
  Concentration and scaling relations, [arXiv:2312.14143](https://arxiv.org/abs/2312.14143) (2023).
- [BSS26] R. Basu, V. Sidoravicius and A. Sly, Rotationally invariant first passage percolation:
  Breaking the $n/\log n$ variance barrier, [arXiv:2604.01214](https://arxiv.org/abs/2604.01214)
  (2026).
- [BR] M. Benaïm and R. Rossignol, Exponential concentration for first passage percolation through
  modified Poincaré inequalities, *Annales de l'Institut Henri Poincaré, Probabilités et
  Statistiques* **44** (2008), 544–573;
  [arXiv:math/0609730v2](https://arxiv.org/abs/math/0609730v2).
- [DCT] H. Duminil-Copin and V. Tassion, A new proof of the sharpness of the phase transition for
  Bernoulli percolation on $\mathbb Z^d$, *L'Enseignement Mathématique* **62** (2016);
  [arXiv:1502.03051](https://arxiv.org/abs/1502.03051).
- [HN] C. D. Howard and C. M. Newman, Geodesics and spanning trees for Euclidean first-passage
  percolation, *Annals of Probability* **29** (2001), 577–623.
- [Kes86] H. Kesten, Aspects of first passage percolation, in *École d'Été de Probabilités de
  Saint-Flour XIV – 1984*, Lecture Notes in Mathematics 1180, Springer, 1986, 125–264.
- [Kes93] H. Kesten, On the speed of convergence in first-passage percolation, *Annals of Applied
  Probability* **3** (1993), 296–338.
