/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldRow
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Literature inputs of the Dauvergne–Zhang uniqueness argument

Each `…Statement` below is a genuine theorem about the directed landscape (the DOV law `P`,
carried to fields), stated as in the source; later packets prove them. None mentions the
conclusion `μ = dovFieldLaw P`.

* `StationaryHorizonInvarianceStatement P`: Dauvergne–Zhang arXiv:2412.13032 Theorem 2.9
  (first sentence; "contained in" Busani–Seppäläinen–Sorensen arXiv:2203.13242 Theorem 2.1):
  the `k`-type stationary horizon `R` (DZ (16)), independent of `L`, satisfies
  `(R_i)_i =d (R_i ◇ L_{s,t} - (R_i ◇ L_{s,t})(0))_i` for all `s < t`, as random functions
  `ℝ → ℝ` (product σ-algebra). The uniqueness half of Theorem 2.9 is not used by DZ §3–4.
* `AiryBrownianDensityStatement P`: DZ Lemma 2.8 = Dauvergne arXiv:2302.00097 Corollary 1.3
  (`k = 1`, restricted to `[a, b]` as in its Remark 1.2): for the parabolic Airy₂ process
  `A(x) = L(0, 0; x, 1)` and `a < b`, the law of `(A(t) - A(a))_{t ∈ [a, b]}` is bounded by a
  constant times the law of a Brownian motion on `[a, b]` started at `0` with diffusion
  coefficient `2` (a bounded Radon–Nikodym derivative).
* `BranchingEstimateStatement P`: DZ Proposition 3.11, for every law `μ` satisfying `IsDLLaw`
  (a pre-landscape in DZ's sense), on the unit slab `[0, 1]`.

Real suprema use Mathlib's convention (`0` when unbounded); all suprema here are almost surely
finite, so the laws agree with the paper's.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

/-- DZ's metric composition `f ◇ S` of a function with a sheet: `y ↦ sup_x f(x) + S(x, y)`. -/
@[expose] noncomputable def leftComp (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) : ℝ :=
  ⨆ x : ℝ, f x + S (x, y)

theorem leftComp_eq_rat (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) :
    leftComp f S y = ⨆ q : ℚ, f q + S (q, y) :=
  (iSup_rat_eq (φ := fun x => f x + S (x, y))
    (f.continuous.add (S.continuous.comp (continuous_id.prodMk continuous_const)))).symm

theorem measurable_leftComp (y : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => leftComp p.1 p.2 y := by
  simp only [leftComp_eq_rat]
  exact Measurable.iSup fun q => ((continuous_eval_const (q : ℝ)).measurable.comp
    measurable_fst).add
    ((continuous_eval_const ((q : ℝ), y)).measurable.comp measurable_snd)

/-- The map of Theorem 2.9: `(R, L) ↦ (R_i ◇ L_{s,t} - (R_i ◇ L_{s,t})(0))_i`. -/
@[expose] noncomputable def horizonEvolve {k : ℕ} (s t : ℝ) (hst : s < t)
    (p : (Fin k → C(ℝ, ℝ)) × Field) (i : Fin k) (y : ℝ) : ℝ :=
  leftComp (p.1 i) (fieldSlab s t hst p.2) y - leftComp (p.1 i) (fieldSlab s t hst p.2) 0

theorem measurable_horizonEvolve {k : ℕ} (s t : ℝ) (hst : s < t) :
    Measurable (horizonEvolve (k := k) s t hst) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun y => ?_
  have hp : Measurable fun p : (Fin k → C(ℝ, ℝ)) × Field => (p.1 i, fieldSlab s t hst p.2) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_fieldSlab s t hst).comp measurable_snd)
  exact ((measurable_leftComp y).comp hp).sub ((measurable_leftComp 0).comp hp)

theorem measurable_horizon_coe (k : ℕ) :
    Measurable fun (R : Fin k → C(ℝ, ℝ)) (i : Fin k) (y : ℝ) => R i y :=
  Measurable.of_eval fun i => Measurable.of_eval fun y =>
    (continuous_eval_const y).measurable.comp (measurable_pi_apply i)

/-- **DZ Theorem 2.9 (stationary-horizon invariance), for the DOV landscape `P`.** For slopes
`a₁ < ⋯ < a_k`, the stationary horizon `R ~ horizonLaw a` independent of `L ~ dovFieldLaw P`,
and any `s < t`, the random functions `(R_i ◇ L_{s,t} - (R_i ◇ L_{s,t})(0))_i` have the law of
`(R_i)_i`. -/
@[expose] def StationaryHorizonInvarianceStatement
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ (s t : ℝ) (hst : s < t),
    ((horizonLaw a).prod (dovFieldLaw P : Measure Field)).map (horizonEvolve s t hst) =
      (horizonLaw a).map fun R i y => R i y

/-- The increments `t ↦ f(t) - f(a)` of a path on `[a, b]`. -/
@[expose] def incrementWindow (a b : ℝ) (f : C(ℝ, ℝ)) : C(Icc a b, ℝ) :=
  ⟨fun t => f t - f a, by fun_prop⟩

theorem measurable_incrementWindow (a b : ℝ) : Measurable (incrementWindow a b) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((continuous_eval_const (t : ℝ)).sub (continuous_eval_const a)).measurable

open KPZDirectedLandscape.Brownian in
/-- **DZ Lemma 2.8 = Dauvergne 2024, Corollary 1.3 (`k = 1`), for the DOV landscape `P`.** For
`a < b`, the law of the increments `A(t) - A(a)`, `t ∈ [a, b]`, of the parabolic Airy₂ process
`A(x) = L(0, 0; x, 1)` is at most a constant times the law of the increments of a Brownian
motion with diffusion coefficient `2` (equivalently: absolutely continuous with a Radon–Nikodym
derivative in `L^∞`). -/
@[expose] def AiryBrownianDensityStatement
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ a b : ℝ, a < b → ∃ C : ℝ≥0, ∀ S : Set C(Icc a b, ℝ), MeasurableSet S →
    (dovFieldLaw P : Measure Field).map
        (fun K => incrementWindow a b (fieldRow 0 1 zero_lt_one 0 K)) S ≤
      C * (brownianLaw 2 0 : Measure C(ℝ, ℝ)).map (incrementWindow a b) S

/-- DZ §3.3: `H = R ◇ L_{0,s}`. -/
@[expose] noncomputable def compFromZero (R : C(ℝ, ℝ)) (L : Field) {s : ℝ} (hs : 0 < s)
    (x : ℝ) : ℝ :=
  leftComp R (fieldSlab 0 s hs L) x

/-- DZ §3.3: `A_i`, the `log¹⁰(r) r^{2/3}`-neighbourhood of
`Ã_i = {x : H(x) + M_{t,1}(x, y) > H ◇ M_{t,1}(y) - log¹⁰(r) r^{1/3}}`. -/
@[expose] noncomputable def branchA (H : ℝ → ℝ) (M : Field) {t : ℝ} (ht : t < 1) (y r : ℝ) :
    Set ℝ :=
  Metric.thickening (Real.log r ^ 10 * r ^ ((2 : ℝ) / 3))
    {x | (⨆ z, H z + fieldAt M t 1 ht z y) - Real.log r ^ 10 * r ^ ((1 : ℝ) / 3) <
      H x + fieldAt M t 1 ht x y}

/-- DZ §3.3: `D_{i,j}`, the `log¹⁰(r) r^{2/3}`-neighbourhood of the set `tilde(D)_{i,j}` of points
where `H_i - H_j` is not locally constant. -/
@[expose] noncomputable def branchD (H H' : ℝ → ℝ) (r : ℝ) : Set ℝ :=
  Metric.thickening (Real.log r ^ 10 * r ^ ((2 : ℝ) / 3))
    {x | ∀ ε > 0, ∃ z ∈ Ioo (x - ε) (x + ε), H x - H' x ≠ H z - H' z}

/-- The independent triple `(R, L, M)` with `R ~ horizonLaw a`, `L ~ dovFieldLaw P`, `M ~ μ`. -/
@[expose] noncomputable def tripleLaw {k : ℕ} (a : Fin k → ℝ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (μ : FieldLaw) :
    Measure ((Fin k → C(ℝ, ℝ)) × Field × Field) :=
  (horizonLaw a).prod ((dovFieldLaw P : Measure Field).prod (μ : Measure Field))

/-- **DZ Proposition 3.11 (branching-point estimate), for the DOV landscape `P` and every
pre-landscape `μ`.** For slopes `a₁ < ⋯ < a_k`, endpoints `y`, and `θ ∈ (0, 1/4)`, there are
`δ > 0` and `r₀ > 0` such that for `0 < r < r₀`, `θ ≤ s`, `t = s + r ≤ 1 - θ` and `i ≠ j`,
with `R, L, M` independent and `H_i = R_i ◇ L_{0,s}`:
`P[A_i ∩ A_j ∩ D_{i,j} = ∅] > 1 - r^{2/3 + δ}`. -/
@[expose] def BranchingEstimateStatement
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ μ : FieldLaw, IsDLLaw μ → ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a →
    ∀ (y : Fin k → ℝ) (θ : ℝ) (hθ : 0 < θ), θ < 1 / 4 →
      ∃ δ > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → ∀ (s : ℝ) (hs : θ ≤ s)
        (hsr : s + r ≤ 1 - θ), ∀ i j : Fin k, i ≠ j →
          1 - r ^ ((2 : ℝ) / 3 + δ) <
            (tripleLaw a P μ).real {ω |
              branchA (compFromZero (ω.1 i) ω.2.1 (hθ.trans_le hs)) ω.2.2
                  (hsr.trans_lt (by linarith)) (y i) r ∩
                branchA (compFromZero (ω.1 j) ω.2.1 (hθ.trans_le hs)) ω.2.2
                  (hsr.trans_lt (by linarith)) (y j) r ∩
                branchD (compFromZero (ω.1 i) ω.2.1 (hθ.trans_le hs))
                  (compFromZero (ω.1 j) ω.2.1 (hθ.trans_le hs)) r = ∅}

end KPZIdentification.DZ

end
