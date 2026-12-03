/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.ElboimSly.Foundations.Brownian.Law
import LeanPool.ElboimSly.Foundations.ProbabilityImports

/-!
# Invariances of Brownian motion

Invariances.

The coordinate laws use Tau Ceti's vector pre-Brownian API. The pointwise path
conditions follow from continuity of the corresponding operations.

* `IsStandardBrownianMotion.scaling`: (a), `t ↦ a B(c t)` with `a² c = 1`;
  `IsStandardBrownianMotion.scaling_lambda` is the form `λ B(t / λ²)`.
* `IsStandardBrownianMotion.shift`: (b), `B(a + t) - B(a)`.
* `IsStandardBrownianMotion.signedSubvector`: (c) and (d), `t ↦ (ε_k B(t)_{ι k})_k`;
  `signedPerm` and `subvector` are the two special cases and `coord` is the 1-dimensional case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ElboimSly.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d d' : ℕ}

open TauCeti.Probability

/-! ### Scaling -/

/-- Invariances (a), scaling. If `a² c = 1`, then `t ↦ a B(c t)` is a standard
Brownian motion. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.scaling
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) {a : ℝ} {c : ℝ≥0}
    (hc : c ≠ 0) (hac : a ^ 2 * c = 1) :
    IsStandardBrownianMotion d (fun t ω => a • B (c * t) ω) P := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hsq : a ^ 2 = ((√(c : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), ← one_div]
    exact (eq_div_iff hc').2 hac
  have hpre : IsPreBrownianVector (fun i t ω => a * B (c * t) ω i) P := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
    · rw [hpos]
      exact hB.toPreBrownianVector.smul hc
    · rw [hneg]
      convert (hB.toPreBrownianVector.smul hc).neg using 1
      funext i t ω
      simp only [Pi.neg_apply, neg_mul]
  apply IsStandardBrownianMotion.of_preBrownianVector hpre
  · intro t
    exact (hB.measurable (c * t)).const_smul a
  · intro ω
    refine ⟨((hB.continuous_zero ω).1.comp (continuous_const.mul continuous_id)).const_smul a, ?_⟩
    funext i
    simp [(hB.continuous_zero ω).2]

/-- Invariances (a), scaling, in the form `t ↦ λ B(t / λ²)`. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.scaling_lambda
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) {lam : ℝ≥0}
    (hl : lam ≠ 0) :
    IsStandardBrownianMotion d (fun t ω => (lam : ℝ) • B (t / lam ^ 2) ω) P := by
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have h := hB.scaling (a := (lam : ℝ)) (c := (lam ^ 2)⁻¹) (inv_ne_zero hl2) (by
    rw [NNReal.coe_inv, NNReal.coe_pow]
    have : (lam : ℝ) ≠ 0 := by exact_mod_cast hl
    field_simp)
  simpa only [div_eq_inv_mul] using h

/-! ### Shift -/

/-- Invariances (b), shift. `t ↦ B(a + t) - B(a)` is a standard Brownian
motion. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.shift
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (a : ℝ≥0) :
    IsStandardBrownianMotion d (fun t ω => B (a + t) ω - B a ω) P := by
  refine IsStandardBrownianMotion.of_preBrownianVector (hB.toPreBrownianVector.shift a) ?_ ?_
  · intro t
    exact (hB.measurable (a + t)).sub (hB.measurable a)
  · intro ω
    refine ⟨?_, by simp⟩
    exact ((hB.continuous_zero ω).1.comp (continuous_const.add continuous_id)).sub continuous_const

/-! ### Signed sub-vectors, permutations -/

/-- Invariances (c), (d). For an injective `ι : Fin d' → Fin d` and signs
`ε_k = ±1`, `t ↦ (ε_k B(t)_{ι k})_k` is a standard `d'`-dimensional Brownian motion. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.signedSubvector
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) {ι : Fin d' → Fin d}
    (hι : Function.Injective ι) (ε : Fin d' → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    IsStandardBrownianMotion d' (fun t ω k => ε k * B t ω (ι k)) P := by
  have hsub := hB.toPreBrownianVector.precomp hι
  refine IsStandardBrownianMotion.of_preBrownianVector ⟨?_, ?_⟩ ?_ ?_
  · intro k
    rcases hε k with hk | hk
    · simpa only [hk, one_mul] using hsub.isPreBrownianReal k
    · rw [hk]
      convert (hsub.isPreBrownianReal k).neg using 1
      funext t ω
      simp only [Pi.neg_apply, neg_one_mul]
  · refine hsub.iIndepFun.comp (fun k (x : ℝ≥0 → ℝ) t => ε k * x t) ?_
    intro k
    exact measurable_pi_iff.2 fun t => measurable_const.mul (measurable_pi_apply t)
  · intro t
    exact measurable_pi_iff.2 fun k =>
      ((measurable_pi_apply (ι k)).comp (hB.measurable t)).const_mul _
  · intro ω
    refine ⟨continuous_pi fun k => continuous_const.mul
      (((continuous_apply (ι k)).comp (hB.continuous_zero ω).1)), ?_⟩
    funext k
    simp [(hB.continuous_zero ω).2]

/-- Invariances (c), signed permutations. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.signedPerm
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (π : Equiv.Perm (Fin d))
    (ε : Fin d → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    IsStandardBrownianMotion d (fun t ω k => ε k * B t ω (π k)) P :=
  hB.signedSubvector π.injective ε hε

/-- Invariances (c), reflection. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.neg
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) :
    IsStandardBrownianMotion d (fun t ω k => -B t ω k) P := by
  have := hB.signedSubvector (ι := id) Function.injective_id (fun _ => -1) (fun _ => Or.inr rfl)
  simpa using this

/-- Invariances (d), sub-vectors. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.subvector
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) {ι : Fin d' → Fin d}
    (hι : Function.Injective ι) :
    IsStandardBrownianMotion d' (fun t ω k => B t ω (ι k)) P := by
  simpa using hB.signedSubvector hι (fun _ => 1) (fun _ => Or.inl rfl)

/-- Invariances (d), coordinates: each coordinate of a standard Brownian
motion is a standard `1`-dimensional Brownian motion. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.coord
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (i : Fin d) :
    IsStandardBrownianMotion 1 (fun t ω (_ : Fin 1) => B t ω i) P :=
  hB.subvector (ι := fun _ => i) fun _ _ _ => Subsingleton.elim _ _

end ElboimSly.Brownian
