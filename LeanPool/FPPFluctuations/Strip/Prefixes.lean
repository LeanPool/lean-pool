/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.NearOptimal
import Mathlib.Tactic.Linarith

/-! # Propagation of strict type along a near-minimizing strip path -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped ENNReal

namespace FPPFluctuations.Strip

private theorem strip_density_le {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ)
    (n : ℝ) (x : Pt 1) : (e1Slab (m := 1) 0 n).density M σ x ≤ M := by
  unfold Slab.density
  split_ifs
  · exact le_rfl
  · exact hσ.upper x

private theorem strip_curve_cost_ne_top {m M : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (n : ℝ) (γ : RectifiableCurve (Pt 1)) :
    γ.cost (fun x => ENNReal.ofReal ((e1Slab 0 n).density M σ x)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top γ.length_ne_top)
    (γ.cost_le_mul_length fun x => ENNReal.ofReal_le_ofReal (strip_density_le hσ n x))

private theorem stripDist_le_curve_cost {m M : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) {n : ℝ} (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n) :
    stripDist M σ n (γ.toFun 0) (γ.toFun 1) ≤
      (γ.cost fun x => ENNReal.ofReal ((e1Slab 0 n).density M σ x)).toReal := by
  simp_rw [strip_eq_set] at hS
  unfold stripDist Slab.passTime restrictedPassageTime
  exact ENNReal.toReal_mono (strip_curve_cost_ne_top hσ n γ)
    (iInf_le_of_le γ (iInf_le_of_le rfl (iInf_le_of_le rfl (iInf_le _ hS))))

private theorem stripDist_le_subcurve_cost {m M : ℝ} {σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) {n : ℝ} (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    stripDist M σ n (γ.toFun a) (γ.toFun b) ≤
      ((γ.subcurve a b ha hab hb).cost
        fun x => ENNReal.ofReal ((e1Slab 0 n).density M σ x)).toReal := by
  have hSub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (γ.subcurve a b ha hab hb).toFun t ∈ strip n :=
    hS _ (Icc_subset_Icc ha hb (Infra.Curves.subParam_mapsTo hab ht))
  simpa only [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end] using
    stripDist_le_curve_cost hσ _ hSub

namespace Frame

variable {m M : ℝ} (Fr : Frame m M)

/-- Type propagation along near-minimizing prefixes (l.105), in the form used everywhere: a
`δ`-optimal strip path from the first source to a point `w` of type `A` with margin `> δ`
has type `A` at every point. Curves are AB rectifiable curves in the strip. -/
theorem isTypeA_of_prefix (c : ℝ) {δ : ℝ} (γ : RectifiableCurve (Pt 1))
    (h0 : γ.toFun 0 = pt 0 Fr.a) (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n)
    (hnear : (γ.cost fun x => ENNReal.ofReal ((e1Slab 0 Fr.n).density M Fr.σ x)).toReal ≤
      Fr.A (γ.toFun 1) + δ)
    (hmargin : Fr.A (γ.toFun 1) + δ < Fr.B (γ.toFun 1) + c) :
    ∀ t ∈ Icc (0 : ℝ) 1, Fr.IsTypeA c (γ.toFun t) := by
  intro t ht
  let ρ := fun x => ENNReal.ofReal ((e1Slab 0 Fr.n).density M Fr.σ x)
  have hρ : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    unfold Slab.density
    exact Measurable.ite (measurableSet_le (continuous_infDist_pt _).measurable measurable_const)
      measurable_const Fr.bounds.measurable
  let γ₀ := γ.subcurve 0 t le_rfl ht.1 ht.2
  let γ₁ := γ.subcurve t 1 ht.1 ht.2 le_rfl
  have hsplit : (γ₀.cost ρ).toReal + (γ₁.cost ρ).toReal = (γ.cost ρ).toReal := by
    rw [← ENNReal.toReal_add (strip_curve_cost_ne_top Fr.bounds Fr.n γ₀)
      (strip_curve_cost_ne_top Fr.bounds Fr.n γ₁)]
    change ((γ.subcurve 0 t le_rfl ht.1 ht.2).cost ρ +
      (γ.subcurve t 1 ht.1 ht.2 le_rfl).cost ρ).toReal = _
    rw [γ.cost_subcurve_add hρ le_rfl ht.1 ht.2 le_rfl, Proofs.Classical.cost_full_subcurve]
  have hA : Fr.A (γ.toFun t) ≤ (γ₀.cost ρ).toReal := by
    have h := stripDist_le_subcurve_cost Fr.bounds γ hS le_rfl ht.1 ht.2
    rwa [h0] at h
  have htail : Fr.d (γ.toFun t) (γ.toFun 1) ≤ (γ₁.cost ρ).toReal :=
    stripDist_le_subcurve_cost Fr.bounds γ hS ht.1 ht.2 le_rfl
  have hB : Fr.B (γ.toFun 1) ≤ Fr.B (γ.toFun t) + Fr.d (γ.toFun t) (γ.toFun 1) :=
    stripDist_triangle Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _)
      (hS t ht) (hS 1 (right_mem_Icc.mpr zero_le_one))
  change (γ.cost ρ).toReal ≤ _ at hnear
  unfold IsTypeA
  linarith only [hsplit, hA, htail, hB, hnear, hmargin]

end Frame

end FPPFluctuations.Strip
