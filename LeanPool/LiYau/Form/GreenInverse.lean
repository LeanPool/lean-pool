/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.MetricSpace.Contracting
public import LeanPool.LiYau.Form.Orbit
public import LeanPool.LiYau.Form.HeatCeiling

/-! # Inverting the generator on a coercive Dirichlet domain -/

@[expose] public section

open MeasureTheory Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable {B M t : ℝ} {u v : Lp ℝ 2 μ}

omit [CompleteSpace F] [MetricSpace X] in
theorem green_norm (b : ‖u‖ ^ 2 ≤ B * inner ℝ v u) (hb : 0 ≤ B) :
    ‖u‖ ≤ B * ‖v‖ := by
  rcases (norm_nonneg u).eq_or_lt with l|l
  · rw [← l]; positivity
  apply le_of_mul_le_mul_right _ l
  rw [mul_assoc,← sq]
  exact b.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hb)

include h in
theorem green_inverse (hb : 0 < B) (i : ∀ a, ‖D.j a‖ ^ 2 ≤ B * D.energy a a)
    (v : Lp ℝ 2 μ) : ∃ u, D.HasOperator u v ∧ ‖u‖ ≤ B * ‖v‖ := by
  let T := fun w => D.j (h.smooth 1 (w + v))
  have g (w) : D.HasOperator (T w) (w + v - T w) := by
    simpa only [yosida,one_smul] using h.smooth_hasOperator zero_lt_one (w + v)
  have a : 0 < 1+B := by positivity
  have k : ContractingWith (B/(1+B)).toNNReal T := by
    constructor
    · rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (by positivity),NNReal.coe_one,div_lt_iff₀ a]
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro w z
    obtain ⟨f,e,l⟩ := operator_sub (g w) (g z)
    have q := i f
    rw [l,e,show w+v-T w-(z+v-T z) = (w-z)-(T w-T z) by abel,
      inner_sub_left,real_inner_self_eq_norm_sq] at q
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
    apply green_norm _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    linarith
  let u := k.fixedPoint
  have e : T u = u := k.fixedPoint_isFixedPt
  have q := g u
  rw [e,add_sub_cancel_left] at q
  refine ⟨u,q,green_norm ?_ hb.le⟩
  obtain ⟨f,ef,l⟩ := q
  have z := i f
  rwa [l,ef] at z

theorem green_ceiling (ht : 0 < t) (hM : 0 ≤ M) (l : D.HasOperator u v)
    (i : ∀ᵐ x ∂μ, |v x| ≤ M) :
    ∀ᵐ x ∂μ, |u x| ≤ |h.heat t u x| + t*M := by
  have n : D.HasOperator (-u) (-v) := by
    obtain ⟨a,rfl,e⟩ := l
    exact ⟨-a,map_neg _ _,fun b => by simp [e]⟩
  have z := h.heat_duhamel_lower ht hM n (by
    filter_upwards [i,Lp.coeFn_neg v] with x hx hy
    rw [hy,Pi.neg_apply]
    exact (neg_le_abs _).trans hx)
  rw [show h.heat t (-u) = -h.heat t u from map_neg (h.heatMap t) u] at z
  filter_upwards [z,Lp.coeFn_neg u,Lp.coeFn_neg (h.heat t u),
    h.heat_duhamel_lower ht hM l (i.mono fun _ hx => (le_abs_self _).trans hx)]
    with x hx he hf hj
  rw [he,hf,Pi.neg_apply,Pi.neg_apply] at hx
  exact abs_le.mpr ⟨by linarith [neg_le_abs (h.heat t u x)],
    by linarith [le_abs_self (h.heat t u x)]⟩

end
end LiYau.FormData.IsDirichlet
