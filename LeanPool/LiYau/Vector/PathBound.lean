/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PathChain

/-! # Integrating a horizontal differential inequality on a subunit arc -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R r b δ M α C : ℝ} {u w : ℝ → X → ℝ} {x y z : X} {D : Set (ℝ × X)}
  {γ : ℝ → X} {a : ι → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

/-- Joint differentiability and the differential gradient bound at a point. -/
def DifferentialBound (V : ι → Field I X) (w : ℝ → X → ℝ) (δ C : ℝ)
    (t : ℝ) (x : X) :=
  Joint I w t x ∧ horizontalPair V (w t) (w t) x - δ * dt w t x ≤ C

theorem travel_deriv (p : 0 < α) (j : 0 < δ)
    (h : DifferentialBound V w δ C s x) (k : ∑ i, a i ^ 2 ≤ 1) :
    -(α*C/δ + δ/(4*α)) ≤ dt w s x * α + ∑ i, a i * horizontal (V i) (w s) x := by
  let L := ∑ i, a i * horizontal (V i) (w s) x
  have e : L^2 ≤ horizontalPair V (w s) (w s) x := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
      (fun i => horizontal (V i) (w s) x)).trans ?_
    simpa only [horizontalPair,sq] using mul_le_of_le_one_left
      (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (horizontal (V i) (w s) x))) k
  change _ ≤ dt w s x * α + L
  have m : L^2 ≤ C + δ * dt w s x := e.trans (sub_le_iff_le_add.mp h.2)
  apply (mul_le_mul_iff_right₀ (show 0 < 4*α*δ by positivity)).mp
  field_simp
  nlinarith [sq_nonneg (2*α*L+δ),mul_le_mul_of_nonneg_left m (sq_nonneg (2*α))]

theorem travel_arc (p : 0 < α) (j : 0 < δ) (q : 0 ≤ r) (c : ContinuousOn γ (Icc 0 r))
    (d : ∀ t ∈ Ioo 0 r, ∃ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 ∧ Velocity V γ t a)
    (h : ∀ t ∈ Icc 0 r, DifferentialBound V w δ C (s + α * t) (γ t)) :
    w s (γ 0) ≤ w (s+α*r) (γ r) + (α*C/δ + δ/(4*α))*r := by
  rcases q.eq_or_lt with e|g
  · subst r; simp
  let f := fun t => w (s + α * t) (γ t)
  have b : ContinuousOn f (Icc 0 r) := by
    intro t i
    have timeContinuous : Continuous (fun r : ℝ => s + α * r) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (h t i).1.self_of_nhds.continuousAt.comp_continuousWithinAt
      (f := fun a : ℝ => (s + α * a, γ a)) (timeContinuous.continuousWithinAt.prodMk (c t i))
  have a (t) (i : t ∈ Ioo 0 r) : DifferentiableAt ℝ f t ∧
      -(α*C/δ + δ/(4*α)) ≤ deriv f t := by
    obtain ⟨a,k,m⟩ := d t i
    have e := h _ (Ioo_subset_Icc_self i)
    have l := m.diagonal e.1
    exact ⟨l.differentiableAt,l.deriv.symm ▸ travel_deriv p j e k⟩
  obtain ⟨t,i,e⟩ := exists_deriv_eq_slope f g b (fun t i => (a t i).1.differentiableWithinAt)
  have l := (a _ i).2
  rw [e,sub_zero,le_div_iff₀ g] at l
  simp only [f,mul_zero,add_zero] at l
  linarith


theorem Travel.compare (d : ControlDistance V) (p : 0 < α) (j : 0 < δ)
    (e : Travel V x y r)
    (h : ∀ t ∈ Icc 0 r, ∀ z, dist x z ≤ t → DifferentialBound V w δ C (s + α * t) z) :
    w s x ≤ w (s+α*r) y + (α*C/δ + δ/(4*α))*r := by
  induction e generalizing s with
  | @arc r γ q c b =>
    apply travel_arc p j q c b
    intro t i
    apply h t i
    exact (d _ _).1 (Travel.arc i.1 (c.mono (Icc_subset_Icc_right i.2))
      (fun z k => b z ⟨k.1,k.2.trans_le i.2⟩))
  | @join x y z r t a b u v =>
    have i := u (s:=s) (fun l m => h l ⟨m.1,m.2.trans (le_add_of_nonneg_right b.nonneg)⟩)
    have k := v (s:=s+α*r) (by
      intro l m w q
      rw [add_assoc,← mul_add]
      exact h (r+l) ⟨add_nonneg a.nonneg m.1,add_le_add_right m.2 _⟩ w
        ((dist_triangle x y w).trans (add_le_add ((d _ _).1 a) q)))
    rw [mul_add,← add_assoc,mul_add]
    linarith

theorem travel_pad (V : ι → Field I X) (x : X) (p : 0 ≤ r) : Travel V x x r := by
  refine Travel.arc (γ:=fun _ => x) p continuousOn_const (fun t _ => ⟨0,by simp,?_⟩)
  unfold Velocity
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, ContinuousLinearMap.smulRight_zero]
  exact hasMFDerivAt_const (I := S) (I' := I) x t

theorem ControlDistance.exact_time (d : ControlDistance V) (i : dist x y < r) :
    Travel V x y r := by
  obtain ⟨s,a,b⟩ := (d x y).exists_between i
  have v : Travel V x y s := a
  simpa using v.join (travel_pad V y (sub_nonneg.mpr b.2.le))


theorem ControlDistance.compare (d : ControlDistance V) (j : 0 < δ)
    (e : dist x y < r) (g : s < t)
    (h : ∀ l ∈ Icc s t, ∀ z ∈ closedBall x r, DifferentialBound V w δ C l z) :
    w s x ≤ w t y + ((t-s)*C/δ + δ*r^2/(4*(t-s))) := by
  have a := dist_nonneg.trans_lt e
  have b := sub_pos.mpr g
  let m := (t-s)/r
  have p := div_pos b a
  have l : m*r = t-s := div_mul_cancel₀ _ a.ne'
  have k := Travel.compare (s:=s) d p j (d.exact_time e) (C:=C) (w:=w) (by
    intro w i z q
    apply h
    · exact ⟨le_add_of_nonneg_right (mul_nonneg p.le i.1),
        by linarith [show (t-s)/r*w ≤ t-s from (mul_le_mul_of_nonneg_left i.2 p.le).trans l.le]⟩
    exact mem_closedBall.mpr (by rw [dist_comm]; exact q.trans i.2))
  rw [div_mul_cancel₀ _ a.ne',add_sub_cancel] at k
  convert k using 2
  field_simp

end
end LiYau.VectorForm
