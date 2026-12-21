/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Control

/-! # Reachability and the travel-time triangle inequality for smooth fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

theorem Velocity.reverse (h : Velocity V γ (r - t) a) :
    Velocity V (fun s => γ (r-s)) t (-a) := by
  have b : HasDerivAt (fun s => r-s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub r
  apply (HasMFDerivAt.comp t h b.hasFDerivAt.hasMFDerivAt).congr_mfderiv
  let v : TangentSpace I (γ (r - t)) := ∑ i, a i • (V i).val (γ (r - t))
  change ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
    (ContinuousLinearMap.toSpanSingleton ℝ (-1))) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (∑ i, (-a) i • (V i).val (γ (r - t)))
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
  simp [v]

theorem Travel.reverse (h : Travel V x y r) : Travel V y x r := by
  induction h with
  | join _ _ a b => rw [add_comm]; exact b.join a
  | @arc r γ p c d =>
    have b : ContinuousOn (fun s => γ (r-s)) (Icc 0 r) :=
      c.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
    have k : Travel V (γ (r-0)) (γ (r-r)) r := by
      refine Travel.arc (γ:=fun s => γ (r-s)) p b ?_
      intro s i
      obtain ⟨a,l,u⟩ := d (r-s) ⟨sub_pos.mpr i.2,sub_lt_self _ i.1⟩
      exact ⟨-a,by simpa using l,u.reverse⟩
    simpa using k

theorem Travel.refl (V : ι → Field I X) (x : X) : Travel V x x 0 :=
  Travel.arc (γ:=fun _ => x) le_rfl continuousOn_const (by simp)

theorem Travel.nonneg (h : Travel V x y r) : 0 ≤ r := by
  induction h with
  | arc p _ _ => exact p
  | join _ _ a b => exact add_nonneg a b

/-- The infimum of durations of admissible travel from x to y. -/
def duration (V : ι → Field I X) (x y : X) := sInf {r | Travel V x y r}

theorem Travel.lower (h : Travel V x y r) : duration V x y ≤ r :=
  csInf_le ⟨0,fun _ i => Travel.nonneg i⟩ h


/-- Arbitrarily short controls reach a neighborhood of each point. -/
def Accessible (V : ι → Field I X) : Prop :=
  ∀ x : X, ∀ r > 0, ∀ᶠ y in 𝓝 x, ∃ s < r, Travel V x y s

namespace Accessible
variable [PreconnectedSpace X] (A : Accessible V)
include A
theorem reachable (o : X) : ∀ x, ∃ r, Travel V o x r := by
  let S := {x : X | ∃ r, Travel V o x r}
  have i : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨r,j⟩
    filter_upwards [A x 1 one_pos] with y h
    obtain ⟨s,_,k⟩ := h
    exact ⟨_,j.join k⟩
  have c : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x j
    filter_upwards [A x 1 one_pos] with y h
    obtain ⟨s,_,k⟩ := h
    rintro ⟨r,d⟩
    exact j ⟨_,d.join k.reverse⟩
  have q : IsClopen S := ⟨by simpa using c.isClosed_compl,i⟩
  have e := q.eq_univ ⟨o,0,Travel.refl V o⟩
  exact fun x => (show x ∈ S by rw [e]; trivial)


theorem infimum (x y : X) : IsGLB {r | Travel V x y r} (duration V x y) :=
  isGLB_csInf (A.reachable x y) ⟨0,fun _ i => Travel.nonneg i⟩

theorem duration_zero (x : X) : duration V x x = 0 :=
  le_antisymm (Travel.refl V x).lower ((A.infimum x x).2 fun _ h => Travel.nonneg h)

theorem duration_symm (x y : X) : duration V x y = duration V y x :=
  le_antisymm ((A.infimum y x).2 fun _ p => (Travel.reverse p).lower)
    ((A.infimum x y).2 fun _ p => (Travel.reverse p).lower)

theorem duration_triangle (x y z : X) :
    duration V x z ≤ duration V x y + duration V y z := by
  rw [← sub_le_iff_le_add]
  apply (A.infimum x y).2
  intro r hr
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  exact (A.infimum y z).2 fun _ hs => sub_le_iff_le_add.mpr
    (by rw [add_comm]; exact (Travel.join hr hs).lower)

end Accessible

end VectorForm
end
end LiYau
