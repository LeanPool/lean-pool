/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.UniformAd
public import LeanPool.LiYau.Lie.GlobalFlow

/-! # A linear bound on the cost of long one-parameter arcs in arbitrary directions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)

open Large (Line)
variable [LocallyCompactSpace X] [SecondCountableTopology X]

omit [Fintype ι] [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [LieGroup I ∞ X] [Group X] in
theorem travel_chain (γ : ℝ → X) {B : ℝ} (p : 0 ≤ B)
    (h : ∀ s t : ℝ, B * |s-t| < 1 → dist (γ s) (γ t) < 1) (t : ℝ) :
    dist (γ 0) (γ t) ≤ B*|t| + 1 := by
  let n := ⌊B*|t|⌋₊+1
  have k : B*|t| < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one (B*|t|)
  have j : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) k
  have e (m : ℕ) : dist (γ 0) (γ (m*(t/n))) ≤ (m:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      refine (dist_triangle _ (γ (m*(t/n))) _).trans (add_le_add ih (h _ _ ?_).le)
      rw [add_mul,one_mul,sub_add_cancel_left,abs_neg,abs_div,abs_of_pos j,
        ← mul_div_assoc,div_lt_iff₀ j,one_mul]
      exact k
  have q := e n
  rw [mul_div_cancel₀ _ j.ne'] at q
  exact q.trans (by unfold n;push_cast;exact add_le_add (Nat.floor_le (by positivity)) le_rfl)

omit [Fintype ι] [I.Boundaryless] [LocallyCompactSpace X] [SecondCountableTopology X]
  [LieGroup I ∞ X] [FiniteDimensional ℝ E] in
theorem line_test (c : CMDiff ∞ f) {B : ℝ} (a : ∀ x, |horizontal v f x| ≤ B)
    (h : Line v γ) (s t : ℝ) : |f (γ s) - f (γ t)| ≤ B * |s-t| := by
  have b (x) : HasDerivAt (f ∘ γ) (horizontal v f (γ x)) x := by
    exact VectorForm.hasDerivAt_comp_of_hasMFDerivAt (h.2 x)
      ((c (γ x)).mdifferentiableAt (by simp))
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (b x).hasDerivWithinAt) (fun x _ => a (γ x))
    convex_univ (mem_univ t) (mem_univ s)

omit [I.Boundaryless] in
theorem line_cost (A : ControlDistance V) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, ‖v‖ ≤ B → ∀ γ, Line ((T).symm v) γ →
      ∀ t : ℝ, ∃ s ≤ C * (|t|+1), Travel V 1 (γ t) s := by
  let : IsIsometricSMul X X := A.isometric
  obtain ⟨W,w,j,s,k⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    (isOpen_ball (x:=(1:X))) (singleton_subset_iff.mpr (mem_ball_self one_pos))
  obtain ⟨f,c,_,l,e⟩ := exists_contMDiff_support_eq_eq_one_iff I w isClosed_singleton j
  have a : HasCompactSupport f := by rw [HasCompactSupport,tsupport,l];exact k
  obtain ⟨C,hC,b⟩ := test_bound c a
  let M := C*|B|
  have p : 0 ≤ M := by unfold M;positivity
  refine ⟨M+2,by positivity,fun v q γ h t => ?_⟩
  have u : dist 1 (γ t) ≤ M * |t| + 1 := by
    rw [← h.1]
    apply travel_chain γ p _ t
    intro x y g
    by_contra! i
    let F := f ∘ ((γ x)⁻¹ * ·)
    have z : CMDiff ∞ F := c.comp (contMDiff_mul_left (n:=∞))
    have r (w) : |horizontal ((T).symm v) F w| ≤ M := by
      unfold F
      rw [horizontal_shift _ c]
      exact (b _ _).trans (mul_le_mul_of_nonneg_left (q.trans (le_abs_self _)) hC)
    have d := line_test z r h x y
    have e₀ : F (γ x) = 1 := by simpa [F] using (e 1).mp (mem_singleton _)
    have e₁ : F (γ y) = 0 := by
      by_contra o
      have u := s (subset_closure (l ▸ (show (γ x)⁻¹*γ y ∈ Function.support f from o)))
      rw [mem_ball,← dist_mul_left (γ x),mul_inv_cancel_left,mul_one,dist_comm] at u
      exact i.not_gt u
    rw [e₀,e₁,sub_zero,abs_one] at d
    exact g.not_ge d
  obtain ⟨m,j,_,v⟩ := (A 1 (γ t)).exists_between (show dist 1 (γ t) < (M+2)*(|t|+1) by
    nlinarith [abs_nonneg t])
  exact ⟨m,v.le,j⟩

end Blow
end
end LiYau.Horizontal
