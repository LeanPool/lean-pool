/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Reachable
public import LeanPool.LiYau.Vector.Bump
public import LeanPool.LiYau.Vector.Dilation

/-! # Constructing the control metric on an accessible manifold -/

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
variable [PreconnectedSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [FiniteDimensional ℝ E]

omit [PreconnectedSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [FiniteDimensional ℝ E] in
theorem normalize_test (V : ι → Field I X) (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, horizontalPair V (fun y => a*f y) (fun y => a*f y) x ≤ 1 := by
  have b : HasCompactSupport (horizontalNorm V f) := by
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro x h
    by_contra n
    exact h (by simp [horizontalNorm,horizontalPair,off _ n])
  obtain ⟨C,j⟩ := b.exists_bound_of_continuous (horizontalNorm_continuous V c)
  let a := max 1 C
  have p : 0 < a := one_pos.trans_le (le_max_left _ _)
  refine ⟨a⁻¹,by positivity,?_⟩
  intro x
  have z : horizontalNorm V f x ≤ a :=
    (le_abs_self _).trans ((j x).trans (le_max_right _ _))
  simp only [horizontalPair,horizontal_scale _ _ (c x)]
  apply le_trans _ (show (a^2)⁻¹ * horizontalPair V f f x ≤ 1 from
    (inv_mul_le_iff₀ (by positivity)).mpr (by rw [mul_one]; exact (Real.sqrt_le_iff.mp z).2))
  rw [horizontalPair,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [← inv_pow]; ring)

namespace Accessible
variable (A : Accessible V)
include A

theorem separate {U : Set X} (o : IsOpen U) (i : x ∈ U) :
    ∃ a > 0, ∀ y, duration V x y < a → y ∈ U := by
  obtain ⟨f,c,k,s,_,j⟩ := bump I (isCompact_singleton (x:=x)) o (singleton_subset_iff.mpr i)
  obtain ⟨a,p,l⟩ := normalize_test V c k
  refine ⟨a,p,?_⟩
  intro y h
  by_contra e
  apply h.not_ge
  apply (A.infimum x y).2
  intro r b
  have z := Travel.bound b (f:=fun y => a*f y) (contMDiff_const.mul c) l
  simpa [show f x = 1 from (j _ (mem_singleton _)).self_of_nhds,
    image_eq_zero_of_notMem_tsupport (mt (@s y) e),abs_of_pos p] using z

/-- The metric determined by the travel duration, with the given topology. -/
abbrev metric : MetricSpace X :=
  MetricSpace.ofDistTopology (duration V) A.duration_zero A.duration_symm A.duration_triangle
    (by
      intro U
      constructor
      · exact fun o _ i => A.separate o i
      intro j
      apply isOpen_iff_mem_nhds.mpr
      intro x i
      obtain ⟨r,p,k⟩ := j x i
      filter_upwards [A x r p] with y hy
      obtain ⟨s,l,b⟩ := hy
      exact k y (b.lower.trans_lt l)) (fun x y i => by
        by_contra h
        obtain ⟨r,p,k⟩ := A.separate (isOpen_compl_singleton (x:=y)) h
        exact k y (i.trans_lt p) rfl)

theorem control :
    @ControlDistance E H X ι _ _ _ I A.metric _ _ _ V := by
  intro x y
  have h := A.infimum x y
  convert h using 1
  ext r
  clear h
  constructor
  · intro j
    change @Travel E H X ι _ _ _ I A.metric _ _ _ V x y r at j
    induction j with
    | arc p c d => exact Travel.arc p c d
    | join _ _ a b => exact a.join b
  intro j
  change Travel _ _ _ _ at j
  induction j with
  | arc p c d => exact @Travel.arc E H X ι _ _ _ I A.metric _ _ _ V _ _ p c d
  | join _ _ a b => exact @Travel.join E H X ι _ _ _ I A.metric _ _ _ V _ _ _ _ _ a b
end Accessible

end VectorForm
end
end LiYau
