/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FreeTwo

/-! # The free model spans at the identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace FreeTwo
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
local notation "D" => Axis ι
local notation "X" => (Axis ι → ℝ)
local notation "J" => 𝓘(ℝ,Axis ι → ℝ)

/-- The linear part of the free step-two field, taking horizontal coordinates into bracket
coordinates. -/
def linearPart (i : ι) : X →L[ℝ] X :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0) (fun p : Pair ι =>
    unit i p.val.2 • ContinuousLinearMap.proj (.inl p.val.1) -
      unit i p.val.1 • ContinuousLinearMap.proj (.inl p.val.2)))

omit [Fintype ι] in
theorem derivative [Finite D] (i : ι) (x : X) :
    let _ := Fintype.ofFinite D
    fderiv ℝ (frame i) x = linearPart i := by
  let _ := Fintype.ofFinite D
  have e : frame i = fun y => linearPart i y + frame i 0 := by
    ext y (k|p) <;> simp [frame,linearPart,area,mul_comm]
  rw [e,fderiv_add_const,(linearPart i).hasFDerivAt.fderiv]

theorem leaf (i : ι) :
    coordinateWord fields (.leaf i) 0 = (Pi.basisFun ℝ D) (.inl i) := by
  change frame i 0 = _
  ext (k|p) <;> simp [frame,Pi.basisFun_apply,Pi.single_apply,unit,area]

theorem bracket (p : Pair ι) :
    coordinateWord fields (.bracket (.leaf p.val.1) (.leaf p.val.2)) 0 =
      (2:ℝ) • (Pi.basisFun ℝ D) (.inr p) := by
  rw [coordinate_bracket]
  change fderiv ℝ (frame _) 0 (frame _ 0) - fderiv ℝ (frame _) 0 (frame _ 0) = _
  rw [derivative,derivative]
  ext (k|q)
  · simp [linearPart,Pi.basisFun_apply]
  by_cases e : q = p
  · subst q
    simp [linearPart,frame,unit,Pi.basisFun_apply,p.property.ne,p.property.ne']
    ring
  have h : ¬(q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) :=
    fun j => e (Subtype.ext (Prod.ext j.1 j.2))
  have g : ¬(q.val.1 = p.val.2 ∧ q.val.2 = p.val.1) := by
    rintro ⟨j,l⟩
    have z := q.property
    rw [j,l] at z
    exact p.property.not_gt z
  simp [linearPart,frame,unit,Pi.basisFun_apply,e]
  split_ifs <;> simp_all [unit]

theorem rank : BracketRank (fields (ι:=ι)) 0 := by
  apply bracketRank_iff.mpr
  change Submodule.span ℝ (range (fun w => coordinateWord fields w (0:X))) = ⊤
  apply top_unique
  rw [← (Pi.basisFun ℝ D).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i|p,rfl⟩
  · rw [← leaf]
    exact Submodule.subset_span (mem_range_self (f:=fun w => coordinateWord fields w (0:X))
      (.leaf i))
  have h := Submodule.subset_span (R:=ℝ)
    (mem_range_self (f:=fun w => coordinateWord fields w (0:X))
      (.bracket (.leaf p.val.1) (.leaf p.val.2)))
  rw [bracket p] at h
  exact (Submodule.smul_mem_iff _ (by norm_num : (2:ℝ) ≠ 0)).mp h

end FreeTwo

end
end LiYau.VectorForm
