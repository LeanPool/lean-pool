/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedModel
public import LeanPool.LiYau.Vector.LiftRank

/-! # The free model of step two in area coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace FreeTwo
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

abbrev Pair (ι : Type*) [LinearOrder ι] := {p : ι × ι // p.1 < p.2}
abbrev Axis (ι : Type*) [LinearOrder ι] := ι ⊕ Pair ι


local notation "D" => Axis ι
local notation "X" => (Axis ι → ℝ)
local notation "J" => 𝓘(ℝ,Axis ι → ℝ)

def weight : Axis ι → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

omit [Fintype ι] in
theorem pos (i : D) : 0 < weight i := by cases i <;> simp [weight]

def unit (i j : ι) : ℝ := if j = i then 1 else 0

def area (i : ι) (x : X) (p : Pair ι) :=
  x (.inl p.val.1) * unit i p.val.2 - x (.inl p.val.2) * unit i p.val.1

def frame (i : ι) (x : X) : X := Sum.elim (unit i) (area i x)

theorem smooth (i : ι) : ContDiff ℝ ∞ (frame i) := by
  apply contDiff_pi.mpr
  rintro (k | p)
  · exact contDiff_const
  exact ((contDiff_apply ℝ (fun _ => ℝ) (Sum.inl p.val.1 : D)).mul contDiff_const).sub
    ((contDiff_apply ℝ (fun _ => ℝ) (Sum.inl p.val.2 : D)).mul contDiff_const)

def fields (i : ι) : Field J X :=
  ⟨frame i,contMDiff_vectorSpace_iff_contDiff.mpr (smooth i)⟩

theorem homogeneous :
    DegreeOne (fields (ι:=ι)) (Homeomorph.refl X) (anisotropic weight) := by
  intro a p i f c x
  let G := anisotropic (weight (ι:=ι)) a p
  have g : Scales fields G a := by
    refine ⟨G.contDiff.contMDiff,fun k y => ?_⟩
    rw [mfderiv_eq_fderiv,G.hasFDerivAt.fderiv]
    change G (frame k y) = a • frame k (G y)
    ext (j | z) <;> simp [G,anisotropic_apply,frame,weight,area]; ring
  exact g.first i (c _)

end FreeTwo

end
end LiYau.VectorForm
