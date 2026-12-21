/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpLocal
public import LeanPool.LiYau.Form.Sturm
public import LeanPool.LiYau.SemigroupPI

/-! # The Poincaré kernel of an intrinsic Dirichlet form -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p)
namespace Kernel

open Classical in
/-- The heat kernel of the Dirichlet part form with killing at the boundary of the open set. -/
def partKernel (U : Set X) : ℝ → X → X → ℝ :=
  if o : IsOpen U then (K.killedRows_exists h o).some.kernel else 0

omit [μ.IsOpenPosMeasure] in
theorem partKernel_open (o : IsOpen U) :
    K.partKernel h U = (K.killedRows_exists h o).some.kernel := dite_eq_left o

variable [CompleteSpace X]

/-- The intrinsic heat kernel and its killed kernels for the Poincaré argument. -/
def intrinsicPI (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : PIKernel X where
  toCKernel := K.intrinsicC h d m B
  pU := (K.intrinsicHeat_kernel h d m).partKernel h
  pU_meas := by
    intro U t
    unfold partKernel
    split
    · exact KilledRows.spatial _ _
    exact measurable_const
  pU_nonneg := by
    intro U t x y
    unfold partKernel
    split
    · exact KilledRows.nonneg _ _ _ _
    exact le_rfl
  pU_le := by
    intro U o t ht x y
    rw [partKernel_open _ _ o]
    exact KilledRows.dominated _ ht x y
  Lb := D.GeneratorBound
  duhamel := by
    intro U o f c a k i C e t ht
    rw [partKernel_open _ _ o]
    exact KilledRows.duhamel (((K.intrinsicHeat_kernel h d m).killedRows_exists h o).some)
      c a k i e ht
  energy := by
    intro U V o b _ i f l t ht
    let : ProperSpace X := h.intrinsic_proper d m
    rw [partKernel_open _ _ o]
    exact KilledRows.energy (((K.intrinsicHeat_kernel h d m).killedRows_exists h o).some)
      d b.isCompact_closure i l ht

end Kernel
end IsDirichlet
end
end LiYau.FormData
