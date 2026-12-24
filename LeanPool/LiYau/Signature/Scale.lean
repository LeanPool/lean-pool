/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Axis

/-! # Positive weights and exact dilations for the truncated model -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

omit [Fintype ι] in
theorem level_pos (u : Axis ι N) : 0 < level u := Nat.succ_pos _

omit [Fintype ι] in
theorem read_scale (w : Fin k → ι) (z : Z) (a : ℝ) (p : 0 < a) :
    read N w (anisotropic level a p z) = a^k * read N w z := by
  cases k with
  | zero => simp [read]
  | succ k =>
    by_cases h : k < N <;> simp [read,h,anisotropic_apply,level]

theorem homogeneous :
    DegreeOne (fields (ι:=ι) (N:=N)) (Homeomorph.refl Z) (anisotropic level) := by
  intro a p i f c x
  let G := anisotropic (level (ι:=ι) (N:=N)) a p
  have g : Scales fields G a := by
    refine ⟨G.contDiff.contMDiff,fun j y => ?_⟩
    rw [mfderiv_eq_fderiv,G.hasFDerivAt.fderiv]
    change G (generator j y) = a • generator j (G y)
    ext u
    by_cases h : u.2 0 = j <;> simp [G,anisotropic_apply,generator,h,level,read_scale,pow_succ]
    ring
  exact g.first i (c _)

end
end LiYau.Signature
