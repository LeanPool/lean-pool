/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Unit

/-! # Two-sided bounds for the new intrinsic distance -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)


/-- The distance obtained by maximizing increments of weighted unit tests. -/
def rho (x y : X) := sSup {r : ℝ | ∃ f, w.unitTest H d f ∧ r = f x - f y}

include i

theorem test_upper (x y : X) {f : X → ℝ} (p : w.unitTest H d f) :
    f x - f y ≤ w.b * dist x y := by
  rw [← inv_mul_le_iff₀ w.bpos,mul_sub]
  exact (i x y).1 ⟨_,w.scale_down H d p,rfl⟩

theorem lub (x y : X) :
    IsLUB {r : ℝ | ∃ f, w.unitTest H d f ∧ r = f x - f y} (w.rho H d x y) := by
  refine isLUB_csSup ⟨_,_,(w.dirichlet H).admissible_constant (w.dominant H d) 0,rfl⟩
    ⟨w.b * dist x y,?_⟩
  rintro _ ⟨f,p,rfl⟩
  exact w.test_upper H d i _ _ p

theorem rho_upper (x y : X) : w.rho H d x y ≤ w.b * dist x y := by
  apply (w.lub H d i x y).2
  rintro _ ⟨f,p,rfl⟩
  exact w.test_upper H d i _ _ p

theorem rho_lower (x y : X) : w.a * dist x y ≤ w.rho H d x y := by
  rw [← le_div_iff₀' w.pos]
  apply (i x y).2
  rintro _ ⟨f,p,rfl⟩
  rw [le_div_iff₀' w.pos,mul_sub]
  exact (w.lub H d i x y).1 ⟨_,w.scale_up H d p,rfl⟩

theorem rho_self (x : X) : w.rho H d x x = 0 := by
  simpa using le_antisymm (w.rho_upper H d i x x)
    ((show w.b * dist x x ≤ w.a * dist x x by simp).trans (w.rho_lower H d i x x))

theorem rho_triangle (x y z : X) :
    w.rho H d x z ≤ w.rho H d x y + w.rho H d y z := by
  apply (w.lub H d i x z).2
  rintro _ ⟨f,p,rfl⟩
  rw [← sub_add_sub_cancel (f x) (f y) (f z)]
  exact add_le_add ((w.lub H d i x y).1 ⟨f,p,rfl⟩) ((w.lub H d i y z).1 ⟨f,p,rfl⟩)

theorem rho_symm (x y : X) : w.rho H d x y = w.rho H d y x := by
  have l (u v : X) : w.rho H d u v ≤ w.rho H d v u := by
    apply (w.lub H d i u v).2
    rintro _ ⟨f,p,rfl⟩
    exact (w.lub H d i v u).1 ⟨_,(w.dirichlet H).admissible_negative
      (w.dominant H d) p,by ring⟩
  exact le_antisymm (l x y) (l y x)

end Weight
end
end LiYau
