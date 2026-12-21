/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveFactor

/-!
# Transporting the surjection along a homeomorphism

Lift a target loop after changing coordinates. Moving it back preserves
the based homotopy, including the two casts at the basepoint.
-/
@[expose] public section

open Set Topology
namespace WhiteheadDirect

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {J : Type*} {V : J → Set Y} {g : C(X, Y)}

theorem CoverEpi.change (h : CoverEpi g V) (e : Z ≃ₜ Y) (p : C(X, Z))
    (eq : ∀ x, e (p x) = g x) (x : X) :
    Function.Surjective (FundamentalGroup.map p x) := by
  intro l
  obtain ⟨⟨γ⟩⟩ := l
  let γ' := (γ.map e.continuous).cast (eq x).symm (eq x).symm
  obtain ⟨r,hr⟩ := h.lift γ'
  let a : C(Y,Z) := ⟨e.symm,e.symm.continuous⟩
  have he (z : X) : p z = a (g z) := by
    rw [← eq z]
    exact (e.symm_apply_apply _).symm
  have hom := hr.map a
  have back : ((r.map g.continuous).map a.continuous).cast (he x) (he x) =
      r.map p.continuous := Path.ext (funext fun s => (he (r s)).symm)
  have last : (γ'.map a.continuous).cast (he x) (he x) = γ :=
    Path.ext (funext fun s => e.symm_apply_apply (γ s))
  suffices h' : (r.map p.continuous).Homotopic γ from
    ⟨FundamentalGroup.fromPath (.mk r),
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h')⟩
  obtain ⟨H⟩ := hom
  have result := H.pathCast (he x) (he x)
  rw [back,last] at result
  exact ⟨result⟩

end WhiteheadDirect
