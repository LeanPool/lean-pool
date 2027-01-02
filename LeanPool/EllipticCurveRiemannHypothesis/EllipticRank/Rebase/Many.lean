/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Send
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.DimPi

/-! # Injectivity of products of frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X X' : C.Obj} {r : Trace X X'} {L U : X.Sub}
variable {I : NSA.Obj.{0}} [G.Small I]
variable {Y Y' : I → C.Obj}

theorem Frames.pi_inj
    (hr : Frames r L U)
    {K : ∀ i, (Y i).Sub} {f : ∀ i, X ⟶ₕ Y i} {f' : ∀ i, X' ⟶ₕ Y' i}
    (send : ∀ i {x : X.El ⊤} {x'}, Match r x x' → (f i x ∈ₕ K i ↔ f' i x' = 0))
    (inj : (Hom.pi f).Injective)
    (dim : (Sub.pi K).dim = L.dim)
    (y : Legal Y := by legal) (y' : Legal Y' := by legal)
    (k : Legal K := by legal) (g : Legal f := by legal) (g' : Legal f' := by legal) :
    (Hom.pi f').Injective := by
  have e : (Hom.pi f).image L = Sub.pi K := by
    apply Sub.eq_of_le_of_dim_ge _ (by rw [dim,inj.dim_image])
    rw [Hom.image_le,Sub.le_iff]
    intro x a
    rw [Hom.mem_preimage,Sub.mem_pi]
    intro i
    rw [Hom.eval_pi]
    exact (send i (hr.lower.mpr a)).mpr (by simp)
  rw [Hom.injective_iff]
  intro x' h
  obtain ⟨x,m⟩ := hr.lift x'
  rw [← hr.lower_iff m,← inj.apply_mem_image,e,Sub.mem_pi]
  intro i
  rw [Hom.eval_pi,send i m,← Hom.eval_pi,h]
  simp

end OAI.NumberTheory.RankCircuits.Square
