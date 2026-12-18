/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
A marked arrow carries the joint of the mark with a list to the joint of the image mark
with the image list. Reading the image joint back along the base arrow recovers the
original joint.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_joint_ext {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)) :
    SameGaloisType
      (asTuple M.incl M.incl_arrow (seqJoint M.b t))
      ((asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))).restrict
        f.onX f.onX_arrow)
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨N.μ, N.hμ, N.Y, f.onY, SystemArrow.refl (W.asSystem N.hμ N.Y), f.onY_arrow,
    W.structural_iso N.Y N.Y _ (W.isStructIso_refl N.Y), fun v => ?_, fun i => ?_⟩
  · have h := congrArg (fun g => SystemArrow.onVertex g v) f.comm
    change (f.onY.onVertex v).comp (M.incl.onVertex v) =
      (Language.Embedding.refl K.τ _).comp
        (((SystemArrow.comp f.onX N.incl).onVertex v))
    rw [Language.Embedding.refl_comp]
    exact h
  · cases i with
    | inl k =>
      have h := f.preserves_mark k
      simp only [Equiv.refl_symm, asTuple, seqJoint,
        TupleOver.restrict, SystemArrow.refl] at h ⊢
      exact h
    | inr j =>
      change (f.onY.mapOcc (t j)) =
        (SystemArrow.refl (W.asSystem N.hμ N.Y)).mapOcc (f.onY.mapOcc (t j))
      rfl

end
end AEC
