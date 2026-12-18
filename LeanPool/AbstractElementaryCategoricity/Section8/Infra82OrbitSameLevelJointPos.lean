/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82JointExt
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
Tied freeness of the mark joint with a nonempty bounded list, on the testing tail.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_orbit_same_level_joint_pos {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → M.μ = N.μ →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          Nonempty ι →
          PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
            (asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
            (Equiv.refl (M.bIdx ⊕ ι)) := by
  obtain ⟨T, hE, htied⟩ := infra_72_tied_of_isolated_scheme W hpack R hR
  refine ⟨T, hE, ?_⟩
  intro M N f hMT hlev hMark ι t₁ _t₂ hι _hne _horb
  have hfin : Finite M.bIdx :=
    Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hb : #M.bIdx < M.μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M.μ M.hμ)
  have hidx : #(M.bIdx ⊕ ι) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hb hι
  exact htied M.X N.X f.onX f.onX_arrow
    (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
    (asTuple N.incl N.incl_arrow
      (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
    (Equiv.refl _) (Equiv.refl _) hlev hMT hidx rfl hlev.symm (M.dominated ι t₁ hι)
    (infra_82_joint_ext f t₁) hMark

end
end AEC
