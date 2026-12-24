/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
Tied freeness of an empty mark joint with an empty list, along a mixed-level marked arrow.
There is no tuple entry, so a sequence-move of the parameters is the diagram of their pushes
along the two inclusions.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_preserve_lift_empty {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
      M.μ ∈ R → N.μ ∈ R → M.μ ≤ N.μ →
      ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
        IsEmpty M.bIdx → IsEmpty ι →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow (seqJoint M.b t))
          (asTuple N.incl N.incl_arrow
            (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
          (Equiv.sumCongr f.markMap (Equiv.refl ι)) := by
  classical
  intro M N f _hMR _hNR hle ι t hB hι
  have : IsEmpty (M.bIdx ⊕ ι) := ⟨fun s =>
    match s with
    | Sum.inl a => hB.elim a
    | Sum.inr a => hι.elim a⟩
  intro seq β Z Z0 hlong _hβτ hβ hmove
  have hne : Nonempty seq.κIndex := by
    refine Cardinal.mk_ne_zero_iff.mp ?_
    exact ne_of_gt (lt_of_le_of_lt zero_le hlong)
  obtain ⟨i0⟩ := hne
  have hcard : #((M.bIdx ⊕ ι) ⊕ β) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_eq_zero_iff.mpr ⟨fun a => IsEmpty.elim ‹_› a⟩, zero_add]
    exact hβ
  have hcardN : #((M.bIdx ⊕ ι) ⊕ β) < N.μ := lt_of_lt_of_le hcard hle
  let q := asTuple M.incl M.incl_arrow (seqJoint M.b t)
  let qB := asTuple N.incl N.incl_arrow (seqJoint N.b (fun i => f.onY.mapOcc (t i)))
  let L0 : (M.bIdx ⊕ ι) ⊕ β → Occurrence K S (W.asSystem M.hμ M.X) :=
    seqJoint (seq.family i0) Z0
  let R0 : (M.bIdx ⊕ ι) ⊕ β → Occurrence K S (W.asSystem N.hμ N.X) :=
    seqJoint (fun j =>
      ⟨(seq.family i0 j).1, f.onX.onVertex (seq.family i0 j).1 (seq.family i0 j).2⟩) Z
  have himgL : (fun s => (⟨(L0 s).1, M.incl.onVertex (L0 s).1 (L0 s).2⟩ :
      Occurrence K S (W.asSystem M.hμ M.Y))) = typeJoint (p := q) Z0 := by
    funext s
    cases s with
    | inl i => exact IsEmpty.elim ‹IsEmpty (M.bIdx ⊕ ι)› i
    | inr _ => rfl
  have himgR : (fun s => (⟨(R0 s).1, N.incl.onVertex (R0 s).1 (R0 s).2⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y))) =
      AEC.General.infra612Anchored (Equiv.sumCongr f.markMap (Equiv.refl ι))
        N.incl qB.val Z := by
    funext s
    cases s with
    | inl i => exact IsEmpty.elim ‹IsEmpty (M.bIdx ⊕ ι)› i
    | inr _ => rfl
  have d1 := W.diagram_preserved M.X M.Y M.incl M.incl_arrow L0 hcard hcard
  have d3 := W.diagram_preserved N.X N.Y N.incl N.incl_arrow R0 hcardN hcardN
  have d2 := hmove i0
  have d12 := W.diagram_trans M.Y M.X N.X _ L0 R0 (W.diagram_symm M.X M.Y L0 _ d1) d2
  have d123 := W.diagram_trans M.Y N.X N.Y _ R0 _ d12 d3
  rw [himgL, himgR] at d123
  exact d123

end
end AEC
