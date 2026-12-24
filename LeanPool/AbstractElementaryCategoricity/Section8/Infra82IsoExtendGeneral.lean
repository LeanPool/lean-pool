/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82AmalgamEligible

/-!
# Hole tip `infra_82_iso_extend_general`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.2 proof): "An isomorphism of the two bases matching these lists
exists by bounded diagram homogeneity in C. ... The first part of the Lemma gives
an isomorphism of the pairs taking the old tuple to its image." Base iso extends
to a pair iso. Port of `infra_82_iso_single` / `infra_82_pair_extend`.

Specializes the pointed test at the empty extra tuple (`PEmpty`), after matching marks
along the free-extension identification from `P.along`. Prop 7.5(2) enters through
`infra_82_pointed_general`. -/
theorem infra_82_iso_extend_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ _hT : Tail W.eligible T,
      ∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  -- Nest amalgamation under the Prop 7.5 eligible subclass, then specialize the
  -- pointed test at the empty extra tuple.
  obtain ⟨Tpt, hTptElig, h75leaf⟩ := infra_75_iso_arbitrary W hpack (hcompIso.overBase harr) hElig
  obtain ⟨Tam, hTam, hsub, hAm⟩ := retAmalgamationTail W hpack Tpt hTptElig
  -- Rebuild the pointed test on `Tam ⊆ Tpt` via the leaf (same as `pointed_general`).
  refine ⟨Tam, hTam, fun M N e hM hN hbij he => ?_⟩
  have hMpt : M.μ ∈ Tpt := hsub hM
  have hNpt : N.μ ∈ Tpt := hsub hN
  have hap : General.AmalgamationAt W M.hμ := by
    have := (hAm M.μ hM).1
    convert this
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  let tEmpty : PEmpty.{u + 1} → Occurrence K S (W.asSystem M.hμ M.Y) := fun i => i.elim
  let tEmpty' : PEmpty.{u + 1} → Occurrence K S (W.asSystem N.hμ N.Y) := fun i => i.elim
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
      tEmpty i = M.incl.mapOcc x → tEmpty' i = N.incl.mapOcc (e.mapOcc x) :=
    fun i => i.elim
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hv
    have hlev : M.μ = N.μ := by
      have h1 : #((W.asSystem M.hμ M.X).obj v0).carrier = M.μ := W.vertex_card M.hμ M.X v0
      have h2 : #((W.asSystem N.hμ N.X).obj v0).carrier = N.μ := W.vertex_card N.hμ N.X v0
      rw [← h1, ← h2]
      exact Cardinal.mk_congr (Equiv.ofBijective _ (hbij v0))
    obtain ⟨σ, hMark⟩ := infra_82_mark_galois_along hpack e he hlev hap
    have hGal := infra_82_sgt_pempty_of_marks e he σ hMark
    -- Pointed sufficiency via the nested Prop 7.5 leaf.
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (h75leaf M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩
  · obtain ⟨e0, -, -⟩ := P.along e he
    let σ : M.bIdx ≃ N.bIdx := M.realEq.trans (e0.trans N.realEq.symm)
    have hGal : SameGaloisType
        (asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b))
        (markedJointOver M N e he σ tEmpty') (Equiv.refl _) (Equiv.refl _) := by
      let φ : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) :=
        ⟨fun v => (hv ⟨v⟩).elim, fun v => (hv ⟨v⟩).elim, fun {i} _ _ => (hv ⟨i⟩).elim⟩
      refine ⟨N.μ, N.hμ, N.Y, φ, SystemArrow.refl _,
        (harr (X := M.Y) (Y := N.Y) φ).mpr ⟨fun v => (hv ⟨v⟩).elim, DD.preserves_of_isEmpty hv φ⟩,
        W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => (hv ⟨v⟩).elim,
        fun i => (hv ⟨((asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b)).val
          ((Equiv.refl _).symm i)).1⟩).elim⟩
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (h75leaf M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩

/-- Base isomorphism extends to a pair isomorphism on an eligible subclass of `R`. -/
theorem infra_82_iso_extend_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hE : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  obtain ⟨Tpt, hTpt, _h75⟩ := infra_75_iso_arbitrary W hpack (hcompIso.overBase harr) hElig
  have hInt : EligibleSubclass W.eligible (Tpt ∩ R) := EligibleSubclass.inter hTpt hR
  obtain ⟨Tam, hTam, hsub, hAm⟩ := infra_82_amalgam_eligible W hpack (Tpt ∩ R) hInt
  have hER : EligibleSubclass R Tam :=
    ⟨fun μ hμ => (hsub hμ).2, hTam.2.1, hTam.2.2⟩
  refine ⟨Tam, hER, fun M N e hM hN hbij he => ?_⟩
  have hMpt : M.μ ∈ Tpt := (hsub hM).1
  have hap : General.AmalgamationAt W M.hμ := by
    have := hAm M.μ hM
    convert this
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  let tEmpty : PEmpty.{u + 1} → Occurrence K S (W.asSystem M.hμ M.Y) := fun i => i.elim
  let tEmpty' : PEmpty.{u + 1} → Occurrence K S (W.asSystem N.hμ N.Y) := fun i => i.elim
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
      tEmpty i = M.incl.mapOcc x → tEmpty' i = N.incl.mapOcc (e.mapOcc x) :=
    fun i => i.elim
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hv
    have hlev : M.μ = N.μ := by
      have h1 : #((W.asSystem M.hμ M.X).obj v0).carrier = M.μ := W.vertex_card M.hμ M.X v0
      have h2 : #((W.asSystem N.hμ N.X).obj v0).carrier = N.μ := W.vertex_card N.hμ N.X v0
      rw [← h1, ← h2]
      exact Cardinal.mk_congr (Equiv.ofBijective _ (hbij v0))
    obtain ⟨σ, hMark⟩ := infra_82_mark_galois_along hpack e he hlev hap
    have hGal := infra_82_sgt_pempty_of_marks e he σ hMark
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (_h75 M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩
  · obtain ⟨e0, -, -⟩ := P.along e he
    let σ : M.bIdx ≃ N.bIdx := M.realEq.trans (e0.trans N.realEq.symm)
    have hGal : SameGaloisType
        (asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b))
        (markedJointOver M N e he σ tEmpty') (Equiv.refl _) (Equiv.refl _) := by
      let φ : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) :=
        ⟨fun v => (hv ⟨v⟩).elim, fun v => (hv ⟨v⟩).elim, fun {i} _ _ => (hv ⟨i⟩).elim⟩
      refine ⟨N.μ, N.hμ, N.Y, φ, SystemArrow.refl _,
        (harr (X := M.Y) (Y := N.Y) φ).mpr ⟨fun v => (hv ⟨v⟩).elim, DD.preserves_of_isEmpty hv φ⟩,
        W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => (hv ⟨v⟩).elim,
        fun i => (hv ⟨((asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b)).val
          ((Equiv.refl _).symm i)).1⟩).elim⟩
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (_h75 M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩

end
end AEC
