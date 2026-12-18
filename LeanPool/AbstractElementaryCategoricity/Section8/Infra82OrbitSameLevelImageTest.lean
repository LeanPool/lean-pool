/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82BaseHomogeneity
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82JointExt
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTypeIsoGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveTest
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveCompute
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedIsolated
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMiOverA
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:80-92
- step: The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its
  image.
- excerpt: The approximation calculation and the testing bound show that it transports the whole
  joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to
  its image.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.2 proof, same level (aec.tex 3327): "Choose bounded approximation lists in the old base
computing this joint type and its mark marginal at the needed testing arities, and include the base
entries of t. An isomorphism of the two bases matching these lists exists by bounded diagram
homogeneity in C. The approximation calculation and the testing bound show that it transports the
whole joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old tuple
to its image." The image joint `(b, f t₁)` is the free extension of `tp(b, t₁/M.X)` (`htied`), so
the
pushed list `f Z` computes it (Lemma 7.2 "Moreover", mixed form, 2827-2830,
`infra_72s_mixed_isolated`,
with the mark marginal `hFree`); the automorphism `eα` of `N.X` matching the lists preserves the
prescribed type of the mark (Definition 8.1, 3303 "The assignment commutes with isomorphisms") and
the
diagram over `f Z` (`hD`), hence the whole joint type; the base entries follow, and the first part
of
the Lemma (`infra_82_mixed_preserve_test` at the level of `N`) gives the pair isomorphism.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub had no level hypothesis, so neither
Lemma 7.2's closure refinement (2816 "at sufficiently closed eligible levels") nor the pair test
could
be applied. It now returns an eligible subclass `T` of `R`, takes `[CategoricalUnbounded K]`, the
Section 8 standing assumptions `hcompIso : IsOrdinaryScheme W` and `hElig` (aec.tex 3301
"Throughout this
Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings
preserving its specified maps and distinguished data. In particular, there is no additional
condition
on intersections or on bases"; "An unbounded output class is asserted under the eligible-subclass
hypothesis of Convention 5.3"), and the mark marginal `hFree` (3327 "The prescribed type of the mark
in the second base is the free extension of its type in the first base"), which the caller
`infra_82_orbit_same_level_above` already derives. -/
theorem infra_82_orbit_same_level_image_test {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
    ∀ (_hv : Nonempty S.Vertex) (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
    M.μ ∈ T → M.μ = N.μ →
    ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
    #ι < M.μ → Nonempty ι →
    ∀ (α : MarkedArrow K S W P M M), α.markMap = Equiv.refl _ →
    (∀ v, Function.Bijective (α.onX.onVertex v)) →
    (∀ v, Function.Bijective (α.onY.onVertex v)) →
    (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
    AEC.General.IsTiedFreeMixed f.onX (asTuple M.incl M.incl_arrow M.b)
      (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k))) (Equiv.refl M.bIdx) →
    AEC.General.IsTiedFreeMixed f.onX
      (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
      (asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
      (Equiv.refl (M.bIdx ⊕ ι)) →
    ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
      (_e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
    IsIsolatingFragment
      (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
      (Equiv.refl (M.bIdx ⊕ ι)) Z →
    W.permitted (X := M.X) (Y := N.X) _e →
    (∀ v, Function.Bijective (_e.onVertex v)) →
    (∀ j, _e.mapOcc (Z j) = f.onX.mapOcc (Z j)) →
    ∀ (eα : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X))
      (heα : W.IsStructIso (X := N.X) (Y := N.X) eα),
    (∀ j, eα.mapOcc (f.onX.mapOcc (Z j)) = f.onX.mapOcc (α.onX.mapOcc (Z j))) →
    W.DiagramEq (X := N.Y) (Y := N.Y)
      (typeJoint (p := asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
        (fun j => f.onX.mapOcc (Z j)))
      (typeJoint (p := asTuple (SystemArrow.comp eα N.incl)
          (W.comp eα N.incl (W.structural_iso N.X N.X eα heα) N.incl_arrow)
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i))))
        (fun j => f.onX.mapOcc (Z j))) →
    PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
      (fun i => f.onY.mapOcc (t₂ i)) := by
  classical
  obtain ⟨T1, hT1, hIso⟩ := infra_72s_mixed_isolated W _hpack R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T2, hT2, Ham⟩ := infra_79s_amalgam_subclass W _hpack T1 hT1W
  have hT2W : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hT2 hT1W
  obtain ⟨T, hT, hTest⟩ :=
    infra_82_mixed_preserve_test W P _hpack _harr _hiso hcompIso hElig T2 hT2W
  refine ⟨T, EligibleSubclass.trans hT (EligibleSubclass.trans hT2 hT1), ?_⟩
  intro _hv M N f hMT hlev ι t₁ t₂ hι hne α hαb hαX hαY hαt hFree htied γ Z _e hfrag he hbij
    hmatch eα heα hmap hD
  have hM2 : M.μ ∈ T2 := hT.1 hMT
  have hM1 : M.μ ∈ T1 := hT2.1 hM2
  have hN2 : N.μ ∈ T2 := hlev ▸ hM2
  have hN1 : N.μ ∈ T1 := hlev ▸ hM1
  have hNT : N.μ ∈ T := hlev ▸ hMT
  have hinfM : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hfin : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hb : #M.bIdx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinfM
  have hidx : #(M.bIdx ⊕ ι) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM hb hι
  have hιN : #ι < N.μ := hlev ▸ hι
  -- the pushed list computes the image joint type (Lemma 7.2 "Moreover")
  let Q₁ := asTuple N.incl N.incl_arrow
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
  have H := hIso M.X N.X f.onX f.onX_arrow
    (asTuple M.incl M.incl_arrow (seqJoint M.b t₁)) Q₁
    (Equiv.refl _) (Equiv.refl _) Z hlev.le hM1 hN1 hidx rfl rfl hfrag
    (infra_82_joint_ext f t₁) hFree
  have heαp : W.permitted (X := N.X) (Y := N.X) eα := W.structural_iso N.X N.X eα heα
  have heαb := W.isStructIso_bijective N.X N.X eα heα
  let Q₂ := asTuple (SystemArrow.comp eα N.incl) (W.comp eα N.incl heαp N.incl_arrow)
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i)))
  -- `eα` preserves the prescribed type of the mark (Definition 8.1)
  have I := infra_82_mark_type_iso_general _hpack P _hiso N N rfl (Ham N.μ hN2 N.hμ) eα heαp heαb
  have hE1 : (N.realEq.trans (((P.arity N.hμ N.X).trans (P.arity N.hμ N.X).symm).trans
      N.realEq.symm)) = Equiv.refl _ := by
    ext k; simp
  rw [hE1] at I
  have hmarg : SameGaloisType (Q₁.marginal ((Equiv.refl _).symm.trans (Equiv.refl _)))
      (Q₂.marginal ((Equiv.refl _).symm.trans (Equiv.refl _)))
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, g1, g2, h1, h2, hc, hv⟩ := I
    exact ⟨ρ, hρ, top, g1, g2, h1, h2, hc, fun k => hv (f.markMap k)⟩
  have hdiag : W.DiagramEq (X := Q₁.host) (Y := Q₂.host)
      (alignJoint ((Equiv.refl _).symm.trans (Equiv.refl _))
        (typeJoint (p := Q₁) (General.pushParams f.onX Z)))
      (alignJoint ((Equiv.refl _).symm.trans (Equiv.refl _))
        (typeJoint (p := Q₂) (General.pushParams f.onX Z))) :=
    infra_72s_dEq_congr hD (by rintro (k | j) <;> rfl) (by rintro (k | j) <;> rfl)
  have Hs := H.2 Q₂ ((Equiv.refl _).symm.trans (Equiv.refl _)) rfl hmarg hdiag
  -- the joint types agree in the form of the pair isomorphism test
  have hsgt : SameGaloisType
      (asTuple N.incl N.incl_arrow (Sum.elim (fun i => f.onY.mapOcc (t₁ i)) N.b))
      (markedJointOver N N eα heαp (Equiv.refl _) (fun i => f.onY.mapOcc (t₂ i)))
      (Equiv.refl (ι ⊕ N.bIdx)) (Equiv.refl (ι ⊕ N.bIdx)) := by
    obtain ⟨ρ, hρ, top, g1, g2, h1, h2, hc, hv⟩ := Hs
    refine ⟨ρ, hρ, top, g1, g2, h1, h2, hc, ?_⟩
    have hmk : ∀ k, g1.mapOcc (N.b (f.markMap k)) = g2.mapOcc (N.b (f.markMap k)) :=
      fun k => hv (Sum.inl k)
    rintro (i | k)
    · exact hv (Sum.inr i)
    · have h := hmk (f.markMap.symm k)
      rw [Equiv.apply_symm_apply] at h
      exact h
  -- `eα` takes the indicated base entries to their counterparts
  have hbase : ∀ i (x : Occurrence K S (W.asSystem N.hμ N.X)),
      f.onY.mapOcc (t₁ i) = N.incl.mapOcc x →
        f.onY.mapOcc (t₂ i) = N.incl.mapOcc (eα.mapOcc x) := by
    intro i x hx
    obtain ⟨ρ, hρ, top, g1, g2, -, -, hc, hv⟩ := hsgt
    have hident := hv (Sum.inl i)
    change g1.mapOcc (f.onY.mapOcc (t₁ i)) = g2.mapOcc (f.onY.mapOcc (t₂ i)) at hident
    rw [hx] at hident
    have hpush := DFunLike.congr_fun (hc x.1) x.2
    change (g1.onVertex x.1) ((N.incl.onVertex x.1) x.2) =
      (g2.onVertex x.1) ((N.incl.onVertex x.1) ((eα.onVertex x.1) x.2)) at hpush
    have hcomm : g1.mapOcc (N.incl.mapOcc x) = g2.mapOcc (N.incl.mapOcc (eα.mapOcc x)) :=
      congrArg (fun z : ((W.asSystem hρ top).obj x.1).carrier =>
        (⟨x.1, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush
    exact mapOcc_injective g2 (hident.symm.trans hcomm)
  -- the first part of the Lemma
  exact hTest N N hNT rfl eα heαp heαb (Equiv.refl _) _ _ hιN hbase hsgt

end
end AEC
