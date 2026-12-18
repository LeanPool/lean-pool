/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTiedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82JointExt
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sTiedOfIsolatedMixed

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:94-100
- step: Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2.
- excerpt: Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2.
  Matched small approximation lists can be matched in the two large bases by underlying
  homogeneity. Those lists compute the transported types, and the pair isomorphism test applies at
  the large level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.2 proof, aec.tex 3329: "Their joint types with the marks lift freely by the mixed-level
form of Lemma 7.2." REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub had the
threshold shape (`∃ θ`, levels in the given `R` above `θ`), which cannot absorb the further closure
refinement that Lemma 7.2 needs ("at sufficiently closed eligible levels", 2816); it now returns an
eligible subclass `T` of `R` (as `infra_82_orbit_same_level_joint_pos`, the same-level analogue),
and takes `[CategoricalUnbounded K]` and the Definition 8.1 hypothesis `hTA` (3303) for the mark
marginal. Assembly: Lemma 7.2 mixed (`infra_72s_tied_of_isolated_mixed`) applied to the joint
`(b, t)` (isolated relative to `b` by all-domination, Definition 7.4) with the marginal from
`infra_82_mark_tied_general`, then reindexed to `N.b` by the mark matching. -/
theorem infra_82_mixed_preserve_lift_list {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          Nonempty ι →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) ∧
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) := by
  obtain ⟨T, hT, h72⟩ := infra_72s_tied_of_isolated_mixed W hpack R hR
  refine ⟨T, hT, ?_⟩
  have side : ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
      M.μ ∈ T → N.μ ∈ T → M.μ < N.μ →
      ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow (seqJoint M.b t))
          (asTuple N.incl N.incl_arrow
            (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
          (Equiv.sumCongr f.markMap (Equiv.refl ι)) := by
    intro M N f hMT hNT hlt ι t hι
    have hfin : Finite M.bIdx :=
      Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
    have hb : #M.bIdx < M.μ :=
      (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M.μ M.hμ)
    have hidx : #(M.bIdx ⊕ ι) < M.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hb hι
    have hMark := infra_82_mark_tied_general P hTA hlt.le M.incl M.incl_arrow N.incl
      N.incl_arrow f.onX f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq
      M.realizes N.realEq N.realizes f.preserves_mark
    have H := h72 M.X N.X f.onX f.onX_arrow
      (asTuple M.incl M.incl_arrow (seqJoint M.b t))
      (asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i))))
      (Equiv.refl _) (Equiv.refl _) hlt.le hMT hNT hidx rfl rfl (M.dominated ι t hι)
      (infra_82_joint_ext f t) hMark
    have hrefl : W.permitted (X := N.Y) (Y := N.Y) (SystemArrow.refl _) :=
      W.structural_iso _ _ _ (W.isStructIso_refl _)
    have hS : SameGaloisType
        (asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i))))
        (asTuple N.incl N.incl_arrow (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
        (Equiv.sumCongr f.markMap (Equiv.refl ι)) (Equiv.refl _) := by
      refine ⟨N.μ, N.hμ, N.Y, SystemArrow.refl _, SystemArrow.refl _, hrefl, hrefl,
        fun v => rfl, fun j => ?_⟩
      rcases j with k | i
      · have h : N.b (f.markMap (f.markMap.symm k)) = N.b k := by rw [Equiv.apply_symm_apply]
        exact congrArg (fun o : Occurrence K S (W.asSystem N.hμ N.Y) =>
          (⟨o.1, (SystemArrow.refl (W.asSystem N.hμ N.Y)).onVertex o.1 o.2⟩ :
            Occurrence K S (W.asSystem N.hμ N.Y))) h
      · rfl
    have H' := infra_79s_tiedFreeMixed_right_congr f.onX
      (q := asTuple M.incl M.incl_arrow (seqJoint M.b t))
      (qB := asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i))))
      (qB' := asTuple N.incl N.incl_arrow (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
      (Equiv.refl _) (Equiv.sumCongr f.markMap (Equiv.refl ι)) H hS hidx hlt.le hlt.le
    exact (Equiv.refl_trans (Equiv.sumCongr f.markMap (Equiv.refl ι))) ▸ H'
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι _hne σ α _hασ _hαt
  have hM2 : M₂.μ ∈ T := hMeq ▸ hMT
  have hN2 : N₂.μ ∈ T := hNeq ▸ hNT
  have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
  exact ⟨side M₁ N₁ f₁ hMT hNT hlt t₁ hι, side M₂ N₂ f₂ hM2 hN2 hlt2 t₂ (hMeq ▸ hι)⟩

end
end AEC
