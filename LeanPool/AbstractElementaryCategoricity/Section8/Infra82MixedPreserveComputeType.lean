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
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedComputeDiag
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedComputeMarg
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedIsolated

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:94-100
- step: Those lists compute the transported types, and the pair isomorphism test applies at the
  large level.
- excerpt: Matched small approximation lists can be matched in the two large bases by underlying
  homogeneity. Those lists compute the transported types, and the pair isomorphism test applies at
  the large level.
- proof (assembled): the joint type `tp(f₁ t₁, b₁/N₁.X)` is isolated relative to the mark by the
  pushed fragment `f₁ Z` (Lemma 7.2 "Moreover ... using the same isolating fragment as q", mixed
  form `infra_72s_mixed_isolated`); the competitor `(f₂ t₂, b₂)` read over `N₁.X` along `e` has
  the same mark marginal (`infra_82_mixed_compute_marg`, Definition 8.1) and the same diagram over
  `f₁ Z` (`infra_82_mixed_compute_diag`, with the base match `e (f₁ Z) = f₂ (α Z)`).
- REPAIR OF STUB DECOMPOSITION (not of the paper): returns an eligible subclass `T` of `R`
  instead of a threshold `θ` (the Lemma 7.2 closure refinement, 2816 "at sufficiently closed
  eligible levels", is a refinement, as in `infra_82_mixed_preserve_lift_list`), and threads
  `[CategoricalUnbounded K]` and `hTA : P.TiedAlongGeneral` (Definition 8.1, as in `lemma_8_2`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_preserve_compute_type {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) →
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) →
            ∀ {γ : Type u}
              (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
                (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
                (∀ v, Function.Bijective (e.onVertex v)) →
                (∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                  f₂.onX.mapOcc (α.onX.mapOcc (Z j))) →
                SameGaloisType
                  (asTuple N₁.incl N₁.incl_arrow
                    (Sum.elim (fun i => f₁.onY.mapOcc (t₁ i)) N₁.b))
                  (markedJointOver N₁ N₂ e he
                    (f₁.markMap.symm.trans (σ.trans f₂.markMap))
                    (fun i => f₂.onY.mapOcc (t₂ i)))
                  (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) := by
  obtain ⟨TA, hTA', hA⟩ := infra_72s_mixed_isolated W hpack R hR
  have hRA : EligibleSubclass W.eligible TA := EligibleSubclass.trans hTA' hR
  obtain ⟨TB, hTB, hB⟩ := infra_82_mixed_compute_marg W P hpack hiso hTA TA hRA
  refine ⟨TB, EligibleSubclass.trans hTB hTA', ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι σ α hασ hαt
    hFree1 _hFree2 γ Z hZ e he hbij hmatch
  subst hασ
  have hMA : M₁.μ ∈ TA := hTB.1 hMT
  have hNA : N₁.μ ∈ TA := hTB.1 hNT
  have hfin : Finite M₁.bIdx :=
    Finite.of_equiv _ (M₁.realEq.trans (P.arity M₁.hμ M₁.X)).symm
  have hb : #M₁.bIdx < M₁.μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M₁.μ M₁.hμ)
  have hidx : #(M₁.bIdx ⊕ ι) < M₁.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M₁.μ M₁.hμ) hb hι
  have hbγ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M₁.μ M₁.hμ) hidx hZ.1
  -- the mark lifts tied-freely (Definition 8.1)
  have hMark := infra_82_mark_tied_general P hTA hlt.le M₁.incl M₁.incl_arrow N₁.incl
    N₁.incl_arrow f₁.onX f₁.onX_arrow f₁.onY f₁.onY_arrow f₁.comm M₁.b N₁.b f₁.markMap M₁.realEq
    M₁.realizes N₁.realEq N₁.realizes f₁.preserves_mark
  -- Lemma 7.2, "Moreover": the image joint type is isolated by the pushed fragment
  have hIso := hA M₁.X N₁.X f₁.onX f₁.onX_arrow
    (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
    (asTuple N₁.incl N₁.incl_arrow
      (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i))))
    (Equiv.refl _) (Equiv.refl _) Z hlt.le hMA hNA hidx rfl rfl hZ
    (infra_82_joint_ext f₁ t₁) hMark
  -- the competitor, read over `N₁.X` along `e`
  let q' : TupleOver K S W N₁.hμ N₁.X :=
    ⟨N₂.μ, N₂.hμ, N₂.Y, SystemArrow.comp e N₂.incl, W.comp e N₂.incl he N₂.incl_arrow,
      M₁.bIdx ⊕ ι,
      seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k))) (fun i => f₂.onY.mapOcc (t₂ i))⟩
  have hmarg := hB M₁ M₂ N₁ N₂ f₁ f₂ α hMT hMeq hNT hNeq hlt.le e he hbij
  have hD := infra_82_mixed_compute_diag f₁ f₂ α t₁ t₂ hαt Z hbγ (hMeq ▸ hbγ)
    (hbγ.trans hlt) (hNeq ▸ hbγ.trans hlt)
  have hdiag : W.DiagramEq (X := N₁.Y) (Y := q'.host)
      (alignJoint ((Equiv.refl (M₁.bIdx ⊕ ι)).symm.trans (Equiv.refl _))
        (typeJoint (p := asTuple N₁.incl N₁.incl_arrow
          (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i))))
          (General.pushParams f₁.onX Z)))
      (alignJoint (Equiv.refl _) (typeJoint (p := q') (General.pushParams f₁.onX Z))) := by
    have hx : alignJoint ((Equiv.refl (M₁.bIdx ⊕ ι)).symm.trans (Equiv.refl _))
        (typeJoint (p := asTuple N₁.incl N₁.incl_arrow
          (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i))))
          (General.pushParams f₁.onX Z)) =
        seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
          (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))) := by
      funext x
      rcases x with (k | i) | j <;> rfl
    have hy : alignJoint (Equiv.refl _) (typeJoint (p := q') (General.pushParams f₁.onX Z)) =
        seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
            (fun i => f₂.onY.mapOcc (t₂ i)))
          (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j)))) := by
      funext x
      rcases x with (k | i) | j
      · rfl
      · rfl
      · exact congrArg N₂.incl.mapOcc (hmatch j)
    rw [← hx, ← hy] at hD
    exact hD
  obtain ⟨ρ, hρ, top, g1, g2, hg1, hg2, hc, hv⟩ :=
    hIso.2 q' (Equiv.refl _) hNeq.symm hmarg hdiag
  refine ⟨ρ, hρ, top, g1, g2, hg1, hg2, hc, fun i => ?_⟩
  rcases i with i | j
  · exact hv (Sum.inr i)
  · have h : g1.mapOcc (N₁.b (f₁.markMap (f₁.markMap.symm j))) =
        g2.mapOcc (N₂.b (f₂.markMap (α.markMap (f₁.markMap.symm j)))) :=
      hv (Sum.inl (f₁.markMap.symm j))
    rw [Equiv.apply_symm_apply] at h
    exact h

end
end AEC
