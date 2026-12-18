/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82ReflectLargeSwap
public import LeanPool.AbstractElementaryCategoricity.Section8.ReflectGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:112-120
- step: To check that the small isomorphism transports the types, test a parameter tuple of the
  size required by the uniform testing bound. Match that test upstairs over both approximation
  lists.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A marked arrow commutes with the inclusions, on occurrences. -/
theorem infra_82_rst_incl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (x : Occurrence K S (W.asSystem M.hμ M.X)) :
    f.onY.mapOcc (M.incl.mapOcc x) = N.incl.mapOcc (f.onX.mapOcc x) := by
  have h := DFunLike.congr_fun (congrArg (fun g => SystemArrow.onVertex g x.1) f.comm) x.2
  exact Sigma.ext rfl (heq_of_eq h)

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "To check that the small isomorphism transports the
types, test a parameter tuple of the size required by the uniform testing bound. Match that test
upstairs over both approximation lists. Each list computes the free extension of its small type
there, and the large pair isomorphism identifies the answers. Transport back to the small bases.
The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types."
The small isomorphism `e` carries the first small approximation list `Z` (isolating the joint
`(b₁, t₁)`, all-domination) to the copy `Wcopy`, realized in the second small base jointly with the
second small approximation list `Z₂` (3331 "realize a copy of this list over the second small
approximation list"). The test is `Z` itself: its diagram with `(b₁, t₁)` goes upstairs along the
large
pair isomorphism `β ∘ f₁` to the diagram of `β f₁ Z` with the image joint `f₂(b₂, t₂)`; the
diagram of `Wcopy` with `(b₂, t₂)` goes upstairs along `f₂` to that of `f₂ Wcopy`; the second list
computes the image joint (`infra_82_reflect_large_swap`), and `f₂ Wcopy`, `β f₁ Z` have one diagram
over `f₂ Z₂`, so the answers agree. The mark marginal is `infra_82_mark_reflect_general`, and the
isolating list `Z` identifies the whole types (Lemma 7.2 / Definition 7.4, Theorem 6.6).
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): new stub carrying the small-level type match
that `infra_82_mixed_reflect_types` hands to the small pair isomorphism test; the second
approximation list `Z₂` and the joint copy are threaded from `infra_82_mixed_reflect_above`. -/
theorem infra_82_reflect_small_type {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W) (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (β : MarkedArrow K S W P N₁ N₂),
            β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap) →
            (∀ i, β.onY.mapOcc (f₁.onY.mapOcc (t₁ i)) = f₂.onY.mapOcc (t₂ i)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            IsIsolatingFragment (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            IsIsolatingFragment (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (Equiv.refl (M₂.bIdx ⊕ ι)) Z₂ →
          ∀ (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
              (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) →
          ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X))
            (he : W.permitted (X := M₁.X) (Y := M₂.X) e),
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = Wcopy j) →
            SameGaloisType (asTuple M₁.incl M₁.incl_arrow (Sum.elim t₁ M₁.b))
              (markedJointOver M₁ M₂ e he σ t₂)
              (Equiv.refl (ι ⊕ M₁.bIdx)) (Equiv.refl (ι ⊕ M₁.bIdx)) := by
  classical
  obtain ⟨T1, hT1, hSw⟩ := infra_82_reflect_large_swap W P hpack hiso hTA R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T, hT, hMk⟩ := infra_82_mark_reflect_general hpack hiso hTA T1 hT1W
  refine ⟨T, EligibleSubclass.trans hT hT1, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι σ β hβσ hβt γ Z hZ γ₂ Z₂ hZ₂
    Wc hCopy e he hbij hmatch
  -- the mark marginal
  have Hm := hMk f₁ f₂ β σ hβσ hMeq hNeq hlt.le hMT hNT e he hbij
  -- bounds
  have hinfM : ℵ₀ ≤ M₁.μ := W.eligible_infinite M₁.μ M₁.hμ
  have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
  have hfin : Finite M₁.bIdx := Finite.of_equiv _ (M₁.realEq.trans (P.arity M₁.hμ M₁.X)).symm
  have hb : #M₁.bIdx < M₁.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinfM
  have hγ : #γ < M₁.μ := hZ.1
  have hγ₂ : #γ₂ < M₁.μ := by rw [hMeq]; exact hZ₂.1
  have hb1 : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM (Cardinal.add_lt_of_lt hinfM hb hι) hγ
  have hs2 : #(γ₂ ⊕ γ) < M₁.μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM hγ₂ hγ
  have hb1M2 : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₂.μ := hMeq ▸ hb1
  have hb1N2 : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₂.μ := hNeq ▸ (hb1.trans hlt)
  have hs2M : #(γ₂ ⊕ γ) < M₂.μ := hMeq ▸ hs2
  have hs2N : #(γ₂ ⊕ γ) < N₂.μ := hNeq ▸ (hs2.trans hlt)
  -- `f₂ Wcopy` and `β f₁ Z` have one diagram over `f₂ Z₂`
  have hpres2 := W.diagram_preserved M₂.X N₂.X f₂.onX f₂.onX_arrow (Sum.elim Z₂ Wc) hs2M hs2N
  have hSwapHyp : W.DiagramEq (X := N₂.X) (Y := N₂.X)
      (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j)) (fun j => f₂.onX.mapOcc (Wc j)))
      (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
        (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) := by
    have h := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres2) hCopy
    exact infra_72s_dEq_congr h (by rintro (j | j) <;> rfl) (fun _ => rfl)
  -- the second list computes the image joint upstairs
  have Dsw := hSw M₂ N₂ f₂ (hMeq ▸ hT.1 hMT) (hNeq ▸ hT.1 hNT) hlt2 t₂ (hMeq ▸ hι) Z₂ hZ₂
    _ _ (hMeq ▸ hγ) hSwapHyp
  let ρ : (M₁.bIdx ⊕ ι) ⊕ γ → (M₂.bIdx ⊕ ι) ⊕ γ := Sum.map (Sum.map σ id) id
  have hρ : Function.Injective ρ :=
    Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨σ.injective, fun _ _ h => h⟩, fun _ _ h => h⟩
  have Dsw' := W.diagramEq_precomp N₂.Y N₂.Y _ _ ρ hρ Dsw
  -- the test `Z` goes upstairs along `β ∘ f₁`, its copy along `f₂`
  let q₁ := asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁)
  let q' := (asTuple M₂.incl M₂.incl_arrow (seqJoint (fun k => M₂.b (σ k)) t₂)).restrict e he
  let g := SystemArrow.comp f₁.onY β.onY
  have hg : W.permitted (X := M₁.Y) (Y := N₂.Y) g := W.comp f₁.onY β.onY f₁.onY_arrow β.onY_arrow
  have D1 := W.diagram_preserved M₁.Y N₂.Y g hg (typeJoint (p := q₁) Z) hb1 hb1N2
  have D2 := W.diagram_preserved M₂.Y N₂.Y f₂.onY f₂.onY_arrow (typeJoint (p := q') Z)
    hb1M2 hb1N2
  have E1 := infra_72s_dEq_congr D1 (fun _ => rfl) (ys' := fun j =>
      typeJoint (p := asTuple N₂.incl N₂.incl_arrow
        (seqJoint (fun k => N₂.b (f₂.markMap k)) (fun i => f₂.onY.mapOcc (t₂ i))))
        (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) (ρ j)) (by
    rintro ((k | i) | j)
    · change β.onY.mapOcc (f₁.onY.mapOcc (M₁.b k)) = N₂.b (f₂.markMap (σ k))
      have h1 : f₁.onY.mapOcc (M₁.b k) = N₁.b (f₁.markMap k) := f₁.preserves_mark k
      have h2 : β.onY.mapOcc (N₁.b (f₁.markMap k)) = N₂.b (β.markMap (f₁.markMap k)) :=
        β.preserves_mark _
      rw [h1, h2, hβσ]
      simp
    · exact hβt i
    · change β.onY.mapOcc (f₁.onY.mapOcc (M₁.incl.mapOcc (Z j))) = _
      rw [infra_82_rst_incl f₁, infra_82_rst_incl β]
      rfl)
  have E2 := infra_72s_dEq_congr D2 (fun _ => rfl) (ys' := fun j =>
      typeJoint (p := asTuple N₂.incl N₂.incl_arrow
        (seqJoint (fun k => N₂.b (f₂.markMap k)) (fun i => f₂.onY.mapOcc (t₂ i))))
        (fun j => f₂.onX.mapOcc (Wc j)) (ρ j)) (by
    rintro ((k | i) | j)
    · exact f₂.preserves_mark (σ k)
    · rfl
    · change f₂.onY.mapOcc (M₂.incl.mapOcc (e.mapOcc (Z j))) = _
      rw [hmatch j, infra_82_rst_incl f₂]
      rfl)
  have hdiag0 := W.diagram_trans _ _ _ _ _ _ E1
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ Dsw') (W.diagram_symm _ _ _ _ E2))
  have hdiag : W.DiagramEq (X := q₁.host) (Y := q'.host)
      (alignJoint (Equiv.refl _) (typeJoint (p := q₁) Z))
      (alignJoint (Equiv.refl _) (typeJoint (p := q') Z)) :=
    infra_72s_dEq_congr hdiag0 (by rintro ((k | i) | j) <;> rfl)
      (by rintro ((k | i) | j) <;> rfl)
  have hmarg : SameGaloisType (q₁.marginal (Equiv.refl _)) (q'.marginal (Equiv.refl _))
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ', hρ', top, g1, g2, h1, h2, hc, hv⟩ := Hm
    exact ⟨ρ', hρ', top, g1, g2, h1, h2, hc, fun k => hv k⟩
  -- the isolating list `Z` identifies the whole types
  obtain ⟨ρ', hρ', top, g1, g2, h1, h2, hc, hv⟩ :=
    hZ.2 q' (Equiv.refl _) hMeq.symm hmarg hdiag
  refine ⟨ρ', hρ', top, g1, g2, h1, h2, hc, ?_⟩
  rintro (i | k)
  · exact hv (Sum.inr i)
  · exact hv (Sum.inl k)

end
end AEC
