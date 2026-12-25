/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfDefs
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sLocal
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, limit stage: local character for the finite tuple, the induction hypothesis and
  transitivity
- excerpt: aec.tex 3062 "At a limit j, local character for the finite tuple x gives a proper stage
  i < j from which x/M_j is free. The induction hypothesis and transitivity give freeness from A."
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `claim_limit` /
  `infra_711_limit` (Proposition 6.13 on the stages below `j`: `infra_613s_local`,
  `infra_613s_trans`). Proved (Dec 8): port of `infra711BelowChain` + `claim_limit`; the stages
  below `j`, re-indexed by their order type, form a `General.SameLevelChain` with union `M_j` (the
  pre-chain's `continuous` field). Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The stages below a limit stage `j` of a pre-chain, as a `SameLevelChain` with union `M_j`
(port of `infra711BelowChain`). -/
def infra713sBelowChain {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ] [WellFoundedLT L.δ]
    (C : General.TiedListPreChain L) (j : WithTop L.δ)
    (hnc : ∀ i, ¬ i ⋖ j) (hex : ∃ i, i < j) : General.SameLevelChain W hμ := by
  classical
  let α := {i : WithTop L.δ // i < j}
  let r : α → α → Prop := (· < ·)
  let e : (k : Ordinal.{u}) → k < Ordinal.type r → α := fun k hk => Ordinal.enum r ⟨k, hk⟩
  have emono : ∀ {k k' : Ordinal.{u}} (hk : k < Ordinal.type r) (hk' : k' < Ordinal.type r),
      k ≤ k' → (e k hk).val ≤ (e k' hk').val := by
    intro k k' hk hk' hkk'
    have := (Ordinal.enum_le_enum r (o₁ := ⟨k', hk'⟩) (o₂ := ⟨k, hk⟩)).2 hkk'
    exact not_lt.1 this
  exact
  { δ := Ordinal.type r
    hlim := by
      obtain ⟨i0, hi0⟩ := hex
      have hne : Nonempty α := ⟨⟨i0, hi0⟩⟩
      have hpos : (0 : Ordinal.{u}) < Ordinal.type r :=
        pos_iff_ne_zero.2 (Ordinal.type_ne_zero_iff_nonempty.2 hne)
      refine ⟨hpos, (Order.isSuccLimit_iff _).2 ⟨not_isMin_iff.2 ⟨0, hpos⟩, ?_⟩⟩
      intro b hb
      let m : α := e b hb.lt
      apply hnc m.val
      refine ⟨m.property, fun y hmy hyj => ?_⟩
      let a : α := ⟨y, hyj⟩
      have hta : Ordinal.typein r a ≤ b := hb.le_of_lt (Ordinal.typein_lt_type r a)
      have h1 : (e _ (Ordinal.typein_lt_type r a)).val ≤ m.val := emono _ _ hta
      have h2 : e _ (Ordinal.typein_lt_type r a) = a := Ordinal.enum_typein r a
      rw [h2] at h1
      exact absurd hmy (not_lt.2 h1)
    obj := fun k hk => C.stage (e k hk).val
    le := fun hk hk' hkk' => C.step (emono hk hk' hkk')
    le_arrow := fun hk hk' hkk' => C.step_arrow _
    le_comp := fun hi hj hk hij hjk => by
      apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
    unionObj := C.stage j
    toUnion := fun k hk => C.step (e k hk).property.le
    toUnion_arrow := fun k hk => C.step_arrow _
    toUnion_comp := fun hi hj hij => by
      apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
    joint := fun x => by
      obtain ⟨v, y⟩ := x
      obtain ⟨i, h, y', hy⟩ := C.continuous j hnc hex v y
      let a : α := ⟨i, h⟩
      refine ⟨Ordinal.typein r a, Ordinal.typein_lt_type r a, ?_⟩
      have key : ∀ b : α, b = a → ∃ z : Occurrence K S (W.asSystem hμ (C.stage b.val)),
          (C.step b.property.le).mapOcc z = ⟨v, y⟩ := by
        rintro b rfl
        exact ⟨⟨v, y'⟩, by rw [← hy]; rfl⟩
      exact key _ (Ordinal.enum_typein r a) }

/-- **Lemma 7.11, limit stage (scheme).** -/
theorem infra_713s_wf_limit (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
          (C : General.TiedListPreChain L) (j : WithTop L.δ),
        (∀ i, ¬ i ⋖ j) → (∃ i, i < j) → (∀ i, i < j → C.Claim i) → C.Claim j := by
  obtain ⟨T, hT, H⟩ := infra_613s_local W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L _ _ _ C j hnc hex IH x hfin hxν hprod
  classical
  let p := x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)
  have : Finite p.idx := hfin
  let D := infra713sBelowChain C j hnc hex
  have hpμ : #p.idx < μ := (Cardinal.mk_lt_aleph0 _).trans_le (W.eligible_infinite μ hμ)
  have hcof : #p.idx < D.δ.cof := (Cardinal.mk_lt_aleph0 _).trans_le
    (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr D.hlim.2))
  obtain ⟨k, hk, hloc⟩ := H μ hμT hμ D p hxν hpμ hcof
  let ek := Ordinal.enum (α := {i : WithTop L.δ // i < j}) (· < ·) ⟨k, hk⟩
  have hc := IH ek.val ek.property x hfin hxν (C.prodBelow_mono ek.property.le hprod)
  have hXA : General.IsTiedFree (C.into ek.val)
      ((p.restrict (C.step ek.property.le) (C.step_arrow _)).restrict (C.into _) (C.into_arrow _))
      (p.restrict (C.step ek.property.le) (C.step_arrow _)) (Equiv.refl _) := by
    refine infra_713s_tiedFree_transport ?_ rfl (C.into_arrow _) (C.into_arrow _) hc
    refine (infra_713s_restrict_restrict x _ _ _ _ _ _ ?_).symm
    apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
  have htr := infra_613s_trans hW (C.into ek.val) (C.into_arrow _)
    (C.step ek.property.le) (C.step_arrow _) p hXA hloc
  refine infra_713s_tiedFree_transport rfl ?_ _ (C.into_arrow j) htr
  apply SystemArrow.ext; intro v; exact C.into_step _ v

end
end AEC
