/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Projection
public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralLemma6Part1Scheme
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest

/-! # Projection orbit -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- The counting step of Proposition 9.1. Suppose the branches have identical whole
projected diagrams. In two branches with different words, at some differing coordinate
the marks must have the same full diagram with the respective (possibly forgotten)
parameter lists. Thus the words cannot encode a separating query. -/
theorem binaryOrbitCollision (hP : P.Comparison) (pd : TermPresentationData C)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {I α β : Type u}
    {σ b : Cardinal.{u}} (hinf : ℵ₀ ≤ σ) (hpow : (#I) ^ σ = #I)
    (hb : b + σ < #I) (hlab : #(Σ v, pd.fs.Lab v) ≤ b)
    (hI : #I < μ) (hα : #α ≤ #I) (hβ : #β ≤ σ)
    (Y : (I → Bool) → C.Object μ hμ)
    (marks : ∀ η, P.Retained (Y η) (I × α))
    (query : ∀ η, β → Occurrence K S (C.asSystem _ (Y η)))
    (hsame : ∀ η, D.DiagramEq (P.obj (Y η)) (P.obj (Y fun _ => false))
      (P.proj (marks η)) (P.proj (marks fun _ => false))) :
    ∃ (η θ : I → Bool) (i : I), η i ≠ θ i ∧
      C.DiagramEq (Y η) (Y θ) (seqJoint (fun k => P.full (marks η) (i,k)) (query η))
        (seqJoint (fun k => P.full (marks θ) (i,k)) (query θ)) := by
  classical
  let zero : I → Bool := fun _ => false
  let params := P.full (marks zero)
  have hσI : σ ≤ #I := (le_add_self : σ ≤ b + σ).trans hb.le
  have hi := hinf.trans hσI
  have hsize : #(I × α) ≤ #I := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hi le_rfl hα
  have hm := hsize.trans_lt hI
  have maps (η : I → Bool) := (C.diagram_iso (Y η) (Y zero) _ params hm).mp
    ((hP _ _ _ _ hm hm).mpr (hsame η))
  choose g hgiso hg using maps
  let xs (η : I → Bool) : β → Occurrence K S (C.asSystem _ (Y zero)) :=
    fun k => (g η).mapOcc (query η k)
  obtain ⟨R, hR, hits⟩ := general_lemma_6_1_scheme C pd σ (#I) b hinf hpow hb hlab
    μ hμ hI (Y zero) hβ hsize params
  choose rep mem d using fun η => hits (xs η)
  have n_inj : ¬ Function.Injective (fun η => (⟨rep η, mem η⟩ : R)) := by
    intro inj
    have hc := (mk_le_of_injective inj).trans hR
    have hwords : #(I → Bool) = 2 ^ (#I) := by simp
    exact (not_le_of_gt (cantor (#I))) (hwords ▸ hc)
  obtain ⟨η, θ, same, ne⟩ := Function.not_injective_iff.mp n_inj
  obtain ⟨i, diff⟩ : ∃ i, η i ≠ θ i := by
    by_contra! h
    exact ne (funext h)
  refine ⟨η, θ, i, diff, ?_⟩
  have hr : rep η = rep θ := congrArg Subtype.val same
  have dq := d η
  rw [hr] at dq
  have joint := C.diagram_trans _ _ _ _ _ _ dq (C.diagram_symm _ _ _ _ (d θ))
  let sel : α ⊕ β → β ⊕ (I × α) := Sum.elim (fun a => Sum.inr (i, a)) Sum.inl
  have hs : Function.Injective sel := by
    rintro (a | a) (b' | b') h <;> simp_all [sel]
  have slice := WorkingScheme.diagramEq_precomp _ _ _ _ sel hs joint
  have hsum : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_of_le hi hα (hβ.trans hσI)).trans_lt hI
  have copy (w : I → Bool) : C.DiagramEq (Y w) (Y zero)
      (seqJoint (fun k => P.full (marks w) (i, k)) (query w))
      (fun j => Sum.elim (xs w) params (sel j)) := by
    refine (C.diagram_iso _ _ _ _ hsum).mpr ⟨g w, hgiso w, ?_⟩
    rintro (a | a)
    · exact hg w (i, a)
    · rfl
  exact C.diagram_trans _ _ _ _ _ _ (copy η)
    (C.diagram_trans _ _ _ _ _ _ slice (C.diagram_symm _ _ _ _ (copy θ)))

/-- At a closed base level, the orbit contradiction reduces injectivity for actual
same-level types to producing the paper's binary branches. Each bit specifies a Galois
marginal over the entire base, not merely a parameter-free diagram. -/
theorem sameLevel_of_binaryBranches (hC : IsWorkingPackage C) (hP : P.Comparison)
    {R : Set Cardinal.{u}} (tail : Infra72TestingTail C R)
    (pd : TermPresentationData C) {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    (hm : μ ∈ tail.T) (hsl : μ.IsStrongLimit) (hlab : #(Σ v, pd.fs.Lab v) < μ)
    {X : C.Object μ hμ} (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx)
    (hp : p.ν = μ) (hq : q.ν = μ) (hi : #q.idx < μ)
    (branches : ∀ χ : Cardinal.{u}, ℵ₀ ≤ χ → #q.idx ≤ χ → (2 : Cardinal) ^ χ < μ →
      let I := χ.ord.ToType
      ∃ (Y : (I → Bool) → C.Object μ hμ)
        (a : ∀ η, SystemArrow K S (C.asSystem _ X) (C.asSystem _ (Y η)))
        (ha : ∀ η, C.permitted X (Y η) (a η)) (marks : ∀ η, P.Retained (Y η) (I × q.idx)),
        (∀ η, D.DiagramEq (P.obj (Y η)) (P.obj (Y fun _ => false))
          (P.proj (marks η)) (P.proj (marks fun _ => false))) ∧
        ∀ η i, let t := asTuple (a η) (ha η) (fun k => P.full (marks η) (i,k))
          if η i then SameGaloisType q.toFull t (Equiv.refl _) (Equiv.refl _)
          else SameGaloisType p.toFull t e (Equiv.refl _)) :
    SameGaloisType p.toFull q.toFull e (Equiv.refl _) := by
  classical
  by_contra hne
  obtain ⟨β, f, hβ, sep⟩ := infra_72_differing_test hC tail hm p.toFull q.toFull e
    (Equiv.refl _) hp hq hi hne
  have h0 := (tail.mem hm).2.1
  have hf : #β < μ := hβ.trans_lt ((tail.mem hm).2.2 _ (le_max_right _ _) (max_lt hi h0))
  let σ := max (#β) ℵ₀
  let b := #(Σ v, pd.fs.Lab v)
  have hσ : σ < μ := max_lt hf h0
  obtain ⟨χ, hlow, hχ, hpow⟩ := exists_power_fixed_below hsl (le_max_right (#β) ℵ₀)
    hσ (max_lt hi (add_lt_of_lt h0.le hlab hσ))
  have hαχ := (le_max_left (#q.idx) (b + σ)).trans hlow.le
  have hbχ := (le_max_right (#q.idx) (b + σ)).trans_lt hlow
  have hχinf := (le_max_right (#β) ℵ₀).trans (le_add_self.trans hbχ.le)
  obtain ⟨Y, a, ha, marks, same, bits⟩ := branches χ hχinf hαχ (hsl.isStrongPrelimit hχ)
  let I := χ.ord.ToType
  have hI : #I = χ := mk_ord_toType χ
  let test (η : I → Bool) := fun j => (a η).mapOcc (f j)
  obtain ⟨η, θ, i, diff, equal⟩ := P.binaryOrbitCollision hP pd (le_max_right (#β) ℵ₀)
    (hI.symm ▸ hpow) (hI.symm ▸ hbχ) (le_refl b) (hI.symm ▸ hχ) (hI.symm ▸ hαχ)
    (le_max_left _ _) Y marks test same
  let joint (w : I → Bool) := seqJoint (fun k => P.full (marks w) (i,k)) (test w)
  have readBit (w : I → Bool) :
      (w i = false → C.DiagramEq p.host (Y w) (alignJoint e (typeJoint (p :=
        p.toFull) f)) (joint w)) ∧
      (w i = true → C.DiagramEq q.host (Y w)
        (alignJoint (Equiv.refl q.idx) (typeJoint (p := q.toFull) f)) (joint w)) := by
    have H := bits w i
    constructor <;> intro hw <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at H
    all_goals
      have d := infra_612s_dEq_of_sameGalois H f hi hf
      convert d using 1 <;> rfl
  apply sep
  cases he : η i <;> cases ht : θ i
  · exact (diff (he.trans ht.symm)).elim
  · exact C.diagram_trans _ _ _ _ _ _ ((readBit η).1 he)
      (C.diagram_trans _ _ _ _ _ _ equal (C.diagram_symm _ _ _ _ ((readBit θ).2 ht)))
  · exact C.diagram_trans _ _ _ _ _ _ ((readBit θ).1 ht)
      (C.diagram_trans _ _ _ _ _ _ (C.diagram_symm _ _ _ _ equal)
        (C.diagram_symm _ _ _ _ ((readBit η).2 he)))
  · exact (diff (he.trans ht.symm)).elim

end AEC.SchemeProjection

end
