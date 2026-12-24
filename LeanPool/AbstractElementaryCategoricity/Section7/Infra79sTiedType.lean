/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: tied freeness over X of a realization at the larger level depends only on its type over B
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of
  level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to
  b over A." (Proposition 7.8 realizes the lifted type itself.)
- note: piece of `infra_79s_transport`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Right congruence of mixed tied freeness along a Galois type (any working scheme; the
single-model form is `infra_79_tiedFreeMixed_right_congr`): the conclusion only reads bounded
diagrams of the upper tuple over its base. -/
theorem infra_79s_tiedFreeMixed_right_congr {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : TupleOver K S W hν A}
    {qB qB' : TupleOver K S W hμ B} (eB : q.idx ≃ qB.idx)
    (e' : qB.idx ≃ qB'.idx) (H : General.IsTiedFreeMixed f q qB eB)
    (hS : SameGaloisType qB qB' e' (Equiv.refl _))
    (hidx : #q.idx < ν) (hν1 : ν ≤ qB.ν) (hν2 : ν ≤ qB'.ν) :
    General.IsTiedFreeMixed f q qB' (eB.trans e') := by
  classical
  intro seq ι Z Z0 hlen hιτ hιν hmove
  have d := H seq Z Z0 hlen hιτ hιν hmove
  have hsz : #(qB'.idx ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      ← Cardinal.mk_congr (eB.trans e')]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hidx hιν
  have D := infra_79s_diagramEq_of_sameGalois hS Z (hsz.trans_le hν1) (hsz.trans_le hν2)
  have D' := infra_79s_dEq_transport D (Equiv.sumCongr (eB.trans e') (Equiv.refl ι))
    (xs' := General.infra612Anchored eB qB.incl qB.val Z)
    (ys' := General.infra612Anchored (eB.trans e') qB'.incl qB'.val Z)
    (by
      rintro (k | x)
      · change qB.val (eB k) = qB.val (e'.symm (e' (eB k)))
        rw [Equiv.symm_apply_apply]
      · rfl)
    (by rintro (k | x) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ d D'

/-- If a tuple over `B` is tied free over its restriction to `X`, so is every tuple with the same
type over `B`. -/
theorem infra_79s_tied_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {X : W.Object ν hν} {B : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (t1 t2 : TupleOver K S W hl B) (e : t1.idx ≃ t2.idx),
        t1.ν = l → t2.ν = l → #t1.idx < ν →
        SameGaloisType t1 t2 e (Equiv.refl _) →
        General.IsTiedFreeMixed ι (t1.restrict ι hι) t1 (Equiv.refl _) →
        General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 (Equiv.refl _) := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro ν l hνT hlT hν hl hνl X B ι hι t1 t2 e h1 h2 hlen hgal htied
  -- move the upper tuple: `tp(t₁/B) = tp(t₂/B)`
  have HR := infra_79s_tiedFreeMixed_right_congr ι (q := t1.restrict ι hι) (Equiv.refl _) e
    htied hgal hlen (le_of_le_of_eq hνl h1.symm) (le_of_le_of_eq hνl h2.symm)
  -- move the lower tuple: the restrictions to `X` have the same bounded diagrams
  have hres : SameGaloisType (t1.restrict ι hι) (t2.restrict ι hι) e (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hgal
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
    ext x
    exact DFunLike.congr_fun (hcomm v) (ι.onVertex v x)
  have hlen2 : #(t2.restrict ι hι).idx < ν := (Cardinal.mk_congr e).symm.trans_lt hlen
  have HL := infra_79s_tiedFreeMixed_left_congr ι (q := t1.restrict ι hι)
    (q' := t2.restrict ι hι) (qB := t2) ((Equiv.refl t1.idx).trans e) e.symm HR
    (fun {β} Z hβ => by
      have hs : #(t2.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlen2 hβ
      have D := infra_79s_diagramEq_of_sameGalois hres Z
        (infra_79s_lt_host (t1.restrict ι hι) (alignJoint e (typeJoint (p :=
          t1.restrict ι hι) Z)) hs)
        (infra_79s_lt_host (t2.restrict ι hι) (alignJoint (Equiv.refl _)
          (typeJoint (p := t2.restrict ι hι) Z)) hs)
      have D' := W.diagram_symm _ _ _ _ D
      refine infra_79s_dEq_transport D' (Equiv.sumCongr (Equiv.refl _) (Equiv.refl β)) ?_ ?_
      · rintro (k | x) <;> rfl
      · rintro (k | x)
        · change t1.val (e.symm k) = t1.val (e.symm k); rfl
        · rfl)
  have h1' : e.symm.trans ((Equiv.refl _).trans e) = Equiv.refl t2.idx := by
    ext k; simp
  have key : ∀ e' : t2.idx ≃ t2.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 e' →
      General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ h1' HL

end
end AEC
