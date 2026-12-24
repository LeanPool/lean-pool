/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:24-26
- step: "The prescribed type of the mark in the second base is the free extension of its type in
  the first base." (same level, 3327) and "Their joint types with the marks lift freely by the
  mixed-level form of Lemma 7.2." (common larger level, 3329; mark marginal)
- excerpt: Definition 8.1 (aec.tex 3303): "for every arrow X → X', including an arrow between
  eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The mark is carried to a tied free extension (any levels `ν ≤ μ`).** If `b` in `HA ⊇ A`
realizes `p_A`, `bN` in `HB ⊇ B` realizes `p_B`, and a commuting pair of arrows carries `b` to
`bN` read through `σ` ("taking the mark to the mark", Definition 8.1), then the type of the carried
mark over `B` is a tied free extension of the type of `b` over `A`. English, aec.tex 3327: "The
prescribed type of the mark in the second base is the free extension of its type in the first
base", from Definition 8.1 (3303) "for every arrow X → X', including an arrow between eligible
levels, p_{X'} is the free extension of p_X" (tied reading `TiedAlongGeneral`). -/
theorem infra_82_mark_tied_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (P : StationaryPrescription K S W) (hTA : P.TiedAlongGeneral)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hνμ : ν ≤ μ)
    {A HA : W.Object ν hν} {B HB : W.Object μ hμ}
    (inclA : SystemArrow K S (W.asSystem hν A) (W.asSystem hν HA))
    (hinclA : W.permitted (X := A) (Y := HA) inclA)
    (inclB : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ HB))
    (hinclB : W.permitted (X := B) (Y := HB) inclB)
    (fX : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hfX : W.permitted (X := A) (Y := B) fX)
    (fY : SystemArrow K S (W.asSystem hν HA) (W.asSystem hμ HB))
    (hfY : W.permitted (X := HA) (Y := HB) fY)
    (hcomm : SystemArrow.comp inclA fY = SystemArrow.comp fX inclB)
    {idx idxN : Type u} (b : idx → Occurrence K S (W.asSystem hν HA))
    (bN : idxN → Occurrence K S (W.asSystem hμ HB)) (σ : idx ≃ idxN)
    (eA : idx ≃ (P.assign hν A).idx)
    (_hA : SameGaloisType (asTuple inclA hinclA b) (P.assign hν A) eA (Equiv.refl _))
    (eB : idxN ≃ (P.assign hμ B).idx)
    (hB : SameGaloisType (asTuple inclB hinclB bN) (P.assign hμ B) eB (Equiv.refl _))
    (hcarry : ∀ i, fY.mapOcc (b i) = bN (σ i)) :
    General.IsTiedFreeMixed fX (asTuple inclA hinclA b)
      (asTuple inclB hinclB (fun k => bN (σ k))) (Equiv.refl idx) := by
  classical
  obtain ⟨hT1, hT2⟩ := hTA A B fX hfX
  have hinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  have hfin : Finite idx := Finite.of_equiv _ (eA.trans (P.arity hν A)).symm
  have hidx : #idx < ν := (Cardinal.lt_aleph0_of_finite idx).trans_le hinf
  have hfinA : Finite (P.assign hν A).idx := Finite.of_equiv _ (P.arity hν A).symm
  have hidxA : #(P.assign hν A).idx < ν := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- `tp(bN∘σ / B) = p_B`, matched through `(eB.symm.trans σ.symm)`
  have hS : SameGaloisType (P.assign hμ B) (asTuple inclB hinclB (fun k =>
    bN (σ k))) (eB.symm.trans σ.symm) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hval⟩ := hB
    refine ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hc v).symm, fun j => ?_⟩
    have h := hval (eB (σ j))
    erw [Equiv.symm_apply_apply] at h
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
    exact h.symm
  -- move the upper tuple from `p_B` to the carried mark
  have hpBν : ν ≤ (P.assign hμ B).ν := by rw [P.assign_level hμ B]; exact hνμ
  have H1 := infra_79s_tiedFreeMixed_right_congr fX (q := (P.assign hν A)) (qB :=
    P.assign hμ B) (qB' := asTuple inclB hinclB (fun k => bN (σ k)))
    ((P.arity hν A).trans (P.arity hμ B).symm) (eB.symm.trans σ.symm) hT2 hS hidxA hpBν hνμ
  -- restriction of `hS` to `A`
  have hSr : SameGaloisType ((P.assign hμ B).restrict fX hfX) ((asTuple inclB hinclB (fun k =>
    bN (σ k))).restrict fX hfX) (eB.symm.trans σ.symm) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hval⟩ := hS
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
    ext x
    exact DFunLike.congr_fun (hc v) (fX.onVertex v x)
  -- the mark of `HA`, read over `A`, is the carried mark restricted along `fX`
  have hext : SameGaloisType (asTuple inclA hinclA b) ((asTuple inclB hinclB (fun k =>
    bN (σ k))).restrict fX hfX) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, HB, fY, SystemArrow.refl _, hfY,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
    · have h := congrArg (fun g => SystemArrow.onVertex g v) hcomm
      change (fY.onVertex v).comp (inclA.onVertex v) =
        (Language.Embedding.refl K.τ _).comp ((inclB.onVertex v).comp (fX.onVertex v))
      rw [Language.Embedding.refl_comp]
      exact h
    · have h := hcarry i
      change (⟨(b i).1, fY.onVertex (b i).1 (b i).2⟩ : Occurrence K S (W.asSystem hμ HB)) =
        ⟨(bN (σ i)).1, (Language.Embedding.refl K.τ _) (bN (σ i)).2⟩
      exact h
  -- `tp(b/A)` agrees with `p_A` read through `((P.arity hν A).trans (P.arity hμ B).symm).trans
  -- (eB.symm.trans σ.symm)`, on bounded queries (diagram level)
  have hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)), #β < ν →
      W.DiagramEq (X := (asTuple inclA hinclA b).host) (Y := (P.assign hν A).host)
        (typeJoint (p := asTuple inclA hinclA b) Z) (fun s => typeJoint (p := (P.assign hν A)) Z
          (Sum.map (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)).symm
            id s)) := by
    intro β Z hβ
    have hs : #(idx ⊕ β) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hidx hβ
    have hsB : #((P.assign hμ B).idx ⊕ β) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_congr (eB.symm.trans σ.symm)]
      exact Cardinal.add_lt_of_lt hinf hidx hβ
    have hpA : ν ≤ (P.assign hν A).ν := le_of_eq (P.assign_level hν A).symm
    have D1 := infra_79s_diagramEq_of_sameGalois hext Z hs (hs.trans_le hνμ)
    have D2 := W.diagram_symm _ _ _ _ (infra_79s_diagramEq_of_sameGalois hSr Z
      (hs.trans_le hpBν) (hs.trans_le hνμ))
    have D3 := W.diagram_symm _ _ _ _ (infra_79s_diagramEq_of_sameGalois hT1 Z
      (hsB.trans_le hpA) (hsB.trans_le hpBν))
    have D3' := infra_79s_dEq_transport D3 (Equiv.sumCongr (eB.symm.trans σ.symm).symm
      (Equiv.refl β))
      (xs' := alignJoint (eB.symm.trans σ.symm) (typeJoint (p :=
        (P.assign hμ B).restrict fX hfX) Z))
      (ys' := alignJoint (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans
        σ.symm)) (typeJoint (p := (P.assign hν A)) Z))
      (by rintro (k | x) <;> rfl)
      (by
        rintro (k | x)
        · change (P.assign hν A).val ((((P.arity hν A).trans (P.arity hμ B).symm).trans
          (eB.symm.trans σ.symm)).symm k) = (P.assign hν A).val (((P.arity hν A).trans (P.arity
            hμ B).symm).symm ((eB.symm.trans σ.symm).symm k)); rfl
        · rfl)
    have D := W.diagram_trans _ _ _ _ _ _ (W.diagram_trans _ _ _ _ _ _ D1 D2) D3'
    exact infra_79s_dEq_transport D (Equiv.refl _) (by rintro (k | x) <;> rfl)
      (by rintro (k | x) <;> rfl)
  have H2 := infra_79s_tiedFreeMixed_left_congr fX (q := (P.assign hν A)) (q' :=
    (asTuple inclA hinclA b)) (qB := (asTuple inclB hinclB (fun k => bN (σ k))))
    (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm))
      (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)).symm H1 hD
  exact (Equiv.symm_trans_self
    (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm))) ▸ H2

end
end AEC
