/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: restriction to A of an identification of the lifts identifies the types over A
- excerpt: aec.tex 2922 "Isolation of q_B identifies the free lifts, and restriction identifies
  q_{A'} with q_A. Every approximation and comparison here has size below ν; no approximation to
  the whole of B is used."
- note: piece of `infra_79s_mixed_76`; single-model source `the closing block of
  infra_78_tied_descent_mixed (infra_78_sameGalois_of_diagramEq)`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A Galois identification over `B` restricts along an arrow `A → B` (same witness). -/
theorem infra_79s_sameGalois_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object l hl}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
    (hf : W.permitted (X := A) (Y := B) f)
    {t1 t2 : TupleOver K S W hl B} {I : Type u} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict f hf) (t2.restrict f hf) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext x
  exact DFunLike.congr_fun (hcomm v) (f.onVertex v x)

/-- Reindex both sides of a Galois identification along an equivalence of the common index. -/
theorem infra_79s_sameGalois_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {t1 t2 : TupleOver K S W hν A} {I J : Type u} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) (σ : I ≃ J) (e1' : t1.idx ≃ J) (e2' : t2.idx ≃ J)
    (h1 : ∀ j, e1'.symm j = e1.symm (σ.symm j)) (h2 : ∀ j, e2'.symm j = e2.symm (σ.symm j)) :
    SameGaloisType t1 t2 e1' e2' := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun j => ?_⟩
  rw [h1, h2]
  exact hval (σ.symm j)

/-- If two lifts along `f` have the same type over `B`, the types over `A` they extend are equal. -/
theorem infra_79s_m76_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA qA' : TupleOver K S W hν A) (qB qB' : TupleOver K S W hl B)
        (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
        General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
        SameGaloisType qB qB' (e.symm.trans eA) (e'.symm.trans eA') →
        SameGaloisType qA qA' eA eA' := by
  obtain ⟨T, hT, hA⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν l hνT hlT hν hl hνl A B f hf qA qA' qB qB' e e' uIdx cIdx eA eA' hAν hA'ν hBν hB'ν
    hlen hgal hgal' htied htied' hBB
  have hap := hA l hlT hl
  -- `tp(q_A/A) = tp(q_B/B) ↾ A`, read on the index `u ⊕ c`
  have A1 : SameGaloisType qA (qB.restrict f hf) eA (e.symm.trans eA) :=
    infra_79s_sameGalois_reindex hgal (e.symm.trans eA) _ _
      (fun j => by simp) (fun _ => rfl)
  -- restriction of the identification of the lifts
  have A2 : SameGaloisType (qB.restrict f hf) (qB'.restrict f hf)
      (e.symm.trans eA) (e'.symm.trans eA') := infra_79s_sameGalois_restrict f hf hBB
  have A3 : SameGaloisType (qB'.restrict f hf) qA' (e'.symm.trans eA') eA' :=
    SameGaloisType.symm (infra_79s_sameGalois_reindex hgal' (e'.symm.trans eA') _ _
      (fun j => by simp) (fun _ => rfl))
  have hqA : qA.ν ≤ l := hAν.trans_le hνl
  have hqA' : qA'.ν ≤ l := hA'ν.trans_le hνl
  have A4 := infra_79s_trans_at hW hap (r1 := qB.restrict f hf) hBν hqA hB'ν.le A1 A2
  exact infra_79s_trans_at hW hap (r1 := qB'.restrict f hf) hB'ν hqA hqA' A4 A3

end
end AEC
