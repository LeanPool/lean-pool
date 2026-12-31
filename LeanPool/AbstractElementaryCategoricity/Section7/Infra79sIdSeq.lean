/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a long bounded approximation sequence for the restricted large mark inside X
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal
  with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; Lemma 6.9 (aec.tex 2701 "At sufficiently closed levels there
  are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite
  length κ"), used as in aec.tex 2916 "Choose a sufficiently long bounded approximation list
  (w_i)_{i<τ} for this type inside A, where τ < ν".
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A level-`ν` section of a host containing the base image and a tuple of size `≤ ν`
(Def 5.2(2) downward; aec.tex 2916 "a level-ν section containing A and w"). -/
theorem infra_79s_seq_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν lv : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hlv : lv ∈ W.eligible} {X : W.Object ν hν} (H : W.Object lv hlv)
    (inc : SystemArrow K S (W.asSystem hν X) (W.asSystem hlv H))
    (hinc : W.permitted (X := X) (Y := H) inc) {idx : Type u}
    (val : idx → Occurrence K S (W.asSystem hlv H)) (hνl : ν ≤ lv) (hidx : #idx ≤ ν) :
    ∃ (C : W.Object ν hν) (j : SystemArrow K S (W.asSystem hν C) (W.asSystem hlv H))
      (inc' : SystemArrow K S (W.asSystem hν X) (W.asSystem hν C))
      (val' : idx → Occurrence K S (W.asSystem hν C)),
      W.permitted (X := C) (Y := H) j ∧ W.permitted (X := X) (Y := C) inc' ∧
      inc'.comp j = inc ∧ ∀ i, j.mapOcc (val' i) = val i := by
  classical
  let xs := Sum.elim inc.mapOcc val
  have hb : #(Occurrence K S (W.asSystem hν X) ⊕ idx) ≤ ν := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (General.cardOcc X) hidx).trans (add_eq_self (W.eligible_infinite _ hν)).le
  obtain ⟨C, j, hj, hjr⟩ := hW.2.1.downward hlv hν H _ xs hνl hb
  obtain ⟨inc', hinc', hc⟩ := infra_79s_factorImage inc j hinc hj (fun x => hjr (.inl x))
  have hv : ∀ i, ∃ y, j.mapOcc y = val i := fun i => by
    obtain ⟨y, hy⟩ := hjr (.inr i)
    exact ⟨y, hy.symm⟩
  choose val' hval' using hv
  exact ⟨C, j, inc', val', hj, hinc', hc, hval'⟩

/-- **Lemma 6.9 for a mixed host.** At closed levels `ν ≤ l` of the tail, a bounded tuple over a
level-`ν` object `X`, hosted at level `l` and restricted along a permitted `ι : X → B`, has
approximation sequences inside `X` of every bounded size `τ ≥ τ0` with length above `τ + ℵ₀`. -/
theorem infra_79s_id_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {X : W.Object ν hν} {B : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι) (q : TupleOver K S W hl B),
        q.ν = l → #q.idx < ν → ∀ τ0, τ0 < ν →
        ∃ seq : ApproximationSequence (q.restrict ι hι),
          τ0 ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν l hνT hlT hν hl hνl X B ι hι q hq hidx τ0 hτ0
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  let σ : Cardinal.{u} := max τ0 ℵ₀
  have hσν : σ < ν := max_lt hτ0 hν0
  have hsucc : Order.succ σ < ν := by
    obtain ⟨ℓ, -, hℓ, hℓν⟩ := (tail.mem hνT).1.2.2 σ hσν
    exact (Order.succ_le_of_lt hℓ).trans_lt hℓν
  have hql : ν ≤ q.ν := le_of_le_of_eq hνl hq.symm
  obtain ⟨C, j, inc', val', hj, hinc', hc, hv⟩ := infra_79s_seq_section hW q.host
    (SystemArrow.comp ι q.incl) (W.comp ι q.incl hι q.incl_arrow) q.val hql hidx.le
  obtain ⟨R⟩ := tail.retract hνT X C inc' hinc'
  obtain ⟨seq, hτ, hlong⟩ :=
    General.retractionSequence hinc' val' R (le_max_right _ _) hsucc hidx
  have hνinf := W.eligible_infinite ν hν
  refine ⟨⟨seq.τ, seq.κIndex, seq.family, seq.concat_bounded, ?_⟩, ?_, hlong⟩
  · intro β Z hβ
    have hβν : #β < ν := hβ.trans_lt (hτ ▸ hσν)
    have hcν : #(q.idx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hνinf hidx hβν
    have hcl : #(q.idx ⊕ β) < q.ν := lt_of_lt_of_le hcν hql
    have dA := W.diagram_preserved C q.host j hj
      (typeJoint (p := asTuple inc' hinc' val') Z) hcν hcl
    have eA : (fun t => (⟨(typeJoint (p := asTuple inc' hinc' val') Z t).1,
        j.onVertex _ (typeJoint (p := asTuple inc' hinc' val') Z t).2⟩ :
          Occurrence K S (W.asSystem q.hν q.host))) =
        typeJoint (p := q.restrict ι hι) Z := by
      funext t
      rcases t with i | k
      · exact hv i
      · change j.mapOcc (inc'.mapOcc (Z k)) = (SystemArrow.comp ι q.incl).mapOcc (Z k)
        rw [← SystemArrow.mapOcc_comp, hc]
    rw [eA] at dA
    refine (Cardinal.mk_le_of_injective (f := fun i => (⟨i.val, fun hs => i.property
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ dA) hs)⟩ :
        {i : seq.κIndex // ¬ W.DiagramEq (X := C) (Y := X)
          (typeJoint (p := asTuple inc' hinc' val') Z) (seqJoint (seq.family i) Z)}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))).trans
        (seq.few_exceptions Z hβ)
  · change τ0 ≤ seq.τ
    rw [hτ]
    exact le_max_left _ _

end
end AEC
