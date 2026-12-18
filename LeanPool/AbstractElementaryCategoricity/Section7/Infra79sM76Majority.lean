/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72MovesAgreeScheme

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: majority evaluation of a query from B against a tied-free lift
- excerpt: aec.tex 2920 "In either free coupling, symmetry identifies the joint diagram with w by
  the majority evaluation of tp(w/A) against the candidate tuple. Thus all but the prescribed
  bounded number of i < τ give the diagram of that candidate with w."
- note: piece of `infra_79s_m76_marginal` and `infra_79s_m76_approx`; scheme form of the
  single-model `infra_78_tied_majority_mixed`. The query `Y` of `B` is the tuple over `B` hosted at
  `B` itself; its type over `A` is its restriction along `f`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Majority evaluation (Lemma 7.6 proof, any scheme).** For a tied-free lift `qB` of `qA` along
`f`, a bounded query `Y` from `B` and an approximation sequence `S` of `tp(Y/A)` inside `A`, all but
a bounded set of members `S.family k` answer `qA` as `Y` answers `qB`. -/
theorem infra_79s_m76_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} (hνl : ν ≤ l)
    {A : W.Object ν hν} {B : W.Object l hl}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
    (hf : W.permitted (X := A) (Y := B) f)
    (qA : TupleOver K S W hν A) (qB : TupleOver K S W hl B) (e : qA.idx ≃ qB.idx)
    (hT : General.IsTiedFreeMixed f qA qB e)
    (seq : ApproximationSequence qA) (hlong : seq.τ + ℵ₀ < #seq.κIndex)
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hl B)) (hβτ : #β ≤ seq.τ) (hβν : #β < ν)
    (Sq : ApproximationSequence ((⟨l, hl, B, SystemArrow.refl _,
      W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩ :
        TupleOver K S W hl B).restrict f hf))
    (hS : #(seq.κIndex × qA.idx) ≤ Sq.τ) :
    ∃ E : Set Sq.κIndex, #E ≤ #(seq.κIndex × qA.idx) + ℵ₀ ∧
      ∀ k, k ∉ E →
        W.DiagramEq (X := qA.host) (Y := qB.host)
          (typeJoint (p := qA) (Sq.family k))
          (General.infra612Anchored e qB.incl qB.val Y) := by
  classical
  let Q : TupleOver K S W hl B := ⟨l, hl, B, SystemArrow.refl _,
    W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩
  let FAM : seq.κIndex × qA.idx → Occurrence K S (W.asSystem hν A) :=
    fun x => seq.family x.1 x.2
  obtain ⟨Y0, hmove0⟩ := infra_610s_ta_move hW f hf hνl seq Y hβν
  have hans := hT seq Y Y0 hlong hβτ hβν hmove0
  let E : Set Sq.κIndex := {k | ¬ W.DiagramEq (X := (Q.restrict f hf).host) (Y := A)
    (typeJoint (p := Q.restrict f hf) FAM) (seqJoint (Sq.family k) FAM)}
  refine ⟨E, Sq.few_exceptions FAM hS, fun k hk => ?_⟩
  have hk : W.DiagramEq (X := (Q.restrict f hf).host) (Y := A)
      (typeJoint (p := Q.restrict f hf) FAM) (seqJoint (Sq.family k) FAM) := not_not.mp hk
  have hmove1 : General.infra78IsMoveMixed f seq Y (Sq.family k) := by
    intro i
    let ρ : qA.idx ⊕ β → β ⊕ (seq.κIndex × qA.idx) := Sum.elim (fun a => Sum.inr (i, a)) Sum.inl
    have hρ : Function.Injective ρ := by
      rintro (a | a) (c | c) h <;> simp_all [ρ]
    have h := W.diagram_symm _ _ _ _
      (WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ ρ hρ hk)
    have hx : (fun j => seqJoint (Sq.family k) FAM (ρ j)) = seqJoint (seq.family i)
      (Sq.family k) := by
      funext t; rcases t with t | t <;> rfl
    have hy : (fun j => typeJoint (p := Q.restrict f hf) FAM (ρ j)) =
        seqJoint (fun j => (⟨(seq.family i j).1, f.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hl B))) Y := by
      funext t; rcases t with t | t <;> rfl
    rw [hx, hy] at h
    exact h
  have hβκ : #β + ℵ₀ < #seq.κIndex := (add_le_add hβτ le_rfl).trans_lt hlong
  have hagree := infra_72_moves_agree_scheme f seq Y Y0 (Sq.family k) hmove0 hmove1 hβτ hβκ
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hagree) hans

end
end AEC
