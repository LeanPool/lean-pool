/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sMoveMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: uniqueness: two tied free lifts of p have one type over B
- excerpt: aec.tex 2710 "Theorem 6.10 (Stationary free extension). Let A → B be an arrow at a
  sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type
  p_B over B, called its free lift, extending p. At every desired query size whose approximation
  and testing costs are bounded at the originating level, it is computed by transporting
  sufficiently long approximations in A. At one level this includes every bounded query size; in a
  mixed-level use the costs must remain below the level of A."
- note: free lift = `General.IsTiedFreeMixed` (answers by transporting approximations, Def 6.8 /
  Lemma 6.9); "extending p" read as agreement of diagrams over queries in A below the level of A
  (2802 "A type over an object at a smaller eligible level is computed in a section of that
  level"); single-model sources `infra_78_tied_free_lift_mixed`, `theorem_6_10`. Interpretation,
  not a repair. The lift is "a specified actual type", so two tied free lifts have the same Galois
  type over B (Theorem 6.6 at the level of B).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 6.10, uniqueness (any scheme, mixed levels).** -/
theorem infra_610s_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (_hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A)
        (qB qB' : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx) (eB' : p.idx ≃ qB'.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ → qB'.ν = μ →
        General.IsTiedFreeMixed f p qB eB → General.IsTiedFreeMixed f p qB' eB' →
        SameGaloisType qB qB' eB.symm eB'.symm := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro ν μ ⟨hνT, hν1⟩ ⟨hμT, hμ1⟩ hν hμ hνμ A B f hf p qB qB' eB eB' hpν hidx hq hq' hT hT'
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hτ0 : tail.g (max (#p.idx) ℵ₀) < ν :=
    (tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hidx hν0)
  -- Theorem 6.6 at `μ` (aec.tex 2643): otherwise a query of size at most `g(|v| + ℵ₀)` in `B`
  -- separates the two lifts
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT qB qB' eB.symm eB'.symm hq hq'
    (hidx.trans_le hνμ) hneq
  apply hnot
  -- both lifts answer it as `p` on one move into `A` of a long approximation sequence
  obtain ⟨seq, hlo, hlong, -⟩ := Hseq ν hν1 hν p hpν hidx _ hτ0
  have hβτ : #β ≤ seq.τ := hβ.trans hlo
  have hβν : #β < ν := hβ.trans_lt hτ0
  let xs : seq.κIndex × p.idx → Occurrence K S (W.asSystem hν A) := fun ij => seq.family ij.1 ij.2
  obtain ⟨Y0, hY0⟩ := infra_610s_move_mixed hW f hf hνμ xs Y seq.concat_bounded hβν
  have hmv : General.infra78IsMoveMixed f seq Y Y0 := by
    intro i
    let ρ : p.idx ⊕ β → (seq.κIndex × p.idx) ⊕ β := Sum.map (fun j => (i, j)) id
    have hρ : Function.Injective ρ := Sum.map_injective.mpr
      ⟨fun a b h => (Prod.ext_iff.mp h).2, Function.injective_id⟩
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hY0
    convert hpre using 1 <;> funext t <;> cases t <;> rfl
  have d1 := hT seq Y Y0 hlong hβτ hβν hmv
  have d2 := hT' seq Y Y0 hlong hβτ hβν hmv
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1) d2

end
end AEC
