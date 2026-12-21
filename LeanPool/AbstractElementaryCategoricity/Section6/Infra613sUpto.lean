/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.TiedFreeUpToScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: testing reduction: freeness on all queries up to the testing size is freeness
- excerpt: aec.tex 2710 "There is a specified actual type p_B over B, called its free lift,
  extending p. At every desired query size whose approximation and testing costs are bounded at the
  originating level, it is computed by transporting sufficiently long approximations in A. At one
  level this includes every bounded query size"
- note: any-scheme port of `infra_78_tiedFree_of_upTo` (`AEC/Section7/TiedLocalCharacter.lean`):
  compare with the tied free lift (`infra_610s_exist`); on tests up to the testing bound both
  answer as `q ↾ A`, so Theorem 6.6 (`infra_72_differing_test`) makes them one Galois type. The
  test size `τ₀` depends only on the level and the arity `|v| = κ` (the testing bound of Theorem
  6.6 is a function of the arity, not assumed monotone). Piece of `infra_613s_local`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Testing reduction for tied freeness (any scheme).** -/
theorem infra_613s_upto {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (κ : Cardinal.{u}), κ < μ →
        ∃ τ₀ : Cardinal.{u}, ℵ₀ ≤ τ₀ ∧ τ₀ < μ ∧
          ∀ {A B : W.Object μ hμ}
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
            (hf : W.permitted (X := A) (Y := B) f) (q : TupleOver K S W hμ B),
            q.ν = μ → #q.idx = κ →
            General.IsTiedFreeUpTo f (q.restrict f hf) q (Equiv.refl _) τ₀ →
            General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨(tail.T ∩ T1) ∩ T2, (tail.subclass.inter h1).inter h2, ?_⟩
  rintro μ ⟨⟨hμT, hμ1⟩, hμ2⟩ hμ κ hκ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hg : tail.g (max κ ℵ₀) < μ :=
    (tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hκ hμ0)
  refine ⟨max (tail.g (max κ ℵ₀)) ℵ₀, le_max_right _ _, max_lt hg hμ0, ?_⟩
  intro A B f hf q hqν hidx hup
  have hidxμ : #q.idx < μ := hidx ▸ hκ
  obtain ⟨qB, eB, hBν, -, hTBM⟩ :=
    Hex μ μ hμ2 hμ2 hμ hμ le_rfl f hf (q.restrict f hf) hqν hidxμ
  have hTB : General.IsTiedFree f (q.restrict f hf) qB eB := hTBM
  have hS : SameGaloisType qB q eB.symm (Equiv.refl q.idx).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT qB q eB.symm
      (Equiv.refl q.idx).symm hBν hqν hidxμ hneq
    apply hnot
    have hβ' : #β ≤ tail.g (max κ ℵ₀) := by rw [← hidx]; exact hβ
    obtain ⟨seq, hlo, hlong, -, -⟩ := Hseq μ hμ1 hμ (q.restrict f hf) hqν hidxμ _ hg
    have hβτ : #β ≤ seq.τ := hβ'.trans hlo
    have hβμ : #β < μ := hβ'.trans_lt hg
    obtain ⟨Y0, hmv⟩ := infra_610s_ta_move hW f hf le_rfl seq Y hβμ
    have d1 := hTB seq Y Y0 hlong hβτ hβμ hmv
    have d2 := hup seq Y Y0 hlong hβτ hβμ (hβ'.trans (le_max_left _ _)) hmv
    have d := W.diagram_trans qB.host q.host q.host _ _ _
      (W.diagram_symm q.host qB.host _ _ d1) d2
    exact infra_613s_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' ι Z Z0' hlong' hι' hιμ hmv
  have dL := hTB seq' Z Z0' hlong' hι' hιμ hmv
  have hsum : #(q.idx ⊕ ι) < μ := by
    simp only [mk_sum, lift_id]
    exact add_lt_of_lt hμ0.le hidxμ hιμ
  have hs1 : #(q.idx ⊕ ι) < qB.ν := by rw [hBν]; exact hsum
  have hs2 : #(q.idx ⊕ ι) < q.ν := by rw [hqν]; exact hsum
  have dS := infra_79s_diagramEq_of_sameGalois hS Z hs1 hs2
  have dS' : W.DiagramEq (X := qB.host) (Y := q.host)
      (General.infra612Anchored eB qB.incl qB.val Z)
      (General.infra612Anchored (Equiv.refl q.idx) q.incl q.val Z) :=
    infra_613s_diagramEq_of_eq dS (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  exact W.diagram_trans _ qB.host q.host _ _ _ dL dS'

end
end AEC
