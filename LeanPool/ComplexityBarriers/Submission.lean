/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComplexityBarriers.CircuitLowerBounds
public import LeanPool.ComplexityBarriers.MetaBarriers
public import LeanPool.ComplexityBarriers.ProofComplexity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pnp_10d_er_proof_soundness :
    ∀ {F db : ComplexityBarriers.ProofComplexity.CNF}
      (_π : ComplexityBarriers.ProofComplexity.ERProof F db),
      (ComplexityBarriers.ProofComplexity.Satisfiable F ↔
          ComplexityBarriers.ProofComplexity.Satisfiable db) ∧
        ([] ∈ db → ¬ComplexityBarriers.ProofComplexity.Satisfiable F) :=
  _root_.ComplexityBarriers.ProofComplexity.pnp_10d_er_proof_soundness

public theorem problem_pnp_11b_php_resolution_width_lower_bound :
    ∀ (n : ℕ),
      3 ≤ n →
        ∀
          (π :
            ComplexityBarriers.ProofComplexity.ResProof
              (ComplexityBarriers.ProofComplexity.phpFormula n) []),
          ∃ (c' : ComplexityBarriers.ProofComplexity.Clause),
            ComplexityBarriers.ProofComplexity.DerivedInResProof π c' ∧
              n / 3 + 1 ≤ List.length c' :=
  _root_.ComplexityBarriers.ProofComplexity.pnp_11b_php_resolution_width_lower_bound

public theorem problem_pnp_12a_bsw_treelike_size_width :
    ∀ (F : ComplexityBarriers.ProofComplexity.CNF) (w0 d : ℕ),
      (∀ c0 ∈ F, List.length c0 ≤ w0) →
        ∀ (π : ComplexityBarriers.ProofComplexity.TreeResWProof F []),
          ComplexityBarriers.ProofComplexity.treeWSize π < 2 ^ d →
            ∃ (σ : ComplexityBarriers.ProofComplexity.TreeResWProof F []),
              ComplexityBarriers.ProofComplexity.treeWMaxWidth σ ≤ w0 + d :=
  _root_.ComplexityBarriers.ProofComplexity.pnp_12a_bsw_treelike_size_width

public theorem problem_pnp_14a_subdegree_boolean_disagreement_half :
    ∀ (n : ℕ),
      1 ≤ n →
        ∀ (terms : List ((ℕ → Bool) → ℝ)),
          (∀ t ∈ terms,
              ∃ k < n,
                ∀ (x : ℕ → Bool),
                  t (ComplexityBarriers.Enumeration.setBit x k Bool.false) =
                    t (ComplexityBarriers.Enumeration.setBit x k Bool.true)) →
            (∀ (x : ℕ → Bool),
                ComplexityBarriers.CircuitLowerBounds.sumRealPolyTerms terms x = 1 ∨
                  ComplexityBarriers.CircuitLowerBounds.sumRealPolyTerms terms x = -1) →
              ComplexityBarriers.CircuitLowerBounds.agreeCount n
                    (ComplexityBarriers.CircuitLowerBounds.sumRealPolyTerms terms) =
                  2 ^ (n - 1) ∧
                ComplexityBarriers.CircuitLowerBounds.disagreeCount n
                    (ComplexityBarriers.CircuitLowerBounds.sumRealPolyTerms terms) =
                  2 ^ (n - 1) :=
  _root_.ComplexityBarriers.CircuitLowerBounds.pnp_14a_subdegree_boolean_disagreement_half

public theorem problem_pnp_16a_natural_proofs_prf_barrier :
    ∀ (m num den errNum errDen : ℕ) (C F : List (List Bool)) (P : List Bool → Bool),
      (∀ f ∈ F, f ∈ C) →
        ComplexityBarriers.MetaBarriers.LargeProperty m num den P →
          ComplexityBarriers.MetaBarriers.UsefulAgainst C P →
            ComplexityBarriers.MetaBarriers.IsPRFAgainst m errNum errDen F P →
              HDiv.hDiv (α := ℝ) (↑num : ℝ) (↑den : ℝ) ≤
                HDiv.hDiv (α := ℝ) (↑errNum : ℝ) (↑errDen : ℝ) :=
  _root_.ComplexityBarriers.MetaBarriers.pnp_16a_natural_proofs_prf_barrier

public theorem problem_pnp_17b_bgs_oracle_separation :
    ∀ (M : ℕ → ℕ → ComplexityBarriers.MetaBarriers.OracleTree),
      (∀ (k n : ℕ), (M k n).depth ≤ n ^ k + k) →
        ∃ (B : List Bool → Bool),
          ∀ (k : ℕ),
            ∃ (n : ℕ),
              ComplexityBarriers.MetaBarriers.OracleTree.eval B (M k n) ≠
                Decidable.decide
                  (∃ w ∈ ComplexityBarriers.MetaBarriers.allStrings n, B w = Bool.true) :=
  _root_.ComplexityBarriers.MetaBarriers.pnp_17b_bgs_oracle_separation

public theorem problem_pnp_18a_algebrization_low_degree_obstruction.{u_1} :
    ∀ {α : Type u_1} (n q : ℕ) (alphaList : List α) (transcript : List Bool → List α)
      (decideOut : List α → Bool),
      (∀ B ∈ ComplexityBarriers.Enumeration.allBoolTables (2 ^ n),
          (transcript B).length = q) →
        (∀ B ∈ ComplexityBarriers.Enumeration.allBoolTables (2 ^ n),
            ∀ a ∈ transcript B, a ∈ alphaList) →
          alphaList.length ^ q < 2 ^ 2 ^ n →
            ∃ B1 ∈ ComplexityBarriers.Enumeration.allBoolTables (2 ^ n),
              ∃ B2 ∈ ComplexityBarriers.Enumeration.allBoolTables (2 ^ n),
                B1 ≠ B2 ∧
                  transcript B1 = transcript B2 ∧
                    decideOut (transcript B1) = decideOut (transcript B2) :=
  _root_.ComplexityBarriers.MetaBarriers.pnp_18a_algebrization_low_degree_obstruction
