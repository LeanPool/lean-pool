/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SupportedSchurGraph

/-! Partial-trace and faithful-regularization identities for supported Schur graph states. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.SchurGraph
variable {a b d : Type*} [Fintype a] [Fintype d]

/-- The canonical identification of helper-sum/system with a sum of tensor blocks. -/
def pack (i : (a ⊕ b) × d) : (a × d) ⊕ (b × d) :=
  match i.1 with
  | Sum.inl j => Sum.inl (j, i.2)
  | Sum.inr j => Sum.inr (j, i.2)

/-- Actual finite system partial trace in the block-sum coordinates. -/
def helperMarginal (X : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ) :
    Matrix (a ⊕ b) (a ⊕ b) ℂ := fun i j => ∑ k : d, X (pack (i, k)) (pack (j, k))

omit [Fintype a] in
lemma helperMarginal_add (X Y : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ) :
    helperMarginal (X + Y) = helperMarginal X + helperMarginal Y := by
  ext i j
  simp [helperMarginal, Finset.sum_add_distrib]

omit [Fintype a] in
lemma helperMarginal_smul (c : ℝ)
    (X : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ) :
    helperMarginal (c • X) = c • helperMarginal X := by
  ext i j
  simp [helperMarginal, ← Finset.mul_sum]

lemma lower_trace_null {F : Matrix (a × d) (a × d) ℂ} (hF : F.IsHermitian)
    (A : Matrix (a × d) (b × d) ℂ)
    (hT : ∀ i : a, ∀ j : b, ∑ k : d, (F * A) (i, k) (j, k) = 0) :
    ∀ i : b, ∀ j : a, ∑ k : d, (Aᴴ * F) (i, k) (j, k) = 0 := by
  intro i j
  have he := congrArg star (hT j i)
  have hm : Aᴴ * F = (F * A)ᴴ := by rw [conjTranspose_mul, hF.eq]
  rw [hm]
  simpa [Matrix.conjTranspose_apply] using he

/-- The off-diagonal block trace-null condition is exactly the helper-marginal join. -/
theorem graph_equal_helperMarginal {F : Matrix (a × d) (a × d) ℂ}
    (hF : F.IsHermitian) (A : Matrix (a × d) (b × d) ℂ) (h : ℝ)
    (hT : ∀ i : a, ∀ j : b, ∑ k : d, (F * A) (i, k) (j, k) = 0) :
    helperMarginal (S F A h) = helperMarginal (R F A h) := by
  classical
  have hL := lower_trace_null hF A hT
  ext (i | i) (j | j) <;>
    simp [helperMarginal, pack, S, R, ← Finset.mul_sum, hT, hL]

/-- A common arbitrary noise matrix preserves the actual equal-helper marginal. -/
theorem common_regularization_equal_helperMarginal {F : Matrix (a × d) (a × d) ℂ}
    (hF : F.IsHermitian) (A : Matrix (a × d) (b × d) ℂ) (h ε z : ℝ)
    (Ω : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ)
    (hT : ∀ i : a, ∀ j : b, ∑ k : d, (F * A) (i, k) (j, k) = 0) :
    helperMarginal (z • (S F A h + ε • Ω)) =
      helperMarginal (z • (R F A h + ε • Ω)) := by
  rw [helperMarginal_smul, helperMarginal_smul, helperMarginal_add, helperMarginal_add,
    graph_equal_helperMarginal hF A h hT]

/-- Adding a fixed positive definite noise matrix makes the graph state faithful. -/
lemma graph_regularization_posDef [Finite b] {F : Matrix (a × d) (a × d) ℂ}
    (hF : F.PosSemidef) (A : Matrix (a × d) (b × d) ℂ) (h ε : ℝ) (hε : 0 < ε)
    {Ω : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ} (hΩ : Ω.PosDef) :
    (S F A h + ε • Ω).PosDef ∧ (R F A h + ε • Ω).PosDef := by
  classical
  exact ⟨Matrix.PosDef.posSemidef_add (S_posSemidef hF A h) (hΩ.smul hε),
    Matrix.PosDef.posSemidef_add (R_posSemidef hF A h) (hΩ.smul hε)⟩

end C149.SchurGraph
