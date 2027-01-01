/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Arith.Diophantine.Bounds

/-!
# Diophantine transfer: interfaces for assembly

* `FiniteTransfer`: fixed degrees; includes the `p`-adic case.
* `HybridTransfer`: growing degrees and quasi-polynomial measures in ℂ.

All tuple indices here in Type.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

/-! ## Fixed degree -/

/--
The compatibility conditions on the `Arith` data given by `hasFiniteMeasure_iff_int`, `individual`,
`boxes`, `finiteBranches`, `of_algebraic`.
-/
class FiniteTransfer : Prop where
  hasFiniteMeasure_iff_int {K : Type} [NormedField K] [CharZero K] [Algebra ℤ K]
    {ι : Type} [Finite ι] (x : ι → K) : HasFiniteMeasure x ↔ HasFiniteIntMeasure x
  individual {K : Type} [NormedField K] [CharZero K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ d →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ Real.exp (height (f.coeff i)) ≤ H) →
      aeval x f ≠ 0 → H ^ (-C) ≤ ‖aeval x f‖
  boxes {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBoxMeasure x
  finiteBranches {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBranchMeasure x
  of_algebraic {K : Type} [NormedField K] [CharZero K]
    {ι κ : Type} [Finite ι] [Finite κ] {x : ι → K} {y : κ → K}
    (hx : HasFiniteMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y j)) :
    HasFiniteMeasure y
  adjoin {K : Type} [NormedField K] [CharZero K] {s : Set K} :
    FiniteDiophantineType s → FiniteDiophantineType (IntermediateField.adjoin ℚ s : Set K)
  algebraicClosure {B K : Type} [Field B] [NormedField K] [CharZero K] [Algebra B K]
    {F : IntermediateField B K} :
    FiniteDiophantineType (F : Set K) →
    FiniteDiophantineType (algebraicClosure F K : Set K)

export FiniteTransfer (hasFiniteMeasure_iff_int)

section

variable {K : Type} [NormedField K] [CharZero K]

namespace HasFiniteMeasure

export FiniteTransfer (individual boxes finiteBranches of_algebraic)

lemma fdt_adjoin (transfer : FiniteTransfer) {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) :
    FiniteDiophantineType (IntermediateField.adjoin ℚ (Set.range x) : Set K) := by
  have := transfer
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦ isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin ℚ _)

end HasFiniteMeasure

namespace FiniteDiophantineType

export FiniteTransfer (adjoin algebraicClosure)

lemma mono {s t : Set K} (hs : FiniteDiophantineType s) (h : t ⊆ s) :
    FiniteDiophantineType t :=
  fun ι _ x hx ↦ hs ι x (fun i ↦ h (hx i))

end FiniteDiophantineType

end

/-! ## Linear-hybrid to growing, finite, quasi -/

/--
The compatibility conditions on the `Arith` data given by `of_algebraic`, `adjoin`,
`algebraicClosure`, `hasFiniteMeasure`, `hasHybridMeasure`.
-/
class HybridTransfer : Prop where
  /-- Algebraic tuple transfer. -/
  of_algebraic {ι κ : Type} [Finite ι] [Finite κ] {x : ι → ℂ} {y : κ → ℂ}
    (hx : HasLinearHybridMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin qbar (Set.range x)) (y j)) :
    HasLinearHybridMeasure y
  adjoin {s : Set ℂ} : LinearHybridDiophantineType s →
    LinearHybridDiophantineType (IntermediateField.adjoin qbar s : Set ℂ)
  algebraicClosure {F : IntermediateField qbar ℂ} : LinearHybridDiophantineType (F : Set ℂ) →
    LinearHybridDiophantineType (algebraicClosure F ℂ : Set ℂ)

  hasFiniteMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasLinearHybridMeasure x → HasFiniteMeasure x
  hasHybridMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasLinearHybridMeasure x → HasHybridMeasure x
  hasQuasiMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasHybridMeasure x → HasQuasiMeasure x
  hasGrowingMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasHybridMeasure x → HasGrowingMeasure x
  /-- P2 univariate consequence. -/
  univariate {x : ℂ} : HasQuasiMeasure (fun _ : Unit ↦ x) → HasQuasiUnivariateMeasure x

namespace HasHybridMeasure
export HybridTransfer (hasQuasiMeasure hasGrowingMeasure)
end HasHybridMeasure

namespace HasQuasiMeasure
export HybridTransfer (univariate)
end HasQuasiMeasure

namespace HasLinearHybridMeasure

export HybridTransfer (of_algebraic hasFiniteMeasure hasHybridMeasure)

variable (transfer : HybridTransfer) {ι : Type} [Finite ι] {x : ι → ℂ}
include transfer

lemma hasGrowingMeasure (hx : HasLinearHybridMeasure x) : HasGrowingMeasure x := by
  have := transfer
  exact hx.hasHybridMeasure.hasGrowingMeasure

lemma hasQuasiMeasure (hx : HasLinearHybridMeasure x) : HasQuasiMeasure x := by
  have := transfer
  exact hx.hasHybridMeasure.hasQuasiMeasure

lemma type_adjoin (hx : HasLinearHybridMeasure x) :
    LinearHybridDiophantineType (IntermediateField.adjoin qbar (Set.range x) : Set ℂ) := by
  have := transfer
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦
    isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin qbar _)

end HasLinearHybridMeasure

namespace LinearHybridDiophantineType

export HybridTransfer (adjoin algebraicClosure)

variable {s t : Set ℂ}

lemma mono (hs : LinearHybridDiophantineType s) (h : t ⊆ s) : LinearHybridDiophantineType t :=
  fun ι _ x hx ↦ hs ι x (fun i ↦ h (hx i))

variable (transfer : HybridTransfer)
include transfer

lemma finite (hs : LinearHybridDiophantineType s) : FiniteDiophantineType s := by
  have := transfer
  exact fun ι _ x hx ↦ (hs ι x hx).hasFiniteMeasure

lemma quasi (hs : LinearHybridDiophantineType s) : QuasiDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasQuasiMeasure transfer

lemma growing (hs : LinearHybridDiophantineType s) : GrowingDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasGrowingMeasure transfer

end LinearHybridDiophantineType

/-! ## Growing estimates -/

lemma hasGrowingMeasure_iff_pos {ι : Type*} (x : ι → ℂ) :
    HasGrowingMeasure x ↔
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
      (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2 : ℝ)^J) → aeval x f ≠ 0 →
      (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖ := by
  refine ⟨?_, fun ⟨C, _, h⟩ ↦ ⟨C, h⟩⟩
  rintro ⟨C, h⟩
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun J hJ f hd hb hf ↦
    le_trans ?_ (h J hJ f hd hb hf)⟩
  have : 1 ≤ J := le_trans (by norm_num) hJ
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le this (le_max_left ..))))

/-- P4 varying branches as consequence of the growing bound. -/
def GrowingTransfer : Prop :=
  ∀ {ι : Type} [Finite ι] {x : ι → ℂ}, HasGrowingMeasure x → HasGrowingBranchMeasure x

end OAI.NumberTheory.Transcendence.Arith
