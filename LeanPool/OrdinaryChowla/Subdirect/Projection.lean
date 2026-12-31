/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Budget
public import LeanPool.OrdinaryChowla.Subdirect.Quotient
public import LeanPool.OrdinaryChowla.Progressions.Linear.AdaptedBasisGeometry
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalLieSubalgebra

/-! # Log-height of the two-step projection -/

@[expose] public section
noncomputable section

open Module OAI.Erdos3 Real

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

lemma array_budget {k T : ℕ} (hp : 0 ≤ p) (hk : (k : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ exp ((p + 2) ^ 99)) :
    ((T ^ Fintype.card (Fin k × Fin k) : ℕ) : ℝ) ≤ exp ((p + 2) ^ 101) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hT (k * k)).trans
  rw [← exp_natCast_mul, exp_le_exp, Nat.cast_mul, show 101 = 2 + 99 by decide, pow_add, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (Nat.cast_nonneg k) (by linarith)) (by positivity)

lemma scalar_budget {d D : ℕ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ exp ((p + 2) ^ 101)) (hD : (D : ℝ) ≤ exp ((p + 2) ^ 45)) :
    ((2 * d * D : ℕ) : ℝ) ≤ exp ((p + 2) ^ 103) := by
  have h₂ : ((2 : ℕ) : ℝ) ≤ exp ((p + 2) ^ 101) := by
    apply le_trans _ (add_one_le_exp _)
    have hp' := poly_ge hp (show 1 ≤ 101 by decide)
    norm_num
    linarith
  exact cost_product hp (cost_product hp h₂ hd) (hD.trans (exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith) (by decide : 45 ≤ 102))))

/-- The splitting, alternating matrix, and projection all have a single
    bound determined solely by dimension and input structure constants. -/
structure Frame.Bounds (F : Frame L m) (e : Basis (Fin m) ℚ L) (p : ℝ) : Prop where
  basis : ∀ i j, rationalLogHeight (e.repr (F.b i) j) ≤ (p + 2) ^ 8
  inverse : ∀ i j, rationalLogHeight (F.b.repr (e i) j) ≤ (p + 2) ^ 45
  horizontal : ∀ i j, rationalLogHeight (F.horizontal (e i) j) ≤ (p + 2) ^ 45
  scalar : ∀ i, rationalLogHeight (F.scalar (e i)) ≤ (p + 2) ^ 103
  denominator : (F.den : ℝ) ≤ exp ((p + 2) ^ 101)
  bracket : F.bracket.Bounded (exp ((p + 2) ^ 101))

theorem two_step (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x, y⁆ ≠ 0)
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ F : Frame L m, F.Bounds e p := by
  let H := ⌊exp p⌋₊
  let J := lieCoordinateHeight m H 2
  let D := rationalSolveHeight m J
  let T := rationalLieStructureHeight m (max J D)
  have h₀ : (m : ℝ) ≤ (p + 2) ^ 8 := by linarith [poly_ge hp (show 1 ≤ 8 by decide)]
  have hJ : (J : ℝ) ≤ exp ((p + 2) ^ 8) :=
    lieCoordinateHeight_le_exp m H 2 hp hm (Nat.floor_le (exp_pos p).le)
  have hD : (D : ℝ) ≤ exp ((p + 2) ^ 45) :=
    (rationalSolveHeight_le_budget _ _ (by positivity) h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 5))
  have hT : (T : ℝ) ≤ exp ((p + 2) ^ 99) :=
    (rationalLieStructureHeight_inverse_budget _ _ _ (by positivity) h₀ h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 11))
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  obtain ⟨F, hb⟩ := frame_exists hnil hna hc'
  have hJ₀ : 1 ≤ J := lieCoordinateHeight_pos _ _ _
  have hi := inverse_basis_entries_height e F.b hJ₀ hb
  have ht := basis_change_structure_height e F.b hJ₀ hb
    (fun i j k => (hc' i j k).mono (input_le_layer_cost m H 2))
  rw [Fintype.card_fin] at hi ht
  have ha : ∀ i, RationalHeightLE (F.array i) T :=
    fun i => ht (F.index i.1) (F.index i.2) F.central
  have hk : (F.k : ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  have hA := array_budget hp hk hT
  have hd : (F.den : ℝ) ≤ exp ((p + 2) ^ 101) :=
    (Nat.cast_le.mpr (arrayDenominator_le F.array (fun i => (ha i).2))).trans hA
  refine ⟨F, ⟨fun i j => logHeight_le (hb i j) hJ, fun i j => logHeight_le (hi i j) hD,
    fun i j => logHeight_le (hi i (F.index j)) hD, ?_, hd, ?_⟩⟩
  · intro i
    have hu : RationalHeightLE ((2 * F.den : ℕ) : ℚ) (2 * F.den) := by
      have hn (n : ℕ) (hn : 0 < n) : RationalHeightLE (n : ℚ) n := by
        simpa [RationalHeightLE] using (show 1 ≤ n from hn)
      exact hn _ (Nat.mul_pos (by decide) F.den_pos)
    push_cast at hu
    exact logHeight_le (hu.mul (hi i F.central)) (scalar_budget hp hd hD)
  · intro i j
    have hM : (((F.bracket.M i j).natAbs : ℕ) : ℝ) ≤ exp ((p + 2) ^ 101) :=
      (Nat.cast_le.mpr (clearedArray_natAbs_le F.array ha (i, j))).trans hA
    simpa using hM

end Chowla.Subdirect
