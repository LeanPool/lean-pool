/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Budget
public import LeanPool.OrdinaryChowla.LocalSieve.Cover
public import LeanPool.OrdinaryChowla.Progressions.Estimates.ImageRepresentatives
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHSmoothPartitionBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The zero-kernel estimate in the geometric parameter range -/

@[expose] public section
noncomputable section

/-! ## A uniform trajectory theorem on rational BCH nilmanifolds

The bounded representatives theorem supplies the coordinate box.
The quotient projection is Lipschitz there with the quantitative
constant from the BCH metric estimates. These two inputs furnish a
finite code with the required size bound.
-/

section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

/-- Uniformity in the dimension and the coefficient, lattice and
inverse-radius bounds. The exponent depends only on the step and the
fixed exponent in the inverse-radius bound. -/
theorem bch_code (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (u r : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (H : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      0 < r → 1 / r ≤ Real.exp ((u + 2) ^ a) →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      Code (dist : X → X → ℝ) (Real.exp ((u + D) ^ D)) (2 * r) := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_bch_partition_input_exp_bound s a C₀ hC₀
  refine ⟨C + 5, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H u r hl hin hout hc hu hd hH hl' hr hri
  let := realificationQuotientMetricSpace e Γ l hl hout
  let B : ℝ≥0 := ⟨Real.exp ((u + C₀) ^ C₀), Real.exp_nonneg _⟩
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
  let Λ := Γ.map NilpotentLieBCHGroup.realificationHom
  let φ := basisHomeomorph (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let f : (ι → ℝ) → G ⧸ Λ := fun v => QuotientGroup.mk (φ.symm v)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B} :=
    lipschitzOn_quotient_basisHomeomorph_symm_box (e.baseChange ℝ) (lieStructureConstants e)
      (fun i j k => (realLieBasis_structure e i j k).symm) hc Λ
      (realification_subgroup_closed_discrete e Γ l hl hout).1 B hB
  have hcov : ∀ x, ∃ v : ι → ℝ, (∀ i, |v i| ≤ B) ∧ f v = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨z, hz, γ, hγ, hg⟩ := hrep e hnil Γ l H u hl hin hc hu hd hH hl' g
      refine ⟨φ z, hz, ?_⟩
      unfold f
      rw [Homeomorph.symm_apply_apply, hg]
      exact (quotient_mk_mul_mem Λ z ⟨γ, hγ⟩).symm
  obtain ⟨hb, hk, hri'⟩ := hbudget (Fintype.card ι) H u hu hd hH
  exact code_of_box f (Real.exp_pos _) hr hf hcov hC hu hd hb hk (hri.trans hri')

/-- The large sieve comparison for every trajectory on a realified
nilmanifold. The same numerical threshold works for all manifolds with
the indicated bounds. -/
theorem bch_uniform (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), 200 ^ 4 ≤ P → 2 ≤ H₀ → H₀ ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → 8 * (Q : ℝ) * T ≤ Real.exp ((u + 2) ^ a) →
      Room P H₀ Q (Real.exp ((u + D) ^ D)) T →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P * H) Q T dist traj := by
  obtain ⟨D, hD, h⟩ := bch_code s a
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hP h₀ hp hh hQ hT hi hs
  let := realificationQuotientMetricSpace e Γ l hl hout
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have c := h e hnil Γ l Ht u (1 / (8 * (Q : ℝ) * T)) hl hin hout hc hu hd hHt hl'
    (by positivity) (by simpa only [one_div, inv_inv] using hi)
  exact uniform_of_code hP h₀ hp hh hQ hT hs c

end Chowla.LocalSieve

end

/-! ## A single enlargement for the large sieve budget

When Q and the inverse tolerance are bounded by exp u, the log of the
required base length is bounded by a fixed polynomial in u. The prime
band only enters through its logarithm.
-/

section

open Real
namespace Chowla.LocalSieve

variable {u T : ℝ} {D H₀ Q P : ℕ}

theorem radius_bound (hu : 0 ≤ u) (hq : (Q : ℝ) ≤ exp u) (ht : T ≤ exp u)
    (ht' : 0 ≤ T) : 8 * (Q : ℝ) * T ≤ exp ((u + 2) ^ 3) := by
  calc
    _ ≤ exp 8 * exp u * exp u :=
      mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp 8]) hq
        (Nat.cast_nonneg _) (exp_pos _).le) ht ht' (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hu, sq_nonneg u, pow_nonneg hu 3]

private theorem enlarge (hu : 0 ≤ u) (hD : 2 ≤ D) :
    2 * (524288 + 7 * u + (u + D) ^ D) ≤ (u + (D + 10 : ℕ)) ^ (D + 10) := by
  let w := u + (D + 10 : ℕ)
  have hw : 10 ≤ w := by unfold w; push_cast; linarith only [hu, Nat.cast_nonneg D (α := ℝ)]
  have hw' : 1 ≤ w := by linarith only [hw]
  have h₁ : 1 ≤ w ^ D := one_le_pow₀ hw'
  have h₂ : u ≤ w ^ D :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (D + 10))).trans
      (le_self_pow₀ hw' (by omega))
  have h₃ : (u + D) ^ D ≤ w ^ D :=
    pow_le_pow_left₀ (by positivity)
      (by unfold w; push_cast; linarith) _
  have h₄ : 2000000 ≤ w ^ 10 :=
    (by norm_num : (2000000 : ℝ) ≤ 10 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hw _)
  change _ ≤ w ^ (D + 10)
  rw [pow_add]
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁)]

theorem room_of_power (hu : 0 ≤ u) (hD : 2 ≤ D)
    (h₀ : 1 ≤ H₀) (hq : (Q : ℝ) ≤ exp u) (ht : T ≤ exp u) (ht' : 0 ≤ T)
    (hl : log P ≤ (H₀ : ℝ) ^ (1 / 5 : ℝ))
    (hsize : exp ((u + (D + 10 : ℕ)) ^ (D + 10)) ≤ H₀) :
    Room P H₀ Q (exp ((u + D) ^ D)) T := by
  let A := 524288 * (Q : ℝ) ^ 3 * exp ((u + D) ^ D) * T ^ 4
  have hA : A ≤ exp (524288 + 7 * u + (u + D) ^ D) := by
    have hnum : 524288 ≤ exp (524288 : ℝ) := by linarith only [add_one_le_exp 524288]
    calc
      _ ≤ exp 524288 * (exp u) ^ 3 * exp ((u + D) ^ D) * (exp u) ^ 4 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hnum (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity)
              (exp_pos _).le) (exp_pos _).le)
          (pow_le_pow_left₀ ht' ht _) (by positivity) (by positivity)
      _ = _ := by
        rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
  have hsq : A ^ 2 ≤ (H₀ : ℝ) := by
    apply (pow_le_pow_left₀ (by unfold A; positivity) hA 2).trans
    rw [← exp_natCast_mul, Nat.cast_ofNat]
    exact (exp_le_exp.mpr (enlarge hu hD)).trans hsize
  have hlog : log P ≤ √(H₀ : ℝ) := by
    rw [sqrt_eq_rpow]
    exact hl.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast h₀) (by norm_num))
  have hA' : 0 ≤ A := by unfold A; positivity
  have hroot : A ≤ √(H₀ : ℝ) := (le_sqrt hA' (Nat.cast_nonneg _)).mpr hsq
  exact ((mul_le_mul_of_nonneg_left hlog hA').trans
    (mul_le_mul_of_nonneg_right hroot (sqrt_nonneg _))).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))

end Chowla.LocalSieve

end

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

theorem bch_uniform_power (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), H₀ ^ 2 ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → (Q : ℝ) ≤ Real.exp u → T ≤ Real.exp u →
      Real.log P ≤ (H₀ : ℝ) ^ (1 / 5 : ℝ) → Real.exp ((u + D) ^ D) ≤ H₀ →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P * H) Q T dist traj := by
  obtain ⟨D, hD, h⟩ := bch_uniform s 3
  refine ⟨D + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hp hh hQ hT hq ht hlog hsize
  have hd' : 12 ≤ D + 10 := by omega
  have hlower : (12 : ℝ) ≤ u + (D + 10 : ℕ) :=
    (by exact_mod_cast hd' : (12 : ℝ) ≤ (D + 10 : ℕ)).trans (le_add_of_nonneg_left hu)
  have hbase : (200 : ℝ) ^ 4 ≤ H₀ := by
    calc
      _ ≤ 12 ^ 12 := by norm_num
      _ ≤ (u + (D + 10 : ℕ)) ^ 12 := pow_le_pow_left₀ (by norm_num) hlower _
      _ ≤ (u + (D + 10 : ℕ)) ^ (D + 10) :=
        pow_le_pow_right₀ (by linarith only [hlower]) hd'
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hsize)
  have hbase' : 200 ^ 4 ≤ H₀ := by exact_mod_cast hbase
  have hp' := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans hp
  have hT' := zero_le_one.trans hT
  exact h e hnil Γ l Ht u hl hin hout hc hu hd hHt hl' P H₀ H Q T
    (hbase'.trans hp') (by omega) hp' hh hQ hT (radius_bound hu hq ht hT')
    (room_of_power hu hD (by omega) hq ht hT' hlog hsize)

end Chowla.LocalSieve
