/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Continuum dyadic time grid -/

@[expose] public section

namespace PathLaws.DL

/-- The points with both time coordinates on the level-`k` dyadic grid
(DOV `L:landscape-S`). -/
def dyadicTimeLevel (k : ℕ) : Set {z : Fin 4 → ℝ // z 2 < z 3} :=
  {z | (∃ a : ℤ, (2 : ℝ) ^ k * z.val 2 = a) ∧
       (∃ b : ℤ, (2 : ℝ) ^ k * z.val 3 = b)}

/-- The dyadic-time points of DOV `L:landscape-S`. -/
def dyadicTimePoints : Set {z : Fin 4 → ℝ // z 2 < z 3} :=
  ⋃ k, dyadicTimeLevel k

/-- Refining the resolution preserves both integer-scaled times
(DOV `L:landscape-S`). -/
theorem dyadicTimeLevel_mono {k l : ℕ} (hkl : k ≤ l) :
    dyadicTimeLevel k ⊆ dyadicTimeLevel l := by
  intro z hz
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  -- Multiply each integer numerator by the extra power of two at level l.
  constructor
  · refine ⟨(2 : ℤ) ^ d * a, ?_⟩
    rw [pow_add, mul_comm ((2 : ℝ) ^ k), mul_assoc, ha]
    push_cast
    rfl
  · refine ⟨(2 : ℤ) ^ d * b, ?_⟩
    rw [pow_add, mul_comm ((2 : ℝ) ^ k), mul_assoc, hb]
    push_cast
    rfl

/-- Every finite family of dyadic-time points has a common resolution
(DOV `L:landscape-S`). -/
theorem finite_common_dyadicTimeLevel
    (F : Finset {z : Fin 4 → ℝ // z 2 < z 3})
    (hF : ∀ z ∈ F, z ∈ dyadicTimePoints) :
    ∃ k, ∀ z ∈ F, z ∈ dyadicTimeLevel k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert a F ha ih =>
      -- Choose a level for the new point and one for the remaining finite family.
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hF a (Finset.mem_insert_self a F))
      obtain ⟨l, hl⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
      -- The larger level contains both, including when a time is negative.
      refine ⟨max k l, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact dyadicTimeLevel_mono (le_max_left _ _) hk
      · exact dyadicTimeLevel_mono (le_max_right _ _) (hl z hz)


private theorem dyadic_floor_bounds (k : ℕ) (t : ℝ) :
    t - ((2 : ℝ) ^ k)⁻¹ < (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k ∧
      (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k ≤ t := by
  -- Divide the integer floor inequalities by the positive dyadic scale.
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have h₁ := Int.sub_one_lt_floor ((2 : ℝ) ^ k * t)
  have h₂ := Int.floor_le ((2 : ℝ) ^ k * t)
  constructor
  · apply (lt_div_iff₀ hp).2
    have hinv : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = 1 := inv_mul_cancel₀ (ne_of_gt hp)
    nlinarith only [h₁, hinv]
  · apply (div_le_iff₀ hp).2
    nlinarith only [h₂]

private theorem tendsto_dyadic_floor (t : ℝ) :
    Filter.Tendsto (fun k : ℕ => (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k)
      Filter.atTop (nhds t) := by
  -- The mesh tends to zero, so the floor bounds squeeze the approximation.
  have hmesh : Filter.Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  have hlower : Filter.Tendsto (fun k : ℕ => t - ((2 : ℝ) ^ k)⁻¹)
      Filter.atTop (nhds t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hmesh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun k => (dyadic_floor_bounds k t).1.le)
    (fun k => (dyadic_floor_bounds k t).2)


/-- Dyadic-time points are dense in the strict-time carrier, with unrestricted
spatial coordinates (DOV `L:landscape-S` and `T:landscape-r4`). -/
theorem dense_dyadicTimePoints : Dense dyadicTimePoints := by
  classical
  rw [dense_iff_closure_eq, ← Set.univ_subset_iff]
  intro z _
  let f : ℕ → Fin 4 → ℝ := fun k i =>
    if i = 2 then (⌊(2 : ℝ) ^ k * z.val 2⌋ : ℝ) / (2 : ℝ) ^ k
    else if i = 3 then (⌊(2 : ℝ) ^ k * z.val 3⌋ : ℝ) / (2 : ℝ) ^ k
    else z.val i
  -- Floor approximations converge coordinatewise, keeping space fixed.
  have hf : Filter.Tendsto f Filter.atTop (nhds z.val) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases h₂ : i = 2
    · subst i
      simpa [f] using tendsto_dyadic_floor (z.val 2)
    · by_cases h₃ : i = 3
      · subst i
        simpa [f] using tendsto_dyadic_floor (z.val 3)
      · simp [f, h₂, h₃]
  have hord : ∀ᶠ k in Filter.atTop, f k 2 < f k 3 :=
    Filter.Tendsto.eventually_lt ((tendsto_pi_nhds.mp hf) 2)
      ((tendsto_pi_nhds.mp hf) 3) z.property
  let fallback : {z : Fin 4 → ℝ // z 2 < z 3} := ⟨![0, 0, 0, 1], by norm_num⟩
  let g : ℕ → {z : Fin 4 → ℝ // z 2 < z 3} := fun k =>
    if h : f k 2 < f k 3 then ⟨f k, h⟩ else fallback
  -- Eventual strict order lets the approximants lift into the open subtype.
  have hg : Filter.Tendsto g Filter.atTop (nhds z) := by
    apply tendsto_subtype_rng.mpr
    apply hf.congr'
    filter_upwards [hord] with k hk
    simp [g, hk]
  apply mem_closure_of_tendsto hg
  filter_upwards [hord] with k hk
  -- At every such level, scaling each floor approximation gives an integer.
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
  change g k ∈ dyadicTimeLevel k
  simp only [g, dite_eq_left hk]
  change (∃ a : ℤ, (2 : ℝ) ^ k * f k 2 = a) ∧
    (∃ b : ℤ, (2 : ℝ) ^ k * f k 3 = b)
  simp only [f, ↓reduceIte, show (3 : Fin 4) ≠ 2 by decide]
  constructor
  · refine ⟨⌊(2 : ℝ) ^ k * z.val 2⌋, ?_⟩
    field_simp
  · refine ⟨⌊(2 : ℝ) ^ k * z.val 3⌋, ?_⟩
    field_simp


/-- The integer numerators of all endpoints in a finite dyadic family have one
common resolution and a common absolute bound (DOV `L:landscape-S`). -/
theorem finite_dyadicTime_bounded_numerators
    (F : Finset {z : Fin 4 → ℝ // z 2 < z 3})
    (hF : ∀ z ∈ F, z ∈ dyadicTimePoints) :
    ∃ k M : ℕ, ∀ z ∈ F, ∃ a b : ℤ,
      (2 : ℝ) ^ k * z.val 2 = a ∧ (2 : ℝ) ^ k * z.val 3 = b ∧
      -(M : ℤ) ≤ a ∧ a ≤ M ∧ -(M : ℤ) ≤ b ∧ b ≤ M := by
  classical
  obtain ⟨k, hk⟩ := finite_common_dyadicTimeLevel F hF
  -- Select numerators at the common level and bound them by a finite supremum.
  let a : {z // z ∈ F} → ℤ := fun z => Classical.choose (hk z.val z.property).1
  let b : {z // z ∈ F} → ℤ := fun z => Classical.choose (hk z.val z.property).2
  let M : ℕ := Finset.univ.sup fun z : {z // z ∈ F} => max (a z).natAbs (b z).natAbs
  refine ⟨k, M, ?_⟩
  intro z hz
  let w : {z // z ∈ F} := ⟨z, hz⟩
  have hM : max (a w).natAbs (b w).natAbs ≤ M := by
    exact Finset.le_sup (f := fun z => max (a z).natAbs (b z).natAbs) (Finset.mem_univ w)
  have ha : ((a w).natAbs : ℤ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hb : ((b w).natAbs : ℤ) ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have ha' : |a w| ≤ (M : ℤ) := by simpa only [Int.natCast_natAbs] using ha
  have hb' : |b w| ≤ (M : ℤ) := by simpa only [Int.natCast_natAbs] using hb
  refine ⟨a w, b w, Classical.choose_spec (hk z hz).1,
    Classical.choose_spec (hk z hz).2, ?_, ?_, ?_, ?_⟩
  · exact (abs_le.mp ha').1
  · exact (abs_le.mp ha').2
  · exact (abs_le.mp hb').1
  · exact (abs_le.mp hb').2


/-- A finite dyadic family is indexed by one consecutive strictly increasing
integer-offset grid (DOV `L:landscape-S`). -/
theorem finite_dyadicTime_grid
    (F : Finset {z : Fin 4 → ℝ // z 2 < z 3})
    (hF : ∀ z ∈ F, z ∈ dyadicTimePoints) :
    ∃ k N : ℕ, ∃ grid : Fin (N + 1) → ℝ,
      StrictMono grid ∧
      (∀ i : Fin N, grid i.succ - grid i.castSucc = ((2 : ℝ) ^ k)⁻¹) ∧
      ∀ z ∈ F, ∃ i j, i < j ∧ grid i = z.val 2 ∧ grid j = z.val 3 := by
  obtain ⟨k, M, hM⟩ := finite_dyadicTime_bounded_numerators F hF
  let grid : Fin (2 * M + 1) → ℝ := fun i => ((i.val : ℝ) - M) / (2 : ℝ) ^ k
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  refine ⟨k, 2 * M, grid, ?_, ?_, ?_⟩
  · -- Positive mesh preserves the order of integer offsets.
    intro i j hij
    dsimp [grid]
    apply (div_lt_div_iff_of_pos_right hp).2
    exact sub_lt_sub_right (by exact_mod_cast hij) _
  · -- Adjacent offsets differ by one mesh width.
    intro i
    dsimp [grid]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · intro z hz
    obtain ⟨a, b, ha, hb, ha₁, ha₂, hb₁, hb₂⟩ := hM z hz
    -- Shift each bounded integer numerator into the natural index range.
    have ha0 : 0 ≤ a + (M : ℤ) := by omega
    have hb0 : 0 ≤ b + (M : ℤ) := by omega
    have hai : ((a + (M : ℤ)).toNat : ℤ) = a + M := Int.toNat_of_nonneg ha0
    have hbi : ((b + (M : ℤ)).toNat : ℤ) = b + M := Int.toNat_of_nonneg hb0
    have hia : (a + (M : ℤ)).toNat < 2 * M + 1 := by omega
    have hib : (b + (M : ℤ)).toNat < 2 * M + 1 := by omega
    let i : Fin (2 * M + 1) := ⟨(a + M).toNat, hia⟩
    let j : Fin (2 * M + 1) := ⟨(b + M).toNat, hib⟩
    -- Strict time order transfers to numerator and index order.
    have hab : a < b := by
      have h := mul_lt_mul_of_pos_left z.property hp
      rw [ha, hb] at h
      exact_mod_cast h
    refine ⟨i, j, ?_, ?_, ?_⟩
    · change (a + (M : ℤ)).toNat < (b + (M : ℤ)).toNat
      omega
    · -- Undo the integer shift to recover the lower time.
      dsimp [grid, i]
      have hcast : (((a + (M : ℤ)).toNat : ℕ) : ℝ) = (a : ℝ) + M := by
        exact_mod_cast hai
      rw [hcast]
      apply (div_eq_iff (ne_of_gt hp)).2
      linarith only [ha]
    · -- Undo the same shift to recover the upper time.
      dsimp [grid, j]
      have hcast : (((b + (M : ℤ)).toNat : ℕ) : ℝ) = (b : ℝ) + M := by
        exact_mod_cast hbi
      rw [hcast]
      apply (div_eq_iff (ne_of_gt hp)).2
      linarith only [hb]

end PathLaws.DL
