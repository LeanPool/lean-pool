/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Single-band occupation energies

This is the occupation-number arithmetic of the Pass B zero-coupling energy
and gap formula. The identification with the antisymmetric oscillator spectrum
requires a separate analytic argument.
-/

@[expose] public section

open scoped BigOperators

namespace C187.Occupation

noncomputable section

/-- The longitudinal and transverse occupation numbers of one oscillator mode. -/
abbrev Orbital := ℕ × ℕ

/-- Sum of the longitudinal and transverse one-body energies. -/
def orbitalEnergy (wx wy : ℝ) (a : Orbital) : ℝ :=
  ((a.1 : ℝ) + 1 / 2) * wx + ((a.2 : ℝ) + 1 / 2) * wy

/-- The sum of the oscillator energies of the occupied orbitals. -/
def fillingEnergy (wx wy : ℝ) (s : Finset Orbital) : ℝ :=
  ∑ a ∈ s, orbitalEnergy wx wy a

/-- The inclusion of longitudinal levels with transverse level zero. -/
def longitudinal : ℕ ↪ Orbital :=
  ⟨fun j => (j, 0), fun _ _ h => congrArg Prod.fst h⟩

/-- Fill the first `n` longitudinal orbitals in the lowest transverse band. -/
def groundFilling (n : ℕ) : Finset Orbital := (Finset.range n).map longitudinal

theorem mem_groundFilling {n : ℕ} {a : Orbital} :
    a ∈ groundFilling n ↔ a.1 < n ∧ a.2 = 0 := by
  rcases a with ⟨j, q⟩
  rw [groundFilling, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, heq⟩
    change (i, 0) = (j, q) at heq
    cases heq
    exact ⟨Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩

@[simp]
theorem card_groundFilling (n : ℕ) : (groundFilling n).card = n := by
  simp [groundFilling]

/-- The cheaper promotion above the top occupied orbital. -/
def fillingGap (wx wy : ℝ) (n : ℕ) : ℝ :=
  min wx (wy - ((n - 1 : ℕ) : ℝ) * wx)

theorem fillingGap_pos {wx wy : ℝ} {n : ℕ} (hx : 0 < wx)
    (hy : ((n - 1 : ℕ) : ℝ) * wx < wy) : 0 < fillingGap wx wy n :=
  lt_min hx (sub_pos.mpr hy)

theorem ground_filling_energy (wx wy : ℝ) (n : ℕ) :
    fillingEnergy wx wy (groundFilling n) = wx * (n : ℝ)^2 / 2 + (n : ℝ) * wy / 2 := by
  unfold fillingEnergy groundFilling
  rw [Finset.sum_map]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change _ + orbitalEnergy wx wy (n, 0) = _
    simp only [orbitalEnergy, Nat.cast_succ, Nat.cast_zero, zero_add]
    ring

private theorem occupied_energy_le_top {wx wy : ℝ} {n : ℕ} {a : Orbital}
    (hx : 0 ≤ wx) (ha : a ∈ groundFilling n) :
    orbitalEnergy wx wy a ≤ orbitalEnergy wx wy (n - 1, 0) := by
  obtain ⟨hj, hq⟩ := mem_groundFilling.mp ha
  have hj' : (a.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show a.1 ≤ n - 1 by omega)
  unfold orbitalEnergy
  simp only [hq, Nat.cast_zero, zero_add]
  gcongr

private theorem outside_energy_ge_top_add_gap {wx wy : ℝ} {n : ℕ} {a : Orbital}
    (hn : 1 ≤ n) (hx : 0 ≤ wx) (hy : 0 ≤ wy) (ha : a ∉ groundFilling n) :
    orbitalEnergy wx wy (n - 1, 0) + fillingGap wx wy n ≤ orbitalEnergy wx wy a := by
  have hstep : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  by_cases hq : a.2 = 0
  · have hj : (n : ℝ) ≤ (a.1 : ℝ) := by
      exact_mod_cast (show n ≤ a.1 by
        by_contra! hj
        exact ha (mem_groundFilling.mpr ⟨hj, hq⟩))
    have hm := mul_le_mul_of_nonneg_right hj hx
    calc
      _ ≤ orbitalEnergy wx wy (n - 1, 0) + wx :=
        add_le_add (le_refl _) (min_le_left wx _)
      _ ≤ _ := by
        simp only [orbitalEnergy, hq, Nat.cast_zero, zero_add]
        linear_combination hm + wx * hstep
  · have hq' : (1 : ℝ) ≤ (a.2 : ℝ) := by
      exact_mod_cast (show 1 ≤ a.2 by omega)
    have hm := mul_le_mul_of_nonneg_right hq' hy
    have ha0 := mul_nonneg (show (0 : ℝ) ≤ (a.1 : ℝ) by positivity) hx
    calc
      _ ≤ orbitalEnergy wx wy (n - 1, 0) + (wy - ((n - 1 : ℕ) : ℝ) * wx) :=
        add_le_add (le_refl _) (min_le_right _ _)
      _ ≤ _ := by
        simp only [orbitalEnergy, Nat.cast_zero, zero_add]
        linear_combination hm + ha0

/-- Any different filling of equal cardinality costs at least the single-band gap. -/
theorem filling_energy_add_gap_le {wx wy : ℝ} {n : ℕ} {s : Finset Orbital}
    (hn : 2 ≤ n) (hx : 0 < wx) (hy : ((n - 1 : ℕ) : ℝ) * wx < wy)
    (hcard : s.card = n) (hne : s ≠ groundFilling n) :
    fillingEnergy wx wy (groundFilling n) + fillingGap wx wy n ≤ fillingEnergy wx wy s := by
  let b := groundFilling n
  let top := orbitalEnergy wx wy (n - 1, 0)
  let gap := fillingGap wx wy n
  have hgap : 0 < gap := fillingGap_pos hx hy
  have hy0 : 0 ≤ wy :=
    le_trans (mul_nonneg (by positivity) hx.le) hy.le
  have hcards : (s \ b).card = (b \ s).card :=
    Finset.card_sdiff_comm (hcard.trans (card_groundFilling n).symm)
  have hcount : (1 : ℝ) ≤ ((s \ b).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (s \ b).card from Finset.card_pos.mpr
      (Finset.sdiff_nonempty.mpr (fun h => hne (Finset.eq_of_subset_of_card_le h
        (by simp [hcard])))))
  have hhigh : ((s \ b).card : ℝ) * (top + gap) ≤ ∑ a ∈ s \ b, orbitalEnergy wx wy a := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := s \ b) (f := fun _ => top + gap)
        (g := orbitalEnergy wx wy) (fun _ ha => outside_energy_ge_top_add_gap
          (by omega) hx.le hy0 (Finset.mem_sdiff.mp ha).2))
  have hlow : (∑ a ∈ b \ s, orbitalEnergy wx wy a) ≤ ((b \ s).card : ℝ) * top := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := b \ s) (f := orbitalEnergy wx wy) (g := fun _ => top)
        (fun _ ha => occupied_energy_le_top hx.le (Finset.mem_sdiff.mp ha).1))
  have hscaled := mul_le_mul_of_nonneg_right hcount hgap.le
  change fillingEnergy wx wy b + gap ≤ fillingEnergy wx wy s
  unfold fillingEnergy
  rw [← Finset.sum_inter_add_sum_sdiff b s, ← Finset.sum_inter_add_sum_sdiff s b,
    Finset.inter_comm b s]
  rw [← hcards] at hlow
  nlinarith

theorem ground_filling_energy_le {wx wy : ℝ} {n : ℕ} {s : Finset Orbital}
    (hn : 2 ≤ n) (hx : 0 < wx) (hy : ((n - 1 : ℕ) : ℝ) * wx < wy)
    (hcard : s.card = n) :
    fillingEnergy wx wy (groundFilling n) ≤ fillingEnergy wx wy s := by
  by_cases heq : s = groundFilling n
  · rw [heq]
  · have hgap := fillingGap_pos hx hy
    have hsep := filling_energy_add_gap_le hn hx hy hcard heq
    linarith

/-- Promote the top member of the single band to an unoccupied orbital. -/
def replaceTop (n : ℕ) (a : Orbital) : Finset Orbital :=
  insert a ((groundFilling n).erase (n - 1, 0))

private theorem replace_top_spec {wx wy : ℝ} {n : ℕ} {a : Orbital}
    (hn : 1 ≤ n) (ha : a ∉ groundFilling n) :
    (replaceTop n a).card = n ∧ replaceTop n a ≠ groundFilling n ∧
      fillingEnergy wx wy (replaceTop n a) = fillingEnergy wx wy (groundFilling n) +
        (orbitalEnergy wx wy a - orbitalEnergy wx wy (n - 1, 0)) := by
  have ht : (n - 1, 0) ∈ groundFilling n := mem_groundFilling.mpr ⟨by omega, rfl⟩
  have hnew : a ∉ (groundFilling n).erase (n - 1, 0) :=
    fun h => ha (Finset.mem_of_mem_erase h)
  unfold replaceTop
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_of_mem ht, card_groundFilling]
    omega
  · intro heq
    apply ha
    rw [← heq]
    exact Finset.mem_insert_self _ _
  · unfold fillingEnergy
    rw [Finset.sum_insert hnew]
    have hsplit := Finset.sum_erase_add (groundFilling n) (orbitalEnergy wx wy) ht
    linarith

theorem longitudinal_promotion (wx wy : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (replaceTop n (n, 0)).card = n ∧ replaceTop n (n, 0) ≠ groundFilling n ∧
      fillingEnergy wx wy (replaceTop n (n, 0)) =
        fillingEnergy wx wy (groundFilling n) + wx := by
  have hnot : (n, 0) ∉ groundFilling n := fun h => (Nat.lt_irrefl n) (mem_groundFilling.mp h).1
  obtain ⟨hcard, hne, henergy⟩ := replace_top_spec (wx := wx) (wy := wy) (by omega) hnot
  refine ⟨hcard, hne, ?_⟩
  rw [henergy]
  have hstep : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  simp only [orbitalEnergy, Nat.cast_zero, zero_add]
  linear_combination -wx * hstep

theorem transverse_promotion (wx wy : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (replaceTop n (0, 1)).card = n ∧ replaceTop n (0, 1) ≠ groundFilling n ∧
      fillingEnergy wx wy (replaceTop n (0, 1)) =
        fillingEnergy wx wy (groundFilling n) + (wy - ((n - 1 : ℕ) : ℝ) * wx) := by
  have hnot : (0, 1) ∉ groundFilling n := fun h => Nat.one_ne_zero (mem_groundFilling.mp h).2
  obtain ⟨hcard, hne, henergy⟩ := replace_top_spec (wx := wx) (wy := wy) (by omega) hnot
  refine ⟨hcard, hne, ?_⟩
  rw [henergy]
  simp only [orbitalEnergy, Nat.cast_zero, Nat.cast_one, zero_add]
  ring

theorem filling_gap_attained (wx wy : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Finset Orbital, s.card = n ∧ s ≠ groundFilling n ∧
      fillingEnergy wx wy s = fillingEnergy wx wy (groundFilling n) + fillingGap wx wy n := by
  by_cases h : wx ≤ wy - ((n - 1 : ℕ) : ℝ) * wx
  · refine ⟨replaceTop n (n, 0), ?_⟩
    simpa [fillingGap, min_eq_left h] using longitudinal_promotion wx wy hn
  · refine ⟨replaceTop n (0, 1), ?_⟩
    simpa [fillingGap, min_eq_right (le_of_not_ge h)] using transverse_promotion wx wy hn

/-- The sum of the filling energies of the two species. -/
def sectorFillingEnergy (wx wy : ℝ) (s t : Finset Orbital) : ℝ :=
  fillingEnergy wx wy s + fillingEnergy wx wy t

theorem sector_ground_filling_energy (wx wy : ℝ) (N M : ℕ) :
    sectorFillingEnergy wx wy (groundFilling N) (groundFilling M) =
      wx * ((N : ℝ)^2 + (M : ℝ)^2) / 2 + ((N + M : ℕ) : ℝ) * wy / 2 := by
  simp only [sectorFillingEnergy, ground_filling_energy, Nat.cast_add]
  ring

private theorem top_index_mul_mono {wx : ℝ} (hx : 0 ≤ wx) {n m : ℕ} (h : n ≤ m) :
    ((n - 1 : ℕ) : ℝ) * wx ≤ ((m - 1 : ℕ) : ℝ) * wx := by
  apply mul_le_mul_of_nonneg_right _ hx
  exact_mod_cast Nat.sub_le_sub_right h 1

private theorem filling_gap_antitone {wx wy : ℝ} (hx : 0 ≤ wx) {n m : ℕ}
    (h : n ≤ m) : fillingGap wx wy m ≤ fillingGap wx wy n :=
  min_le_min le_rfl (sub_le_sub_left (top_index_mul_mono hx h) wy)

/-- The two-population sector's first non-ground occupation costs at least the
cheaper promotion for the larger population. -/
theorem sector_filling_energy_add_gap_le {wx wy : ℝ} {N M : ℕ}
    {s t : Finset Orbital} (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < wx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * wx < wy)
    (hs : s.card = N) (ht : t.card = M) (hne : s ≠ groundFilling N ∨ t ≠ groundFilling M) :
    sectorFillingEnergy wx wy (groundFilling N) (groundFilling M) +
      fillingGap wx wy (max N M) ≤ sectorFillingEnergy wx wy s t := by
  have hleft := le_max_left N M
  have hright := le_max_right N M
  have hyN := (top_index_mul_mono hx.le hleft).trans_lt hy
  have hyM := (top_index_mul_mono hx.le hright).trans_lt hy
  unfold sectorFillingEnergy
  rcases hne with hne | hne
  · linarith [filling_energy_add_gap_le hN hx hyN hs hne,
      ground_filling_energy_le hM hx hyM ht, filling_gap_antitone (wy := wy) hx.le hleft]
  · linarith [filling_energy_add_gap_le hM hx hyM ht hne,
      ground_filling_energy_le hN hx hyN hs, filling_gap_antitone (wy := wy) hx.le hright]

theorem sector_filling_gap_attained (wx wy : ℝ) {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ s t : Finset Orbital, s.card = N ∧ t.card = M ∧
      (s ≠ groundFilling N ∨ t ≠ groundFilling M) ∧
      sectorFillingEnergy wx wy s t = sectorFillingEnergy wx wy (groundFilling N)
        (groundFilling M) + fillingGap wx wy (max N M) := by
  rcases le_total N M with h | h
  · obtain ⟨t, ht, hne, he⟩ := filling_gap_attained wx wy hM
    refine ⟨groundFilling N, t, card_groundFilling N, ht, Or.inr hne, ?_⟩
    rw [max_eq_right h]
    unfold sectorFillingEnergy
    linarith
  · obtain ⟨s, hs, hne, he⟩ := filling_gap_attained wx wy hN
    refine ⟨s, groundFilling M, hs, card_groundFilling M, Or.inl hne, ?_⟩
    rw [max_eq_left h]
    unfold sectorFillingEnergy
    linarith

end

end C187.Occupation
