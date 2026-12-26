/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Counting signatures for a zero-length query

At length zero, one starting position contributes a pair of bounded depths. Count their
possible values before taking the product for the two positions.
-/

@[expose] public section

namespace MarkerExact

/-- The last level at which a marker one unit ahead is visible. -/
def rightBound (k s : ℕ) : ℕ := if k = 2 then s - 2 else s - 1

/-- The maximal visible power dividing a position, including a zero position. -/
def depth (k bound a : ℕ) : ℕ := Nat.findGreatest (fun j => k ^ j ∣ a) bound

/-- Divisibility at the start and at the next position, respectively. -/
def history (k s a : ℕ) : ℕ × ℕ :=
  (depth k (s - 1) a, depth k (rightBound k s) (a + 1))

/-- Collect one divisibility history for each starting position. -/
def pairHistory (k s : ℕ) (a : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (history k s a.1, history k s a.2)

/-- Proposed number of histories for one track at a positive exponent. -/
def singleCount (k s : ℕ) : ℕ :=
  if k = 2 then (if s ≤ 2 then s else 2 * s - 3) else 2 * s - 1

theorem depth_le (k bound a : ℕ) : depth k bound a ≤ bound :=
  Nat.findGreatest_le _

theorem depth_dvd (k bound a : ℕ) : k ^ depth k bound a ∣ a := by
  exact Nat.findGreatest_spec (P := fun j => k ^ j ∣ a) (Nat.zero_le bound) (by simp)

theorem le_depth_iff (k bound a j : ℕ) (hj : j ≤ bound) :
    j ≤ depth k bound a ↔ k ^ j ∣ a := by
  constructor
  · exact fun h => dvd_trans (Nat.pow_dvd_pow k h) (depth_dvd k bound a)
  · exact fun h => Nat.le_findGreatest hj h

theorem depth_zero (k bound : ℕ) : depth k bound 0 = bound :=
  le_antisymm (depth_le k bound 0)
    ((le_depth_iff k bound 0 bound le_rfl).2 (dvd_zero _))

private theorem depth_mono_tests (k bound a b : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ bound → k ^ j ∣ a → k ^ j ∣ b) :
    depth k bound a ≤ depth k bound b := by
  by_cases hz : depth k bound a = 0
  · rw [hz]
    exact Nat.zero_le _
  have hi := depth_le k bound a
  exact (le_depth_iff k bound b _ hi).2 (h _ (by omega) hi (depth_dvd k bound a))

theorem depth_eq_iff (k bound a b : ℕ) :
    depth k bound a = depth k bound b ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ bound → (k ^ j ∣ a ↔ k ^ j ∣ b) := by
  constructor
  · intro h j _ hj
    rw [← le_depth_iff k bound a j hj, ← le_depth_iff k bound b j hj, h]
  · intro h
    exact le_antisymm (depth_mono_tests _ _ _ _ (fun j hp hj => (h j hp hj).1))
      (depth_mono_tests _ _ _ _ (fun j hp hj => (h j hp hj).2))

theorem history_eq_iff (k s a b : ℕ) :
    history k s a = history k s b ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ s - 1 → (k ^ j ∣ a ↔ k ^ j ∣ b)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ rightBound k s →
        (k ^ j ∣ a + 1 ↔ k ^ j ∣ b + 1)) := by
  simp only [history, Prod.mk.injEq, depth_eq_iff]

theorem pairHistory_eq_iff (k s : ℕ) (a b : ℕ × ℕ) :
    pairHistory k s a = pairHistory k s b ↔
      history k s a.1 = history k s b.1 ∧ history k s a.2 = history k s b.2 := by
  simp only [pairHistory, Prod.mk.injEq]

theorem depth_power {k bound j : ℕ} (hk : 2 ≤ k) (hj : j ≤ bound) :
    depth k bound (k ^ j) = j := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨hj, fun _ => dvd_refl _, ?_⟩
  intro t ht _ h
  have le := Nat.le_of_dvd (Nat.pow_pos (show 0 < k by omega)) h
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right hk ht)) le

private theorem base_dvd_power (k : ℕ) {j : ℕ} (hj : 1 ≤ j) : k ∣ k ^ j := by
  simpa using Nat.pow_dvd_pow k hj

private theorem no_consecutive {k a : ℕ} (hk : 2 ≤ k) (h : k ∣ a) :
    ¬ k ∣ a + 1 := by
  intro h'
  have h1 := Nat.dvd_one.mp ((Nat.dvd_add_iff_right h).mpr h')
  omega

private theorem depth_of_not_dvd {k a : ℕ} (bound : ℕ) (h : ¬ k ∣ a) :
    depth k bound a = 0 := by
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro j hj _ hjd
  exact h (dvd_trans (base_dvd_power k hj) hjd)

private theorem base_dvd_of_depth {k bound a : ℕ} (h : 0 < depth k bound a) :
    k ∣ a :=
  dvd_trans (base_dvd_power k h) (depth_dvd k bound a)

private theorem positive_depth {k bound a : ℕ} (h : k ∣ a) (hb : 1 ≤ bound) :
    1 ≤ depth k bound a :=
  (le_depth_iff k bound a 1 hb).2 (by simpa using h)

/-- Binary parity excludes the origin precisely when both tests see level one. -/
def firstLower (k s : ℕ) : ℕ := if k = 2 ∧ 3 ≤ s then 1 else 0

/-- Candidate pairs of depths for a single start. -/
def historyValues (k s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (firstLower k s) (s - 1)).image fun i => (i, 0)) ∪
    ((Finset.Icc 1 (rightBound k s)).image fun i => (0, i))

theorem history_mem {k : ℕ} (hk : 2 ≤ k) (s a : ℕ) :
    history k s a ∈ historyValues k s := by
  rw [historyValues, Finset.mem_union]
  by_cases hz : depth k (rightBound k s) (a + 1) = 0
  · left
    refine Finset.mem_image.mpr ⟨depth k (s - 1) a, Finset.mem_Icc.mpr
      ⟨?_, depth_le _ _ _⟩, by simp [history, hz]⟩
    unfold firstLower
    split
    · next h =>
      obtain ⟨rfl, hs⟩ := h
      have ht : 1 ≤ rightBound 2 s := by simp [rightBound]; omega
      have hn : ¬ 2 ∣ a + 1 := by
        intro h'
        have := positive_depth h' ht
        omega
      exact positive_depth (show 2 ∣ a by omega) (by omega)
    · exact Nat.zero_le _
  · right
    have hd := base_dvd_of_depth (Nat.pos_of_ne_zero hz)
    have h0 : depth k (s - 1) a = 0 :=
      depth_of_not_dvd _ (fun h => no_consecutive hk h hd)
    exact Finset.mem_image.mpr ⟨depth k (rightBound k s) (a + 1),
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, depth_le _ _ _⟩,
      by simp [history, h0]⟩

theorem history_on_power {k s i : ℕ} (hk : 2 ≤ k)
    (lo : firstLower k s ≤ i) (hi : i ≤ s - 1) :
    history k s (k ^ i) = (i, 0) := by
  have hz : depth k (rightBound k s) (k ^ i + 1) = 0 := by
    by_cases h : i = 0
    · subst i
      by_cases h2 : k = 2
      · have small : s ≤ 2 := by
          unfold firstLower at lo
          split at lo <;> omega
        have hbound : rightBound k s = 0 := by simp [rightBound, h2]; omega
        rw [hbound]
        rfl
      · apply depth_of_not_dvd
        intro hd
        have le := Nat.le_of_dvd (show 0 < k ^ 0 + 1 by simp) hd
        rw [Nat.pow_zero] at le
        omega
    · exact depth_of_not_dvd _ (no_consecutive hk (base_dvd_power k (by omega)))
  simp only [history, depth_power hk hi, hz]

theorem history_before_power {k s i : ℕ} (hk : 2 ≤ k)
    (lo : 1 ≤ i) (hi : i ≤ rightBound k s) :
    history k s (k ^ i - 1) = (0, i) := by
  have hp : 1 ≤ k ^ i := Nat.pow_pos (by omega)
  have succ : k ^ i - 1 + 1 = k ^ i := Nat.sub_add_cancel hp
  have hd : k ∣ k ^ i - 1 + 1 := by rw [succ]; exact base_dvd_power _ lo
  have hz : depth k (s - 1) (k ^ i - 1) = 0 :=
    depth_of_not_dvd _ (fun h => no_consecutive hk h hd)
  simp only [history, hz, succ, depth_power hk hi]

theorem history_range {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    Set.range (history k s) = (historyValues k s : Set (ℕ × ℕ)) := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨a, rfl⟩
    exact history_mem hk s a
  · intro hv
    change v ∈ historyValues k s at hv
    rw [historyValues, Finset.mem_union] at hv
    rcases hv with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
      exact ⟨k ^ i, history_on_power hk h₁ h₂⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
      exact ⟨k ^ i - 1, history_before_power hk h₁ h₂⟩

theorem historyValues_card (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (historyValues k s).card = singleCount k s := by
  have disj : Disjoint
      ((Finset.Icc (firstLower k s) (s - 1)).image fun i => ((i, 0) : ℕ × ℕ))
      ((Finset.Icc 1 (rightBound k s)).image fun i => ((0, i) : ℕ × ℕ)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp hw
    have hz : j = 0 := congrArg Prod.snd h
    have := (Finset.mem_Icc.mp hj).1
    omega
  have inj₁ : Function.Injective (fun i : ℕ => ((i, 0) : ℕ × ℕ)) :=
    fun _ _ h => congrArg Prod.fst h
  have inj₂ : Function.Injective (fun i : ℕ => ((0, i) : ℕ × ℕ)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [historyValues, Finset.card_union_of_disjoint disj,
    Finset.card_image_of_injective _ inj₁, Finset.card_image_of_injective _ inj₂,
    Nat.card_Icc, Nat.card_Icc]
  unfold singleCount firstLower rightBound
  split_ifs <;> omega

theorem history_card {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Nat.card (Set.range (history k s)) = singleCount k s := by
  rw [history_range hk]
  change Nat.card ↥(historyValues k s) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, historyValues_card k hs]

theorem pairHistory_range (k s : ℕ) :
    Set.range (pairHistory k s) =
      Set.range (history k s) ×ˢ Set.range (history k s) := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem pairHistory_card {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Nat.card (Set.range (pairHistory k s)) = (singleCount k s) ^ 2 := by
  rw [pairHistory_range, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod,
    history_card hk hs, pow_two]

end MarkerExact
