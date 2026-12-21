/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Sturmian energy — Core definitions

Objects in this module:
- `Admissible s r A`: finite subset of `{0, ..., s - 1}` of cardinality `r`.
- `H p A`: geometric pair energy `∑ i ∈ A, ∑ j ∈ A with i < j, 1 / p ^ (j - i)`.
- `R s A`: reflection `{s - 1 - i | i ∈ A}`.
- `AStar s r`: `{ (i * s) / (r - 1) | i < r - 1 } ∪ { s - 1 }`.
-/

@[expose] public section

namespace SturmianEnergy

/-- An admissible subset of `{0, ..., s - 1}` of cardinality `r`. -/
def Admissible (s r : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range s ∧ A.card = r

/-- The geometric energy `H(p, A) = ∑_{i ∈ A} ∑_{j ∈ A, i < j} 1 / p^(j - i)`. -/
noncomputable def H (p : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A with i < j, (1 : ℝ) / p ^ (j - i)

/-- Reflection of a subset of `{0, ..., s - 1}`: `R_s(A) = {s - 1 - i | i ∈ A}`. -/
def R (s : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.image (fun i => s - 1 - i)

/-- The canonical optimizer candidate `A*(s, r) = { ⌊i * s / (r - 1)⌋ | i < r - 1 } ∪ { s - 1 }`. -/
def AStar (s r : ℕ) : Finset ℕ :=
  ((Finset.range (r - 1)).image (fun i => i * s / (r - 1))) ∪ {s - 1}

lemma mem_R_iff {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) {x : ℕ} :
    x ∈ R s A ↔ x < s ∧ s - 1 - x ∈ A := by
  simp only [R, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have his : i < s := Finset.mem_range.mp (hA hi)
    refine ⟨by omega, ?_⟩
    have heq : s - 1 - (s - 1 - i) = i := by omega
    rw [heq]
    exact hi
  · rintro ⟨hxs, hmem⟩
    refine ⟨s - 1 - x, hmem, by omega⟩

lemma R_subset_range {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    R s A ⊆ Finset.range s := by
  intro x hx
  rw [Finset.mem_range]
  exact ((mem_R_iff hA).mp hx).1

lemma R_card {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    (R s A).card = A.card := by
  unfold R
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxs : x < s := Finset.mem_range.mp (hA hx)
  have hys : y < s := Finset.mem_range.mp (hA hy)
  dsimp only at hxy
  omega

lemma R_admissible {s r : ℕ} {A : Finset ℕ} (hA : Admissible s r A) :
    Admissible s r (R s A) :=
  ⟨R_subset_range hA.1, by rw [R_card hA.1, hA.2]⟩

lemma R_involutive {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    R s (R s A) = A := by
  ext x
  rw [mem_R_iff (R_subset_range hA), mem_R_iff hA]
  constructor
  · rintro ⟨hxs, _, hmem⟩
    have heq : s - 1 - (s - 1 - x) = x := by omega
    rwa [heq] at hmem
  · intro hx
    have hxs : x < s := Finset.mem_range.mp (hA hx)
    refine ⟨hxs, by omega, ?_⟩
    have heq : s - 1 - (s - 1 - x) = x := by omega
    rwa [heq]

lemma R_inj {s : ℕ} {A B : Finset ℕ} (hA : A ⊆ Finset.range s) (hB : B ⊆ Finset.range s)
    (h : R s A = R s B) : A = B := by
  rw [← R_involutive hA, ← R_involutive hB, h]

/-- Reflection invariance of the geometric energy: `H(p, R_s(A)) = H(p, A)`. -/
theorem H_R (p : ℝ) {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    H p (R s A) = H p A := by
  unfold H
  -- Rewrite double sum over `i ∈ R s A` and `j ∈ R s A` with `i < j`
  have hsum :
      ∑ i ∈ R s A, ∑ j ∈ R s A with i < j, (1 : ℝ) / p ^ (j - i) =
      ∑ j ∈ A, ∑ i ∈ A with i < j, (1 : ℝ) / p ^ (j - i) := by
    rw [R, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjs : j < s := Finset.mem_range.mp (hA hj)
      have hfilt :
          (A.image (fun i => s - 1 - i)).filter (fun k => s - 1 - j < k) =
          (A.filter (fun i => i < j)).image (fun i => s - 1 - i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hlt⟩
          have his : i < s := Finset.mem_range.mp (hA hi)
          exact ⟨i, ⟨hi, by omega⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hij⟩, rfl⟩
          have his : i < s := Finset.mem_range.mp (hA hi)
          exact ⟨⟨i, hi, rfl⟩, by omega⟩
      rw [hfilt, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i hi
        have his : i < s := Finset.mem_range.mp (hA (Finset.mem_filter.mp hi).1)
        have hij : i < j := (Finset.mem_filter.mp hi).2
        have hdiff : s - 1 - i - (s - 1 - j) = j - i := by omega
        rw [hdiff]
      · intro x hx y hy hxy
        have hxs : x < s := Finset.mem_range.mp (hA (Finset.mem_filter.mp hx).1)
        have hys : y < s := Finset.mem_range.mp (hA (Finset.mem_filter.mp hy).1)
        dsimp only at hxy
        omega
    · intro x hx y hy hxy
      have hxs : x < s := Finset.mem_range.mp (hA hx)
      have hys : y < s := Finset.mem_range.mp (hA hy)
      dsimp only at hxy
      omega
  rw [hsum]
  -- Swap the order of summation in the double sum over pairs `i < j`
  have hswap :
      ∑ j ∈ A, ∑ i ∈ A with i < j, (1 : ℝ) / p ^ (j - i) =
      ∑ j ∈ A, ∑ i ∈ A, if i < j then (1 : ℝ) / p ^ (j - i) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_filter]
  have hswap2 :
      ∑ i ∈ A, ∑ j ∈ A with i < j, (1 : ℝ) / p ^ (j - i) =
      ∑ i ∈ A, ∑ j ∈ A, if i < j then (1 : ℝ) / p ^ (j - i) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
  rw [hswap, hswap2, Finset.sum_comm]

/-- Helper: `i ↦ i * s / (r - 1)` is strictly increasing on `ℕ` when `2 ≤ r ≤ s`. -/
lemma floor_map_strictMono {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    StrictMono (fun i => i * s / (r - 1)) := by
  intro i j hij
  have hm : 0 < r - 1 := by omega
  have hms : r - 1 ≤ s := by omega
  have hle : i * s + (r - 1) ≤ j * s := by
    have : (i + 1) * s ≤ j * s := Nat.mul_le_mul_right s hij
    nlinarith
  have h1 : i * s / (r - 1) + 1 = (i * s + (r - 1)) / (r - 1) := by
    rw [Nat.add_div_right _ hm]
  have h2 : (i * s + (r - 1)) / (r - 1) ≤ j * s / (r - 1) :=
    Nat.div_le_div_right hle
  change i * s / (r - 1) < j * s / (r - 1)
  omega

/-- Every element `i * s / (r - 1)` for `i < r - 1` is strictly less than `s - 1`. -/
lemma floor_map_lt_pred {s r i : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (hi : i < r - 1) :
    i * s / (r - 1) < s - 1 := by
  have hm : 0 < r - 1 := by omega
  rw [Nat.div_lt_iff_lt_mul hm]
  have hi_le : i ≤ r - 2 := by omega
  have h1 : i * s ≤ (r - 2) * s := Nat.mul_le_mul_right s hi_le
  have h2 : (r - 2) * s < (s - 1) * (r - 1) := by
    have hmul1 : (r - 2) * s + s = (r - 1) * s := by
      have : r - 2 + 1 = r - 1 := by omega
      calc (r - 2) * s + s = (r - 2 + 1) * s := by ring
        _ = (r - 1) * s := by rw [this]
    have hmul2 : (s - 1) * (r - 1) + (r - 1) = (r - 1) * s := by
      have : s - 1 + 1 = s := by omega
      calc (s - 1) * (r - 1) + (r - 1) = (r - 1) * (s - 1 + 1) := by ring
        _ = (r - 1) * s := by rw [this]
    omega
  exact lt_of_le_of_lt h1 h2

/-- `A*(s, r)` is admissible whenever `2 ≤ r ≤ s`. -/
theorem AStar_admissible {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    Admissible s r (AStar s r) := by
  constructor
  · intro x hx
    rw [Finset.mem_range]
    simp only [AStar, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton] at hx
    rcases hx with ⟨i, hi, rfl⟩ | rfl
    · have := floor_map_lt_pred hr hrs hi
      omega
    · omega
  · unfold AStar
    have hdisj : Disjoint ((Finset.range (r - 1)).image (fun i => i * s / (r - 1))) {s - 1} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, hi, heq⟩
      have hlt := floor_map_lt_pred hr hrs (Finset.mem_range.mp hi)
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    rw [Finset.card_image_of_injective _ (floor_map_strictMono hr hrs).injective]
    rw [Finset.card_range]
    omega

/-- Explicit membership characterization of `A*(s, r)` for `j < s - 1`. -/
lemma mem_AStar_iff_lt {s r j : ℕ} (hj : j < s - 1) :
    j ∈ AStar s r ↔ ∃ i < r - 1, i * s / (r - 1) = j := by
  simp only [AStar, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro (h | rfl)
    · exact h
    · omega
  · intro h
    exact Or.inl h

lemma mem_AStar_zero {s r : ℕ} (hr : 2 ≤ r) : 0 ∈ AStar s r := by
  simp only [AStar, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  left
  exact ⟨0, by omega, by simp⟩

lemma mem_AStar_last {s r : ℕ} : s - 1 ∈ AStar s r := by
  simp [AStar]

/-- Helper for ceiling prefix counts: `j = i * s / m` for some `i < m` iff
`((j + 1) * m + s - 1) / s > (j * m + s - 1) / s`. -/
lemma exists_floor_eq_iff_ceil_jump {s m j : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hj : j < s) :
    (∃ i < m, i * s / m = j) ↔ (j * m + s - 1) / s < ((j + 1) * m + s - 1) / s := by
  have hs : 0 < s := by omega
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨i, hi, rfl⟩
    set q := i * s / m
    have hq1 : q * m ≤ i * s := Nat.div_mul_le_self (i * s) m
    have hq2 : i * s < (q + 1) * m := by
      have h := Nat.lt_div_mul_add (a := i * s) hm0
      have hmul : (q + 1) * m = q * m + m := by ring
      rw [hmul]
      exact h
    have hleft : (q * m + s - 1) / s ≤ i := by
      rw [Nat.div_le_iff_le_mul_add_pred hs]
      have hcomm : s * i = i * s := Nat.mul_comm s i
      omega
    have hright : i + 1 ≤ ((q + 1) * m + s - 1) / s := by
      rw [Nat.le_div_iff_mul_le hs]
      have : (i + 1) * s = i * s + s := by ring
      omega
    omega
  · intro hlt
    set i := (j * m + s - 1) / s
    have hup : ((j + 1) * m + s - 1) / s ≤ m := by
      rw [Nat.div_le_iff_le_mul_add_pred hs]
      have h1 : j + 1 ≤ s := by omega
      have h2 : (j + 1) * m ≤ s * m := Nat.mul_le_mul_right m h1
      omega
    have hi_lt : i < m := by omega
    refine ⟨i, hi_lt, ?_⟩
    have h1 : i * s ≤ j * m + s - 1 := Nat.div_mul_le_self _ s
    have h2 : j * m + s - 1 < (i + 1) * s := by
      have h := Nat.lt_div_mul_add (a := j * m + s - 1) hs
      have hmul : (i + 1) * s = i * s + s := by ring
      rw [hmul]
      exact h
    have h3 : (i + 1) * s ≤ (j + 1) * m + s - 1 := by
      have hi1 : i + 1 ≤ ((j + 1) * m + s - 1) / s := by omega
      exact (Nat.le_div_iff_mul_le hs).mp hi1
    have hlo : j * m ≤ i * s := by
      have : (i + 1) * s = i * s + s := by ring
      omega
    have hhi : i * s < (j + 1) * m := by
      have : (i + 1) * s = i * s + s := by ring
      have : (j + 1) * m = j * m + m := by ring
      omega
    have hge : j ≤ i * s / m := (Nat.le_div_iff_mul_le hm0).mpr hlo
    have hltj : i * s / m < j + 1 := (Nat.div_lt_iff_lt_mul hm0).mpr hhi
    omega

/-- Uniqueness criterion (arithmetic core of T2):
`A*(s, r) = R_s(A*(s, r)) ↔ Nat.gcd s (r - 1) = 1`. -/
theorem AStar_eq_R_iff {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    AStar s r = R s (AStar s r) ↔ Nat.gcd s (r - 1) = 1 := by
  set m := r - 1 with hm_def
  have hm : 1 ≤ m := by omega
  have hm_lt_s : m < s := by omega
  have hAs_sub : AStar s r ⊆ Finset.range s := (AStar_admissible hr hrs).1
  constructor
  · intro heq
    by_contra hgcd
    set d := Nat.gcd s m
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right s (by omega)
    have hd_gt : 1 < d := by omega
    have hdm : d ∣ m := Nat.gcd_dvd_right s m
    have hds : d ∣ s := Nat.gcd_dvd_left s m
    set i := m / d
    have hi_pos : 1 ≤ i := by
      have : d ≤ m := Nat.le_of_dvd (by omega) hdm
      exact Nat.div_pos this hd_pos
    have hi_lt : i < m := Nat.div_lt_self (by omega) hd_gt
    have him : i * d = m := Nat.div_mul_cancel hdm
    set x := i * s / m
    have hx_mem : x ∈ AStar s r := by
      rw [mem_AStar_iff_lt (floor_map_lt_pred hr hrs hi_lt)]
      exact ⟨i, hi_lt, rfl⟩
    have hx_R : x ∈ R s (AStar s r) := by rwa [← heq]
    have hrx_mem : s - 1 - x ∈ AStar s r := ((mem_R_iff hAs_sub).mp hx_R).2
    rcases hds with ⟨s', hs'⟩
    have hmul : i * s = m * s' := by
      calc i * s = i * (d * s') := by rw [hs']
        _ = (i * d) * s' := by ring
        _ = m * s' := by rw [him]
    have hx_eq : x = s' := by
      change i * s / m = s'
      rw [hmul, Nat.mul_div_right s' (by omega)]
    have hs'_pos : 1 ≤ s' := by
      by_contra h0
      have : s' = 0 := by omega
      rw [this, mul_zero] at hs'
      omega
    have hs'_lt_s : s' < s := by
      rw [hs']
      exact lt_mul_of_one_lt_left (by omega) hd_gt
    have hrx_lt : s - 1 - x < s - 1 := by omega
    rw [mem_AStar_iff_lt hrx_lt] at hrx_mem
    rcases hrx_mem with ⟨j, hj, hjeq⟩
    have hjeq' : j * s / m = s - 1 - s' := by
      rw [← hx_eq]
      exact hjeq
    have hjs_lt : j * s < (s - s') * m := by
      have h1 := Nat.lt_div_mul_add (a := j * s) (show 0 < m by omega)
      have h2 : j * s / m * m + m = (j * s / m + 1) * m := by ring
      have h3 : j * s / m + 1 = s - s' := by omega
      rw [h2, h3] at h1
      exact h1
    have hmi_eq : (m - i) * s = (s - s') * m := by
      zify [show i ≤ m by omega, show s' ≤ s by omega]
      have hmul_z : (i : ℤ) * (s : ℤ) = (m : ℤ) * (s' : ℤ) := by exact_mod_cast hmul
      linarith
    have hj_lt_mi : j < m - i := by
      by_contra hge
      have : (m - i) * s ≤ j * s := Nat.mul_le_mul_right s (by omega)
      omega
    have hjs_ge : (s - 1 - s') * m ≤ j * s := by
      rw [← hjeq']
      exact Nat.div_mul_le_self (j * s) m
    have hj_le : j ≤ m - i - 1 := by omega
    have hjs_ub : j * s ≤ (m - i - 1) * s := Nat.mul_le_mul_right s hj_le
    have hmi1 : (m - i - 1) * s + s = (m - i) * s := by
      have hsub : m - i - 1 + 1 = m - i := by omega
      calc (m - i - 1) * s + s = (m - i - 1 + 1) * s := by ring
        _ = (m - i) * s := by rw [hsub]
    have hss1 : (s - 1 - s') * m + m = (s - s') * m := by
      have hsub : s - 1 - s' + 1 = s - s' := by omega
      calc (s - 1 - s') * m + m = (s - 1 - s' + 1) * m := by ring
        _ = (s - s') * m := by rw [hsub]
    omega
  · intro hgcd
    ext x
    rw [mem_R_iff hAs_sub]
    constructor
    · intro hx
      have hxs : x < s := Finset.mem_range.mp (hAs_sub hx)
      refine ⟨hxs, ?_⟩
      by_cases hx0 : x = 0
      · subst hx0
        have : s - 1 - 0 = s - 1 := by omega
        rw [this]
        exact mem_AStar_last
      by_cases hxl : x = s - 1
      · subst hxl
        have : s - 1 - (s - 1) = 0 := by omega
        rw [this]
        exact mem_AStar_zero hr
      have hx_lt : x < s - 1 := by omega
      have hrx_lt : s - 1 - x < s - 1 := by omega
      rw [mem_AStar_iff_lt hx_lt] at hx
      rcases hx with ⟨i, hi, hieq⟩
      have hi_pos : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        subst this
        simp at hieq
        omega
      rw [mem_AStar_iff_lt hrx_lt]
      refine ⟨m - i, by omega, ?_⟩
      have hndvd : ¬ (m ∣ i * s) := by
        intro hdvd
        have hcop : Nat.Coprime m s := by
          rw [Nat.coprime_comm]
          exact hgcd
        have him : m ∣ i := hcop.dvd_of_dvd_mul_right hdvd
        have := Nat.le_of_dvd (by omega) him
        omega
      have hrem_pos : 0 < i * s % m := by
        by_contra h0
        exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
      have hdiv_mod := Nat.div_add_mod (i * s) m
      have hmod_lt : i * s % m < m := Nat.mod_lt _ (by omega)
      have hieq' : i * s / m = x := hieq
      rw [hieq'] at hdiv_mod
      have hlo : (s - 1 - x) * m ≤ (m - i) * s := by
        zify [show i ≤ m by omega, show x + 1 ≤ s by omega, show 1 ≤ s by omega,
          show x ≤ s - 1 by omega] at hdiv_mod hmod_lt ⊢
        nlinarith
      have hhi : (m - i) * s < (s - 1 - x + 1) * m := by
        zify [show i ≤ m by omega, show x + 1 ≤ s by omega, show 1 ≤ s by omega,
          show x ≤ s - 1 by omega] at hdiv_mod hrem_pos ⊢
        nlinarith
      have hge : s - 1 - x ≤ (m - i) * s / m := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
      have hlt : (m - i) * s / m < s - 1 - x + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
      change (m - i) * s / m = s - 1 - x
      omega
    · rintro ⟨hxs, hmem⟩
      by_cases hx0 : x = 0
      · subst hx0; exact mem_AStar_zero hr
      by_cases hxl : x = s - 1
      · subst hxl; exact mem_AStar_last
      have hx_lt : x < s - 1 := by omega
      have hrx_lt : s - 1 - x < s - 1 := by omega
      rw [mem_AStar_iff_lt hrx_lt] at hmem
      rcases hmem with ⟨j, hj, hjeq⟩
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        subst this
        simp at hjeq
        omega
      rw [mem_AStar_iff_lt hx_lt]
      refine ⟨m - j, by omega, ?_⟩
      have hndvd : ¬ (m ∣ j * s) := by
        intro hdvd
        have hcop : Nat.Coprime m s := by
          rw [Nat.coprime_comm]
          exact hgcd
        have hjm : m ∣ j := hcop.dvd_of_dvd_mul_right hdvd
        have := Nat.le_of_dvd (by omega) hjm
        omega
      have hrem_pos : 0 < j * s % m := by
        by_contra h0
        exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
      have hdiv_mod := Nat.div_add_mod (j * s) m
      have hmod_lt : j * s % m < m := Nat.mod_lt _ (by omega)
      have hjeq' : j * s / m = s - 1 - x := hjeq
      rw [hjeq'] at hdiv_mod
      have hlo : x * m ≤ (m - j) * s := by
        zify [show j ≤ m by omega, show x + 1 ≤ s by omega, show 1 ≤ s by omega,
          show x ≤ s - 1 by omega] at hdiv_mod hmod_lt ⊢
        nlinarith
      have hhi : (m - j) * s < (x + 1) * m := by
        zify [show j ≤ m by omega, show x + 1 ≤ s by omega, show 1 ≤ s by omega,
          show x ≤ s - 1 by omega] at hdiv_mod hrem_pos ⊢
        nlinarith
      have hge : x ≤ (m - j) * s / m := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
      have hlt : (m - j) * s / m < x + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
      change (m - j) * s / m = x
      omega

end SturmianEnergy
