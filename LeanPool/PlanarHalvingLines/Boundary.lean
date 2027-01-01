/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-! # Dyadic grids and their boundary neighborhoods -/

@[expose] public section

namespace Halving
namespace Boundary

open MeasureTheory Set

variable {k : ℕ}

/-- The cell index given by `⌊(z c - ω c) * 2 ^ j⌋`. -/
noncomputable def cellIdx (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) (c : Fin k) : ℤ :=
  ⌊(z c - ω c) * 2 ^ j⌋

/-- The cell given by `{y | ∀ c, cellIdx ω j y c = cellIdx ω j z c}`. -/
def cell (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {y | ∀ c, cellIdx ω j y c = cellIdx ω j z c}

/-- The lo given by `ω c + cellIdx ω j z c / 2 ^ j`. -/
noncomputable def lo (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) (c : Fin k) : ℝ :=
  ω c + cellIdx ω j z c / 2 ^ j

/-- The existence condition `∃ c, z c - lo ω i z c ≤ r ∨ lo ω i z c + 1 / 2 ^ i - z c ≤ r`. -/
def NearCellBdry (ω : Fin k → ℝ) (i : ℕ) (z : Fin k → ℝ) (r : ℝ) : Prop :=
  ∃ c, z c - lo ω i z c ≤ r ∨ lo ω i z c + 1 / 2 ^ i - z c ≤ r

/--
The near bdry given by `NearCellBdry ω j z (κ / 2 ^ j) ∨ NearCellBdry ω (j + 1) z (κ / 2 ^
j)`.
-/
def NearBdry (κ : ℝ) (ω : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) : Prop :=
  NearCellBdry ω j z (κ / 2 ^ j) ∨ NearCellBdry ω (j + 1) z (κ / 2 ^ j)

/-- The existence condition `∃ c : Fin k, ∃ n : ℤ, |z c - (ω c + n / 2 ^ j)| ≤ r`. -/
def NearGrid (ω z : Fin k → ℝ) (j : ℕ) (r : ℝ) : Prop :=
  ∃ c : Fin k, ∃ n : ℤ, |z c - (ω c + n / 2 ^ j)| ≤ r
/-- The box given by `{y | ∀ c, |y c - z c| ≤ r}`. -/
def box (z : Fin k → ℝ) (r : ℝ) : Set (Fin k → ℝ) := {y | ∀ c, |y c - z c| ≤ r}

open Classical in
/-- The numerical trunc info used in the boundary estimate. -/
noncomputable def truncInfo (σ : Set (Fin k → ℝ) → ℝ) (C D : ℝ) (ω z : Fin k → ℝ) (j : ℕ) : ℝ :=
  if σ (cell ω (j + 1) z) = 0 then C * D
  else min (Real.logb 2 (σ (cell ω j z) / σ (cell ω (j + 1) z))) (C * D)

open Classical in
/--
The counted trunc given by `if (2 : ℝ) ^ (-D) ≤ σ (cell ω j z) ∧ NearBdry κ ω j z then
truncInfo σ C D ω z j else 0`.
-/
noncomputable def countedTrunc (σ : Set (Fin k → ℝ) → ℝ) (C D κ : ℝ) (ω z : Fin k → ℝ)
    (j : ℕ) : ℝ :=
  if (2 : ℝ) ^ (-D) ≤ σ (cell ω j z) ∧ NearBdry κ ω j z then truncInfo σ C D ω z j else 0

open Classical in
/--
The counted full given by `if NearBdry κ ω j z then Real.logb 2 (σ (cell ω j z) / σ (cell ω
(j + 1) z)) else 0`.
-/
noncomputable def countedFull (σ : Set (Fin k → ℝ) → ℝ) (κ : ℝ) (ω z : Fin k → ℝ) (j : ℕ) : ℝ :=
  if NearBdry κ ω j z then Real.logb 2 (σ (cell ω j z) / σ (cell ω (j + 1) z)) else 0

lemma lo_le_and_lt (ω z : Fin k → ℝ) (j : ℕ) (c : Fin k) :
    lo ω j z c ≤ z c ∧ z c < lo ω j z c + 1 / 2 ^ j := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h1 := Int.floor_le ((z c - ω c) * 2 ^ j)
  have h2 := Int.lt_floor_add_one ((z c - ω c) * 2 ^ j)
  unfold lo cellIdx
  constructor
  · have : (⌊(z c - ω c) * 2 ^ j⌋ : ℝ) / 2 ^ j ≤ z c - ω c := by
      rw [div_le_iff₀ hp]; exact h1
    linarith
  · have : z c - ω c < ((⌊(z c - ω c) * 2 ^ j⌋ : ℝ) + 1) / 2 ^ j := by
      rw [lt_div_iff₀ hp]; exact h2
    rw [add_div] at this
    linarith

lemma mem_cell_self (ω z : Fin k → ℝ) (j : ℕ) : z ∈ cell ω j z := fun _ => rfl
lemma box_mono (z : Fin k → ℝ) {r r' : ℝ} (h : r ≤ r') : box z r ⊆ box z r' :=
  fun _ hy c => (hy c).trans h

lemma cell_subset_box (ω z : Fin k → ℝ) (j : ℕ) : cell ω j z ⊆ box z (1 / 2 ^ j) := by
  intro y hy c
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hyc := hy c
  unfold cellIdx at hyc
  have h1 := Int.floor_le ((y c - ω c) * 2 ^ j)
  have h2 := Int.lt_floor_add_one ((y c - ω c) * 2 ^ j)
  have h3 := Int.floor_le ((z c - ω c) * 2 ^ j)
  have h4 := Int.lt_floor_add_one ((z c - ω c) * 2 ^ j)
  rw [hyc] at h1 h2
  have e : (y c - z c) * 2 ^ j = (y c - ω c) * 2 ^ j - (z c - ω c) * 2 ^ j := by ring
  have h5 : |(y c - z c) * 2 ^ j| < 1 := by
    rw [abs_lt, e]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hp] at h5
  rw [le_div_iff₀ hp]; exact h5.le

lemma box_subset_cell {ω z : Fin k → ℝ} {j : ℕ} {ρ : ℝ}
    (h : ∀ c (n : ℤ), ρ < |z c - (ω c + n / 2 ^ j)|) : box z ρ ⊆ cell ω j z := by
  intro y hy c
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z j c
  have hlo' : lo ω j z c = ω c + (cellIdx ω j z c : ℝ) / 2 ^ j := rfl
  have e1 := h c (cellIdx ω j z c)
  have e2 := h c (cellIdx ω j z c + 1)
  rw [← hlo', abs_of_nonneg (by linarith)] at e1
  have e3 : ω c + ((cellIdx ω j z c + 1 : ℤ) : ℝ) / 2 ^ j = lo ω j z c + 1 / 2 ^ j := by
    rw [hlo']; push_cast; ring
  rw [e3, abs_of_neg (by linarith)] at e2
  have hyc := hy c
  rw [abs_le] at hyc
  have hy1 : ω c + (cellIdx ω j z c : ℝ) / 2 ^ j < y c := by rw [← hlo']; linarith [hyc.1]
  have hy2 : y c < ω c + (cellIdx ω j z c : ℝ) / 2 ^ j + 1 / 2 ^ j := by
    rw [← hlo']; linarith [hyc.2]
  change ⌊(y c - ω c) * 2 ^ j⌋ = cellIdx ω j z c
  rw [Int.floor_eq_iff]
  constructor
  · have : (cellIdx ω j z c : ℝ) / 2 ^ j ≤ y c - ω c := by linarith
    rwa [div_le_iff₀ hp] at this
  · have : y c - ω c < ((cellIdx ω j z c : ℝ) + 1) / 2 ^ j := by rw [add_div]; linarith
    rwa [lt_div_iff₀ hp] at this

lemma nearGrid_of_nearBdry {κ : ℝ} {ω z : Fin k → ℝ} {j : ℕ} (h : NearBdry κ ω j z) :
    NearGrid ω z (j + 1) (κ / 2 ^ j) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z j c
    have hlo' : lo ω j z c = ω c + (cellIdx ω j z c : ℝ) / 2 ^ j := rfl
    rcases hc with hc | hc
    · refine ⟨c, 2 * cellIdx ω j z c, ?_⟩
      have e : ω c + ((2 * cellIdx ω j z c : ℤ) : ℝ) / 2 ^ (j + 1) = lo ω j z c := by
        rw [hlo', pow_succ]; push_cast; field_simp
      rw [e, abs_of_nonneg (by linarith)]; exact hc
    · refine ⟨c, 2 * cellIdx ω j z c + 2, ?_⟩
      have e : ω c + ((2 * cellIdx ω j z c + 2 : ℤ) : ℝ) / 2 ^ (j + 1) =
          lo ω j z c + 1 / 2 ^ j := by
        rw [hlo', pow_succ]; push_cast; field_simp; ring
      rw [e, abs_of_neg (by linarith)]; linarith
  · obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z (j + 1) c
    have hlo' : lo ω (j + 1) z c = ω c + (cellIdx ω (j + 1) z c : ℝ) / 2 ^ (j + 1) := rfl
    rcases hc with hc | hc
    · refine ⟨c, cellIdx ω (j + 1) z c, ?_⟩
      rw [← hlo', abs_of_nonneg (by linarith)]; exact hc
    · refine ⟨c, cellIdx ω (j + 1) z c + 1, ?_⟩
      have e : ω c + ((cellIdx ω (j + 1) z c + 1 : ℤ) : ℝ) / 2 ^ (j + 1) =
          lo ω (j + 1) z c + 1 / 2 ^ (j + 1) := by
        rw [hlo']; push_cast; ring
      rw [e, abs_of_neg (by linarith)]; linarith

/--
The event given by `{ω | NearGrid ω z (j + 1) (κ / 2 ^ j) ∧ (i = j ∨ NearGrid ω z (j + 1) (1
/ 2 ^ i))}`.
-/
def Ev (κ : ℝ) (z : Fin k → ℝ) (j i : ℕ) : Set (Fin k → ℝ) :=
  {ω | NearGrid ω z (j + 1) (κ / 2 ^ j) ∧ (i = j ∨ NearGrid ω z (j + 1) (1 / 2 ^ i))}

/-- The mb given by `max (σ (box z r)) ε`. -/
noncomputable def Mb (σ : Set (Fin k → ℝ) → ℝ) (ε : ℝ) (z : Fin k → ℝ) (r : ℝ) : ℝ :=
  max (σ (box z r)) ε

/--
The drop given by `Real.logb 2 (Mb σ ε z (1 / 2 ^ i)) - Real.logb 2 (Mb σ ε z (1 / 2 ^ (i +
1)))`.
-/
noncomputable def drop (σ : Set (Fin k → ℝ) → ℝ) (ε : ℝ) (z : Fin k → ℝ) (i : ℕ) : ℝ :=
  Real.logb 2 (Mb σ ε z (1 / 2 ^ i)) - Real.logb 2 (Mb σ ε z (1 / 2 ^ (i + 1)))

variable {σ : Set (Fin k → ℝ) → ℝ} {ε : ℝ}

lemma Mb_pos (hε : 0 < ε) (z : Fin k → ℝ) (r : ℝ) : 0 < Mb σ ε z r :=
  lt_max_of_lt_right hε

lemma Mb_mono (hσ : Monotone σ) (z : Fin k → ℝ) {r r' : ℝ} (h : r ≤ r') :
    Mb σ ε z r ≤ Mb σ ε z r' :=
  max_le_max (hσ (box_mono z h)) le_rfl

lemma drop_nonneg (hσ : Monotone σ) (hε : 0 < ε) (z : Fin k → ℝ) (i : ℕ) :
    0 ≤ drop σ ε z i := by
  unfold drop
  have h : (1 : ℝ) / 2 ^ (i + 1) ≤ 1 / 2 ^ i :=
    one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Mb_pos hε z _) (Mb_mono hσ z h)
  linarith

lemma sum_drop (σ : Set (Fin k → ℝ) → ℝ) (ε : ℝ) (z : Fin k → ℝ) (j m : ℕ) :
    ∑ i ∈ Finset.Ico j (j + m), drop σ ε z i =
      Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) - Real.logb 2 (Mb σ ε z (1 / 2 ^ (j + m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    unfold drop; ring

lemma tsum_min_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∑' l : ℕ, ENNReal.ofReal (min κ (1 / 2 ^ l)) ≤
      ENNReal.ofReal (3 * κ * (1 + Real.logb 2 (1 / κ))) := by
  set w : ℕ → ℝ := fun l => min κ (1 / 2 ^ l) with hw
  have hw0 : ∀ l, 0 ≤ w l := fun l => le_min hκ0.le (by positivity)
  have hwle : ∀ l, w l ≤ (1 / 2 : ℝ) ^ l := fun l => by
    rw [one_div_pow]; exact min_le_right _ _
  have hws : Summable w := Summable.of_nonneg_of_le hw0 hwle summable_geometric_two
  change ∑' l, ENNReal.ofReal (w l) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hws]
  apply ENNReal.ofReal_le_ofReal
  set L := Real.logb 2 (1 / κ) with hL_def
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hκ0]; linarith)
  set N := ⌈L⌉₊ with hN_def
  have hN1 : (N : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have hN2 : L ≤ N := Nat.le_ceil L
  have h2N : (1 / 2 : ℝ) ^ N ≤ κ := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hN2
    rw [hL_def, Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_natCast] at h
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ0] at h; linarith
  rw [← hws.sum_add_tsum_nat_add N]
  have hA : ∑ l ∈ Finset.range N, w l ≤ N * κ := by
    calc ∑ l ∈ Finset.range N, w l ≤ ∑ _l ∈ Finset.range N, κ :=
          Finset.sum_le_sum fun l _ => min_le_left _ _
      _ = N * κ := by simp
  have hB : ∑' l, w (l + N) ≤ 2 * κ := by
    have hg : Summable fun l : ℕ => (1 / 2 : ℝ) ^ N * (1 / 2) ^ l :=
      summable_geometric_two.mul_left _
    calc ∑' l, w (l + N) ≤ ∑' l : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2) ^ l := by
          refine Summable.tsum_le_tsum (fun l => (hwle _).trans (le_of_eq ?_))
            (hws.comp_injective (add_left_injective N)) hg
          rw [pow_add, mul_comm]
      _ = (1 / 2) ^ N * 2 := by rw [tsum_mul_left, tsum_geometric_two]
      _ ≤ 2 * κ := by linarith
  have h1 : (N : ℝ) * κ ≤ (L + 1) * κ := mul_le_mul_of_nonneg_right hN1.le hκ0.le
  nlinarith [mul_nonneg hL hκ0.le]

end Boundary
end Halving
