/-
Copyright (c) 2026 ProofMesh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ProofMesh contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # A multiscale lattice construction for integer-distance avoidance

Lean Pool extracted the lattice construction from the upstream monolithic proof, narrowed its
imports, and factored the energy and score estimates through one quadratic charge predicate.
-/

@[expose] public noncomputable section

namespace Erdos953

namespace Lattice

/-- Horizontal scale at the given recursion depth. -/
def scale (k : ℕ) : ℕ := 2 ^ k

/-- Squared Euclidean distance between integer lattice points. -/
def squaredDistance (x y : ℤ × ℤ) := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- The distance is at least one unit away from consecutive multiples of the scale. -/
def Separated (d : ℕ) (x y : ℤ × ℤ) := ∃ j : ℕ,
  ((d : ℤ) * j + 1) ^ 2 ≤ squaredDistance x y ∧ squaredDistance x y ≤ ((d : ℤ) * (j + 1) - 1) ^ 2

/-- The height and offset inequalities used to place the lattice columns. -/
def Pattern (b : ℕ) := ∃ z p : ℕ → ℤ,
  (∀ i < b ^ 2, |z i| ≤ b ∧ 0 ≤ p i ∧ 8 * p i ≤ 1000000000000 * (b : ℤ)) ∧
  ∀ i j : ℕ, i < j → j < b ^ 2 →
    (z j - z i) ^ 2 ≤ 128 * ((j : ℤ) - i) ∧
    ((j : ℤ) - i) * (p i + 1 - p j) ≤ 10000000 * (b : ℤ) * (z j - z i) ^ 2

/-- A valid lattice-column pattern exists at every dyadic scale. -/
def PatternsExist := ∀ k : ℕ, Pattern (scale k)

/-- The lattice point in a column and row of the construction. -/
def latticePoint (b : ℕ) (z p : ℕ → ℤ) (i : ℕ × ℕ) : ℤ × ℤ :=
  (1024 * (1000000000000 * (b : ℤ)) * i.1 + p i.1, 1000000000000 * (b : ℤ) * z i.1 + i.2)

theorem squared_distance_bounds {d g w h y : ℤ}
    (hd : 8 ≤ d) (hg : 1 ≤ g) (hw : w ^ 2 ≤ 128 * g)
    (hu : 4 * |y| ≤ d) (hh : 8 * h ≤ d) (hf : -d ≤ 8 * h) (hp : 100000 * g * (1 - h) ≤ d * w ^ 2) :
    (d * (1024 * g) + 1) ^ 2 ≤ (1024 * d * g + h) ^ 2 + (d * w + y) ^ 2 ∧
      (1024 * d * g + h) ^ 2 + (d * w + y) ^ 2 ≤ (d * (1024 * g + 1) - 1) ^ 2 := by
  have hd0 : 0 ≤ d := by omega
  have hg0 : 0 ≤ g := by omega
  have hs : 16 * y ^ 2 ≤ d ^ 2 := by
    have he := pow_le_pow_left₀ (show 0 ≤ 4 * |y| by positivity) hu 2
    rw [mul_pow, sq_abs] at he
    exact he
  have hm : d ≤ d * g := by nlinarith
  have hy : d ^ 2 * w ^ 2 ≤ 4 * (d * w + y) ^ 2 := by
    by_cases e : w = 0
    · subst w; nlinarith [sq_nonneg y]
    have h1 : 1 ≤ w ^ 2 := by rcases lt_or_gt_of_ne e with h|h <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg d), sq_nonneg (d * w + 2 * y)]
  constructor
  · by_cases h1 : h ≤ 1
    · have h2 := mul_le_mul_of_nonneg_left hp hd0
      have h3 := mul_nonneg (show 0 ≤ 1 - h by omega) (show 0 ≤ d * g - 1 by omega)
      nlinarith only [hy, h2, h3, sq_nonneg (1 - h), sq_nonneg (d * w + y)]
    have h2 := pow_le_pow_left₀ (show 0 ≤ d * (1024 * g) + 1 by positivity)
      (show d * (1024 * g) + 1 ≤ 1024 * d * g + h by linarith) 2
    linarith [sq_nonneg (d * w + y)]
  · have h1 : 0 ≤ 1024 * d * g + h := by linarith
    have h2 := pow_le_pow_left₀ (show 0 ≤ 8 * (1024 * d * g + h) by positivity)
      (show 8 * (1024 * d * g + h) ≤ 8 * (1024 * d * g) + d by linarith) 2
    have h3 := mul_le_mul_of_nonneg_left hw (sq_nonneg d)
    have h4 := mul_le_mul_of_nonneg_left hm hd0
    have h5 := mul_nonneg (show 0 ≤ d - 8 by omega) (show 0 ≤ d * g by positivity)
    nlinarith only [h2, h3, h4, h5, hs, sq_nonneg (d * w - y), sq_nonneg (d - 1), sq_nonneg d]

theorem Separated.symm {x y : ℤ × ℤ} {d : ℕ} (h : Separated d x y) : Separated d y x := by
  have he : squaredDistance y x = squaredDistance x y := by unfold squaredDistance; ring
  unfold Separated
  rw [he]
  exact h

/-- The rectangular array of column and row indices at scale `b`. -/
def pointIndices (b : ℕ) :=
  (Finset.range (b ^ 2)) ×ˢ (Finset.range (250000000000 * b))

theorem index_bounds {b : ℕ} {x : ℕ × ℕ} (h : x ∈ pointIndices b) :
    x.1 < b ^ 2 ∧ (x.2 : ℤ) < 250000000000 * (b : ℤ) := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
  exact ⟨Finset.mem_range.mp h1, by exact_mod_cast Finset.mem_range.mp h2⟩

theorem separate_lattice_points {b : ℕ} (hb : 0 < b) {z p : ℕ → ℤ}
    (hu : ∀ i < b ^ 2, |z i| ≤ b ∧ 0 ≤ p i ∧ 8 * p i ≤ 1000000000000 * (b : ℤ))
    (hs : ∀ i j : ℕ, i < j → j < b ^ 2 →
      (z j - z i) ^ 2 ≤ 128 * ((j : ℤ) - i) ∧
      ((j : ℤ) - i) * (p i + 1 - p j) ≤ 10000000 * (b : ℤ) * (z j - z i) ^ 2)
    {x y : ℕ × ℕ} (hx : x ∈ pointIndices b) (hy : y ∈ pointIndices b) (hn : x ≠ y) :
    Separated (1000000000000 * b) (latticePoint b z p x) (latticePoint b z p y) := by
  have ordered : ∀ u ∈ pointIndices b, ∀ v ∈ pointIndices b, u.1 < v.1 →
      Separated (1000000000000 * b) (latticePoint b z p v) (latticePoint b z p u) := by
    intro u hu' v hv' huv
    obtain ⟨hi, hx'⟩ := index_bounds hu'
    obtain ⟨hj, hy'⟩ := index_bounds hv'
    obtain ⟨_, h1, h2⟩ := hu _ hi
    obtain ⟨_, h3, h4⟩ := hu _ hj
    obtain ⟨hw, hp⟩ := hs _ _ huv hj
    have h := squared_distance_bounds (d:=1000000000000 * (b : ℤ)) (g:=(v.1 : ℤ) -
      u.1) (w:=z v.1 - z u.1)
      (h:=p v.1 - p u.1) (y:=(v.2 : ℤ) - u.2)
      (by omega) (by omega) hw (by
        have e : |(v.2 : ℤ) - u.2| ≤ 250000000000 * (b : ℤ) := by rw [abs_le]; omega
        omega) (by omega) (by omega)
      (by linarith only [hp])
    refine ⟨1024 * (v.1 - u.1), ?_⟩
    simp only [squaredDistance, latticePoint]
    push_cast [huv.le]
    constructor <;> linarith only [h.1, h.2]
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact Separated.symm (ordered _ hx _ hy h)
  · obtain ⟨_, hx'⟩ := index_bounds hx
    obtain ⟨_, hy'⟩ := index_bounds hy
    have h0 : x.2 ≠ y.2 := fun e ↦ hn (Prod.ext h e)
    have hl : 1 ≤ ((x.2 : ℤ) - y.2) ^ 2 := by
      rcases lt_or_gt_of_ne h0 with hl|hl
      · have : (x.2 : ℤ) + 1 ≤ y.2 := by omega
        nlinarith
      · have : (y.2 : ℤ) + 1 ≤ x.2 := by omega
        nlinarith
    have hh := pow_le_pow_left₀ (abs_nonneg ((x.2 : ℤ) - y.2))
      (show |(x.2 : ℤ) - y.2| ≤ 1000000000000 * (b : ℤ) - 1 by rw [abs_le]; omega) 2
    rw [sq_abs] at hh
    refine ⟨0, ?_⟩
    simp only [squaredDistance, latticePoint, h]
    push_cast
    constructor <;> linarith only [hl, hh]
  · exact ordered _ hy _ hx h

theorem lattice_point_in_ball {b t : ℕ} (hb : 0 < b) (ht : 64 * b ≤ t) {z p : ℕ → ℤ}
    (hu : ∀ i < b ^ 2, |z i| ≤ b ∧ 0 ≤ p i ∧ 8 * p i ≤ 1000000000000 * (b : ℤ))
    {x : ℕ × ℕ} (hx : x ∈ pointIndices b) :
    squaredDistance (latticePoint b z p x) (0, 0) ≤ (((1000000000000 * b : ℕ) : ℤ) *
      t ^ 2) ^ 2 := by
  obtain ⟨hi, hx'⟩ := index_bounds hx
  obtain ⟨hz, hp, hp'⟩ := hu _ hi
  have h0 : (1 : ℤ) ≤ b := by omega
  have h1 : (x.1 : ℤ) < (b : ℤ) ^ 2 := by exact_mod_cast hi
  have h2 : 64 * (b : ℤ) ≤ t := by omega
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  let X := (latticePoint b z p x).1
  let Y := (latticePoint b z p x).2
  have hl : |X|+|Y| ≤ 1000000000000 * (b : ℤ) * t ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg b)
    have hn := mul_le_mul_of_nonneg_left h1.le (Int.natCast_nonneg b)
    have hs := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 (Int.natCast_nonneg b)
    have hr := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 (Int.natCast_nonneg b)
    have hw := mul_le_mul_of_nonneg_left h0 (sq_nonneg (b : ℤ))
    have hv := mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg b)
    have hx0 : 0 ≤ X := by simp only [X, latticePoint]; positivity
    rw [abs_of_nonneg hx0, ←le_sub_iff_add_le', abs_le]
    simp only [X, Y, latticePoint]
    constructor <;> linarith
  have h := pow_le_pow_left₀ (by positivity) hl 2
  have hc := mul_nonneg (abs_nonneg X) (abs_nonneg Y)
  change (X - 0) ^ 2 + (Y - 0) ^ 2 ≤ _
  push_cast
  nlinarith only [h, hc, sq_abs X, sq_abs Y]

/-- Increases of the height function are separated by a quadratic charge. -/
def Charged (z : ℕ → ℤ) (H w : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → H i < H (i + 1) → H j < H (j + 1) →
    ((z j : ℝ) - z i) ^ 2 ≤ ((j : ℝ) - i) * (w j - w i)

/-- Energy inequality for a height profile with bounded increases. -/
def Energy (b : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ (H w : ℕ → ℝ), Monotone w →
    (∀ i, H (i + 1) ≤ H i + 1) →
    Charged z H w →
    H (b ^ 2) - H 0 ≤ 17 * (b : ℝ) + 1000000 * b * (w (b ^ 2) - w 0)

/-- An energy bound gives offsets that satisfy the column-separation inequalities. -/
def OffsetsExist : Prop := ∀ (b : ℕ) (z : ℕ → ℤ), 0 < b → Energy b z →
  ∃ p : ℕ → ℤ, (∀ i < b ^ 2, 0 ≤ p i ∧ 8 * p i ≤ 1000000000000 * (b : ℤ)) ∧
    ∀ i j : ℕ, i < j → j < b ^ 2 →
      ((j : ℤ) - i) * (p i + 1 - p j) ≤ 10000000 * (b : ℤ) * (z j - z i) ^ 2

theorem join_cost {a b r s u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r ^ 2 ≤ a * u) (hs : s ^ 2 ≤ b * v) : (r + s) ^ 2 ≤ (a + b) * (u + v) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  nlinarith only [sq_nonneg (b * r - a * s),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ b * (a + b) by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ a * (a + b) by positivity)]

/-- Scores of height profiles whose last strict increase is at column `i`. -/
def scores (b : ℕ) (z : ℕ → ℤ) (i : ℕ) : Set ℝ :=
  {r | ∃ H w : ℕ → ℝ, Monotone w ∧
    (∀ n, H (n + 1) ≤ H n + 1) ∧
    Charged z H w ∧
    H i < H (i + 1) ∧ (∀ n, i < n → H n = H (i + 1) ∧ w n = w i) ∧
    r = H (i + 1) - H 0 - 1000000 * (b : ℝ) * (w i - w 0)}

theorem unit_score (b : ℕ) (z : ℕ → ℤ) (i : ℕ) : 1 ∈ scores b z i := by
  refine ⟨fun n ↦ if i < n then 1 else 0, fun _ ↦ 0, monotone_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs <;> norm_num
  · intro x y hxy hx hy
    by_cases h : i < x + 1
    · simp [show i < y by omega, show i < y + 1 by omega] at hy
    simp [h, show ¬ i < x by omega] at hx
  · simp
  · intro n hn
    simp [hn]
  simp

theorem score_cap {b : ℕ} {z : ℕ → ℤ} (he : Energy b z) {i : ℕ} (hi : i < b ^ 2)
    {r : ℝ} (h : r ∈ scores b z i) : r ≤ 17 * (b : ℝ) := by
  obtain ⟨H, w, hw, hH, hg, _, ht, rfl⟩ := h
  have hb := he H w hw hH hg
  rw [(ht _ hi).1, (ht _ hi).2] at hb
  linarith

theorem score_bdd {b : ℕ} {z : ℕ → ℤ} (he : Energy b z) {i : ℕ} (hi : i < b ^ 2) :
    BddAbove (scores b z i) := ⟨17 * (b : ℝ), fun _ h ↦ score_cap he hi h⟩

/-- The squared height difference divided by the horizontal index gap. -/
noncomputable def stepCost (z : ℕ → ℤ) (i j : ℕ) : ℝ :=
  ((z j : ℝ) - z i) ^ 2 / ((j : ℝ) - i)

theorem step_spec {z : ℕ → ℤ} {i j : ℕ} (hij : i < j) :
    0 ≤ stepCost z i j ∧ ((j : ℝ) - i) * stepCost z i j = ((z j : ℝ) - z i) ^ 2 := by
  have hj : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
  unfold stepCost
  exact ⟨by positivity, mul_div_cancel₀ _ hj.ne'⟩

theorem append_score {b i j : ℕ} {z : ℕ → ℤ} (hij : i < j)
    {r : ℝ} (hr : r ∈ scores b z i) :
    r + 1 - 1000000 * (b : ℝ) * stepCost z i j ∈ scores b z j := by
  obtain ⟨H, w, hw, hH, hg, hI, ht, rfl⟩ := hr
  obtain ⟨hn, he⟩ := step_spec (z:=z) hij
  let G (n : ℕ) := if n ≤ j then H n else H (i + 1) + 1
  let W (n : ℕ) := if n < j then w n else w i + stepCost z i j
  have ge (x : ℕ) : w x ≤ w i := by
    rcases le_or_gt x i with h|h
    · exact hw h
    exact (ht x h).2.le
  have act {x : ℕ} (hx : G x < G (x + 1)) :
      x = j ∨ (x ≤ i ∧ H x < H (x + 1)) := by
    by_cases xj : x = j
    · exact Or.inl xj
    right
    have hxj : x < j := by
      by_contra! h
      simp [G, show ¬ x ≤ j by omega, show ¬ x + 1 ≤ j by omega] at hx
    simp only [G, ite_eq_left hxj.le, ite_eq_left (show x + 1 ≤ j by omega)] at hx
    refine ⟨?_, hx⟩
    by_contra! hi
    rw [(ht x hi).1, (ht (x + 1) (by omega)).1] at hx
    exact lt_irrefl _ hx
  refine ⟨G, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    unfold W
    split_ifs with h k
    · exact hw hxy
    · exact le_trans (ge x) (le_add_of_nonneg_right hn)
    · omega
    exact le_rfl
  · intro x
    rcases lt_trichotomy x j with h | rfl | h
    · simpa only [G, ite_eq_left h.le, ite_eq_left (show x + 1 ≤ j by omega)] using hH x
    · simp [G, (ht _ hij).1]
    simp [G, show ¬ x + 1 ≤ j by omega, show ¬ x ≤ j by omega]
  · intro x y hxy hx hy
    rcases act hx with rfl | ⟨hx', hx''⟩
    · have := act hy
      omega
    rw [show W x = w x by exact ite_eq_left (by omega)]
    rcases act hy with rfl | ⟨hy', hy''⟩
    · rw [show W y = w i + stepCost z i y by exact ite_eq_right (by omega)]
      rcases eq_or_lt_of_le hx' with rfl | hxi
      · rw [add_sub_cancel_left, he]
      have h1 := hg x i hxi hx'' hI
      have ht' := join_cost (sub_pos.mpr (show (x : ℝ) < i by exact_mod_cast hxi))
        (sub_pos.mpr (show (i : ℝ) < y by exact_mod_cast hij)) h1 he.ge
      convert ht' using 1 <;> ring
    rw [show W y = w y by exact ite_eq_left (by omega)]
    exact hg x y hxy hx'' hy''
  · simp [G, (ht j hij).1]
  · intro n hjn
    simp [G, W, show ¬ n ≤ j by omega, show ¬ n < j by omega]
  · simp only [G, W, ite_eq_right (show ¬ j + 1 ≤ j by omega), ite_eq_left (Nat.zero_le j),
      ite_eq_right (lt_irrefl j), ite_eq_left (show 0 < j by omega)]
    ring

theorem offsets_exist : OffsetsExist := by
  intro b z _ he
  let R (i : ℕ) : ℝ := sSup (scores b z i)
  let p (i : ℕ) : ℤ := ⌊2 * R i⌋
  have ne (i : ℕ) : (scores b z i).Nonempty := ⟨1, unit_score b z i⟩
  have upper (i : ℕ) : (p i : ℝ) ≤ 2 * R i := Int.floor_le _
  have lower (i : ℕ) : 2 * R i < (p i : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    have lo : 1 ≤ R i := le_csSup (score_bdd he hi) (unit_score b z i)
    have up : R i ≤ 17 * (b : ℝ) := csSup_le (ne i) (fun _ hr ↦ score_cap he hi hr)
    have h0 : (0 : ℝ) ≤ p i := by linarith [lower i]
    have h1 : 8 * (p i : ℝ) ≤ 1000000000000 * (b : ℝ) := by linarith [upper i]
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  intro i j hij hj
  have r : R i ≤ R j - 1 + 1000000 * (b : ℝ) * stepCost z i j := by
    apply csSup_le (ne i)
    intro s hs
    have hu : s + 1 - 1000000 * (b : ℝ) * stepCost z i j ≤ R j :=
      le_csSup (score_bdd he hj) (append_score hij hs)
    linarith
  have d : (p i : ℝ) + 1 - p j ≤ 2000000 * (b : ℝ) * stepCost z i j := by
    linarith [upper i, lower j]
  have g : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij.le)
  have f : ((j : ℝ) - i) * ((p i : ℝ) + 1 - p j) ≤ 10000000 * (b : ℝ) * ((z j : ℝ) - z i) ^ 2 := by
    calc
      _ ≤ ((j : ℝ) - i) * (2000000 * (b : ℝ) * stepCost z i j) := mul_le_mul_of_nonneg_left d g
      _ = 2000000 * (b : ℝ) * (((j : ℝ) - i) * stepCost z i j) := by ring
      _ ≤ _ := by
        rw [(step_spec (z:=z) hij).2]
        exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (sq_nonneg _)
  exact_mod_cast f

theorem scale_pos (k : ℕ) : 0 < scale k := pow_pos (by decide) _

theorem scale_succ (k : ℕ) : scale (k + 1) = 2 * scale k := by unfold scale; rw [pow_succ, mul_comm]

theorem scale_succ_sq (k : ℕ) : (scale (k + 1)) ^ 2 = 4 * (scale k) ^ 2 := by rw [scale_succ]; ring

/-- The recursive height sequence across four consecutive blocks. -/
def curve : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k + 1, i =>
    let n := (scale k) ^ 2
    if i < n then curve k i - scale k
    else if i < 2 * n then curve k (i - n)
    else if i < 3 * n then curve k (i - 2 * n) + scale k
    else -curve k (i - 3 * n)

theorem curve_first_quarter {k i : ℕ} (h : i < (scale k) ^ 2) : curve (k + 1) i = curve k i -
  scale k := by
  rw [curve]; simp only [ite_eq_left h]

theorem curve_second_quarter {k i : ℕ} (h : i < (scale k) ^ 2) :
    curve (k + 1) ((scale k) ^ 2 + i) = curve k i := by
  rw [curve]
  simp only [ite_eq_right (show ¬(scale k) ^ 2 + i < (scale k) ^ 2 by omega),
    ite_eq_left (show (scale k) ^ 2 + i < 2 * (scale k) ^ 2 by omega), Nat.add_sub_cancel_left]

theorem curve_third_quarter {k i : ℕ} (h : i < (scale k) ^ 2) :
    curve (k + 1) (2 * (scale k) ^ 2 + i) = curve k i + scale k := by
  rw [curve]
  simp only [ite_eq_right (show ¬2 * (scale k) ^ 2 + i < (scale k) ^ 2 by omega),
    ite_eq_right (show ¬2 * (scale k) ^ 2 + i < 2 * (scale k) ^ 2 by omega),
    ite_eq_left (show 2 * (scale k) ^ 2 + i < 3 * (scale k) ^ 2 by omega), Nat.add_sub_cancel_left]

theorem curve_fourth_quarter {k i : ℕ} (_h : i < (scale k) ^ 2) :
    curve (k + 1) (3 * (scale k) ^ 2 + i) = -curve k i := by
  rw [curve]
  simp only [ite_eq_right (show ¬3 * (scale k) ^ 2 + i < (scale k) ^ 2 by omega),
    ite_eq_right (show ¬3 * (scale k) ^ 2 + i < 2 * (scale k) ^ 2 by omega),
    ite_eq_right (show ¬3 * (scale k) ^ 2 + i < 3 * (scale k) ^ 2 by omega),
      Nat.add_sub_cancel_left]

theorem quarter {i n : ℕ} (hi : i < 4 * n) :
    ∃ a < n, i = a ∨ i = n + a ∨ i = 2 * n + a ∨ i = 3 * n + a := by
  by_cases h : i < n
  · exact ⟨i, h, Or.inl rfl⟩
  by_cases h' : i < 2 * n
  · exact ⟨i - n, by omega, by omega⟩
  by_cases h'' : i < 3 * n
  · exact ⟨i - 2 * n, by omega, by omega⟩
  exact ⟨i - 3 * n, by omega, by omega⟩

theorem sq_le_four_mul_sq {x b : ℤ} (h : |x| < 2 * b) :
    (x + (2 * b - 1)) ^ 2 ≤ 16 * b ^ 2 ∧ x ^ 2 ≤ 16 * b ^ 2 := by
  have he := abs_lt.mp h
  have h0 : 0 ≤ x + (2 * b - 1) := by omega
  have hh : x + (2 * b - 1) ≤ 4 * b := by omega
  have hr : |x| ≤ 4 * b := by omega
  constructor
  · nlinarith only [pow_le_pow_left₀ h0 hh 2]
  · have hs := pow_le_pow_left₀ (abs_nonneg x) hr 2
    rw [sq_abs] at hs
    nlinarith only [hs]

theorem edges {k i : ℕ} (hi : i < (scale k) ^ 2) :
    |curve k i| < scale k ∧
    (curve k i + ((scale k : ℤ) - 1)) ^ 2 ≤ 16 * (i : ℤ) ∧
    (curve k i) ^ 2 ≤ 16 * ((scale k : ℤ) ^ 2 - 1 - i) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa [scale] using hi
    rw [this]; norm_num [curve, scale]
  | succ k ih =>
    rw [scale_succ_sq] at hi
    obtain ⟨j, hj, e⟩ := quarter hi
    obtain ⟨hx, hl, hr⟩ := ih hj
    have ha := abs_lt.mp hx
    have hu : (j : ℤ) + 1 ≤ (scale k : ℤ) ^ 2 := by exact_mod_cast hj
    have hh := scale_pos k
    rw [scale_succ]
    push_cast
    have h0 : |curve k j - scale k| < 2 * (scale k : ℤ) := by rw [abs_lt]; omega
    have h1 : |curve k j| < 2 * (scale k : ℤ) := by omega
    have h2 : |curve k j + scale k| < 2 * (scale k : ℤ) := by rw [abs_lt]; omega
    have h3 : |-curve k j| < 2 * (scale k : ℤ) := by rw [abs_neg]; exact h1
    rcases e with rfl | rfl | rfl|rfl
    · rw [curve_first_quarter hj]
      refine ⟨h0, by linarith only [hl], ?_⟩
      linarith only [(sq_le_four_mul_sq h0).2, hu, sq_nonneg (scale k : ℤ)]
    · rw [curve_second_quarter hj]; push_cast
      exact ⟨h1, by linarith only [(sq_le_four_mul_sq h1).1, Int.natCast_nonneg j],
        by linarith only [(sq_le_four_mul_sq h1).2, hu, sq_nonneg (scale k : ℤ)]⟩
    · rw [curve_third_quarter hj]; push_cast
      refine ⟨h2, ?_, by linarith only [(sq_le_four_mul_sq h2).2, hu]⟩
      linarith only [(sq_le_four_mul_sq h2).1, Int.natCast_nonneg j, sq_nonneg (scale k : ℤ)]
    · rw [curve_fourth_quarter hj]; push_cast
      refine ⟨h3, ?_, by linarith only [hr]⟩
      linarith only [(sq_le_four_mul_sq h3).1, Int.natCast_nonneg j, sq_nonneg (scale k : ℤ)]

theorem cross {n i j x y : ℤ}
    (hx : x ^ 2 ≤ 16 * (n - 1 - i)) (hy : y ^ 2 ≤ 16 * j) :
    (y + 1 - x) ^ 2 ≤ 128 * (n + j - i) ∧ (-y - 1 - x) ^ 2 ≤ 128 * (n + j - i) := by
  constructor
  · nlinarith only [hx, hy, sq_nonneg (x + y), sq_nonneg (x + 1), sq_nonneg (y - 1),
      sq_nonneg x, sq_nonneg y]
  · nlinarith only [hx, hy, sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1),
      sq_nonneg x, sq_nonneg y]

theorem curve_squared_increment {k i j : ℕ} (hi : i < j) (hj : j < (scale k) ^ 2) :
    (curve k j - curve k i) ^ 2 ≤ 128 * ((j : ℤ) - i) := by
  induction k generalizing i j with
  | zero => simp only [scale, pow_zero, one_pow] at hj; omega
  | succ k ih =>
    have hx := (edges (hi.trans hj)).1
    have hy := (edges hj).1
    rw [scale_succ] at hx hy
    push_cast at hx hy
    have far : (scale k) ^ 2 ≤ j - i →
      (curve (k + 1) j - curve (k + 1) i) ^ 2 ≤ 128 * ((j : ℤ) - i) := by
      intro h
      have h0 : (scale k : ℤ) ^ 2 ≤ ((j - i : ℕ) : ℤ) := by exact_mod_cast h
      rw [Int.natCast_sub hi.le] at h0
      nlinarith only [h0, (sq_le_four_mul_sq hx).2, (sq_le_four_mul_sq hy).2,
        sq_nonneg (curve (k + 1) j + curve (k + 1) i), sq_nonneg (scale k : ℤ)]
    rw [scale_succ_sq] at hj
    obtain ⟨u, hu, eu⟩ := quarter (hi.trans hj)
    obtain ⟨v, hv, ev⟩ := quarter hj
    have hc := cross (edges hu).2.2 (edges hv).2.1
    rcases eu with e | e | e|e <;> rcases ev with f | f | f|f <;> subst i <;> subst j <;>
      try (exfalso; clear far hx hy hc; omega)
    · rw [curve_first_quarter hu, curve_first_quarter hv]; linarith only [ih (by omega : u < v) hv]
    · rw [curve_first_quarter hu, curve_second_quarter hv]; push_cast; linarith only [hc.1]
    · exact far (by omega)
    · exact far (by omega)
    · rw [curve_second_quarter hu,
      curve_second_quarter hv]; push_cast; linarith only [ih (by omega : u < v) hv]
    · rw [curve_second_quarter hu, curve_third_quarter hv]; push_cast; linarith only [hc.1]
    · exact far (by omega)
    · rw [curve_third_quarter hu,
      curve_third_quarter hv]; push_cast; linarith only [ih (by omega : u < v) hv]
    · rw [curve_third_quarter hu, curve_fourth_quarter hv]; push_cast; linarith only [hc.2]
    · rw [curve_fourth_quarter hu,
      curve_fourth_quarter hv]; push_cast; linarith only [ih (by omega : u < v) hv]

/-- A translated or reflected copy of the recursive height profile in a block. -/
def Block (k : ℕ) (z : ℕ → ℤ) (s : ℕ) (c e : ℝ) : Prop :=
  (e = 1 ∨ e = -1) ∧ ∀ i < (scale k) ^ 2, (z (s + i) : ℝ) = c + e * (curve k i : ℝ)

theorem sub_blocks {k s : ℕ} {z : ℕ → ℤ} {c e : ℝ} (h : Block (k + 1) z s c e) :
    Block k z s (c - e * scale k) e ∧ Block k z (s + (scale k) ^ 2) c e ∧
    Block k z (s + 2 * (scale k) ^ 2) (c + e * scale k) e ∧ Block k z (s + 3 *
      (scale k) ^ 2) c (-e) := by
  obtain ⟨he, ha⟩ := h
  rw [scale_succ_sq] at ha
  have hn : -e = 1 ∨ -e = -1 := by rcases he with rfl|rfl <;> norm_num
  refine ⟨⟨he, ?_⟩, ⟨he, ?_⟩, ⟨he, ?_⟩, ⟨hn, ?_⟩⟩
  · intro j hj
    rw [ha j (by omega), curve_first_quarter hj]
    push_cast
    ring
  · intro j hj
    rw [add_assoc, ha _ (by omega), curve_second_quarter hj]
  · intro j hj
    rw [add_assoc, ha _ (by omega), curve_third_quarter hj]
    push_cast
    ring
  · intro j hj
    rw [add_assoc, ha _ (by omega), curve_fourth_quarter hj]
    push_cast
    ring

theorem block_range {k s : ℕ} {z : ℕ → ℤ} {c e : ℝ}
    (h : Block k z s c e) {i : ℕ} (hi : s ≤ i) (hi' : i < s + (scale k) ^ 2) :
    |(z i : ℝ) - c| ≤ scale k := by
  have hj : i - s < (scale k) ^ 2 := by omega
  have hv : |(curve k (i - s) : ℝ)| ≤ scale k := by exact_mod_cast (edges hj).1.le
  have he := h.2 _ hj
  rw [Nat.add_sub_of_le hi] at he
  rw [he, add_sub_cancel_left, abs_mul, show |e|=1 by rcases h.1 with rfl|rfl <;> norm_num,
    one_mul]
  exact hv

/-- A position within the block at which the height function increases. -/
def Mark (H : ℕ → ℝ) (s n i : ℕ) := s ≤ i ∧ i < s + n ∧ H i < H (i + 1)

theorem marked {H : ℕ → ℝ} {s n : ℕ} (h : H s < H (s + n)) : ∃ i, Mark H s n i := by
  induction n with
  | zero => exact (lt_irrefl _ h).elim
  | succ n ih =>
    by_cases hn : H s < H (s + n)
    · obtain ⟨i, hl, hu, hi⟩ := ih hn
      exact ⟨i, hl, by omega, hi⟩
    exact ⟨s + n, by omega, by omega, lt_of_le_of_lt (le_of_not_gt hn) h⟩

theorem sq_sub_le_block_charge {z : ℕ → ℤ} {H w : ℕ → ℝ} (hw : Monotone w) (ht : Charged z H w)
    {s n i j : ℕ} (hi : Mark H s n i) (hj : Mark H s n j) :
    ((z j : ℝ) - z i) ^ 2 ≤ (n : ℝ) * (w (s + n) - w s) := by
  have pos : ∀ a b : ℕ, a < b → Mark H s n a → Mark H s n b →
      ((z b : ℝ) - z a) ^ 2 ≤ (n : ℝ) * (w (s + n) - w s) := by
    rintro a b hab ⟨ha, _, ha'⟩ ⟨_, hb, hb'⟩
    have hh : (b : ℝ) - a ≤ (n : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : b ≤ n + a)
    exact (ht a b hab ha' hb').trans
      (mul_le_mul hh (sub_le_sub (hw hb.le) (hw ha)) (sub_nonneg.mpr (hw hab.le)) (by positivity))
  rcases lt_trichotomy i j with h | rfl | h
  · exact pos _ _ h hi hj
  · rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hw (by omega)))
  linarith only [pos _ _ h hj hi]

/-- The nonnegative piecewise-linear profile of width `2 * b`. -/
def tent (b h : ℝ) := max 0 (b - |h|)

/-- The tent term and quadratic correction in the height-increment bound. -/
def model (b r h : ℝ) := r * tent b h + 1000000 * (16 * b ^ 2 - h ^ 2)

theorem model_shift_bound {b r h u E : ℝ} (hb : 0 < b) (hr : 1000000 * b ≤ r)
    (hh : |h| ≤ b) (hu : |u| ≤ 3 * b) (_he : 0 ≤ E) (hd : (h - u) ^ 2 ≤ 4 * b ^ 2 * E) :
    model b r h ≤ model b r u + 100000 * b ^ 2 + (r ^ 2 / 1000) * E := by
  let d := |h - u|
  have hd0 : 0 ≤ d := abs_nonneg _
  have h₂ : d ^ 2 ≤ 4 * b ^ 2 * E := by simpa [d, sq_abs] using hd
  have hr' : 0 ≤ r := by linarith
  have ht : tent b h ≤ tent b u + d := by
    have h₀ : |u| ≤ d + |h| := by
      simpa [d, abs_sub_comm h u] using (abs_sub_le u h 0)
    unfold tent
    exact max_le (by linarith [le_max_left (0 : ℝ) (b - |u|)])
      (by linarith [le_max_right (0 : ℝ) (b - |u|)])
  have hp : u ^ 2 - h ^ 2 ≤ 4 * b * d := by
    have hx : |u + h| ≤ 4 * b := le_trans (abs_add_le _ _) (by linarith)
    calc
      _ ≤ |(u + h) * (h - u)| := by
        rw [show (u + h) * (h - u) = -(u ^ 2 - h ^ 2) by ring, abs_neg]
        exact le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx hd0
  have hlast : 5 * r * d ≤ 100000 * b ^ 2 + (r ^ 2 / 1000) * E := by
    apply le_of_mul_le_mul_left _ (show 0 < b ^ 2 by positivity)
    nlinarith only [sq_nonneg (r * d - 10000 * b ^ 2), mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),
      sq_nonneg (b ^ 2)]
  unfold model
  nlinarith only [mul_le_mul_of_nonneg_left ht hr', hp, mul_le_mul_of_nonneg_right hr hd0, hlast]

theorem sum_tent_translates {b h : ℝ} (_hb : 0 ≤ b) (hh : |h| ≤ 2 * b) :
    tent b (h + b) + tent b h + tent b (h - b) + tent b h = tent (2 * b) h := by
  rw [abs_le] at hh
  unfold tent
  rcases le_or_gt h (-b) with h₀|h₀
  · rw [abs_of_nonpos (show h + b ≤ 0 by linarith), abs_of_nonpos (show h ≤ 0 by linarith),
      abs_of_nonpos (show h - b ≤ 0 by linarith)]
    rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_or_gt h 0 with h₁|h₁
  · rw [abs_of_nonneg (show 0 ≤ h + b by linarith), abs_of_nonpos h₁,
      abs_of_nonpos (show h - b ≤ 0 by linarith)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [abs_of_nonneg (show 0 ≤ h + b by linarith), abs_of_nonneg h₁.le]
  rcases le_or_gt h b with h₂|h₂
  · rw [abs_of_nonpos (show h - b ≤ 0 by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [abs_of_nonneg (show 0 ≤ h - b by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem model_pos {b r u : ℝ} (hb : 0 < b) (hr : 1000000 * b ≤ r) (hu : |u| ≤ 3 * b) :
    0 ≤ model b r u := by
  have hp := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hp
  exact add_nonneg (mul_nonneg (by linarith : 0 ≤ r) (le_max_left _ _))
    (mul_nonneg (by norm_num) (by nlinarith))

theorem combine_block_energy {b h r R E X e : ℝ} (hb : 0 ≤ b) (hh : |h| ≤ 2 * b)
    (he : e = 1 ∨ e = -1) (hE : 0 ≤ E) (hR : R = 63 * r / 64)
    (hk : R * X ≤ model b R (h + e * b) + model b R h + model b R (h - e * b) + model b R h
      + 4 * (100000 * b ^ 2 + (R ^ 2 / 1000) * E) + R ^ 2 * E) :
    r * X ≤ model (2 * b) r h + r ^ 2 * E := by
  have ht : tent b (h + e * b) + tent b h + tent b (h - e * b) + tent b h = tent (2 * b) h := by
    rcases he with rfl|rfl
    · simpa only [one_mul] using sum_tent_translates hb hh
    rw [neg_one_mul, sub_neg_eq_add, ←sub_eq_add_neg]
    linarith only [sum_tent_translates hb hh]
  subst R
  unfold model at hk ⊢
  have hm := congrArg (fun x ↦ r * x) ht
  rcases he with rfl|rfl <;>
    linarith only [hk, hm, sq_nonneg h, sq_nonneg b, mul_nonneg (sq_nonneg r) hE]

/-- The multiscale height-increment bound on every copy of the recursive profile. -/
def BlockEnergyBound (k : ℕ) (z : ℕ → ℤ) (H w : ℕ → ℝ) : Prop :=
  ∀ {s : ℕ} {c e r : ℝ}, Block k z s c e → 1000000 * (scale k : ℝ) ≤ r →
    ∀ {i : ℕ}, Mark H s ((scale k) ^ 2) i →
      r * (H (s + (scale k) ^ 2) - H s) ≤ model (scale k) r ((z i : ℝ) - c) + r ^ 2 * (w (s +
        (scale k) ^ 2) - w s)

theorem local_est {k s : ℕ} {z : ℕ → ℤ} {H w : ℕ → ℝ} {c e r h E : ℝ}
    (hw : Monotone w) (ih : BlockEnergyBound k z H w) (hb : Block k z s c e) (hr : 1000000 *
      (scale k : ℝ) ≤ r)
    (he : 0 ≤ E) (hu : |h - c| ≤ 3 * (scale k : ℝ))
    (hd : ∀ j, Mark H s ((scale k) ^ 2) j → ((z j : ℝ) - h) ^ 2 ≤ 4 * (scale k : ℝ) ^ 2 * E) :
    r * (H (s + (scale k) ^ 2) - H s) ≤ model (scale k) r (h - c) +
      (100000 * (scale k : ℝ) ^ 2 + (r ^ 2 / 1000) * E) + r ^ 2 * (w (s + (scale k) ^ 2) -
        w s) := by
  have hbp : (0 : ℝ) < scale k := by exact_mod_cast scale_pos k
  by_cases hh : H s < H (s + (scale k) ^ 2)
  · obtain ⟨j, hj⟩ := marked hh
    have hh' := block_range hb hj.1 hj.2.1
    have hd' : ((z j : ℝ) - c - (h - c)) ^ 2 ≤ 4 * (scale k : ℝ) ^ 2 * E :=
      by linarith only [hd j hj]
    have ht := model_shift_bound hbp hr hh' hu he hd'
    linarith only [ht, ih hb hr hj]
  have hr0 : 0 ≤ r := by linarith
  have hk := mul_nonpos_of_nonneg_of_nonpos hr0 (sub_nonpos.mpr (le_of_not_gt hh))
  exact hk.trans (add_nonneg (add_nonneg (model_pos hbp hr hu) (by positivity))
    (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hw (by omega)))))

theorem block_energy_zero {z : ℕ → ℤ} {H w : ℕ → ℝ} (hw : Monotone w)
    (hh : ∀ i, H (i + 1) ≤ H i + 1) : BlockEnergyBound 0 z H w := by
  intro s c e r h hr i hm
  have hn : (scale 0) ^ 2 = 1 := rfl
  change 1000000 * (↑(1 : ℕ) : ℝ) ≤ r at hr
  rw [Nat.cast_one] at hr
  rw [hn] at hm ⊢
  have hi : i = s := by unfold Mark at hm; omega
  have he := h.2 0 (by decide)
  simp only [curve, Int.cast_zero, mul_zero, add_zero] at he
  rw [hi, he, sub_self]
  have h1 := mul_le_mul_of_nonneg_left (hh s) (by linarith : 0 ≤ r)
  have h2 := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hw (show s ≤ s + 1 by omega)))
  norm_num [model, tent, scale]
  linarith only [h1, h2]

theorem block_energy_succ {k : ℕ} {z : ℕ → ℤ} {H w : ℕ → ℝ} (hw : Monotone w)
    (ht : Charged z H w) (ih : BlockEnergyBound k z H w) : BlockEnergyBound (k + 1) z H w := by
  intro s c e r hb hr i hi
  let n := (scale k) ^ 2
  let b : ℝ := scale k
  let h : ℝ := z i
  let R := 63 * r / 64
  let E := w (s + 4 * n) - w s
  have hbp : 0 < b := by unfold b; exact_mod_cast scale_pos k
  have hh := block_range hb hi.1 hi.2.1
  rw [scale_succ_sq] at hi ⊢
  rw [scale_succ] at hh hr ⊢
  push_cast at hh hr ⊢
  change |h - c| ≤ 2 * b at hh
  have hr' : 1000000 * b ≤ R := by unfold R b; linarith only [hr]
  have hE : 0 ≤ E := sub_nonneg.mpr (hw (by omega))
  have sub {a : ℕ} {u v : ℝ} (ha : s ≤ a) (ha' : a + n ≤ s + 4 * n)
      (h0 : Block k z a u v) (h1 : |h - u| ≤ 3 * b) :
      R * (H (a + n) - H a) ≤ model b R (h - u) + (100000 * b ^ 2 + (R ^ 2 / 1000) * E)
        + R ^ 2 * (w (a + n) - w a) := by
    apply local_est hw ih h0 hr' hE h1
    intro j hj
    have hm : Mark H s (4 * n) j := by
      change Mark H a n j at hj
      exact ⟨ha.trans hj.1, lt_of_lt_of_le hj.2.1 ha', hj.2.2⟩
    have hx := sq_sub_le_block_charge hw ht hi hm
    push_cast at hx
    exact hx
  obtain ⟨q0, q1, q2, q3⟩ := sub_blocks hb
  have hx : |h - (c - e * b)| ≤ 3 * b ∧ |h - (c + e * b)| ≤ 3 * b := by
    have hu := abs_le.mp hh
    rcases hb.1 with he|he <;> rw [he, abs_le, abs_le] <;> constructor <;> constructor <;> linarith
  have hu : |h - c| ≤ 3 * b := by linarith
  have f0 := sub (le_refl s) (by omega) q0 hx.1
  have f1 := sub (a:=s + n) (by omega) (by omega) q1 hu
  have f2 := sub (a:=s + 2 * n) (by omega) (by omega) q2 hx.2
  have f3 := sub (a:=s + 3 * n) (by omega) (by omega) q3 hu
  rw [show s + n + n = s + 2 * n by omega] at f1
  rw [show s + 2 * n + n = s + 3 * n by omega] at f2
  rw [show s + 3 * n + n = s + 4 * n by omega] at f3
  rw [show h - (c - e * b) = h - c + e * b by ring] at f0
  rw [show h - (c + e * b) = h - c - e * b by ring] at f2
  change r * (H (s + 4 * n) - H s) ≤ model (2 * b) r (h - c) + r ^ 2 * E
  apply combine_block_energy hbp.le hh hb.1 hE (show R = 63 * r / 64 from rfl)
  unfold E at f0 f1 f2 f3 ⊢
  linarith only [f0, f1, f2, f3]

theorem curve_energy (k : ℕ) : Energy (scale k) (curve k) := by
  intro H w hw hh ht
  have h : ∀ j, BlockEnergyBound j (curve k) H w := by
    intro j
    induction j with
    | zero => exact block_energy_zero hw hh
    | succ j ih => exact block_energy_succ hw ht ih
  have hb : (0 : ℝ) < scale k := by exact_mod_cast scale_pos k
  have he : 0 ≤ w ((scale k) ^ 2) - w 0 := sub_nonneg.mpr (hw (Nat.zero_le _))
  by_cases hm : H 0 < H ((scale k) ^ 2)
  · obtain ⟨i, hi⟩ := marked (show H 0 < H (0 + (scale k) ^ 2) by rwa [zero_add])
    have hd : Block k (curve k) 0 0 1 := by
      refine ⟨Or.inl rfl, ?_⟩
      intro j _
      simp
    have hu := h k hd (le_refl (1000000 * (scale k : ℝ))) hi
    rw [zero_add, sub_zero] at hu
    have hl : tent (scale k) (curve k i) ≤ (scale k : ℝ) :=
      max_le hb.le (sub_le_self _ (abs_nonneg _))
    unfold model at hu
    have hpos : 0 < 1000000 * (scale k : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hu, mul_le_mul_of_nonneg_left hl hpos.le, sq_nonneg (curve k i : ℝ)]
  exact le_trans (sub_nonpos.mpr (le_of_not_gt hm)) (by positivity)

theorem patterns_exist : PatternsExist := by
  intro k
  obtain ⟨p, hp, hc⟩ := offsets_exist (scale k) (curve k) (scale_pos k) (curve_energy k)
  exact ⟨curve k, p, fun i hi ↦ ⟨(edges hi).1.le, hp i hi⟩,
    fun i j hi hj ↦ ⟨curve_squared_increment hi hj, hc i j hi hj⟩⟩

/-- Integer lattice points of positive density with squared distances between successive scaled
squares. -/
theorem lattice_density : (
  let sq := fun (x y : ℤ × ℤ) ↦ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2
  ∃ C T : ℕ, 1 ≤ C ∧ 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
    ∃ (d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d ∧ t * d ^ 2 ≤ C * A.card ∧
      (∀ p ∈ A, sq p (0, 0) ≤ ((d : ℤ) * t ^ 2) ^ 2) ∧
      (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
        ((d : ℤ) * j + 1) ^ 2 ≤ sq p v ∧ sq p v ≤ ((d : ℤ) * (j + 1) - 1) ^ 2)
) :=
  by
    have claim := patterns_exist
    intro sq
    refine ⟨512000000000000, 64, by norm_num, by norm_num, ?_⟩
    intro t ht
    let k := Nat.log 2 (t / 64)
    let b := scale k
    have hb : 0 < b := pow_pos (by decide : 0 < 2) _
    have hl : b ≤ t / 64 := Nat.pow_log_le_self 2 (by omega)
    have hh : t / 64 < b * 2 := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t / 64)
      rw [pow_succ] at h
      exact h
    obtain ⟨z, p, hu, hs⟩ := claim k
    let d := 1000000000000 * b
    let f := latticePoint b z p
    let A := (pointIndices b).image f
    have hd : 4 ≤ d := by unfold d; omega
    have safe : ∀ x ∈ pointIndices b, ∀ y ∈ pointIndices b, x ≠ y → Separated d (f x) (f y) :=
      fun _ hx _ hy h ↦ separate_lattice_points hb hu hs hx hy h
    have hi : Set.InjOn f (pointIndices b : Set (ℕ × ℕ)) := by
      intro i hi j hj e
      by_contra he
      obtain ⟨u, hl', _⟩ := safe i hi j hj he
      rw [e] at hl'
      simp only [squaredDistance, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at hl'
      have hp : 0 < ((d : ℤ) * u + 1) ^ 2 := by positivity
      linarith
    have hc : A.card = b ^ 2 * (250000000000 * b) := by
      unfold A
      rw [Finset.card_image_iff.mpr hi]
      simp [pointIndices]
    refine ⟨d, A, hd, ?_, ?_, ?_⟩
    · rw [hc]
      have h : t ≤ 128 * b := by omega
      unfold d
      exact (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact lattice_point_in_ball hb (by omega) hu hx
    · intro u hu' v hv' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv'
      exact safe x hx y hy (fun h ↦ hne (congrArg f h))

end Lattice

end Erdos953
