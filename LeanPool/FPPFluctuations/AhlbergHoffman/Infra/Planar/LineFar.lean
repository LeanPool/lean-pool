/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.LineWinding
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Far-field sides of lines

* `columnFinite_of_tendsto`: a line both of whose ends go to `s = +∞` meets each column finitely
  often; `tendsto_fst_of_eventually_mem_slopeCone`: so does a simple line whose ends lie
  eventually in cones of the right half-plane.
* `lineWinding_eq_zero_of_col`, `lineWinding_eq_zero_of_col_below`: the winding number vanishes
  above, and (for a line with both ends to the right) below, every visit of a column.
* `exists_isRightOf_of_slopeCone`: a line whose backward end lies eventually in a lower cone and
  whose forward end lies eventually in a higher one has every remote point strictly between the
  cones on its right.
* `finite_setOf_isRightOf_ne`: two lines with the same two tails have the same right side outside
  a finite set.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

variable {ℓ : ℤ → ℤ × ℤ}

/-- A finitely supported function on `ℤ` summed over a window `a, …, a + k - 1`. -/
theorem finsum_eq_sum_range_add (F : ℤ → ℤ) (a : ℤ) (k : ℕ)
    (hF : ∀ n, F n ≠ 0 → a ≤ n ∧ n < a + k) :
    ∑ᶠ n : ℤ, F n = ∑ j ∈ Finset.range k, F (a + j) := by
  rw [finsum_eq_sum_of_support_subset F (s := (Finset.range k).image (fun j : ℕ => a + j))]
  · rw [Finset.sum_image]
    intro x _ y _ h
    simpa using h
  · intro n hn
    obtain ⟨h1, h2⟩ := hF n hn
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨(n - a).toNat, by omega, by omega⟩

/-- Telescoping along consecutive integers. -/
theorem sum_range_sub_int (g : ℤ → ℤ) (a : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (g (a + j) - g (a + j + 1)) = g a - g (a + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [add_assoc]; ring

/-- A line both of whose ends go to `s = +∞` meets each column finitely often. -/
theorem columnFinite_of_tendsto (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop) : ColumnFinite ℓ := by
  intro M
  obtain ⟨a, ha⟩ := (tendsto_atTop.1 hhi (M + 1)).exists_forall_of_atTop
  obtain ⟨b, hb⟩ := (tendsto_atTop.1 hlo (M + 1)).exists_forall_of_atTop
  refine (Set.finite_Icc (-(b : ℤ)) a).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    have := hb (-n).toNat (by omega)
    rw [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at this
    omega
  · by_contra h
    have := ha n.toNat (by omega)
    rw [show ((n.toNat : ℕ) : ℤ) = n by omega] at this
    omega

/-- A line both of whose ends go to `s = +∞` has its first coordinates bounded below. -/
theorem exists_le_fst_of_tendsto (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop) : ∃ m₀, ∀ n, m₀ ≤ (ℓ n).1 := by
  obtain ⟨a, ha⟩ := (tendsto_atTop.1 hhi 0).exists_forall_of_atTop
  obtain ⟨b, hb⟩ := (tendsto_atTop.1 hlo 0).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := exists_bound_range (fun k => -(ℓ (-(b : ℤ) + k)).1) (a + b)
  refine ⟨min (-B) 0, fun n => ?_⟩
  rcases lt_or_ge n (-(b : ℤ)) with h | h
  · have := hb (-n).toNat (by omega)
    rw [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at this
    omega
  · rcases lt_or_ge (a : ℤ) n with h' | h'
    · have := ha n.toNat (by omega)
      rw [show ((n.toNat : ℕ) : ℤ) = n by omega] at this
      omega
    · have := hB (n + b).toNat (by omega)
      rw [show -(b : ℤ) + (((n + b).toNat : ℕ) : ℤ) = n by omega] at this
      omega

/-- Lattice points `z` with `0 < z.1` and `θ₁ z.1 ≤ z.2 ≤ θ₂ z.1`. -/
def slopeCone (θ₁ θ₂ : ℝ) : Set (ℤ × ℤ) :=
  {z | 0 < z.1 ∧ θ₁ * z.1 ≤ z.2 ∧ (z.2 : ℝ) ≤ θ₂ * z.1}

theorem finite_slopeCone_inter (θ₁ θ₂ : ℝ) (S : ℤ) :
    {z : ℤ × ℤ | z ∈ slopeCone θ₁ θ₂ ∧ z.1 ≤ S}.Finite := by
  set C : ℤ := ⌈(|θ₁| + |θ₂|) * |(S : ℝ)|⌉
  refine (Set.finite_Icc ((1 : ℤ), -C) (S, C)).subset fun z hz => ?_
  obtain ⟨⟨h0, h1, h2⟩, hS⟩ := hz
  have hz1 : (0 : ℝ) < z.1 := by exact_mod_cast h0
  have hzS : (z.1 : ℝ) ≤ |(S : ℝ)| := by
    have : (z.1 : ℝ) ≤ S := by exact_mod_cast hS
    exact this.trans (le_abs_self _)
  have hC : (|θ₁| + |θ₂|) * |(S : ℝ)| ≤ C := Int.le_ceil _
  have hb : |(z.2 : ℝ)| ≤ (|θ₁| + |θ₂|) * |(S : ℝ)| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le θ₁
      nlinarith [abs_nonneg θ₂, abs_nonneg θ₁]
    · have := le_abs_self θ₂
      nlinarith [abs_nonneg θ₁, abs_nonneg θ₂]
  have hb' : |(z.2 : ℝ)| ≤ C := hb.trans hC
  rw [abs_le] at hb'
  simp only [Set.mem_Icc, Prod.le_def]
  refine ⟨⟨by omega, ?_⟩, hS, ?_⟩
  · have : ((-C : ℤ) : ℝ) ≤ z.2 := by push_cast; linarith
    exact_mod_cast this
  · exact_mod_cast hb'.2

/-- An injective sequence eventually in a cone of the right half-plane goes to `s = +∞`. -/
theorem tendsto_fst_of_eventually_mem_slopeCone {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    {θ₁ θ₂ : ℝ} (h : ∀ᶠ n in atTop, g n ∈ slopeCone θ₁ θ₂) :
    Tendsto (fun n => (g n).1) atTop atTop := by
  rw [tendsto_atTop]
  intro S
  have hfin := (finite_slopeCone_inter θ₁ θ₂ S).preimage (hg.injOn)
  have h2 : ∀ᶠ n in atTop, g n ∉ {z : ℤ × ℤ | z ∈ slopeCone θ₁ θ₂ ∧ z.1 ≤ S} := by
    rw [← Nat.cofinite_eq_atTop]
    exact hfin.eventually_cofinite_notMem
  filter_upwards [h, h2] with n hn hn2
  by_contra hS
  exact hn2 ⟨hn, by omega⟩

/-! ### Winding numbers above and below the visits of a column -/

/-- The winding number vanishes above every visit of the column of `z`. -/
theorem lineWinding_eq_zero_of_col {z : ℤ × ℤ} (h : ∀ n, (ℓ n).1 = z.1 → (ℓ n).2 ≤ z.2) :
    lineWinding ℓ z = 0 := by
  rw [lineWinding]
  have : (fun n : ℤ => crossing (ℓ n) (ℓ (n + 1)) z) = fun _ => 0 := by
    funext n
    unfold crossing
    split_ifs with h1 h2 h3
    · have := h (n + 1) h2.2; omega
    · have := h n h3.1; omega
    · rfl
    · rfl
  rw [this, finsum_zero]

theorem crossing_eq_colRight_sub_of_gap {p q z : ℤ × ℤ} (h : squareLattice.Adj p q)
    (hz : p.2 = q.2 → (p.1 = z.1 ∨ q.1 = z.1) → z.2 < p.2) :
    crossing p q z = colRight z p - colRight z q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨z1, z2⟩ := z
  rw [squareLattice_adj_iff] at h
  simp only at h hz
  simp only [crossing, colRight]
  split_ifs <;> omega

/-- For a line with both ends to the right, the winding number vanishes below every visit of the
column of `z`. -/
theorem lineWinding_eq_zero_of_col_below (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop) {z : ℤ × ℤ}
    (h : ∀ n, (ℓ n).1 = z.1 → z.2 < (ℓ n).2) : lineWinding ℓ z = 0 := by
  have hc := columnFinite_of_tendsto hlo hhi
  have hpt : ∀ n, crossing (ℓ n) (ℓ (n + 1)) z = colRight z (ℓ n) - colRight z (ℓ (n + 1)) := by
    intro n
    apply crossing_eq_colRight_sub_of_gap (hadj n)
    intro he hcol
    rcases hcol with hcol | hcol
    · exact h n hcol
    · rw [he]; exact h (n + 1) hcol
  obtain ⟨K₁, hK₁⟩ := hc.exists_window {z.1, z.1 + 1}
  obtain ⟨a, ha⟩ := (tendsto_atTop.1 hhi (z.1 + 1)).exists_forall_of_atTop
  obtain ⟨b, hb⟩ := (tendsto_atTop.1 hlo (z.1 + 1)).exists_forall_of_atTop
  set K := max K₁ (max a b) with hK
  rw [lineWinding, finsum_eq_sum_range_add _ (-(K : ℤ)) (2 * K)]
  · simp only [hpt]
    rw [sum_range_sub_int (fun n => colRight z (ℓ n))]
    have e1 : colRight z (ℓ (-(K : ℤ))) = 1 := by
      unfold colRight; rw [ite_eq_left]; exact hb K (by omega)
    have e2 : colRight z (ℓ (-(K : ℤ) + ((2 * K : ℕ) : ℤ))) = 1 := by
      unfold colRight; rw [ite_eq_left]
      rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = ((K : ℕ) : ℤ) by push_cast; ring]
      exact ha K (by omega)
    simp only [e1, e2, sub_self]
  · intro n hn
    rw [hpt] at hn
    by_cases hn1 : (ℓ n).1 = z.1 ∨ (ℓ n).1 = z.1 + 1
    · have := hK₁ n (by rcases hn1 with h | h <;> simp [h]); omega
    · by_cases hn2 : (ℓ (n + 1)).1 = z.1 ∨ (ℓ (n + 1)).1 = z.1 + 1
      · have := hK₁ (n + 1) (by rcases hn2 with h | h <;> simp [h]); omega
      · exfalso
        apply hn
        have := hadj n
        rw [squareLattice_adj_iff] at this
        unfold colRight
        split_ifs <;> omega

theorem crossing_eq_zero_of_low {p q z : ℤ × ℤ} (h : squareLattice.Adj p q)
    (hlow : p.2 = q.2 → (p.1 = z.1 ∨ q.1 = z.1) → p.2 ≤ z.2) : crossing p q z = 0 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨z1, z2⟩ := z
  simp only at hlow
  simp only [crossing]
  split_ifs with h1 h2 h3
  · have := hlow h1.1 (Or.inr h2.2); omega
  · have := hlow h1.1 (Or.inl h3.1); omega
  · rfl
  · rfl

/-! ### Remote points between two cones -/

/-- A line whose backward end lies eventually in a lower cone and whose forward end lies
eventually in a higher one has every remote point strictly between the cones on its right. -/
theorem exists_isRightOf_of_slopeCone (hℓ : IsLine squareLattice ℓ)
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (hlo : ∀ᶠ n in atBot, ℓ n ∈ slopeCone θ₁ θ₂)
    (hhi : ∀ᶠ n in atTop, ℓ n ∈ slopeCone θ₃ θ₄) :
    ∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ z.1 → θ₂ * z.1 < z.2 → (z.2 : ℝ) < θ₃ * z.1 →
      IsRightOf ℓ z := by
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.1 hlo
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.1 hhi
  set n₀ : ℕ := (|a₁| + |a₂|).toNat with hn₀
  have hn₀' : (n₀ : ℤ) = |a₁| + |a₂| := Int.toNat_of_nonneg (by positivity)
  have hlo' : ∀ n : ℤ, n ≤ -(n₀ : ℤ) → ℓ n ∈ slopeCone θ₁ θ₂ := fun n hn =>
    ha₁ n (by have := neg_abs_le a₁; have := abs_nonneg a₂; omega)
  have hhi' : ∀ n : ℤ, (n₀ : ℤ) ≤ n → ℓ n ∈ slopeCone θ₃ θ₄ := fun n hn =>
    ha₂ n (by have := le_abs_self a₂; have := abs_nonneg a₁; omega)
  have hloT : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop :=
    tendsto_fst_of_eventually_mem_slopeCone (g := fun n : ℕ => ℓ (-(n : ℤ)))
      (fun x y h => by have := hℓ.injective h; omega)
      (eventually_atTop.2 ⟨n₀, fun n hn => hlo' _ (by omega)⟩)
  have hhiT : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop :=
    tendsto_fst_of_eventually_mem_slopeCone (g := fun n : ℕ => ℓ n)
      (fun x y h => by have := hℓ.injective h; omega)
      (eventually_atTop.2 ⟨n₀, fun n hn => hhi' _ (by omega)⟩)
  have hc := columnFinite_of_tendsto hloT hhiT
  obtain ⟨S₀, hS₀⟩ := exists_bound_range (fun k => (ℓ (-(n₀ : ℤ) + k)).1) (2 * n₀)
  have hmid : ∀ n : ℤ, -(n₀ : ℤ) ≤ n → n ≤ n₀ → (ℓ n).1 < S₀ := fun n h1 h2 => by
    have := hS₀ (n + n₀).toNat (by omega)
    rwa [show -(n₀ : ℤ) + (((n + n₀).toNat : ℕ) : ℤ) = n by omega] at this
  refine ⟨max S₀ 1, fun z hR hz2 hz3 => ?_⟩
  have hz1 : S₀ ≤ z.1 := le_trans (le_max_left _ _) hR
  have hzpos : (0 : ℝ) < z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by omega)
  -- `z` is off the line
  have hz : z ∉ Set.range ℓ := by
    rintro ⟨n, rfl⟩
    rcases le_or_gt (n₀ : ℤ) n with h | h
    · have := (hhi' n h).2.1; linarith
    · rcases le_or_gt n (-(n₀ : ℤ)) with h' | h'
      · have := (hlo' n h').2.2; linarith
      · have := hmid n h'.le h.le; omega
  -- the winding number is `-1`
  have hpt : ∀ n, crossing (ℓ n) (ℓ (n + 1)) z =
      if (n₀ : ℤ) ≤ n then colRight z (ℓ n) - colRight z (ℓ (n + 1)) else 0 := by
    intro n
    split_ifs with hn
    · apply crossing_eq_colRight_sub_of_gap (hℓ.adj n)
      intro he hcol
      have key : ∀ m : ℤ, (n₀ : ℤ) ≤ m → (ℓ m).1 = z.1 → z.2 < (ℓ m).2 := by
        intro m hm hm1
        have h3 := (hhi' m hm).2.1
        rw [hm1] at h3
        have : (z.2 : ℝ) < (ℓ m).2 := by linarith
        exact_mod_cast this
      rcases hcol with hcol | hcol
      · exact key n hn hcol
      · rw [he]; exact key (n + 1) (by omega) hcol
    · by_cases hn' : n < -(n₀ : ℤ)
      · apply crossing_eq_zero_of_low (hℓ.adj n)
        intro he hcol
        have low : ∀ m : ℤ, m ≤ -(n₀ : ℤ) → (ℓ m).1 = z.1 → (ℓ m).2 ≤ z.2 := by
          intro m hm hm1
          have h3 := (hlo' m hm).2.2
          rw [hm1] at h3
          have : ((ℓ m).2 : ℝ) < z.2 := by linarith
          exact_mod_cast this.le
        rcases hcol with hcol | hcol
        · exact low n (by omega) hcol
        · rw [he]; exact low (n + 1) (by omega) hcol
      · apply crossing_eq_zero_of_fst_ne
        left
        have h1 := hmid n (by omega) (by omega)
        omega
  obtain ⟨K₁, hK₁⟩ := hc.exists_window {z.1, z.1 + 1}
  obtain ⟨a, ha⟩ := (tendsto_atTop.1 hhiT (z.1 + 1)).exists_forall_of_atTop
  set k : ℕ := max K₁ a with hk
  have hW : lineWinding ℓ z = -1 := by
    rw [lineWinding, finsum_eq_sum_range_add _ (n₀ : ℤ) k]
    · have e : ∀ j ∈ Finset.range k, crossing (ℓ ((n₀ : ℤ) + j)) (ℓ ((n₀ : ℤ) + j + 1)) z =
          colRight z (ℓ ((n₀ : ℤ) + j)) - colRight z (ℓ ((n₀ : ℤ) + j + 1)) := by
        intro j _
        rw [hpt, ite_eq_left (by omega)]
      rw [Finset.sum_congr rfl e, sum_range_sub_int (fun n => colRight z (ℓ n))]
      have e1 : colRight z (ℓ (n₀ : ℤ)) = 0 := by
        unfold colRight; rw [ite_eq_right]
        have := hmid n₀ (by omega) le_rfl
        omega
      have e2 : colRight z (ℓ ((n₀ : ℤ) + (k : ℤ))) = 1 := by
        unfold colRight; rw [ite_eq_left]
        have := ha (n₀ + k) (by omega)
        push_cast at this; exact this
      simp only [e1, e2]
      norm_num
    · intro n hn
      rw [hpt] at hn
      split_ifs at hn with h0
      · refine ⟨h0, ?_⟩
        by_cases hn1 : (ℓ n).1 = z.1 ∨ (ℓ n).1 = z.1 + 1
        · have := hK₁ n (by rcases hn1 with h | h <;> simp [h]); omega
        · exfalso
          apply hn
          have := hℓ.adj n
          rw [squareLattice_adj_iff] at this
          unfold colRight
          split_ifs <;> omega
      · exact absurd rfl hn
  rcases isLeftOf_or_isRightOf hℓ hz with hL | hRt
  · have h1 := IsLeftOf.lineWinding_eq hℓ hc hL
    rcases leftValue_eq_zero_or_one hℓ hc with h2 | h2 <;> omega
  · exact hRt

/-! ### Lines with the same two tails -/

theorem crossSum_sub_eq_zero_of_notMem_Icc {u v : ℤ × ℤ} (P Q : squareLattice.Walk u v)
    {a b z : ℤ × ℤ} (hP : ∀ x ∈ P.support, x ∈ Set.Icc a b)
    (hQ : ∀ x ∈ Q.support, x ∈ Set.Icc a b) (hz : z ∉ Set.Icc a b) :
    crossSum P z = crossSum Q z := by
  simp only [Set.mem_Icc, Prod.le_def, not_and_or, not_le] at hz hP hQ
  rcases hz with (hz | hz) | (hz | hz)
  · rw [crossSum_eq_zero_of_support P (Or.inl fun x hx => by have := hP x hx; omega),
      crossSum_eq_zero_of_support Q (Or.inl fun x hx => by have := hQ x hx; omega)]
  · rw [crossSum_eq_colRight_sub P fun x hx => by have := hP x hx; omega,
      crossSum_eq_colRight_sub Q fun x hx => by have := hQ x hx; omega]
  · rw [crossSum_eq_zero_of_support P (Or.inl fun x hx => by have := hP x hx; omega),
      crossSum_eq_zero_of_support Q (Or.inl fun x hx => by have := hQ x hx; omega)]
  · rw [crossSum_eq_zero_of_support P (Or.inr (Or.inr fun x hx => by have := hP x hx; omega)),
      crossSum_eq_zero_of_support Q (Or.inr (Or.inr fun x hx => by have := hQ x hx; omega))]

/-- Every finite set of lattice points lies in a box. -/
theorem exists_Icc_of_list (L : List (ℤ × ℤ)) : ∃ a b : ℤ × ℤ, ∀ x ∈ L, x ∈ Set.Icc a b := by
  obtain ⟨M1, h1⟩ := exists_bound_list L (fun x => x.1)
  obtain ⟨M2, h2⟩ := exists_bound_list L (fun x => x.2)
  obtain ⟨M3, h3⟩ := exists_bound_list L (fun x => -x.1)
  obtain ⟨M4, h4⟩ := exists_bound_list L (fun x => -x.2)
  refine ⟨(-M3, -M4), (M1, M2), fun x hx => ?_⟩
  have := h1 x hx; have := h2 x hx; have := h3 x hx; have := h4 x hx
  simp only [Set.mem_Icc, Prod.le_def]
  omega

/-- Two lines with the same two tails have the same right side outside a finite set. -/
theorem finite_setOf_isRightOf_ne {ℓ' : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (hℓ' : IsLine squareLattice ℓ') (hp : ColumnFinite ℓ) (hp' : ColumnFinite ℓ')
    (hfwd : ∃ i j : ℤ, ∀ n : ℕ, ℓ (i + n) = ℓ' (j + n))
    (hbwd : ∃ i j : ℤ, ∀ n : ℕ, ℓ (i - n) = ℓ' (j - n)) :
    {z | ¬ (IsRightOf ℓ z ↔ IsRightOf ℓ' z)}.Finite := by
  obtain ⟨i, j, hij⟩ := hfwd
  obtain ⟨i₀, j₀, hij₀⟩ := hbwd
  -- normalise so that the backward junction comes before the forward one
  set d : ℕ := (|i₀| + |i| + 1).toNat with hd
  set i' : ℤ := i₀ - d with hi'
  set j' : ℤ := j₀ - d with hj'
  have hb : ∀ n : ℕ, ℓ (i' - n) = ℓ' (j' - n) := fun n => by
    have := hij₀ (d + n); push_cast at this; rw [hi', hj']; convert this using 2 <;> ring
  have hii : i' < i := by rw [hi']; have := le_abs_self i₀; have := neg_abs_le i; omega
  have hjj : j' < j := by
    by_contra h
    simp only [not_lt] at h
    have e1 := hb 0
    have e2 := hij (j' - j).toNat
    simp only [Nat.cast_zero, sub_zero] at e1
    rw [show j + (((j' - j).toNat : ℕ) : ℤ) = j' by omega, ← e1] at e2
    have := hℓ.injective e2
    omega
  set L : ℕ := (i - i').toNat with hL
  set L' : ℕ := (j - j').toNat with hL'
  -- the two middle walks have the same endpoints
  let f : ℕ → ℤ × ℤ := fun k => ℓ (i' + k)
  let f' : ℕ → ℤ × ℤ := fun k => ℓ' (j' + k)
  have hf : ∀ k, squareLattice.Adj (f k) (f (k + 1)) := fun k => by
    have := hℓ.adj (i' + k); simpa [f, add_assoc] using this
  have hf' : ∀ k, squareLattice.Adj (f' k) (f' (k + 1)) := fun k => by
    have := hℓ'.adj (j' + k); simpa [f', add_assoc] using this
  have hs : f 0 = f' 0 := by simpa [f, f'] using hb 0
  have ht : f (0 + L) = f' (0 + L') := by
    simp only [f, f', zero_add, hL, hL']
    rw [show i' + (((i - i').toNat : ℕ) : ℤ) = i by omega,
      show j' + (((j - j').toNat : ℕ) : ℤ) = j by omega]
    simpa using hij 0
  let P := seqWalk f hf 0 L
  let Q := (seqWalk f' hf' 0 L').copy hs.symm ht.symm
  obtain ⟨a, b, hab⟩ := exists_Icc_of_list (P.support ++ Q.support)
  have hPab : ∀ x ∈ P.support, x ∈ Set.Icc a b := fun x hx => hab x (List.mem_append_left _ hx)
  have hQab : ∀ x ∈ Q.support, x ∈ Set.Icc a b := fun x hx => hab x (List.mem_append_right _ hx)
  -- outside the box, both lines have the same winding number
  have hWeq : ∀ z ∉ Set.Icc a b, lineWinding ℓ z = lineWinding ℓ' z := by
    intro z hz
    obtain ⟨K, hK⟩ := hp.exists_window {z.1, z.1 + 1}
    obtain ⟨K', hK'⟩ := hp'.exists_window {z.1, z.1 + 1}
    set P₀ : ℕ := (|i'| + |j'| + K + K' + 1).toNat with hP₀
    set Q₀ : ℕ := (|i| + |j| + K + K' + 1).toNat with hQ₀
    have hP₀' : (P₀ : ℤ) = |i'| + |j'| + K + K' + 1 := Int.toNat_of_nonneg (by positivity)
    have hQ₀' : (Q₀ : ℤ) = |i| + |j| + K + K' + 1 := Int.toNat_of_nonneg (by positivity)
    have a1 := le_abs_self i'; have a2 := neg_abs_le i'
    have a3 := le_abs_self j'; have a4 := neg_abs_le j'
    have a5 := le_abs_self i; have a6 := neg_abs_le i
    have a7 := le_abs_self j; have a8 := neg_abs_le j
    have hLL : (L : ℤ) = i - i' := Int.toNat_of_nonneg (by omega)
    have hLL' : (L' : ℤ) = j - j' := Int.toNat_of_nonneg (by omega)
    have hsplit : ∀ (F : ℤ → ℤ) (c c' : ℤ) (m : ℕ), c' = c + m →
        ∑ k ∈ Finset.range (P₀ + m + Q₀), F (c - P₀ + k) =
          ∑ k ∈ Finset.range P₀, F (c - P₀ + k) + ∑ k ∈ Finset.range m, F (c + k) +
            ∑ k ∈ Finset.range Q₀, F (c' + k) := by
      intro F c c' m hc'
      rw [Finset.sum_range_add, Finset.sum_range_add]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; push_cast; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; rw [hc']; push_cast; ring
    have hW1 : lineWinding ℓ z = ∑ k ∈ Finset.range (P₀ + L + Q₀),
        crossing (ℓ (i' - P₀ + k)) (ℓ (i' - P₀ + k + 1)) z := by
      rw [lineWinding, finsum_eq_sum_range_add _ (i' - P₀) (P₀ + L + Q₀)]
      intro n hn
      have := hK n (by rcases crossing_ne_zero_fst hn with h | h <;> simp [h])
      push_cast; omega
    have hW2 : lineWinding ℓ' z = ∑ k ∈ Finset.range (P₀ + L' + Q₀),
        crossing (ℓ' (j' - P₀ + k)) (ℓ' (j' - P₀ + k + 1)) z := by
      rw [lineWinding, finsum_eq_sum_range_add _ (j' - P₀) (P₀ + L' + Q₀)]
      intro n hn
      have := hK' n (by rcases crossing_ne_zero_fst hn with h | h <;> simp [h])
      push_cast; omega
    rw [hW1, hW2, hsplit (fun n => crossing (ℓ n) (ℓ (n + 1)) z) i' i L (by omega),
      hsplit (fun n => crossing (ℓ' n) (ℓ' (n + 1)) z) j' j L' (by omega)]
    have hback : ∑ k ∈ Finset.range P₀, crossing (ℓ (i' - P₀ + k)) (ℓ (i' - P₀ + k + 1)) z =
        ∑ k ∈ Finset.range P₀, crossing (ℓ' (j' - P₀ + k)) (ℓ' (j' - P₀ + k + 1)) z := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have e1 := hb (P₀ - k)
      have e2 := hb (P₀ - k - 1)
      rw [show i' - ((P₀ - k : ℕ) : ℤ) = i' - P₀ + k by omega,
        show j' - ((P₀ - k : ℕ) : ℤ) = j' - P₀ + k by omega] at e1
      rw [show i' - ((P₀ - k - 1 : ℕ) : ℤ) = i' - P₀ + k + 1 by omega,
        show j' - ((P₀ - k - 1 : ℕ) : ℤ) = j' - P₀ + k + 1 by omega] at e2
      rw [e1, e2]
    have hfwd' : ∑ k ∈ Finset.range Q₀, crossing (ℓ (i + k)) (ℓ (i + k + 1)) z =
        ∑ k ∈ Finset.range Q₀, crossing (ℓ' (j + k)) (ℓ' (j + k + 1)) z := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 := hij k
      have e2 := hij (k + 1)
      push_cast at e2
      rw [e1, ← add_assoc, ← add_assoc] at *
      rw [e2]
    have hmid : ∑ k ∈ Finset.range L, crossing (ℓ (i' + k)) (ℓ (i' + k + 1)) z =
        ∑ k ∈ Finset.range L', crossing (ℓ' (j' + k)) (ℓ' (j' + k + 1)) z := by
      have h1 := crossSum_seqWalk f hf 0 L z
      have h2 := crossSum_seqWalk f' hf' 0 L' z
      simp only [f, f', zero_add] at h1 h2
      have h3 : crossSum P z = crossSum Q z :=
        crossSum_sub_eq_zero_of_notMem_Icc P Q hPab hQab hz
      rw [crossSum_copy] at h3
      have e1 : ∀ k : ℕ, ℓ (i' + ((k + 1 : ℕ) : ℤ)) = ℓ (i' + k + 1) := fun k => by
        push_cast; rw [add_assoc]
      have e2 : ∀ k : ℕ, ℓ' (j' + ((k + 1 : ℕ) : ℤ)) = ℓ' (j' + k + 1) := fun k => by
        push_cast; rw [add_assoc]
      simp only [e1, e2] at h1 h2
      rw [← h1, ← h2]
      exact h3
    rw [hback, hfwd', hmid]
  -- the left values agree, by a step of the common forward tail far outside the box
  have hfinpre : {n : ℕ | ℓ (i + n) ∈ Set.Icc (a - (2, 2)) (b + (2, 2))}.Finite :=
    (Set.finite_Icc _ _).preimage (fun x _ y _ h => by
      have := hℓ.injective h; omega)
  obtain ⟨k, hk⟩ := (hfinpre.union (hfinpre.preimage (f := fun n : ℕ => n + 1)
    (fun x _ y _ h => by simpa using h))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or] at hk
  have hface : leftFace (ℓ (i + k)) (ℓ (i + k + 1)) ∉ Set.Icc a b := by
    intro hmem
    apply hk.1
    have hadj := hℓ.adj (i + k)
    rw [squareLattice_adj_iff] at hadj
    simp only [leftFace, Set.mem_Icc, Prod.le_def] at hmem ⊢
    generalize ℓ (i + k) = p at *
    generalize ℓ (i + k + 1) = q at *
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at hadj hmem ⊢
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [dirIndex, face, Prod.ext_iff] at hmem ⊢ <;> omega
  have hlv : leftValue ℓ = leftValue ℓ' := by
    rw [← lineWinding_leftFace hℓ hp (i + k), hWeq _ hface, hij k,
      show i + (k : ℤ) + 1 = i + ((k + 1 : ℕ) : ℤ) by push_cast; ring, hij (k + 1),
      show j + ((k + 1 : ℕ) : ℤ) = j + k + 1 by push_cast; ring,
      lineWinding_leftFace hℓ' hp' (j + k)]
  -- outside the box and the middle vertices, the right sides agree
  have hrange : ∀ z ∉ Set.Icc a b, (z ∈ Set.range ℓ ↔ z ∈ Set.range ℓ') := by
    intro z hzab
    constructor
    · rintro ⟨n, rfl⟩
      rcases le_or_gt i n with h | h
      · refine ⟨j + (n - i), ?_⟩
        have := hij (n - i).toNat
        rw [show i + (((n - i).toNat : ℕ) : ℤ) = n by omega,
          show j + (((n - i).toNat : ℕ) : ℤ) = j + (n - i) by omega] at this
        exact this.symm
      · rcases le_or_gt n i' with h' | h'
        · refine ⟨j' - (i' - n), ?_⟩
          have := hb (i' - n).toNat
          rw [show i' - (((i' - n).toNat : ℕ) : ℤ) = n by omega,
            show j' - (((i' - n).toNat : ℕ) : ℤ) = j' - (i' - n) by omega] at this
          exact this.symm
        · exfalso
          apply hzab
          apply hPab
          rw [mem_support_seqWalk_iff]
          refine ⟨(n - i').toNat, by omega, ?_⟩
          simp only [f, zero_add]
          congr 1; omega
    · rintro ⟨n, rfl⟩
      rcases le_or_gt j n with h | h
      · refine ⟨i + (n - j), ?_⟩
        have := hij (n - j).toNat
        rw [show j + (((n - j).toNat : ℕ) : ℤ) = n by omega,
          show i + (((n - j).toNat : ℕ) : ℤ) = i + (n - j) by omega] at this
        exact this
      · rcases le_or_gt n j' with h' | h'
        · refine ⟨i' - (j' - n), ?_⟩
          have := hb (j' - n).toNat
          rw [show j' - (((j' - n).toNat : ℕ) : ℤ) = n by omega,
            show i' - (((j' - n).toNat : ℕ) : ℤ) = i' - (j' - n) by omega] at this
          exact this
        · exfalso
          apply hzab
          apply hQab
          rw [Walk.support_copy, mem_support_seqWalk_iff]
          refine ⟨(n - j').toNat, by omega, ?_⟩
          simp only [f', zero_add]
          congr 1; omega
  refine (Set.finite_Icc a b).subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq] at hz
  by_contra hzab
  apply hz
  by_cases hz1 : z ∈ Set.range ℓ
  · have hz2 := (hrange z hzab).1 hz1
    constructor
    · intro h; exact absurd hz1 h.notMem_range
    · intro h; exact absurd hz2 h.notMem_range
  · have hz2 : z ∉ Set.range ℓ' := fun h => hz1 ((hrange z hzab).2 h)
    rw [isRightOf_iff_lineWinding hℓ hp hz1, isRightOf_iff_lineWinding hℓ' hp' hz2,
      hWeq z hzab, hlv]

end AhlbergHoffman.Planar
