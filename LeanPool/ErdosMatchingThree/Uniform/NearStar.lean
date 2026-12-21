/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Uniform.Slice
public import LeanPool.ErdosMatchingThree.Uniform.Families
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
NearStar.lean — the Near-Star Lemma.  No shiftedness is needed.

  * `near_star_core`    α has at least 3r - 1 points, D consists of r-sets,
    M₁ and M₂ of (r-1)-sets, and X ∈ M₁ or Y ∈ M₂ whenever
                        E ∈ D, X, Y are pairwise disjoint.  If D ≠ ∅ and |M₁| + |M₂| ≤ (2/25)
                          C(|α|, r-1), then |D| < |M₁| + |M₂|.
  * `near_star_lemma`   the statement for a family F of r-subsets of [n] without three pairwise
    disjoint members and a pair of points u, v

  Proof.  f = 1_{M₁} + 1_{M₂}, T f(E) = average of f over the (r-1)-sets disjoint from E.  Then T f
    ≥ 1 on D, and Chebyshev's inequality
  bounds |D| by the variance of T f.  Write f = e + ℓ + g with ℓ linear and g orthogonal to all
    linear functions.  T contracts g by
  σ₂² ≤ 1/16 by `slice_contract`. The level-one estimate from `slice_mgf` bounds ℓ.
-/

@[expose] public section


open Finset

namespace UniformEMC

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Linear functions on a level -/

/-- The linear function `S ↦ ∑_{x ∈ S} c_x` on the sets of size `j`. -/
def li (j : ℕ) (c : α → ℝ) (S : Finset α) : ℝ := if #S = j then ∑ x ∈ S, c x else 0

/-- The constant function `1` on the sets of size `j`. -/
def cs (j : ℕ) (S : Finset α) : ℝ := if #S = j then 1 else 0

omit [DecidableEq α] [Fintype α] in
lemma lev_li (j : ℕ) (c : α → ℝ) : Lev j (li j c) := by
  classical
  exact fun _ hS => ite_eq_right hS

omit [DecidableEq α] [Fintype α] in
lemma lev_cs (j : ℕ) : Lev j (cs j : Finset α → ℝ) := by
  classical
  exact fun _ hS => ite_eq_right hS

/-- The number of sets of size `j + 1` that contain `x` and not `y`. -/
lemma card_sep {x y : α} (h : x ≠ y) (j : ℕ) :
    #(univ.filter fun S : Finset α => #S = j + 1 ∧ x ∈ S ∧ y ∉ S) = (Fintype.card α - 2).choose j
      := by
  have e : #(({x, y} : Finset α)ᶜ) = Fintype.card α - 2 := by rw [card_compl, card_pair h]
  rw [← e, ← card_powersetCard]
  refine card_bij' (fun S _ => S.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨h1, h2, h3⟩ := hS
    refine mem_powersetCard.mpr ⟨fun z hz => ?_, by rw [card_erase_of_mem h2, h1]; rfl⟩
    rw [mem_erase] at hz
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
    exact ⟨hz.1, fun h' => h3 (h' ▸ hz.2)⟩
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hT
    have hx : x ∉ T := fun h' => by simpa using h1 h'
    have hy : y ∉ T := fun h' => by simpa using h1 h'
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [card_insert_of_notMem hx, h2], mem_insert_self _ _, by simp [h.symm, hy]⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact insert_erase hS.2.1
  · intro T hT
    have hx : x ∉ T := fun h' => by simpa using (mem_powersetCard.mp hT).1 h'
    exact erase_insert hx

/-- The number of sets of size `j + 1` that contain `x`. -/
lemma sum_cs_mem (j : ℕ) (x : α) : ∑ S : Finset α, (if x ∈ S then cs (j + 1) S else 0) =
    (Fintype.card α - 1).choose j := by
  have e : #(({x} : Finset α)ᶜ) = Fintype.card α - 1 := by rw [card_compl, card_singleton]
  have h1 : ∑ S : Finset α, (if x ∈ S then cs (j + 1) S else (0 : ℝ)) = #(univ.filter fun S :
    Finset α => x ∈ S ∧ #S = j + 1) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun S _ => ?_
    unfold cs
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [h1, ← e, ← card_powersetCard]
  congr 1
  refine card_bij' (fun S _ => S.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    refine mem_powersetCard.mpr ⟨fun z hz => ?_, by rw [card_erase_of_mem hS.1, hS.2]; rfl⟩
    simpa using ne_of_mem_erase hz
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hT
    have hx : x ∉ T := fun h' => by simpa using h1 h'
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨mem_insert_self _ _, by rw [card_insert_of_notMem hx, h2]⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact insert_erase hS.1
  · intro T hT
    have hx : x ∉ T := fun h' => by simpa using (mem_powersetCard.mp hT).1 h'
    exact erase_insert hx

/-- The sum of a linear function with `∑ c = 0` over the sets that contain `x`. -/
lemma sum_li_mem {c : α → ℝ} (hc : ∑ x, c x = 0) (j : ℕ) (x : α) :
    ∑ S, (if x ∈ S then li (j + 1) c S else 0) = (Fintype.card α - 2).choose j * c x := by
  have h1 : ∀ S : Finset α, (if x ∈ S then li (j + 1) c S else 0) = -∑ y,
    (if #S = j + 1 ∧ x ∈ S ∧ y ∉ S then c y else 0) := by
    intro S
    unfold li
    by_cases h1 : x ∈ S <;> by_cases h2 : #S = j + 1
    · rw [ite_eq_left h1, ite_eq_left h2]
      have e1 : ∑ y, (if #S = j + 1 ∧ x ∈ S ∧ y ∉ S then c y else 0) = ∑ y ∈ Sᶜ, c y := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext y
        simp [h1, h2]
      rw [e1]
      linarith [sum_add_sum_compl S c]
    · rw [ite_eq_left h1, ite_eq_right h2]
      simp [h2]
    · rw [ite_eq_right h1]
      simp [h1]
    · rw [ite_eq_right h1]
      simp [h1]
  rw [sum_congr rfl fun S _ => h1 S, sum_neg_distrib, sum_comm]
  have h2 : ∀ y : α, ∑ S : Finset α, (if #S = j + 1 ∧ x ∈ S ∧ y ∉ S then c y else 0) =
      (Fintype.card α - 2).choose j * c y - (if x = y then (Fintype.card α - 2).choose j * c y else
        0) := by
    intro y
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    split_ifs with hxy
    · subst hxy
      have : (univ.filter fun S : Finset α => #S = j + 1 ∧ x ∈ S ∧ x ∉ S) = ∅ := by
        rw [filter_eq_empty_iff]
        tauto
      rw [this]
      simp
    · rw [card_sep hxy, sub_zero]
  rw [sum_congr rfl fun y _ => h2 y, sum_sub_distrib, ← mul_sum, hc, sum_ite_eq]
  simp

/-- The inner product with a linear function. -/
lemma sum_mul_li {j : ℕ} {g : Finset α → ℝ} (h : Lev j g) (c : α → ℝ) :
    ∑ S, g S * li j c S = ∑ x, c x * ∑ S, (if x ∈ S then g S else 0) := by
  have e : ∀ S, g S * li j c S = ∑ x, (if x ∈ S then g S * c x else 0) := by
    intro S
    by_cases hS : #S = j
    · rw [li, ite_eq_left hS, mul_sum, sum_ite_mem, univ_inter]
    · rw [h S hS]
      simp
  rw [sum_congr rfl fun S _ => e S, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs
  · ring
  · simp

omit [DecidableEq α] in
lemma sum_li {c : α → ℝ} (hc : ∑ x, c x = 0) (j : ℕ) : ∑ S, li (j + 1) c S = 0 := by
  classical
  have h1 := sum_mul_li (lev_li (j + 1) c) (fun _ => (1 : ℝ))
  have h2 : ∀ S : Finset α, li (j + 1) c S * li (j + 1) (fun _ => (1 : ℝ)) S = (j + 1) * li (j + 1)
    c S := by
    intro S
    by_cases hS : #S = j + 1
    · simp only [li, hS, ite_true, sum_const, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · simp [li, hS]
  have h3 : ∑ x, (1 : ℝ) * ∑ S, (if x ∈ S then li (j + 1) c S else 0) = 0 := by
    simp only [one_mul]
    rw [sum_congr rfl fun x _ => sum_li_mem hc j x, ← mul_sum, hc, mul_zero]
  rw [sum_congr rfl fun S _ => h2 S, ← mul_sum, h3] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

omit [DecidableEq α] in
lemma nsq_li {c : α → ℝ} (hc : ∑ x, c x = 0) (j : ℕ) : nsq (li (j + 1) c) = (Fintype.card α -
    2).choose j * ∑ x, c x ^ 2 := by
  classical
  have h1 := sum_mul_li (lev_li (j + 1) c) c
  rw [nsq, sum_congr rfl fun S _ => sq (li (j + 1) c S), h1, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_li_mem hc]
  ring

/-! ### Averages of constants and of linear functions -/

omit [DecidableEq α] [Fintype α] in
lemma lv_add (j k : ℕ) (f g : Finset α → ℝ) (Z : Finset α) : lv j k (fun S =>
    f S + g S) Z = lv j k f Z + lv j k g Z := by
  classical
  unfold lv av
  split_ifs
  · rw [sum_add_distrib, add_div]
  · simp

omit [DecidableEq α] [Fintype α] in
lemma lv_smul (j k : ℕ) (a : ℝ) (f : Finset α → ℝ) (Z : Finset α) : lv j k (fun S =>
    a * f S) Z = a * lv j k f Z := by
  classical
  unfold lv av
  split_ifs
  · rw [← mul_sum, mul_div_assoc]
  · simp

omit [DecidableEq α] [Fintype α] in
lemma lv_cs {j k : ℕ} (hk : k ≤ j) : lv j k (cs k : Finset α → ℝ) = cs j := by
  classical
  funext Z
  unfold lv av
  by_cases hZ : #Z = j
  · have c1 : (j.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [ite_eq_left hZ, hZ, cs, ite_eq_left hZ, div_eq_one_iff_eq c1,
      sum_congr rfl (g := fun _ => (1 : ℝ)) (fun X hX => show cs k X = 1 from ite_eq_left
        (mem_powersetCard.mp hX).2), sum_const,
      card_powersetCard, hZ]
    simp
  · rw [ite_eq_right hZ, cs, ite_eq_right hZ]

omit [Fintype α] in
lemma up_li (j : ℕ) (c : α → ℝ) (Z : Finset α) : up (li j c) Z = j * li (j + 1) c Z := by
  by_cases hZ : #Z = j + 1
  · have e : ∀ z ∈ Z, li j c (Z.erase z) = ∑ x ∈ Z, c x - c z := by
      intro z hz
      rw [li, ite_eq_left (by rw [card_erase_of_mem hz, hZ]; rfl), ← add_sum_erase Z c hz]
      ring
    rw [up, sum_congr rfl e, sum_sub_distrib, sum_const, hZ, li, ite_eq_left hZ, nsmul_eq_mul]
    push_cast
    ring
  · rw [(lev_li j c).up Z hZ, li, ite_eq_right hZ, mul_zero]

omit [DecidableEq α] [Fintype α] in
lemma lv_li {k : ℕ} (hk : 1 ≤ k) (c : α → ℝ) {j : ℕ} (hj : k ≤ j) (Z : Finset α) : lv j k (li k c)
    Z = k / j * li j c Z := by
  classical
  induction j, hj using Nat.le_induction generalizing Z with
  | base =>
    have : (k : ℝ) ≠ 0 := by positivity
    rw [lv_self (lev_li k c), div_self this, one_mul]
  | succ j hj ih =>
    have h1 := up_lv hj (li k c) Z
    have h2 : up (lv j k (li k c)) Z = k / j * up (li j c) Z := by
      rw [up, up, mul_sum]
      exact sum_congr rfl fun z _ => ih _
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hk.trans hj
    rw [h2, up_li] at h1
    have h3 : ((j : ℝ) + 1) * lv (j + 1) k (li k c) Z = k * li (j + 1) c Z := by
      rw [← h1]
      field_simp
    push_cast
    field_simp
    linarith

/-! ### The level-1 inequality -/

omit [DecidableEq α] in
/-- A function `0 ≤ f ≤ 2` on the `k`-sets with mean `e` has correlation at most `e (ln(2/e) + t²
  Q/4)` with `t ℓ`, where `ℓ` is linear,
`∑ c = 0` and `Q = ∑ c²`. -/
lemma level_one [Nonempty α] {k : ℕ} (hk : k ≤ Fintype.card α) {f : Finset α → ℝ} (hf : Lev k f)
    (h0 : ∀ S, 0 ≤ f S) (h2 : ∀ S, f S ≤ 2)
    {c : α → ℝ} (hc : ∑ x, c x = 0) {e : ℝ} (he : 0 < e) (hm : ∑ S, f S = e * (Fintype.card
      α).choose k) (t : ℝ) :
    t * ∑ S, f S * li k c S ≤ e * (Fintype.card α).choose k * (Real.log (2 / e) + t ^ 2 * (∑ x,
      c x ^ 2) / 4) := by
  classical
  set Q := ∑ x, c x ^ 2
  set A : ℝ := (((Fintype.card α).choose k : ℕ) : ℝ) with hAdef
  have hA : 0 ≤ A := Nat.cast_nonneg _
  -- the moment generating function
  have hmgf : ∑ S ∈ (univ : Finset α).powersetCard k, Real.exp (t * li k c S) ≤ A * Real.exp (t ^ 2
    * Q / 4) := by
    have h := slice_mgf (fun x => t * c x) (univ : Finset α) univ_nonempty k (by rwa [card_univ])
    rw [← mul_sum, hc, card_univ] at h
    refine le_trans (le_of_eq (sum_congr rfl fun S hS => ?_)) (h.trans (le_of_eq ?_))
    · rw [li, ite_eq_left (mem_powersetCard.mp hS).2, mul_sum]
    · congr 2
      rw [sum_congr rfl fun x _ => mul_pow t (c x) 2, ← mul_sum]
      simp [Q]
  -- Gibbs' inequality, pointwise
  set b : ℝ := 2 / e * Real.exp (t ^ 2 * Q / 4) with hb
  have hb0 : 0 < b := by positivity
  have hlb : Real.log b = Real.log (2 / e) + t ^ 2 * Q / 4 := by
    rw [hb, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hpt : ∀ S, f S * (t * li k c S) ≤ f S * (Real.log b - 1) + 2 / b * (if #S = k then Real.exp
    (t * li k c S) else 0) := by
    intro S
    by_cases hS : #S = k
    · rw [ite_eq_left hS]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (t * li k c S)) hb0)
      rw [Real.log_div (Real.exp_pos _).ne' hb0.ne', Real.log_exp] at h1
      have h3 := mul_le_mul_of_nonneg_left (by linarith : t * li k c S ≤ Real.log b - 1 + Real.exp
        (t * li k c S) / b) (h0 S)
      have h4 := mul_le_mul_of_nonneg_right (h2 S) (div_pos (Real.exp_pos (t * li k c S)) hb0).le
      have h5 : 2 / b * Real.exp (t * li k c S) = 2 * (Real.exp (t * li k c S) / b) := by ring
      rw [h5]
      linarith
    · rw [hf S hS, ite_eq_right hS]
      simp
  have hsum := sum_le_sum fun S (_ : S ∈ (univ : Finset (Finset α))) => hpt S
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hm] at hsum
  have e1 : ∑ S : Finset α, (if #S = k then Real.exp (t * li k c S) else 0) = ∑ S ∈ (univ : Finset
    α).powersetCard k, Real.exp (t * li k c S) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [mem_powersetCard]
  have e2 : t * ∑ S, f S * li k c S = ∑ S, f S * (t * li k c S) := by
    rw [mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have e3 : 2 / b * (A * Real.exp (t ^ 2 * Q / 4)) = e * A := by
    rw [hb]
    have := (Real.exp_pos (t ^ 2 * Q / 4)).ne'
    field_simp
  have h6 := mul_le_mul_of_nonneg_left hmgf (by positivity : 0 ≤ 2 / b)
  rw [e1] at hsum
  rw [e2]
  rw [e3] at h6
  rw [hlb] at hsum
  linarith

/-! ### Numbers -/

/-- `C(N-2, i-1) N (N-1) = C(N, i) i (N-i)`. -/
lemma choose_two {N i : ℕ} (hN : i + 2 ≤ N) :
    ((N - 2).choose i : ℝ) * (N * (N - 1)) = N.choose (i + 1) * ((i + 1) * (N - (i + 1))) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have h1 := Nat.choose_mul_succ_eq M i
  have h2 := Nat.add_one_mul_choose_eq (M + 1) i
  have h3 : ((M + 1 - i : ℕ) : ℝ) = M + 1 - i := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h1' : (M.choose i : ℝ) * (M + 1) = (M + 1).choose i * (M + 1 - i) := by
    rw [← h3]
    exact_mod_cast h1
  have h2' : ((M : ℝ) + 1 + 1) * (M + 1).choose i = (M + 1 + 1).choose (i + 1) * (i + 1)
    := by exact_mod_cast h2
  rw [show M + 2 - 2 = M by omega]
  push_cast
  linear_combination ((M : ℝ) + 2) * h1' + ((M : ℝ) + 1 - i) * h2'

lemma log_25 : Real.log 25 < 161 / 50 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have e1 : Real.exp (161 / 50) = Real.exp 1 ^ 3 * Real.exp (11 / 50) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  have h2 : (1.2459 : ℝ) ≤ Real.exp (11 / 50) := by
    have := Real.sum_le_exp_of_nonneg (x := 11 / 50) (by norm_num) 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have h3 : (2.7182 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [e1]
  calc (25 : ℝ) < 2.7182 ^ 3 * 1.2459 := by norm_num
    _ ≤ _ := mul_le_mul h3 h2 (by norm_num) (by positivity)

/-- `e ln(2/e)` is increasing up to `e = 2/25`. -/
lemma e_log_le {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 2 / 25) : e * Real.log (2 / e) ≤ 2 / 25 * (161 / 50)
    := by
  have h2 : Real.log (2 / e) = Real.log 25 + Real.log (2 / 25 / e) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / 25 / e)
  have h4 := log_25
  have h5 : e * (2 / 25 / e) = 2 / 25 := by field_simp
  have h6 : e * Real.log (2 / e) ≤ e * (161 / 50 - 1) + 2 / 25 := by
    rw [h2]
    have := mul_le_mul_of_nonneg_left h3 h0.le
    have := mul_le_mul_of_nonneg_left h4.le h0.le
    linarith
  linarith

/-! ### The lemma -/

omit [Fintype α] in
/-- For `E ∈ D` at least `C(j, k)` pairs: the average of `1_{M₁} + 1_{M₂}` over the `k`-subsets of
  `W = Eᶜ` is at least 1. -/
lemma one_le_av {k : ℕ} {W : Finset α} (hW : 2 * k ≤ #W) {M₁ M₂ : Finset (Finset α)}
    (h : ∀ X Y : Finset α, X ⊆ W → Y ⊆ W → #X = k → #Y = k → Disjoint X Y → X ∈ M₁ ∨ Y ∈ M₂) :
    1 ≤ av k (fun S => (if S ∈ M₁ then (1 : ℝ) else 0) + (if S ∈ M₂ then 1 else 0)) W := by
  have c1 : (0 : ℝ) < (#W).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (0 : ℝ) < (#W - k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have cd : ∀ X ∈ W.powersetCard k, (#((W \ X).powersetCard k) : ℝ) = (#W - k).choose k := by
    intro X hX
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
    rw [card_powersetCard, card_sdiff_of_subset h1, h2]
  -- both sides count pairs of disjoint `k`-subsets of `W`
  have e1 : ∑ X ∈ W.powersetCard k, ∑ Y ∈ (W \ X).powersetCard k, (1 : ℝ) = (#W - k).choose k *
    (#W).choose k := by
    rw [sum_congr rfl (g := fun _ => ((#W - k).choose k : ℝ)) (fun X hX => by rw [sum_const,
      nsmul_eq_mul, mul_one, cd X hX]), sum_const,
      card_powersetCard, nsmul_eq_mul, mul_comm]
  have e2 : ∑ X ∈ W.powersetCard k, ∑ Y ∈ (W \ X).powersetCard k, (if X ∈ M₁ then (1 : ℝ) else 0) =
      (#W - k).choose k * ∑ X ∈ W.powersetCard k, (if X ∈ M₁ then (1 : ℝ) else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun X hX => by rw [sum_const, nsmul_eq_mul, cd X hX]
  have e3 : ∑ X ∈ W.powersetCard k, ∑ Y ∈ (W \ X).powersetCard k, (if Y ∈ M₂ then (1 : ℝ) else 0) =
      (#W - k).choose k * ∑ X ∈ W.powersetCard k, (if X ∈ M₂ then (1 : ℝ) else 0) := by
    rw [sum_comm' (t' := W.powersetCard k) (s' := fun Y => (W \ Y).powersetCard k), mul_sum]
    · exact sum_congr rfl fun X hX => by rw [sum_const, nsmul_eq_mul, cd X hX]
    · intro X Y
      simp only [mem_powersetCard, subset_sdiff]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩
        exact ⟨⟨⟨a1, a4.symm⟩, a2⟩, a3, a5⟩
      · rintro ⟨⟨⟨a1, a4⟩, a2⟩, a3, a5⟩
        exact ⟨⟨a1, a2⟩, ⟨a3, a4.symm⟩, a5⟩
  have hle : ∑ X ∈ W.powersetCard k, ∑ Y ∈ (W \ X).powersetCard k, (1 : ℝ) ≤
      ∑ X ∈ W.powersetCard k, ∑ Y ∈ (W \ X).powersetCard k, ((if X ∈ M₁ then (1 : ℝ) else 0) + (if
        Y ∈ M₂ then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun X hX => sum_le_sum fun Y hY => ?_
    obtain ⟨a1, a2⟩ := mem_powersetCard.mp hX
    obtain ⟨b1, b2⟩ := mem_powersetCard.mp hY
    rw [subset_sdiff] at b1
    rcases h X Y a1 b1.1 a2 b2 b1.2.symm with h' | h'
    · rw [ite_eq_left h']
      split_ifs <;> norm_num
    · rw [ite_eq_left h']
      split_ifs <;> norm_num
  rw [sum_congr rfl fun X _ => sum_add_distrib, sum_add_distrib, e1, e2, e3, ← mul_add,
    ← sum_add_distrib] at hle
  rw [av, le_div_iff₀ c1, one_mul]
  exact le_of_mul_le_mul_left hle c2

private theorem nearStar_linear_bound {j k N e A Q L C₃ B : ℝ}
    (rk : 1 ≤ k) (rj : 2 * k + 1 ≤ j) (rN : N = j + k + 1)
    (hA0 : 0 < A) (hj0 : 0 < j) (hL0 : 0 ≤ L)
    (hBA : B * (k + 1) = A * (j + 1)) (idj : C₃ * (N * (N - 1)) = B * (j * (k + 1)))
    (hQb : (k * (j + 1)) ^ 2 * Q ≤ e ^ 2 * L * (N * (N - 1)) ^ 2) :
    (k / j) ^ 2 * (C₃ * Q) ≤ e * A * (9 / 4 * (e * L)) := by
  have hk0 : 0 < k := by linarith only [rk]
  have hN0 : 0 < N * (N - 1) := by
    exact mul_pos (by linarith only [rN, rk, rj]) (by linarith only [rN, rk, rj])
  have e1 : C₃ * (N * (N - 1)) = A * (j * (j + 1))
    := by rw [idj]; linear_combination j * hBA
  have e2 : (k / j) ^ 2 * (C₃ * Q) * (j * (j + 1) * (N * (N - 1))) = A * ((k * (j + 1)) ^ 2 * Q)
    := by
    have : (k / j) ^ 2 * (C₃ * Q) * (j * (j + 1) * (N * (N - 1))) = (k ^ 2 * (j + 1) / j) * Q
      * (C₃ * (N * (N - 1))) := by
      field_simp
    rw [this, e1]
    field_simp
  have e3 : N * (N - 1) ≤ 9 / 4 * (j * (j + 1)) := by
    rw [rN]
    have hn : j + k + 1 ≤ (3 / 2) * j + 1 / 2 := by linarith only [rj]
    have hm : j + k + 1 - 1 ≤ (3 / 2) * j - 1 / 2 := by linarith only [rj]
    calc (j + k + 1) * (j + k + 1 - 1) ≤
        ((3 / 2) * j + 1 / 2) * ((3 / 2) * j - 1 / 2) :=
      mul_le_mul hn hm (by linarith only [rk, hj0]) (by positivity)
      _ ≤ _ := by nlinarith only [hj0]
  have e4 : (k / j) ^ 2 * (C₃ * Q) * (j * (j + 1) * (N * (N - 1))) ≤ e * A * (9 / 4 * (e * L)) *
    (j * (j + 1) * (N * (N - 1))) := by
    rw [e2]
    calc A * ((k * (j + 1)) ^ 2 * Q) ≤ A * (e ^ 2 * L * (N * (N - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hQb hA0.le
      _ = A * (e ^ 2 * L) * (N * (N - 1)) * (N * (N - 1)) := by ring
      _ ≤ A * (e ^ 2 * L) * (N * (N - 1)) * (9 / 4 * (j * (j + 1))) :=
        mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right e4 (by positivity)

private theorem nearStar_remainder_bound {j k N : ℕ} {g : Finset α → ℝ} {e A B : ℝ}
    (hk : 1 ≤ k) (hjk : 2 * k + 1 ≤ j) (hj : N = j + k + 1)
    (hNdef : N = Fintype.card α) (hA : A = N.choose k) (hB : B = N.choose j)
    (hA0 : 0 < A) (he0 : 0 < e) (hgn : nsq g ≤ 2 * (e * A)) (gl : Lev k g) (gp : Perp g)
    (hBA : B * (k + 1) = A * (j + 1)) :
    nsq (lv j k g) ≤ e * A * (1 / 4) := by
  have rk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have rj : 2 * (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
  have hjk' : k ≤ j := by omega
  have rN : (N : ℝ) = j + k + 1 := by rw [hj]; push_cast; ring
  have h1 := slice_contract hk gl gp hjk' (by omega)
  rw [← hNdef, ← hA, ← hB, rN] at h1
  have e1 : A * (j * (j - 1) * ((j : ℝ) + k + 1 - k) * (j + k + 1 - k - 1)) = A * (j + 1) * (j ^
    2 * (j - 1)) := by ring
  have e2 : B * (k * (k - 1) * ((j : ℝ) + k + 1 - j) * (j + k + 1 - j - 1)) = A * (j + 1) * (k ^
    2 * (k - 1)) := by
    linear_combination ((k : ℝ) ^ 2 * (k - 1)) * hBA
  rw [e1, e2] at h1
  have h2 : nsq (lv j k g) * (j ^ 2 * (j - 1)) ≤ nsq g * (k ^ 2 * (k - 1)) := by
    have h3 : A * (j + 1) * (nsq (lv j k g) * (j ^ 2 * (j - 1))) ≤ A * (j + 1) * (nsq g * (k ^ 2
      * (k - 1))) := by linear_combination h1
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h4 : (k : ℝ) ^ 2 * (k - 1) * 8 ≤ j ^ 2 * (j - 1) := by
    have a1 : (2 * (k : ℝ)) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a2 : 2 * ((k : ℝ) - 1) ≤ j - 1 := by linarith
    calc (k : ℝ) ^ 2 * (k - 1) * 8 = (2 * k) ^ 2 * (2 * (k - 1)) := by ring
      _ ≤ _ := mul_le_mul a1 a2 (by linarith) (by positivity)
  have hj0 : (0 : ℝ) < j := by linarith only [rk, rj]
  have hjj : (0 : ℝ) < j ^ 2 * (j - 1) :=
    mul_pos (pow_pos hj0 _) (by linarith only [rk, rj])
  have h5 : nsq (lv j k g) * (j ^ 2 * (j - 1)) ≤ e * A * (1 / 4) * (j ^ 2 * (j - 1)) := by
    calc nsq (lv j k g) * (j ^ 2 * (j - 1)) ≤ nsq g * (k ^ 2 * (k - 1)) := h2
      _ ≤ 2 * (e * A) * (k ^ 2 * (k - 1)) := mul_le_mul_of_nonneg_right hgn (mul_nonneg (by
        positivity) (by linarith))
      _ = e * A * (1 / 4) * (k ^ 2 * (k - 1) * 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  exact le_of_mul_le_mul_right h5 hjj

omit [DecidableEq α] in
/-- The squared deviation of the averages over the disjoint slices. -/
private theorem nearStar_variance {k j N : ℕ} (hk : 1 ≤ k) (hjk : 2 * k + 1 ≤ j)
    (hj : N = j + k + 1) (hNdef : N = Fintype.card α)
    {f : Finset α → ℝ} (f0 : ∀ S, 0 ≤ f S) (f2 : ∀ S, f S ≤ 2) (fl : Lev k f)
    {e A : ℝ} (hA : A = N.choose k) (hA0 : 0 < A) (he0 : 0 < e) (he25 : e ≤ 2 / 25)
    (fsum : ∑ S, f S = e * A) :
    ∑ Z, (lv j k f Z - e * cs j Z) ^ 2 ≤ e * A * (9 / 4 * (e * Real.log (2 / e)) + 1 / 4) := by
  classical
  have hne' : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  set k := i + 1 with hkdef
  -- real numbers
  have rk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have rj : 2 * (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
  have rN : (N : ℝ) = j + k + 1 := by rw [hj]; push_cast; ring
  -- the linear part of `f`
  set C₂ : ℝ := (((N - 2).choose i : ℕ) : ℝ) with hC₂
  have hC₂0 : 0 < C₂ := by rw [hC₂]; exact_mod_cast Nat.choose_pos (by omega)
  have idk : C₂ * (N * (N - 1)) = A * (k * (N - k)) := by
    have := choose_two (N := N) (i := i) (by omega)
    rw [hC₂, hA, hkdef]
    push_cast
    exact this
  set m : α → ℝ := fun x => ∑ S, (if x ∈ S then f S else 0) with hm
  set c : α → ℝ := fun x => (m x - e * (N - 1).choose i) / C₂ with hc
  have hcC : ∀ x, C₂ * c x = m x - e * (N - 1).choose i := fun x => by simp only [hc]; field_simp
  have hc0 : ∑ x, c x = 0 := by
    have h1 : ∑ x, m x = k * (e * A) := by
      have := sum_mul_li fl (fun _ => (1 : ℝ))
      simp only [one_mul] at this
      rw [hm, ← this, ← fsum, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S = k
      · simp only [li, hS, ite_true, sum_const, nsmul_eq_mul, mul_one]
        ring
      · rw [fl S hS]
        simp
    have h2 : (N : ℝ) * (N - 1).choose i = A * k := by
      have := Nat.add_one_mul_choose_eq (N - 1) i
      rw [show N - 1 + 1 = N by omega] at this
      rw [hA]
      exact_mod_cast this
    have h3 : C₂ * ∑ x, c x = 0 := by
      rw [mul_sum, sum_congr rfl fun x _ => hcC x, sum_sub_distrib, h1, sum_const, card_univ,
        nsmul_eq_mul, ← hNdef]
      linear_combination (-e) * h2
    exact (mul_eq_zero.mp h3).resolve_left hC₂0.ne'
  set Q := ∑ x, c x ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  set g : Finset α → ℝ := fun S => f S + ((-e) * cs k S + (-1) * li k c S) with hg
  have gl : Lev k g := by
    intro S hS
    simp only [hg]
    rw [fl S hS, lev_cs k S hS, lev_li k c S hS]
    ring
  have gp : Perp g := by
    intro x
    have e1 : ∀ S, (if x ∈ S then g S else 0) = (if x ∈ S then f S else 0) + ((-e) * (if x ∈ S then
      cs k S else 0) +
        (-1) * (if x ∈ S then li k c S else 0)) := by
      intro S
      simp only [hg]
      split_ifs <;> ring
    rw [sum_congr rfl fun S _ => e1 S, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_cs_mem, sum_li_mem hc0]
    have := hcC x
    rw [← hNdef, ← hC₂]
    simp only [hm] at this
    linarith
  -- the inner product of `f` and its linear part
  have hfl : ∑ S, f S * li k c S = C₂ * Q := by
    rw [sum_mul_li fl, hQ, mul_sum]
    have e1 : ∀ x, c x * ∑ S, (if x ∈ S then f S else 0) = C₂ * c x ^ 2 + e * (N - 1).choose i * c
      x := by
      intro x
      have := hcC x
      simp only [hm] at this
      linear_combination (-c x) * this
    rw [sum_congr rfl fun x _ => e1 x, sum_add_distrib, ← mul_sum, ← mul_sum, hc0]
    ring
  -- `nsq g ≤ nsq f ≤ 2 e A`
  have hgn : nsq g ≤ 2 * (e * A) := by
    have e1 : nsq f = nsq g + ∑ S, (e * cs k S + li k c S) ^ 2 + 2 * (e * ∑ S, g S * cs k S + ∑ S,
      g S * li k c S) := by
      simp only [nsq, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      simp only [hg]
      ring
    have e2 : ∑ S, g S * cs k S = 0 := by
      rw [← gp.sum_eq_zero gl hk]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S = k
      · rw [cs, ite_eq_left hS, mul_one]
      · rw [gl S hS, zero_mul]
    have e3 : ∑ S, g S * li k c S = 0 := by
      rw [sum_mul_li gl]
      exact sum_eq_zero fun x _ => by rw [gp x, mul_zero]
    have e4 : nsq f ≤ 2 * ∑ S, f S := by
      rw [nsq, mul_sum]
      exact sum_le_sum fun S _ => by nlinarith [f0 S, f2 S]
    have e5 : 0 ≤ ∑ S, (e * cs k S + li k c S) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [e2, e3] at e1
    rw [fsum] at e4
    linarith
  -- the averages
  have hjk' : k ≤ j := by omega
  have hF : ∀ Z, lv j k f Z - e * cs j Z = k / j * li j c Z + lv j k g Z := by
    intro Z
    have e1 : lv j k g Z = lv j k f Z + ((-e) * cs j Z + (-1) * (k / j * li j c Z)) := by
      simp only [hg]
      rw [lv_add j k f (fun S => (-e) * cs k S + (-1) * li k c S), lv_add j k (fun S =>
        (-e) * cs k S) (fun S => (-1) * li k c S),
        lv_smul, lv_smul, lv_cs hjk', lv_li hk c hjk']
    rw [e1]
    ring
  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  set C₃ : ℝ := (((N - 2).choose j' : ℕ) : ℝ) with hC₃
  have hsq : ∑ Z, (lv j k f Z - e * cs j Z) ^ 2 = (k / j) ^ 2 * (C₃ * Q) + nsq (lv j k g) := by
    have e1 : ∑ Z, lv j k g Z * li j c Z = 0 := by
      rw [sum_mul_li (lev_lv j k g)]
      exact sum_eq_zero fun x _ => by rw [perp_lv hk gl gp hjk' x, mul_zero]
    have e2 : nsq (li j c) = C₃ * Q := by
      rw [hj', nsq_li hc0, hC₃, hNdef]
    have e3 : ∑ Z, (lv j k f Z - e * cs j Z) ^ 2 = (k / j) ^ 2 * nsq (li j c) + nsq (lv j k g) + 2
      * (k / j) * ∑ Z, lv j k g Z * li j c Z := by
      rw [nsq, nsq, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun Z _ => ?_
      rw [hF Z]
      ring
    rw [e3, e1, e2]
    ring
  -- the level-1 inequality
  set L := Real.log (2 / e) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  have hk0 : (0 : ℝ) < k := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hQb : (k * (j + 1)) ^ 2 * Q ≤ e ^ 2 * L * (N * (N - 1)) ^ 2 := by
    have fsum' : ∑ S, f S = e * (Fintype.card α).choose k := by rwa [← hNdef, ← hA]
    have h1 := level_one (k := k) (by omega) fl f0 f2 hc0 he0 fsum' (2 * (C₂ / A) / e)
    rw [hfl, ← hL, ← hQ, ← hNdef, ← hA] at h1
    have h2 : C₂ ^ 2 * Q ≤ e ^ 2 * L * A ^ 2 := by
      have e1 : 2 * (C₂ / A) / e * (C₂ * Q) = 2 * (C₂ ^ 2 * Q) / (A * e) := by field_simp
      have e2 : e * A * (L + (2 * (C₂ / A) / e) ^ 2 * Q / 4) = (e ^ 2 * L * A ^ 2 + C₂ ^ 2 * Q) /
        (A * e) := by
        field_simp
        ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)] at h1
      linarith
    have h3 : C₂ * (N * (N - 1)) = A * (k * (j + 1)) := by rw [idk, rN]; ring
    have h4 : A ^ 2 * ((k * (j + 1)) ^ 2 * Q) ≤ A ^ 2 * (e ^ 2 * L * (N * (N - 1)) ^ 2) := by
      calc A ^ 2 * ((k * (j + 1)) ^ 2 * Q) = (A * (k * (j + 1))) ^ 2 * Q := by ring
        _ = C₂ ^ 2 * Q * (N * (N - 1)) ^ 2 := by rw [← h3]; ring
        _ ≤ e ^ 2 * L * A ^ 2 * (N * (N - 1)) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  -- `C(N, j) (k+1) = C(N, k) (j+1)`
  set B : ℝ := ((N.choose j : ℕ) : ℝ) with hB
  have hBA : B * (k + 1) = A * (j + 1) := by
    have h1 := Nat.choose_succ_right_eq N k
    have h2 : N.choose j = N.choose (k + 1) := by
      rw [← Nat.choose_symm_of_eq_add (by omega : N = j + (k + 1))]
    have h3 : N - k = j + 1 := by omega
    rw [h3] at h1
    rw [hB, hA, h2]
    exact_mod_cast h1
  have idj : C₃ * (N * (N - 1)) = B * (j * (k + 1)) := by
    have h1 := choose_two (N := N) (i := j') (by omega)
    have h2 : (N : ℝ) - (j' + 1) = k + 1 := by rw [rN, hj']; push_cast; ring
    rw [h2] at h1
    rw [hC₃, hB, hj']
    push_cast
    exact h1
  have t1 := nearStar_linear_bound rk rj rN hA0 hj0 hL0 hBA idj hQb
  have t2 := nearStar_remainder_bound hk hjk hj hNdef hA hB hA0 he0 hgn gl gp hBA
  rw [hsq]
  linarith only [t1, t2]

omit [DecidableEq α] in
/-- **Near-Star Lemma, abstract form.** -/
theorem near_star_core {k : ℕ} (hk : 1 ≤ k) (hN : 3 * k + 2 ≤ Fintype.card α) {D M₁ M₂ : Finset
    (Finset α)}
    (hD : ∀ E ∈ D, #E = k + 1) (h₁ : ∀ X ∈ M₁, #X = k) (h₂ : ∀ X ∈ M₂, #X = k)
    (h : ∀ E ∈ D, ∀ X Y : Finset α, #X = k → #Y = k → Disjoint E X → Disjoint E Y → Disjoint X Y →
      X ∈ M₁ ∨ Y ∈ M₂)
    (hne : D.Nonempty) (he : (#M₁ + #M₂ : ℝ) ≤ 2 / 25 * (Fintype.card α).choose k) : #D < #M₁ + #M₂
      := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, Fintype.card α = j + k + 1 := ⟨Fintype.card α - k - 1, by omega⟩
  have hjk : 2 * k + 1 ≤ j := by omega
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hne' : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set k := i + 1 with hkdef
  set N := Fintype.card α with hNdef
  set f : Finset α → ℝ := fun S => (if S ∈ M₁ then (1 : ℝ) else 0) + (if S ∈ M₂ then 1 else 0) with
    hf
  have f0 : ∀ S, 0 ≤ f S := fun S => by simp only [hf]; split_ifs <;> norm_num
  have f2 : ∀ S, f S ≤ 2 := fun S => by simp only [hf]; split_ifs <;> norm_num
  have fl : Lev k f := by
    intro S hS
    simp only [hf]
    rw [ite_eq_right fun h' => hS (h₁ S h'), ite_eq_right fun h' => hS (h₂ S h'), add_zero]
  have fsum : ∑ S, f S = #M₁ + #M₂ := by
    simp only [hf]
    rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
    simp
  -- the average of `f` over the sets disjoint from `E ∈ D`
  have hT : ∀ E ∈ D, 1 ≤ lv j k f Eᶜ := by
    intro E hE
    have c : #Eᶜ = j := by rw [card_compl, hD E hE, ← hNdef]; omega
    rw [lv, ite_eq_left c]
    refine one_le_av (by omega) fun X Y hX hY cX cY hXY => h E hE X Y cX cY ?_ ?_ hXY
    · exact disjoint_left.mpr fun x hx hx' => (mem_compl.mp (hX hx')) hx
    · exact disjoint_left.mpr fun x hx hx' => (mem_compl.mp (hY hx')) hx
  set A : ℝ := ((N.choose k : ℕ) : ℝ) with hA
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e * A = #M₁ + #M₂ := ⟨(#M₁ + #M₂) / A, div_mul_cancel₀ _ hA0.ne'⟩
  have he25 : e ≤ 2 / 25 := by
    rw [← hedef] at he
    exact le_of_mul_le_mul_right he hA0
  have he0 : 0 < e := by
    by_contra hcon
    have h0 : (#M₁ + #M₂ : ℝ) ≤ 0
      := by rw [← hedef]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hA0.le
    have hf0 : ∀ S, f S = 0 := by
      intro S
      refine le_antisymm ?_ (f0 S)
      calc f S ≤ ∑ S, f S := single_le_sum (fun S _ => f0 S) (mem_univ S)
        _ ≤ 0 := by rw [fsum]; exact h0
    obtain ⟨E, hE⟩ := hne
    have h1 := hT E hE
    have h2 : lv j k f Eᶜ = 0 := by
      unfold lv av
      rw [sum_eq_zero fun X _ => hf0 X, zero_div]
      split_ifs <;> rfl
    rw [h2] at h1
    linarith
  -- Chebyshev
  have hcheb : #D * (1 - e) ^ 2 ≤ ∑ Z, (lv j k f Z - e * cs j Z) ^ 2 := by
    have e1 : ∑ E ∈ D, (lv j k f Eᶜ - e * cs j Eᶜ) ^ 2 ≤ ∑ Z, (lv j k f Z - e * cs j Z) ^ 2 := by
      rw [← sum_image (f := fun Z => (lv j k f Z - e * cs j Z) ^ 2) (fun X _ Y _ hXY =>
        compl_injective hXY)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    refine le_trans ?_ e1
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun E hE => ?_
    have c1 : #Eᶜ = j := by rw [card_compl, hD E hE, ← hNdef]; omega
    have h1 := hT E hE
    rw [cs, ite_eq_left c1, mul_one]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hv := nearStar_variance hk hjk hj hNdef f0 f2 fl hA hA0 he0 he25 (fsum.trans hedef.symm)
  set L := Real.log (2 / e) with hL
  have hfin : (#D : ℝ) * (1 - e) ^ 2 < e * A * (1 - e) ^ 2 := by
    have a1 := e_log_le he0 he25
    have a2 : (23 / 25 : ℝ) ^ 2 ≤ (1 - e) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have a3 : 9 / 4 * (e * L) + 1 / 4 < (1 - e) ^ 2 := by
      rw [← hL] at a1
      linarith
    calc (#D : ℝ) * (1 - e) ^ 2 ≤ e * A * (9 / 4 * (e * L) + 1 / 4) := hcheb.trans hv
      _ < _ := mul_lt_mul_of_pos_left a3 (by positivity)
  have hfin' : (#D : ℝ) < e * A := lt_of_mul_lt_mul_right hfin (by positivity)
  rw [hedef] at hfin'
  exact_mod_cast hfin'

/-! ### Families of `r`-subsets of `[n]` -/

section Family

variable {n : ℕ}

/-- `D`: the members of `F` that contain neither `u` nor `v`. -/
def dPart (F : Finset (Finset (Fin n))) (u v : Fin n) : Finset (Finset (Fin n)) :=
    F.filter fun S => u ∉ S ∧ v ∉ S

/-- `M_u`: the `(r-1)`-subsets `X` of `[n] \ {u, v}` with `X ∪ {u} ∉ F`. -/
def missing (F : Finset (Finset (Fin n))) (r : ℕ) (u v : Fin n) : Finset (Finset (Fin n)) :=
  (({u, v} : Finset (Fin n))ᶜ.powersetCard (r - 1)).filter fun X => insert u X ∉ F

lemma mem_dPart {F : Finset (Finset (Fin n))} {u v : Fin n} {S : Finset (Fin n)} : S ∈ dPart F u v
    ↔ S ∈ F ∧ u ∉ S ∧ v ∉ S := by
  simp [dPart]

lemma subset_pair_compl {u v : Fin n} {X : Finset (Fin n)} : X ⊆ ({u, v} : Finset (Fin n))ᶜ ↔ u ∉ X
    ∧ v ∉ X := by
  rw [subset_compl_comm, insert_subset_iff, singleton_subset_iff, mem_compl, mem_compl]

lemma mem_missing {F : Finset (Finset (Fin n))} {r : ℕ} {u v : Fin n} {X : Finset (Fin n)} :
    X ∈ missing F r u v ↔ (u ∉ X ∧ v ∉ X) ∧ #X = r - 1 ∧ insert u X ∉ F := by
  rw [missing, mem_filter, mem_powersetCard, subset_pair_compl, and_assoc]

/-- **The bookkeeping**: `|F| + C(n-2, r) + |M_u| + |M_v| ≤ C(n, r) + |D|`.  The sets on the left
  are outside `F`, except for `D`. -/
theorem card_bookkeeping {r : ℕ} (hr : 1 ≤ r) {F : Finset (Finset (Fin n))} (hF : ∀ S ∈ F,
    #S = r) {u v : Fin n} (huv : u ≠ v) :
    #F + (n - 2).choose r + (#(missing F r u v) + #(missing F r v u)) ≤ n.choose r + #(dPart F u v)
      := by
  set P := (({u, v} : Finset (Fin n))ᶜ).powersetCard r with hP
  have cP : #P = (n - 2).choose r
    := by rw [hP, card_powersetCard, card_compl, card_pair huv, Fintype.card_fin]
  have hD : dPart F u v ⊆ P := by
    intro S hS
    rw [mem_dPart] at hS
    exact mem_powersetCard.mpr ⟨subset_pair_compl.mpr hS.2, hF S hS.1⟩
  have inj : ∀ (a b : Fin n), Set.InjOn (insert a) (missing F r a b : Set (Finset (Fin n))) := by
    intro a b X hX Y hY h
    rw [mem_coe, mem_missing] at hX hY
    rw [← erase_insert hX.1.1, ← erase_insert hY.1.1, h]
  have cI : ∀ a b, #((missing F r a b).image (insert a)) = #(missing F r a b) := fun a b =>
    card_image_of_injOn (inj a b)
  have mI : ∀ {a b : Fin n} {S : Finset (Fin n)}, a ≠ b → S ∈ (missing F r a b).image (insert a) →
    #S = r ∧ a ∈ S ∧ b ∉ S ∧ S ∉ F := by
    intro a b S hab hS
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
    rw [mem_missing] at hX
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hX
    refine ⟨by rw [card_insert_of_notMem h1, h3]; omega, mem_insert_self a X, ?_, h4⟩
    rw [mem_insert, not_or]
    exact ⟨hab.symm, h2⟩
  have d1 : Disjoint F (P \ dPart F u v) := by
    rw [disjoint_left]
    intro S h1 h2
    rw [mem_sdiff, hP, mem_powersetCard, subset_pair_compl] at h2
    exact h2.2 (mem_dPart.mpr ⟨h1, h2.1.1⟩)
  have d2 : Disjoint (F ∪ (P \ dPart F u v)) ((missing F r u v).image (insert u)) := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨-, a2, a3, a4⟩ := mI huv h2
    rcases mem_union.mp h1 with h1 | h1
    · exact a4 h1
    · rw [mem_sdiff, hP, mem_powersetCard, subset_pair_compl] at h1
      exact h1.1.1.1 a2
  have d3 : Disjoint (F ∪ (P \ dPart F u v) ∪ (missing F r u v).image (insert u)) ((missing F r v
    u).image (insert v)) := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨-, a2, a3, a4⟩ := mI huv.symm h2
    rcases mem_union.mp h1 with h1 | h1
    · rcases mem_union.mp h1 with h1 | h1
      · exact a4 h1
      · rw [mem_sdiff, hP, mem_powersetCard, subset_pair_compl] at h1
        exact h1.1.1.2 a2
    · exact a3 (mI huv h1).2.1
  have hsub : F ∪ (P \ dPart F u v) ∪ (missing F r u v).image (insert u) ∪ (missing F r v u).image
    (insert v) ⊆
      (univ : Finset (Fin n)).powersetCard r := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, hF S hS⟩
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp (mem_sdiff.mp
      hS).1).2⟩
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, (mI huv hS).1⟩
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, (mI huv.symm hS).1⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1,
    card_sdiff_of_subset hD, cI, cI, cP,
    card_powersetCard, card_univ, Fintype.card_fin] at hc
  have := card_le_card hD
  omega

/-- `|D| < |M_u| + |M_v|` for a family without three pairwise disjoint members,
  if `D ≠ ∅` and `M_u`, `M_v` are small. -/
theorem card_dPart_lt {r : ℕ} (hr : 2 ≤ r) (hn : 3 * r + 1 ≤ n) {F : Finset (Finset (Fin n))} (hF :
    ∀ S ∈ F, #S = r)
    (h : NoThreeDisjoint F) {u v : Fin n} (huv : u ≠ v) (hD : (dPart F u v).Nonempty)
    (he : (#(missing F r u v) + #(missing F r v u) : ℝ) / (n - 2).choose (r - 1) ≤ 2 / 25) :
    #(dPart F u v) < #(missing F r u v) + #(missing F r v u) := by
  have ne : ∀ S ∈ F, S.Nonempty := fun S hS => card_pos.mp (by rw [hF S hS]; omega)
  -- the ground set without u and v
  let p : Fin n → Prop := fun x => x ≠ u ∧ x ≠ v
  have cp : Fintype.card {x // p x} = n - 2 := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun x => p x) = ({u, v} : Finset (Fin n))ᶜ := by
      ext x
      simp [p]
    rw [this, card_compl, card_pair huv, Fintype.card_fin]
  -- sets that avoid u and v, as subsets of the smaller ground set
  let σ : Finset (Fin n) → Finset {x // p x} := fun S => S.subtype p
  have back : ∀ S : Finset (Fin n), u ∉ S → v ∉ S → (σ S).map (Function.Embedding.subtype p) = S
    := by
    intro S h1 h2
    refine subtype_map_of_mem fun x hx => ⟨fun h' => h1 (h' ▸ hx), fun h' => h2 (h' ▸ hx)⟩
  have cσ : ∀ S : Finset (Fin n), u ∉ S → v ∉ S → #(σ S) = #S := by
    intro S h1 h2
    rw [← card_map (Function.Embedding.subtype p), back S h1 h2]
  have injσ : ∀ T : Finset (Finset (Fin n)), (∀ S ∈ T, u ∉ S ∧ v ∉ S) → #(T.image σ) = #T := by
    intro T hT
    refine card_image_of_injOn fun X hX Y hY h' => ?_
    rw [mem_coe] at hX hY
    rw [← back X (hT X hX).1 (hT X hX).2, ← back Y (hT Y hY).1 (hT Y hY).2]
    exact congrArg _ h'
  -- the inverse map
  have fwd : ∀ X : Finset {x // p x}, σ (X.map (Function.Embedding.subtype p)) = X := by
    intro X
    ext x
    simpa [σ] using fun _ => x.property
  have av : ∀ X : Finset {x // p x}, u ∉ X.map (Function.Embedding.subtype p) ∧ v ∉ X.map
    (Function.Embedding.subtype p) := by
    intro X
    constructor <;> intro h' <;> obtain ⟨y, _, hy⟩ := mem_map.mp h' <;>
      have hy' := y.property <;> simp only [p] at hy' <;> simp_all
  have i1 := injσ (dPart F u v) fun S hS => (mem_dPart.mp hS).2
  have i2 := injσ (missing F r u v) fun S hS => (mem_missing.mp hS).1
  have i3 := injσ (missing F r v u) fun S hS => (mem_missing.mp hS).1.symm
  rw [← i1, ← i2, ← i3]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k + 1 - 1 = k := rfl
  refine near_star_core (k := k) (by omega) (by rw [cp]; omega) ?_ ?_ ?_ ?_ (hD.image σ) ?_
  · intro E hE
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hE
    rw [mem_dPart] at hS
    rw [cσ S hS.2.1 hS.2.2, hF S hS.1]
  · intro X hX
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
    rw [mem_missing] at hS
    rw [cσ S hS.1.1 hS.1.2, hS.2.1, hk]
  · intro X hX
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
    rw [mem_missing] at hS
    rw [cσ S hS.1.2 hS.1.1, hS.2.1, hk]
  · intro E hE X Y cX cY d₁ d₂ d₃
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hE
    rw [mem_dPart] at hS
    by_contra hcon
    rw [not_or] at hcon
    set X' := X.map (Function.Embedding.subtype p)
    set Y' := Y.map (Function.Embedding.subtype p)
    have aX := av X
    have aY := av Y
    have h1 : insert u X' ∈ F := by
      by_contra h1
      refine hcon.1 (mem_image.mpr ⟨X', mem_missing.mpr ⟨aX, by rw [card_map, cX, hk], h1⟩, fwd X⟩)
    have h2 : insert v Y' ∈ F := by
      by_contra h2
      refine hcon.2 (mem_image.mpr ⟨Y', mem_missing.mpr ⟨aY.symm, by rw [card_map, cY, hk], h2⟩,
        fwd Y⟩)
    have e₁ : Disjoint S X' := by
      rw [← back S hS.2.1 hS.2.2]
      exact (disjoint_map _).mpr d₁
    have e₂ : Disjoint S Y' := by
      rw [← back S hS.2.1 hS.2.2]
      exact (disjoint_map _).mpr d₂
    have e₃ : Disjoint X' Y' := (disjoint_map _).mpr d₃
    refine h.elim ne hS.1 h1 h2 ?_ ?_ ?_
    · rw [disjoint_insert_right]
      exact ⟨hS.2.1, e₁⟩
    · rw [disjoint_insert_right]
      exact ⟨hS.2.2, e₂⟩
    · rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨huv, aY.1⟩, aX.2, e₃⟩
  · rw [i2, i3, cp]
    have c0 : (0 : ℝ) < (n - 2).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    rw [hk, div_le_iff₀ c0] at he
    exact he

/-- **Near-Star Lemma (Lemma 4.1).**  Let `r ≥ 2`, `n ≥ 3r + 1`, and let `F` be a family of
  `r`-subsets of `[n]` without three pairwise
disjoint members.  Fix two points `u ≠ v`, and let `e = (|M_u| + |M_v|) / C(n-2,
    r-1)`.  If `F` has a member that avoids `u` and `v` and
`e ≤ 2/25`, then `F` is smaller than the 2-star.  (`F` need not be shifted.) -/
theorem near_star_lemma {r : ℕ} (hr : 2 ≤ r) (hn : 3 * r + 1 ≤ n) {F : Finset (Finset (Fin n))} (hF
    : ∀ S ∈ F, #S = r)
    (h : NoThreeDisjoint F) {u v : Fin n} (huv : u ≠ v) (hD : (dPart F u v).Nonempty)
    (he : (#(missing F r u v) + #(missing F r v u) : ℝ) / (n - 2).choose (r - 1) ≤ 2 / 25) :
    #F < n.choose r - (n - 2).choose r := by
  have h1 := card_dPart_lt hr hn hF h huv hD he
  have h2 := card_bookkeeping (by omega : 1 ≤ r) hF huv
  omega

end Family

end UniformEMC
