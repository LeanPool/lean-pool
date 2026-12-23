/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.RationalSlopes

/-!
# A uniform lower bound for the sum-difference exponent

An evaluated total-degree box has small logarithmic growth under doubling.
Instead of counting weak compositions, the covering argument recursively
peels off low powers of a single variable. The two branches each decrease
the budget (number of variables plus the quotient of the degree by block
length) by exactly one.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Total

variable {R : List ℚ} {x y r s : ℚ} {d h n m l : ℕ}

/-- The set of values of polynomials with bounded total degree and nonnegative coefficients. -/
noncomputable def T : List ℚ → ℕ → ℕ → Finset ℚ
  | [], _, h => (range (2 ^ h)).image (fun i : ℕ ↦ (i : ℚ))
  | r :: R, d, h =>
    (univ : Finset (∀ i : Fin (d + 1), ↥(T R (d - i.val) h))).image
      (fun c ↦ ∑ i : Fin (d + 1), r ^ i.val * (c i).val)

lemma nil : x ∈ T [] d h ↔ ∃ a : ℕ, a < 2 ^ h ∧ (a : ℚ) = x := by simp [T]

lemma cons : x ∈ T (r :: R) d h ↔ ∃ c : ℕ → ℚ,
    (∀ i < d + 1, c i ∈ T R (d - i) h) ∧ (∑ i ∈ range (d + 1), r ^ i * c i) = x := by
  rw [T, mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    let a (i : ℕ) := if g : i < d + 1 then (c ⟨i, g⟩).val else 0
    refine ⟨a, ?_, ?_⟩
    · intro i hi
      simpa only [a, dite_eq_left hi] using (c ⟨i, hi⟩).property
    · rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun i _ ↦ by simp only [a, dite_eq_left i.isLt])
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ ⟨_, hc i i.isLt⟩, mem_univ _, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]

lemma zero (R : List ℚ) (d h : ℕ) : (0 : ℚ) ∈ T R d h := by
  induction R generalizing d with
  | nil => exact nil.mpr ⟨0, by positivity, by simp⟩
  | cons _ _ ih => exact cons.mpr ⟨fun _ ↦ 0, fun _ _ ↦ ih _, by simp⟩

lemma one (R : List ℚ) (d : ℕ) (hp : 0 < h) : (1 : ℚ) ∈ T R d h := by
  induction R generalizing d with
  | nil => exact nil.mpr ⟨1, Nat.one_lt_two_pow hp.ne', by simp⟩
  | cons r R ih =>
    refine cons.mpr ⟨fun i ↦ if i = 0 then 1 else 0, ?_, ?_⟩
    · intro i _
      dsimp only
      split
      · exact ih _
      · exact zero _ _ _
    · rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
      · simp
      · exact fun i _ hi ↦ by simp [hi]

lemma big (R : List ℚ) (d : ℕ) (hp : 0 < h) : 1 < (T R d h).card := by
  have sub : ({0, 1} : Finset ℚ) ⊆ T R d h := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero R d h
    · exact one R d hp
  exact lt_of_lt_of_le (by simp) (card_le_card sub)

lemma extend (r : ℚ) (a : ℕ → ℚ) (hm : m ≤ d + 1)
    (ha : ∀ i < m, a i ∈ T R (d - i) h) :
    (∑ i ∈ range m, r ^ i * a i) ∈ T (r :: R) d h := by
  refine cons.mpr ⟨fun i ↦ if i < m then a i else 0, ?_, ?_⟩
  · intro i _
    dsimp only
    split
    · exact ha i (by assumption)
    · exact zero _ _ _
  · rw [← sum_subset (range_mono hm)]
    · exact sum_congr rfl fun i hi ↦ by simp only [ite_eq_left (mem_range.mp hi)]
    · intro i _ hnot
      simp only [ite_eq_right (mt mem_range.mpr hnot), mul_zero]

lemma mono (hde : d ≤ m) (hh : h ≤ n) (hx : x ∈ T R d h) : x ∈ T R m n := by
  induction R generalizing d m x with
  | nil =>
    obtain ⟨a, ha, rfl⟩ := nil.mp hx
    exact nil.mpr ⟨a, ha.trans_le (Nat.pow_le_pow_right (by decide) hh), rfl⟩
  | cons r R ih =>
    obtain ⟨c, hc, rfl⟩ := cons.mp hx
    exact extend r c (Nat.succ_le_succ hde) (fun i hi ↦ ih (by omega) (hc i hi))

lemma add_mem (hx : x ∈ T R d h) (hy : y ∈ T R d h) :
    x + y ∈ T R d (h + 1) := by
  induction R generalizing d x y with
  | nil =>
    obtain ⟨a, ha, rfl⟩ := nil.mp hx
    obtain ⟨b, hb, rfl⟩ := nil.mp hy
    rw [nil, pow_succ]
    exact ⟨a + b, by omega, by simp⟩
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := cons.mp hx
    obtain ⟨b, hb, rfl⟩ := cons.mp hy
    refine cons.mpr ⟨fun i ↦ a i + b i, fun i hi ↦ ih (ha i hi) (hb i hi), ?_⟩
    simp only [mul_add, sum_add_distrib]

lemma grow (hs : s = 0 ∨ s = 1 ∨ s ∈ R) (hx : x ∈ T R d h) (hy : y ∈ T R d h) :
    x + s * y ∈ T R (d + 1) (h + 1) := by
  induction R generalizing d s x y with
  | nil =>
    obtain ⟨a, ha, rfl⟩ := nil.mp hx
    obtain ⟨b, hb, rfl⟩ := nil.mp hy
    rw [nil, pow_succ]
    simp only [List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨a, by omega, by simp⟩
    · exact ⟨a + b, by omega, by simp⟩
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := cons.mp hx
    obtain ⟨b, hb, rfl⟩ := cons.mp hy
    by_cases he : s = r
    · subst s
      let A (i : ℕ) := if i < d + 1 then a i else 0
      let B (i : ℕ) := if i = 0 then 0 else b (i - 1)
      refine cons.mpr ⟨fun i ↦ A i + 1 * B i, ?_, ?_⟩
      · intro i hi
        have hm : B i ∈ T R (d + 1 - i) h := by
          by_cases hz : i = 0
          · simpa [B, hz] using zero R (d + 1 - i) h
          rw [show d + 1 - i = d - (i - 1) by omega]
          simpa [B, hz] using hb (i - 1) (by omega)
        -- The shifted term may have full degree already. Add using
        -- a separate coefficientwise addition bound.
        have hl : A i ∈ T R (d + 1 - i) h := by
          unfold A
          split
          · exact mono (by omega) le_rfl (ha i (by assumption))
          · exact zero _ _ _
        simpa using add_mem hl hm
      · simp only [one_mul, mul_add, sum_add_distrib]
        rw [show ∑ i ∈ range (d + 1 + 1), r ^ i * A i = _ from pad r a (d + 1)]
        congr 1
        rw [sum_range_succ', mul_sum]
        simp only [B, ite_eq_left rfl, mul_zero, add_zero, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel, pow_succ', mul_assoc]
    · have hr : s = 0 ∨ s = 1 ∨ s ∈ R := by simpa [he] using hs
      have hm : (∑ i ∈ range (d + 1), r ^ i * (a i + s * b i)) ∈ T (r :: R) (d + 1) (h + 1) := by
        apply extend r _ (by omega)
        intro i hi
        rw [show d + 1 - i = d - i + 1 by omega]
        exact ih hr (ha i hi) (hb i hi)
      simp only [mul_add, sum_add_distrib] at hm
      rw [mul_sum]
      have he : (∑ i ∈ range (d + 1), s * (r ^ i * b i)) =
          ∑ i ∈ range (d + 1), r ^ i * (s * b i) := sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
      rw [he]
      exact hm

/-- The same coefficients must work for every point of the large box. -/
def Covers (R : List ℚ) (l d n : ℕ) {I : Type} [Fintype I] (c : I → ℚ) : Prop :=
  ∀ x ∈ T R d (n + n), ∃ z : I → ↥(T R (R.length * (l - 1)) n), (∑ a, c a * (z a).val) = x

lemma block {I : Type} [Fintype I] {c : I → ℚ} (hc : Covers R l d n c)
    (r : ℚ) (a : ℕ → ℚ) (hm : m ≤ l)
    (ha : ∀ i < m, a i ∈ T R d (n + n)) :
    ∃ z : I → ↥(T (r :: R) ((r :: R).length * (l - 1)) n),
      (∑ j, c j * (z j).val) = ∑ i ∈ range m, r ^ i * a i := by
  have H (i : ℕ) : (if i < m then a i else 0) ∈ T R d (n + n) := by
    split
    · exact ha i (by assumption)
    · exact zero _ _ _
  choose g hg using fun i ↦ hc _ (H i)
  have hz (j : I) : (∑ i ∈ range m,
    r ^ i * (g i j).val) ∈ T (r :: R) ((r :: R).length * (l - 1)) n := by
    rw [List.length_cons, Nat.succ_mul]
    apply extend r _ (by omega)
    intro i hi
    exact mono (by omega) le_rfl (g i j).property
  refine ⟨fun j ↦ ⟨_, hz j⟩, ?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have e := hg i
  rw [ite_eq_left (mem_range.mp hi)] at e
  rw [← e, mul_sum]
  exact sum_congr rfl (fun j _ ↦ by ring)

theorem cover (R : List ℚ) (d n : ℕ) (hl : 0 < l) :
    ∃ (I : Type) (_ : Fintype I) (c : I → ℚ),
      Fintype.card I ≤ 2 ^ (R.length + d / l + 1) ∧ Covers R l d n c := by
  induction R generalizing d with
  | nil =>
    refine ⟨Fin 2, inferInstance, fun i ↦ (↑(2 ^ n : ℕ) : ℚ) ^ i.val, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
    intro x hx
    obtain ⟨a, ha, rfl⟩ := nil.mp hx
    rw [pow_add] at ha
    have h : 0 < 2 ^ n := by positivity
    have hm := Nat.mod_lt a h
    have hd := (Nat.div_lt_iff_lt_mul h).mpr ha
    let z : Fin 2 → ↥(T [] (([] : List ℚ).length * (l - 1)) n) := fun i ↦
      if i = 0 then ⟨_, nil.mpr ⟨_, hm, rfl⟩⟩ else ⟨_, nil.mpr ⟨_, hd, rfl⟩⟩
    refine ⟨z, ?_⟩
    simp only [Nat.cast_pow, Nat.cast_ofNat, List.length_nil, Fin.sum_univ_two, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, ↓reduceIte, one_mul, Nat.mod_succ, pow_one,
      one_ne_zero, z]
    exact_mod_cast Nat.mod_add_div a (2 ^ n)
  | cons r R ih =>
    induction d using Nat.strong_induction_on with
    | ind d rec =>
      obtain ⟨I, hI, c, hcard, hc⟩ := ih d
      by_cases hd : d < l
      · refine ⟨I, hI, c, hcard.trans (Nat.pow_le_pow_right (by decide) (by simp)), ?_⟩
        intro x hx
        obtain ⟨a, ha, rfl⟩ := cons.mp hx
        exact block hc r a hd (fun i hi ↦ mono (by omega) le_rfl (ha i hi))
      obtain ⟨J, hJ, b, hsize, hb⟩ := rec (d - l) (by omega)
      let C : I ⊕ J → ℚ := Sum.elim c (fun j ↦ r ^ l * b j)
      refine ⟨I ⊕ J, inferInstance, C, ?_, ?_⟩
      · have hq : d / l = (d - l) / l + 1 := by
          simpa only [Nat.sub_add_cancel (show l ≤ d by omega)] using Nat.add_div_right (d - l) hl
        rw [Fintype.card_sum, List.length_cons]
        have he : (r :: R).length + (d - l) / l + 1 = R.length + d / l + 1 := by
          simp only [List.length_cons]; omega
        rw [he] at hsize
        apply (Nat.add_le_add hcard hsize).trans
        rw [show R.length + 1 + d / l + 1 = R.length + d / l + 1 + 1 by omega, pow_succ]
        omega
      intro x hx
      obtain ⟨a, ha, rfl⟩ := cons.mp hx
      obtain ⟨u, hu⟩ := block hc r a le_rfl (fun i hi ↦ mono (by omega) le_rfl (ha i (by omega)))
      have ht : (∑ i ∈ range (d - l + 1), r ^ i * a (l + i)) ∈ T (r :: R) (d - l) (n + n) := by
        refine cons.mpr ⟨fun i ↦ a (l + i), ?_, rfl⟩
        intro i hi
        rw [Nat.sub_sub]
        exact ha _ (by omega)
      obtain ⟨v, hv⟩ := hb _ ht
      refine ⟨Sum.elim u v, ?_⟩
      rw [Fintype.sum_sum_type, show d + 1 = l + (d - l + 1) by omega, sum_range_add]
      simp only [C, Sum.elim_inl, Sum.elim_inr, hu]
      congr 1
      calc
        _ = r ^ l * (∑ j, b j * (v j).val) := by simp only [mul_sum, mul_assoc]
        _ = _ := by rw [hv, mul_sum]; simp only [pow_add, mul_assoc]

theorem doubled (R : List ℚ) (h : d ≤ 2 * n + 1) :
    (T R d (n + n)).card ≤ (T R n n).card ^ (2 ^ (3 * R.length + 1)) := by
  classical
  obtain ⟨l, hl, hb, hq⟩ : ∃ l : ℕ, 0 < l ∧ R.length * (l - 1) ≤ n ∧ d / l ≤ 2 * R.length := by
    by_cases he : R.length = 0
    · exact ⟨d + 1, by omega, by simp [he], by rw [Nat.div_eq_of_lt (Nat.lt_succ_self _)]; omega⟩
    refine ⟨n / R.length + 1, Nat.succ_pos _, by simpa using Nat.mul_div_le n R.length, ?_⟩
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
    have ht := Nat.lt_mul_div_succ n (show 0 < R.length by omega)
    nlinarith
  obtain ⟨I, hI, c, hc, hg⟩ := cover R d n hl
  let f (z : I → ↥(T R n n)) := ∑ i, c i * (z i).val
  have hsub : T R d (n + n) ⊆ univ.image f := by
    intro x hx
    obtain ⟨z, hz⟩ := hg _ hx
    exact mem_image.mpr ⟨fun i ↦ ⟨_, mono hb le_rfl (z i).property⟩, mem_univ _, hz⟩
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, Fintype.card_coe]
  apply Nat.pow_le_pow_right (card_pos.mpr ⟨_, zero R _ _⟩)
  exact hc.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma difference (hx : x ∈ T R d h) (hy : y ∈ T R d h) : Eval R d h (x - y) := by
  induction R generalizing d x y with
  | nil =>
    obtain ⟨a, ha, rfl⟩ := nil.mp hx
    obtain ⟨b, hb, rfl⟩ := nil.mp hy
    rw [Eval]
    have h1 : (a : ℤ) < 2 ^ h := by exact_mod_cast ha
    have h2 : (b : ℤ) < 2 ^ h := by exact_mod_cast hb
    exact ⟨(a : ℤ) - b, abs_le.mpr (by omega), by push_cast; rfl⟩
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := cons.mp hx
    obtain ⟨b, hb, rfl⟩ := cons.mp hy
    rw [Eval]
    refine ⟨d + 1, fun i ↦ a i - b i, le_rfl, fun i hi ↦ ih (ha i hi) (hb i hi), ?_⟩
    simp only [mul_sub, sum_sub_distrib]

/-- The Cartesian square of the total-degree polynomial box with both bounds equal to n. -/
def grid (R : List ℚ) (n : ℕ) := T R n n ×ˢ T R n n

lemma separates (hc : ¬ Ratio R s n) :
    (proj s (grid R n)).card = (T R n n).card ^ 2 := by
  unfold proj grid
  rw [card_image_of_injOn, card_product, sq]
  rintro ⟨x, y⟩ hp ⟨z, t⟩ hq e
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨hz, ht⟩ := mem_product.mp hq
  change x + s * y = z + s * t at e
  by_cases he : y = t
  · subst t
    exact Prod.ext (add_right_cancel e) rfl
  · exfalso
    apply hc
    refine ⟨z - x, y - t, difference hz hx, difference hy ht, sub_ne_zero.mpr he, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr he), mul_sub]
    linarith

lemma next_inputs (R : List ℚ) (n : ℕ) : Inputs R (grid R n) (T R (n + 1) (n + 1)).card := by
  constructor
  · apply card_le_card
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact mono (Nat.le_succ _) (Nat.le_succ _) (mem_product.mp hp).2
  · intro t ht
    apply card_le_card
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact grow ht (mem_product.mp hp).1 (mem_product.mp hp).2

/-- The logarithm of the cardinality of the total-degree box at scale n. -/
def mass (R : List ℚ) (n : ℕ) := Real.log (T R n n).card

lemma positive (R : List ℚ) (hn : 0 < n) : 0 < mass R n :=
  Real.log_pos (by exact_mod_cast big R n hn)

variable {σ : ℝ}

lemma step (hc : ¬ Ratio R s n) (ha : Admissible R s σ) (hn : 0 < n) :
    1 - σ / 2 ≤ Real.log (mass R (n + 1)) - Real.log (mass R n) := by
  have hh : (grid R n).Nonempty := ⟨(0, 0), mem_product.mpr ⟨zero _ _ _, zero _ _ _⟩⟩
  have h := ha.2 (grid R n) _ hh (big R _ (Nat.succ_pos n)).le (next_inputs R n)
  rw [separates hc, Nat.cast_pow, Real.log_pow] at h
  norm_num at h
  have eh : 2 * mass R n ≤ σ * mass R (n + 1) := h
  have hp := positive R hn
  have hq := positive R (Nat.succ_pos n)
  have hd : mass R n / mass R (n + 1) ≤ σ / 2 := by
    apply (div_le_iff₀ hq).mpr
    linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at he
  linarith

lemma end_bound (R : List ℚ) (hn : 0 < n) :
    Real.log (mass R (n + n)) - Real.log (mass R n) ≤
      (3 * (R.length : ℝ) + 1) * Real.log 2 := by
  have hp := positive R hn
  have hq := positive R (show 0 < n + n by omega)
  have h : mass R (n + n) ≤ (2 : ℝ) ^ (3 * R.length + 1) * mass R n := by
    have h1 : 0 < ((T R (n + n) (n + n)).card : ℝ) := by
      exact_mod_cast (show 0 < (T R (n + n) (n + n)).card from lt_trans Nat.zero_lt_one
        (big R _ (by omega)))
    have hl := Real.log_le_log h1 (by
      exact_mod_cast doubled (n := n) (d := n + n) R (by omega) :
      ((T R (n + n) (n + n)).card : ℝ) ≤ ((T R n n).card : ℝ) ^ (2 ^ (3 * R.length + 1)))
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have hh := Real.log_le_log hq h
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at hh
  push_cast at hh
  linarith

/-- The paper uses least *positive* complexity. In particular, if a
degree-zero expression works then the parameter here is one. -/
def PositiveComplexity (R : List ℚ) (s : ℚ) (D : ℕ) : Prop :=
  0 < D ∧ Ratio R s D ∧ ∀ d, 0 < d → d < D → ¬ Ratio R s d

variable {D : ℕ}

theorem telescope (hc : PositiveComplexity R s D) (ha : Admissible R s σ)
    (hm : 0 < m) (hD : m + m ≤ D) :
    (m : ℝ) * (1 - σ / 2) ≤ (3 * (R.length : ℝ) + 1) * Real.log 2 := by
  let F := fun n ↦ Real.log (mass R n)
  calc
    _ = ∑ _i ∈ Ico m (m + m), (1 - σ / 2) := by
      rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Ico m (m + m), (F (i + 1) - F i) := by
      refine sum_le_sum (fun i hi ↦ ?_)
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      exact step (hc.2.2 i (hm.trans_le hl) (hu.trans_le hD)) ha (hm.trans_le hl)
    _ ≤ _ := by rw [sum_Ico_sub _ (by omega)]; exact end_bound R hm

theorem lower (hc : PositiveComplexity R s D) (ha : Admissible R s σ) :
    2 - 6 * (3 * (R.length : ℝ) + 1) * Real.log 2 / D ≤ σ := by
  have hp := hc.1
  have hp' : 0 < (D : ℝ) := by positivity
  rw [sub_le_comm, le_div_iff₀ hp']
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hl
    linarith
  by_cases hz : D = 1
  · subst D
    norm_num
    nlinarith [ha.1, Nat.cast_nonneg (α := ℝ) R.length]
  by_cases hs : 2 ≤ σ
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp'.le) (by positivity)
  have ht := telescope (m := D / 2) hc ha (by omega) (by omega)
  have h3 : (D : ℝ) ≤ 3 * ((D / 2 : ℕ) : ℝ) := by exact_mod_cast (show D ≤ 3 * (D / 2) by omega)
  linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 - σ by linarith)]

lemma eval_integer (R : List ℚ) (d h : ℕ) {a : ℤ} (ha : |a| ≤ (2 : ℤ) ^ h) :
    Eval R d h (a : ℚ) := by
  induction R generalizing d with
  | nil => rw [Eval]; exact ⟨a, ha, rfl⟩
  | cons r R ih =>
    rw [Eval]
    refine ⟨1, fun _ ↦ (a : ℚ), by omega, fun _ _ ↦ ih _, by simp⟩

lemma ratio_exists (R : List ℚ) (s : ℚ) : ∃ D, 0 < D ∧ Ratio R s D := by
  let u := s.num.natAbs + s.den
  have h0 := s.den_pos
  have hu : u < 2 ^ u := Nat.lt_two_pow_self
  have hq : (s.den : ℚ) ≠ 0 := by positivity
  have hn : |s.num| ≤ (2 : ℤ) ^ u := by
    have h : (u : ℤ) ≤ 2 ^ u := by exact_mod_cast hu.le
    apply le_trans _ h
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_add_right _ s.den
  have hd : |(s.den : ℤ)| ≤ (2 : ℤ) ^ u := by
    have h : (u : ℤ) ≤ 2 ^ u := by exact_mod_cast hu.le
    apply le_trans _ h
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.le_add_left _ _
  refine ⟨u, by unfold u; omega, s.num, s.den,
    eval_integer R _ _ hn, ?_, hq, (Rat.num_div_den s).symm⟩
  simpa using eval_integer R u u hd

theorem complexity_exists (R : List ℚ) (s : ℚ) : ∃ D, PositiveComplexity R s D := by
  classical
  have h := ratio_exists R s
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun d hp hl hr ↦ (Nat.find_min h hl) ⟨hp, hr⟩⟩

lemma zero_eval (hx : Eval R 0 0 x) : x = -1 ∨ x = 0 ∨ x = 1 := by
  induction R generalizing x with
  | nil =>
    rw [Eval] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [pow_zero, abs_le] at ha
    have he : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases he with rfl | rfl | rfl <;> norm_num
  | cons r R ih =>
    rw [Eval] at hx
    obtain ⟨t, c, ht, hc, rfl⟩ := hx
    have he : t = 0 ∨ t = 1 := by omega
    rcases he with rfl | rfl
    · simp
    · simpa using ih (hc 0 (by decide))

lemma zero_ratio (hc : Ratio R s 0) (h₀ : s ≠ 0) (h₁ : s ≠ 1) : s = -1 := by
  obtain ⟨x, y, hx, hy, hn, rfl⟩ := hc
  rcases zero_eval hx with rfl | rfl | rfl <;> rcases zero_eval hy with rfl | rfl | rfl <;>
    norm_num at *

theorem from_nonnegative (hc : Complexity R s D) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    PositiveComplexity R s (max 1 D) := by
  by_cases he : D = 0
  · subst D
    rw [zero_ratio hc.1 h₀ h₁]
    refine ⟨by decide, ?_, fun d hp hl ↦ by omega⟩
    change Ratio R (-1) 1
    refine ⟨-1, 1, ?_, ?_, by decide, by norm_num⟩
    · simpa using eval_integer R 1 1 (a := -1) (by norm_num)
    · simpa using eval_integer R 1 1 (a := 1) (by norm_num)
  rw [max_eq_right (show 1 ≤ D by omega)]
  exact ⟨by omega, hc.1, fun d _ ↦ hc.2 d⟩

/-- The infimum of admissible cardinality exponents for an output slope. -/
def SD (R : List ℚ) (s : ℚ) : ℝ := sInf {σ | Admissible R s σ}

lemma two (R : List ℚ) (s : ℚ) : Admissible R s 2 := by
  refine ⟨by norm_num, ?_⟩
  intro A K hA _ h
  have hx : (A.image Prod.fst).card ≤ K := by
    simpa [proj] using h.2 0 (Or.inl rfl)
  have sub : A ⊆ A.image Prod.fst ×ˢ A.image Prod.snd := by
    intro a ha
    exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha⟩
  have hle : (proj s A).card ≤ K ^ 2 := by
    apply card_image_le.trans
    apply (card_le_card sub).trans
    rw [card_product, sq]
    exact Nat.mul_le_mul hx h.1
  have hp : 0 < ((proj s A).card : ℝ) := by exact_mod_cast card_pos.mpr (hA.image _)
  have hh := Real.log_le_log hp (by exact_mod_cast hle : ((proj s A).card : ℝ) ≤ (K : ℝ) ^ 2)
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

theorem admissible_SD (R : List ℚ) (s : ℚ) : Admissible R s (SD R s) := by
  have hn : {σ | Admissible R s σ}.Nonempty := ⟨_, two R s⟩
  refine ⟨le_csInf hn (fun _ h ↦ h.1), ?_⟩
  intro A K hA hK h
  rcases eq_or_lt_of_le hK with hK|hK
  · subst K
    simpa using (two R s).2 A 1 hA le_rfl h
  have hp : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  apply (div_le_iff₀ hp).mp
  exact le_csInf hn (fun σ hσ ↦ (div_le_iff₀ hp).mpr
    ((show Admissible R s σ from hσ).2 A K hA hK.le h))

theorem SD_le (ha : Admissible R s σ) : SD R s ≤ σ :=
  csInf_le (show BddBelow {t | Admissible R s t} from ⟨0, fun _ h ↦ h.1⟩) ha

/-- Uniform even when the number of slopes varies. -/
theorem SD_lower (hc : PositiveComplexity R s D) :
    2 - 6 * (3 * (R.length : ℝ) + 1) * Real.log 2 / D ≤ SD R s := lower hc (admissible_SD R s)

theorem outside_lower (hc : Complexity R s D) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    2 - 6 * (3 * (R.length : ℝ) + 1) * Real.log 2 / (max 1 D : ℕ) ≤ SD R s :=
  SD_lower (from_nonnegative hc h₀ h₁)

end Slopes.Total
