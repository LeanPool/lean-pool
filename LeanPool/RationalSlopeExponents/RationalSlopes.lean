/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Sum

/-! # Evaluated polynomial boxes and their projections -/

@[expose] public section

/- BoxPoly -/
section

open Finset
namespace Slopes

/-- Finite polynomial-value boxes with coefficients and separate degrees bounded by n. -/
noncomputable def box : List ℚ → ℕ → Finset ℚ
  | [], n => (range (2 ^ n)).image (fun j : ℕ ↦ (j : ℚ))
  | r :: R, n =>
    (univ : Finset (Fin n → ↥(box R n))).image (fun c ↦ ∑ i : Fin n, r ^ i.val * (c i).val)

variable {R : List ℚ} {r x y s : ℚ} {m n : ℕ}

theorem nil_mem : x ∈ box [] n ↔ ∃ a : ℕ, a < 2 ^ n ∧ (a : ℚ) = x := by
  simp [box]

theorem cons_mem : x ∈ box (r :: R) n ↔ ∃ c : ℕ → ℚ,
    (∀ i < n, c i ∈ box R n) ∧ (∑ i ∈ range n, r ^ i * c i) = x := by
  rw [box, mem_image]
  constructor
  · rintro ⟨d, _, rfl⟩
    let c (i : ℕ) := if h : i < n then (d ⟨i, h⟩).val else 0
    refine ⟨c, ?_, ?_⟩
    · intro i hi
      simpa only [c, dite_eq_left hi] using (d ⟨i, hi⟩).property
    · rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun i _ ↦ by simp [c, i.isLt])
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ ⟨_, hc i i.isLt⟩, mem_univ _, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]

theorem zero_mem (R : List ℚ) (n : ℕ) : (0 : ℚ) ∈ box R n := by
  induction R with
  | nil => exact nil_mem.mpr ⟨0, by positivity, by simp⟩
  | cons _ _ ih => exact cons_mem.mpr ⟨fun _ ↦ 0, fun _ _ ↦ ih, by simp⟩

theorem constants (R : List ℚ) (hn : 0 < n) {a : ℕ} (ha : a < 2 ^ n) :
    (a : ℚ) ∈ box R n := by
  induction R with
  | nil => exact nil_mem.mpr ⟨_, ha, rfl⟩
  | cons r R ih =>
    have hz := zero_mem R n
    refine cons_mem.mpr ⟨fun i ↦ if i = 0 then (a : ℚ) else 0, ?_, ?_⟩
    · intro i _
      dsimp only
      split <;> assumption
    · rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
      · simp
      · exact fun i _ hi ↦ by simp [hi]

theorem big (R : List ℚ) (hn : 0 < n) : 1 < (box R n).card := by
  have hs : ({0, 1} : Finset ℚ) ⊆ box R n := by
    have ho := constants R hn (a := 1) (Nat.one_lt_two_pow hn.ne')
    simp only [Nat.cast_one] at ho
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem R n
    · exact ho
  exact lt_of_lt_of_le (by simp) (card_le_card hs)

theorem pad (r : ℚ) (a : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (n + 1), r ^ i * (if i < n then a i else 0) =
      ∑ i ∈ range n, r ^ i * a i := by
  rw [sum_range_succ]
  simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
  exact sum_congr rfl (fun i hi ↦ by rw [ite_eq_left (mem_range.mp hi)])

theorem grow (R : List ℚ) (hs : s = 0 ∨ s = 1 ∨ s ∈ R)
    (hx : x ∈ box R n) (hy : y ∈ box R n) :
    x + s * y ∈ box R (n + 1) := by
  induction R generalizing s x y with
  | nil =>
    obtain ⟨a, ha, rfl⟩ := nil_mem.mp hx
    obtain ⟨b, hb, rfl⟩ := nil_mem.mp hy
    rw [nil_mem, pow_succ]
    simp only [List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨a, by omega, by simp⟩
    · exact ⟨a + b, by omega, by simp⟩
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := cons_mem.mp hx
    obtain ⟨b, hb, rfl⟩ := cons_mem.mp hy
    let A (i : ℕ) := if i < n then a i else 0
    have hA (i : ℕ) : A i ∈ box R n := by
      unfold A
      split
      · exact ha i (by assumption)
      · exact zero_mem R n
    by_cases e : s = r
    · subst s
      let B (i : ℕ) := if i = 0 then 0 else b (i - 1)
      refine cons_mem.mpr ⟨fun i ↦ A i + 1 * B i, ?_, ?_⟩
      · intro i hi
        apply ih (Or.inr (Or.inl rfl)) (hA i)
        unfold B
        split
        · exact zero_mem R n
        · exact hb _ (by omega)
      · simp only [one_mul, mul_add, sum_add_distrib]
        rw [show ∑ i ∈ range (n + 1), r ^ i * A i = _ from pad r a n]
        congr 1
        rw [sum_range_succ', mul_sum]
        simp only [B, ite_eq_left rfl, mul_zero, add_zero, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel, pow_succ', mul_assoc]
    · have h : s = 0 ∨ s = 1 ∨ s ∈ R := by simpa [e] using hs
      refine cons_mem.mpr ⟨fun i ↦ A i + s * (if i < n then b i else 0), ?_, ?_⟩
      · intro i _
        dsimp only
        apply ih h (hA i)
        split
        · exact hb i (by assumption)
        · exact zero_mem R n
      · simp only [A, mul_add, sum_add_distrib]
        rw [pad, ← pad r b n, mul_sum]
        congr 1
        exact sum_congr rfl (fun i _ ↦ by ring)

end Slopes
end

/- BoxDouble -/
section
/-! # A uniform bound for the growth of the logarithm on doubling -/
open Finset
namespace Slopes
variable {n : ℕ} {R : List ℚ} {x r : ℚ}

/-- A linear-combination covering of the doubled box by small-box values. -/
def Cover (R : List ℚ) (n : ℕ) {I : Type} [Fintype I] (c : I → ℚ) : Prop :=
  ∀ x ∈ box R (n + n), ∃ z : I → ↥(box R n), (∑ a, c a * (z a).val) = x

theorem half {I : Type} [Fintype I] {c : I → ℚ} (hc : Cover R n c)
    (r : ℚ) (f : ℕ → ℚ) (hf : ∀ i < n, f i ∈ box R (n + n)) :
    ∃ z : I → ↥(box (r :: R) n), (∑ a, c a * (z a).val) = ∑ i ∈ range n, r ^ i * f i := by
  have hF (i : ℕ) : (if i < n then f i else 0) ∈ box R (n + n) := by
    split
    · exact hf _ (by assumption)
    · exact zero_mem _ _
  choose g hg using fun i ↦ hc _ (hF i)
  have hz (a : I) : (∑ i ∈ range n, r ^ i * (g i a).val) ∈ box (r :: R) n :=
    cons_mem.mpr ⟨fun i ↦ (g i a).val, fun i _ ↦ (g i a).property, rfl⟩
  refine ⟨fun a ↦ ⟨_, hz a⟩, ?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have e := hg i
  rw [ite_eq_left (mem_range.mp hi)] at e
  rw [← e, mul_sum]
  exact sum_congr rfl (fun a _ ↦ by ring)

theorem double_cover (R : List ℚ) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (c : I → ℚ),
      Fintype.card I = 2 ^ (R.length + 1) ∧ Cover R n c := by
  induction R with
  | nil =>
    refine ⟨Fin 2, inferInstance, fun i ↦ (↑(2 ^ n : ℕ) : ℚ) ^ i.val, by simp, ?_⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := nil_mem.mp hx
    rw [pow_add] at ha
    have h : 0 < 2 ^ n := by positivity
    have hm := Nat.mod_lt a h
    have hd := (Nat.div_lt_iff_lt_mul h).mpr ha
    let z : Fin 2 → ↥(box [] n) := fun i ↦
      if i = 0 then ⟨_, nil_mem.mpr ⟨_, hm, rfl⟩⟩ else ⟨_, nil_mem.mpr ⟨_, hd, rfl⟩⟩
    refine ⟨z, ?_⟩
    simp only [Nat.cast_pow, Nat.cast_ofNat, Fin.isValue, Fin.sum_univ_two,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, ↓reduceIte, one_mul, Nat.mod_succ, pow_one,
        one_ne_zero, z]
    exact_mod_cast Nat.mod_add_div a (2 ^ n)
  | cons r R ih =>
    obtain ⟨I, hI, c, hcard, hc⟩ := ih
    let C : I ⊕ I → ℚ := Sum.elim c (fun a ↦ r ^ n * c a)
    refine ⟨I ⊕ I, inferInstance, C, ?_, ?_⟩
    · rw [Fintype.card_sum, hcard, List.length_cons, pow_succ _ (R.length + 1)]
      ring
    intro x hx
    obtain ⟨f, hf, rfl⟩ := cons_mem.mp hx
    obtain ⟨a, ha⟩ := half hc r f (fun i hi ↦ hf i (by omega))
    obtain ⟨b, hb⟩ := half hc r (fun i ↦ f (n + i)) (fun i hi ↦ hf _ (by omega))
    refine ⟨Sum.elim a b, ?_⟩
    rw [Fintype.sum_sum_type, sum_range_add]
    simp only [C, Sum.elim_inl, Sum.elim_inr, ha]
    congr 1
    calc
      _ = r ^ n * (∑ i, c i * (b i).val) := by simp only [mul_sum, mul_assoc]
      _ = _ := by rw [hb, mul_sum]; simp only [pow_add, mul_assoc]

theorem double_card (R : List ℚ) (n : ℕ) :
    (box R (n + n)).card ≤ (box R n).card ^ (2 ^ (R.length + 1)) := by
  classical
  obtain ⟨I, hI, c, hcard, hc⟩ := double_cover R n
  let f (z : I → ↥(box R n)) := ∑ a, c a * (z a).val
  have hsub : box R (n + n) ⊆ univ.image f := by
    intro x hx
    obtain ⟨z, hz⟩ := hc _ hx
    exact mem_image.mpr ⟨z, mem_univ _, hz⟩
  exact (card_le_card hsub).trans (card_image_le.trans
    (by rw [card_univ, Fintype.card_fun, Fintype.card_coe, hcard]))

end Slopes
end

/- BoxHeight -/
section
open Finset
namespace Slopes

/-- Recursive coefficient arrays for a polynomial of total degree ≤ D
and integer coefficients bounded by 2^H, evaluated on the given list.
At the next variable its i-th coefficient uses degree at most D-i. -/
noncomputable def Eval : List ℚ → ℕ → ℕ → ℚ → Prop
  | [], _, H, x => ∃ a : ℤ, |a| ≤ (2 : ℤ) ^ H ∧ (a : ℚ) = x
  | r :: R, D, H, x => ∃ (t : ℕ) (c : ℕ → ℚ), t ≤ D + 1 ∧
      (∀ i < t, Eval R (D - i) H (c i)) ∧ (∑ i ∈ range t, r ^ i * c i) = x

/-- A quotient representation with total degree and coefficient-height bound D. -/
def Ratio (R : List ℚ) (s : ℚ) (D : ℕ) : Prop :=
  ∃ x y, Eval R D D x ∧ Eval R D D y ∧ y ≠ 0 ∧ s = x / y

/-- The least bound D for the quotient representation, allowing zero. -/
def Complexity (R : List ℚ) (s : ℚ) (D : ℕ) : Prop :=
  Ratio R s D ∧ ∀ d < D, ¬ Ratio R s d

variable {R : List ℚ} {x y s : ℚ} {n D H : ℕ}

theorem difference (hx : x ∈ box R n) (hy : y ∈ box R n)
    (hd : R.length * n ≤ D) (hh : n ≤ H) : Eval R D H (x - y) := by
  induction R generalizing D x y with
  | nil =>
    obtain ⟨a, ha, rfl⟩ := nil_mem.mp hx
    obtain ⟨b, hb, rfl⟩ := nil_mem.mp hy
    rw [Eval]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    have h1 : (a : ℤ) < 2 ^ H := by exact_mod_cast ha.trans_le hp
    have h2 : (b : ℤ) < 2 ^ H := by exact_mod_cast hb.trans_le hp
    refine ⟨(a : ℤ) - b, abs_le.mpr ?_, by push_cast; rfl⟩
    omega
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := cons_mem.mp hx
    obtain ⟨b, hb, rfl⟩ := cons_mem.mp hy
    rw [List.length_cons, Nat.succ_mul] at hd
    rw [Eval]
    refine ⟨n, fun i ↦ a i - b i, by omega, fun i hi ↦
      ih (ha i hi) (hb i hi) (by omega), ?_⟩
    simp only [mul_sub, sum_sub_distrib]

/-- A finite subset of the rational plane. -/
abbrev Points := Finset (ℚ × ℚ)
/-- The finite image of a planar set under (x,y) ↦ x + s * y. -/
def proj (s : ℚ) (A : Points) := A.image (fun p ↦ p.1 + s * p.2)
/-- The Cartesian square of the polynomial-value box at scale n. -/
noncomputable def grid (R : List ℚ) (n : ℕ) := box R n ×ˢ box R n

theorem separates (hc : Complexity R s D) (h : (R.length + 1) * n < D) :
    (proj s (grid R n)).card = (box R n).card ^ 2 := by
  have hh : R.length * n ≤ (R.length + 1) * n := Nat.mul_le_mul_right _ (by omega)
  have hv : n ≤ (R.length + 1) * n := Nat.le_mul_of_pos_left n (by omega)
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
    apply hc.2 _ h
    refine ⟨z - x, y - t, difference hz hx hh hv, difference hy ht hh hv, sub_ne_zero.mpr he, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr he), mul_sub]
    linarith

/-- The condition that every input projection has cardinality at most K. -/
def Inputs (R : List ℚ) (A : Points) (K : ℕ) : Prop :=
  (A.image Prod.snd).card ≤ K ∧
  ∀ s : ℚ, s = 0 ∨ s = 1 ∨ s ∈ R → (proj s A).card ≤ K

/-- Uniform log-form inequality on finite point sets. Every admissible
exponent for the cardinality inequality satisfies it. -/
def Admissible (R : List ℚ) (s : ℚ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ (A : Points) (K : ℕ), A.Nonempty → 1 ≤ K → Inputs R A K →
    Real.log (proj s A).card ≤ σ * Real.log K

theorem next_inputs (R : List ℚ) (n : ℕ) :
    Inputs R (grid R n) (box R (n + 1)).card := by
  constructor
  · apply card_le_card
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    simpa using grow R (s := 0) (Or.inl rfl) (mem_product.mp hp).2 (zero_mem R n)
  · intro t ht
    apply card_le_card
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact grow R ht (mem_product.mp hp).1 (mem_product.mp hp).2

end Slopes
end

/- LogBound -/
section

/-! # The lower bound for any admissible sum-difference exponent -/
open Finset
namespace Slopes
variable {R : List ℚ} {s : ℚ} {σ : ℝ} {D n m : ℕ}

/-- The logarithm of the cardinality of the polynomial-value box. -/
noncomputable def mass (R : List ℚ) (n : ℕ) := Real.log (box R n).card

theorem positive (R : List ℚ) (hn : 0 < n) : 0 < mass R n :=
  Real.log_pos (by exact_mod_cast big R hn)

theorem step (hc : Complexity R s D) (ha : Admissible R s σ)
    (hn : 0 < n) (hl : (R.length + 1) * n < D) :
    1 - σ / 2 ≤ Real.log (mass R (n + 1)) - Real.log (mass R n) := by
  have hh : (grid R n).Nonempty := ⟨(0, 0), mem_product.mpr ⟨zero_mem _ _, zero_mem _ _⟩⟩
  have h := ha.2 (grid R n) _ hh (big R (Nat.succ_pos n)).le (next_inputs R n)
  rw [separates hc hl, Nat.cast_pow, Real.log_pow] at h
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

theorem end_bound (R : List ℚ) (hn : 0 < n) :
    Real.log (mass R (n + n)) - Real.log (mass R n) ≤
      (R.length + 1 : ℕ) * Real.log 2 := by
  have hp := positive R hn
  have hq := positive R (show 0 < n + n by omega)
  have h : mass R (n + n) ≤ (2 : ℝ) ^ (R.length + 1) * mass R n := by
    have h1 : 0 < ((box R (n + n)).card : ℝ) := by
      exact_mod_cast (show 0 < (box R (n + n)).card from lt_trans Nat.zero_lt_one
        (big R (by omega)))
    have hl := Real.log_le_log h1 (by exact_mod_cast double_card R n :
      ((box R (n + n)).card : ℝ) ≤ ((box R n).card : ℝ) ^ (2 ^ (R.length + 1)))
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have hh := Real.log_le_log hq h
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at hh
  linarith

theorem telescope (hc : Complexity R s D) (ha : Admissible R s σ)
    (hm : 0 < m) (hD : (R.length + 1) * (m + m) ≤ D) :
    (m : ℝ) * (1 - σ / 2) ≤ (R.length + 1 : ℕ) * Real.log 2 := by
  let F := fun n ↦ Real.log (mass R n)
  calc
    _ = ∑ _i ∈ Ico m (m + m), (1 - σ / 2) := by
      rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Ico m (m + m), (F (i + 1) - F i) := by
      refine sum_le_sum (fun i hi ↦ ?_)
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      exact step hc ha (hm.trans_le hl)
        ((Nat.mul_lt_mul_of_pos_left hu (Nat.succ_pos _)).trans_le hD)
    _ ≤ _ := by rw [sum_Ico_sub _ (by omega)]; exact end_bound R hm

/-- No dependence on the heights or denominators of the input slopes.
The same constant works for all finite lists of the given length. -/
theorem lower (hc : Complexity R s D) (ha : Admissible R s σ) (hd : 0 < D) :
    2 - 8 * ((R.length : ℝ) + 1) ^ 2 / (D : ℝ) ≤ σ := by
  let k := R.length + 1
  have hkp : 0 < k := Nat.succ_pos _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkp
  have hd' : 0 < (D : ℝ) := by positivity
  have hg : 2 - 8 * (k : ℝ) ^ 2 / (D : ℝ) ≤ σ := by
    rw [sub_le_comm, le_div_iff₀ hd']
    have ha' := ha.1
    by_cases h : D < 2 * k
    · have h' : (D : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h
      nlinarith
    by_cases he : 2 ≤ σ
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le) (by positivity)
    let m := D / (2 * k)
    have hm : 0 < m := Nat.div_pos (by omega) (by omega)
    have hl : k * (m + m) ≤ D := by
      rw [show k * (m + m) = 2 * k * m by ring]
      exact Nat.mul_div_le _ _
    have hu : D ≤ 4 * k * m := by
      have hh := Nat.lt_mul_div_succ D (show 0 < 2 * k by omega)
      change D < 2 * k * (m + 1) at hh
      nlinarith
    have hg := telescope hc ha hm hl
    have hs : (m : ℝ) * (1 - σ / 2) ≤ (k : ℝ) :=
      hg.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith))
    have hhi : (D : ℝ) ≤ 4 * (k : ℝ) * m := by exact_mod_cast hu
    calc
      _ ≤ (2 - σ) * (4 * (k : ℝ) * m) := mul_le_mul_of_nonneg_left hhi (by linarith)
      _ = 8 * k * (m * (1 - σ / 2)) := by ring
      _ ≤ 8 * (k : ℝ) * k := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  simpa only [k, Nat.cast_add, Nat.cast_one] using hg

end Slopes
end

/- Checks on the statements and on their dependencies. -/
