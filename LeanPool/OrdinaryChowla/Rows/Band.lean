/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Basic
public import LeanPool.OrdinaryChowla.Entropy.Average
public import LeanPool.OrdinaryChowla.Law.Swap
public import LeanPool.OrdinaryChowla.Rows.Error
public import LeanPool.OrdinaryChowla.Rows.Training
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Estimates for the new prime band and for a prime omitted from it -/

@[expose] public section
noncomputable section

/-! ## Comparison of a marked upper block with a divided lower block -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l : ℕ}

/-- The lower starting point of a row. -/
def origin (e n : ℕ) := (n + (e - 1)) / e

theorem dvd_at_remainder (e n v : ℕ) : e ∣ n + v ↔ e ∣ n + (v%e) := by
  have he : n + v = n + (v%e) + e * (v / e) := by rw [add_assoc, Nat.mod_add_div]
  rw [he]
  exact Nat.dvd_add_left (dvd_mul_right _ _)

theorem origin_eq {n r : ℕ} (hr : r < e) (hd : e ∣ n + r) :
    origin e n = (n + r) / e := by
  unfold origin
  apply Nat.div_eq_of_lt_le
  · rw [Nat.div_mul_cancel hd]
    omega
  rw [add_mul, Nat.div_mul_cancel hd, one_mul]
  omega

theorem hit_identity (he : 0 < e) {n v : ℕ} (hd : e ∣ n + v) :
    n + v = e * (origin e n + v / e) := by
  have h := (dvd_at_remainder _ _ _).mp hd
  rw [origin_eq (Nat.mod_lt _ he) h, mul_add, Nat.mul_div_cancel' h, add_assoc, Nat.mod_add_div]

theorem sum_quotient (he : 0 < e) (hn : N ≤ e * H) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin N, F (index he hn i) ≤ (e : ℝ) * ∑ j : Fin H, F j := by
  let ι (i : Fin N) : Fin e × Fin H := (⟨i.val%e, Nat.mod_lt _ he⟩, index he hn i)
  have hi : Function.Injective ι := by
    intro i j hij
    have ha : i.val%e = j.val%e := congrArg (fun x => x.1.val) hij
    have hb : i.val / e = j.val / e := congrArg (fun x => x.2.val) hij
    exact Fin.ext ((Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div]))
  calc
    _ = ∑ t ∈ univ.image ι, F t.2 := (sum_image hi.injOn).symm
    _ ≤ ∑ t : Fin e × Fin H, F t.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hF _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

theorem expect_quotient (he : 0 < e) (hn : N ≤ e * H) (hN : 0 < N) (hH : 0 < H)
    (hl : e * H ≤ 3 * N) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (𝔼 i : Fin N, F (index he hn i)) ≤ 3 * 𝔼 j : Fin H, F j := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (sum_quotient he hn F hF) (Nat.cast_nonneg N :
    (0 : ℝ) ≤ N)).trans ?_
  have he' : (e : ℝ) * H ≤ 3 * N := by exact_mod_cast hl
  have hs : 0 ≤ ∑ i, F i := sum_nonneg (fun _ _ => hF _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he' hs]

theorem slice_bound (u : Cut) (he : 0 < e) (hkl : k ≤ e * l) (v : ℕ) {F : Obs}
    (hf : Bdd F) (hp : ∀ X n, 0 ≤ F X n) :
    I u k (fun X n => Erase.mark e (n + v) * F X (origin e n)) ≤ (e : ℝ) * I u l F := by
  let G : Obs := fun X n => if e ∣ n then F X (n / e) else 0
  have hg : Bdd G := Swap.bdd_guard_dvd e (hf.comp (· / e))
  have h0 (X n) : 0 ≤ G X n := by unfold G; split <;> simp [hp]
  have heq (X n) : Erase.mark e (n + v) * F X (origin e n) = (e : ℝ) * G X (n + v%e) := by
    by_cases h : e ∣ n + v
    · have hd := (dvd_at_remainder _ _ _).mp h
      simp only [Erase.mark, G, h, hd, ite_true, origin_eq (Nat.mod_lt _ he) hd]
    have hd := mt (dvd_at_remainder e n v).mpr h
    simp [Erase.mark, G, h, hd]
  simp_rw [heq]
  rw [I_const_mul u k _ (hg.comp (· + v%e)), I_shift u k hg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (I_prefix u hkl hg h0).trans_eq (I_slice u l F he)

/-- Pull a word back to the row for `e` and apply its Liouville sign. -/
def pull (he : 0 < e) (hn : N ≤ e * H) (a : Block H) : Block N :=
  fun X n v => L e * a X (origin e n) (index he hn v)

theorem one_pull (he : 0 < e) (hn : N ≤ e * H) {a : Block H} (ha : One a) :
    One (pull he hn a) := by
  intro X n i
  rw [pull, abs_mul, abs_L_eq he, one_mul]
  exact ha _ _ _

/-- Dilate the observation by `e` and multiply by the corresponding Liouville sign. -/
def divided (H e : ℕ) (Y : Obs) : Block H :=
  fun X n i => L e * Y X (e * (n + i.val))

theorem one_divided (H : ℕ) (he : 0 < e) {Y : Obs} (hy : UnitBound Y) :
    One (divided H e Y) := by
  intro X n i
  rw [divided, abs_mul, abs_L_eq he, one_mul]
  exact hy _ _

end Chowla.Rows

end

/-! ## Pullback of the true dictionary word and covariance loss -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l M m F : ℕ} {u : Cut} {B C τ : ℝ} {W Z : ℕ → ℝ}
variable {Y : Obs} {a : Block H}

theorem pull_coord (he : 0 < e) (hn : N ≤ e * H) (hi : ∀ n, Z (e * n) = Z n)
    (a : Block H) (Y : Obs) (X n : ℕ) (v : Fin N) :
    rowWeight e Z (n + v.val) * (pull he hn a X n v - view N Y X n v) ^ 2 =
      Erase.mark e (n + v.val) *
        (Z (origin e n + (index he hn v).val) *
          (a X (origin e n) (index he hn v) -
            divided H e Y X (origin e n) (index he hn v)) ^ 2) := by
  by_cases hh : e ∣ n + v.val
  · unfold rowWeight pull view divided
    simp only [index]
    have hs (x y : ℝ) : (L e * x - y) ^ 2 = (x - L e * y) ^ 2 := by
      have h : x - L e * y = L e * (L e * x - y) := by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq he, one_mul]
      rw [h, mul_pow, L_sq he, one_mul]
    rw [hit_identity he hh, hi, hs, mul_assoc]
  simp [rowWeight, Erase.mark, hh]

theorem pull_err (u : Cut) (he : 0 < e) (hn : N ≤ e * H)
    (hN : 0 < N) (hH : 0 < H) (hl : e * H ≤ 3 * N)
    (hkl : k ≤ e * l) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e * n) = Z n)
    (ha : One a) (hy : UnitBound Y) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      (e : ℝ) * (3 * err u l Z a (divided H e Y)) := by
  have hd := one_divided H he hy
  have hm : Bdd fun _ n => Erase.mark e n := by simpa using bdd_mark e 0
  let D (i : Fin H) : Obs := fun X n => Z (n + i.val) * (a X n i - divided H e Y X n i) ^ 2
  have hd' (i) : Bdd (D i) :=
    (hz.comp (· + i.val)).mul ((ha.bdd i).sub (hd.bdd i)).sq
  have hp (i X n) : 0 ≤ D i X n := mul_nonneg (hz0 _) (sq_nonneg _)
  rw [err_expect u k (show Bdd fun _ n => rowWeight e Z n from hm.mul hz)
      (one_pull he hn ha) (one_view hy N),
    err_expect u l hz ha hd]
  have hc := expect_quotient he hn hN hH hl (fun i => I u l (D i))
    (fun i => I_nonneg u l (hd' i) (hp i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg e : (0 : ℝ) ≤ e))
  rw [mul_expect]
  refine expect_le_expect fun v _ => ?_
  refine le_trans (le_of_eq ?_) (slice_bound u he hkl v.val
    (hd' (index he hn v)) (hp (index he hn v)))
  exact I_congr u k fun X n _ _ => pull_coord he hn hi a Y X n v

theorem divided_err (hy : Fit u F Y τ) (he : 0 < e) (hH : 0 < H) (hl : e * l ≤ F)
    (hz : Bdd fun _ n => Z n) (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) :
    err u l Z (view H Y) (divided H e Y) ≤ C * (4 * τ) := by
  have : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  let G : Obs := fun X n => (Y X (e * n) - L e * Y X n) ^ 2
  have hg : Bdd G := ((hy.bound.bdd.comp (e * ·)).sub
    ((bdd_const (L e)).mul hy.bound.bdd)).sq
  have hs (X n i) : (view H Y X n i - divided H e Y X n i) ^ 2 = G X (n + i.val) := by
    have heq : view H Y X n i - divided H e Y X n i =
        -L e * (Y X (e * (n + i.val)) - L e * Y X (n + i.val)) := by
      rw [neg_mul, mul_sub, ← mul_assoc (L e) (L e), ← sq, L_sq he, one_mul, neg_sub]
      rfl
    rw [heq, mul_pow, neg_sq, L_sq he, one_mul]
  rw [err_expect u l hz (one_view hy.bound H) (one_divided H he hy.bound)]
  simp_rw [hs]
  refine le_trans (expect_le_expect (g := fun _ => C * (4 * τ)) ?_) (Fintype.expect_const _).le
  intro i _
  have hi := hg.comp (· + i.val)
  refine le_trans (I_mono u l ((hz.comp (· + i.val)).mul hi) ((bdd_const C).mul hi)
    (fun _ _ => mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))) ?_
  rw [I_const_mul _ _ _ hi, I_shift u l hg]
  exact mul_le_mul_of_nonneg_left (hy.covariance he hl) hc

theorem true_err (hy : Fit u F Y τ) (he : 0 < e) (hn : N ≤ e * H)
    (hN : 0 < N) (hH : 0 < H) (hs : e * H ≤ 3 * N)
    (hkl : k ≤ e * l) (hl : e * l ≤ F) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e * n) = Z n)
    (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) (ha : One a) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      6 * (e : ℝ) * (err u l Z a (view H Y) + C * (4 * τ)) := by
  apply (pull_err u he hn hN hH hs hkl hz hz0 hi ha hy.bound).trans
  have htri := err_triangle u l hz hz0 ha (one_divided H he hy.bound) (one_view hy.bound H)
  have hdiv := divided_err hy he hH hl hz hc hb
  have hp : 0 ≤ (e : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left htri hp, mul_le_mul_of_nonneg_left hdiv hp]

end Chowla.Rows

end

/-! ## Passing the fitted row from one auxiliary weight to another -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N M H e m : ℕ} [NeZero M] {W Z S : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Weight augmented by the two auxiliary contributions. -/
def full (W Z S : ℕ → ℝ) (n : ℕ) := W n * (1 + Z n + S n)

/-- Marked row weight with the additional contribution from `S`. -/
def out (e : ℕ) (W S : ℕ → ℝ) (n : ℕ) := rowWeight e W n * (1 + S n)

theorem Geometry.w_bdd (g : Geometry M N H e m W B) : Bdd fun _ n => W n :=
  (g.depends.of_dvd g.base).bdd

theorem Geometry.full_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) : Bdd fun _ n => full W Z S n :=
  g.w_bdd.mul (((bdd_const 1).add hz.depends.bdd).add hs.depends.bdd)

theorem Geometry.full_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (n) : 0 ≤ full W Z S n :=
  mul_nonneg (g.nonneg _) (add_nonneg (add_nonneg zero_le_one (hz.nonneg _)) (hs.nonneg _))

theorem Geometry.out_bdd (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ) :
    Bdd fun _ n => out e W S n := g.mark_bdd.mul ((bdd_const 1).add hs.depends.bdd)

theorem Geometry.out_nonneg (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (n) : 0 ≤ out e W S n :=
  mul_nonneg (g.mark_nonneg _) (add_nonneg zero_le_one (hs.nonneg _))

theorem Geometry.err_out (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (out e W S) a b =
      err u k (rowWeight e W) a b + err u k (tilt e W S) a b := by
  rw [← err_add u k g.mark_bdd (g.tilt_bdd hs) ha hb]
  congr 1
  funext n
  simp [out, tilt, mul_add]

theorem Geometry.err_full (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (rowWeight e (full W Z S)) a b =
      err u k (tilt e W Z) a b + err u k (out e W S) a b := by
  rw [← err_add u k (g.tilt_bdd hz) (g.out_bdd hs) ha hb]
  congr 1
  funext n
  unfold full out tilt rowWeight
  ring

/-- Both fitting operations use the same inequality. The first has a single
reference word. The second has a separate reference word at each composite
divisor. -/
theorem Geometry.transfer (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t * H * δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {Y : Block N} (hy : One Y) {E : ℝ}
    (htrain : err u k (tilt e W Z) (select A a) (select A b) ≤
      8 * err u k (tilt e W Z) (select A b) Y + 8 * E) :
    err u k (out e W S) (select A a) Y ≤
      32 * (err u k (rowWeight e (full W Z S)) (select A b) Y + E) + 138 * k * δ := by
  have ha := one_select h a
  have hb := one_select h b
  have hz' := (abs_le.mp (g.change u k hz hr hc h a b)).1
  have hs' := (abs_le.mp (g.change u k hs hr hc h a b)).2
  have ht := err_triangle u k (g.out_bdd hs) (g.out_nonneg hs) ha hy hb
  have hp := err_nonneg u k (g.out_bdd hs) (g.out_nonneg hs) hb hy
  rw [g.err_out hs u k ha hb] at ht
  rw [g.err_full hz hs u k hb hy]
  linarith only [htrain, hz', hs', ht, hp]

/-- Lift all entries of the finite lower dictionary to the coordinates of
a divisibility row. Only the locations at hits matter. -/
def liftWords (he : 0 < e) (hn : N ≤ e * H) (A : ι → Fin H → ℝ) (a : ι) (v : Fin N) :=
  L e * A a (index he hn v)

omit [Fintype ι] [Nonempty ι] in
theorem lift_one {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (he : 0 < e) (hn : N ≤ e * H) (a : ι) (v : Fin N) :
    |liftWords he hn A a v| ≤ 1 := by
  rw [liftWords, abs_mul, abs_L_eq he, one_mul]
  exact h _ _

theorem Geometry.fit (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t * H * δ)
    {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {u : Cut} {k l F : ℕ} {Y : Obs} {τ C : ℝ} (hy : Fit u F Y τ)
    (hkl : k ≤ e * l) (hl : e * l ≤ F)
    (hi : ∀ n, full W Z S (e * n) = full W Z S n)
    (hC : 0 ≤ C) (hbound : ∀ n, full W Z S n ≤ C)
    {E : ℝ} (htrain : err u k (tilt e W Z) (select (liftWords g.divisor g.short A) a)
      (pull g.divisor g.short (select A b)) ≤
        8 * err u k (tilt e W Z) (pull g.divisor g.short (select A b)) (view N Y) + 8 * E) :
    err u k (out e W S) (select (liftWords g.divisor g.short A) a) (view N Y) ≤
      32 * (6 * (e : ℝ) * (err u l (full W Z S) (select A b) (view H Y) + C * (4 * τ)) + E) +
        138 * k * δ := by
  have h₁ := g.transfer u k hz hs hr hc (lift_one h g.divisor g.short)
    a (fun X n => b X (origin e n)) (one_view hy.bound N) htrain
  have h₂ := true_err hy g.divisor g.short g.positive g.length g.long hkl hl
    (g.full_bdd hz hs) (g.full_nonneg hz hs) hi hC hbound (one_select h b)
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl)
    (by norm_num)) le_rfl)

end Chowla.Rows

end

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {M P p : ℕ} [NeZero M]

/-- Average mark at the top prime scale. -/
def top (P n : ℕ) := markMean P 0 n

theorem top_flags (P) : Flags (primes P) (top P) := by
  intro x y he
  exact expect_congr rfl fun p hp => by simp [Erase.mark, he _ hp]

theorem top_nonneg (P n) : 0 ≤ top P n := markMean_nonneg _ _ _

theorem top_le (P n) : top P n ≤ 2 * (P : ℝ) := (le_abs_self _).trans (markMean_bound _ _ _)

theorem other_flags (P p) : Flags ((primes P).erase p) (otherMark P p) := by
  intro x y he
  refine expect_congr rfl fun q hq => ?_
  by_cases h : q = p
  · simp [h]
  simp [Erase.mark, h, he q (mem_erase.mpr ⟨h, hq⟩)]

theorem other_nonneg (P p n) : 0 ≤ otherMark P p n :=
  expect_nonneg fun _ _ => ite_nonneg le_rfl (Erase.mark_nonneg _ _)

theorem other_le (P p n) : otherMark P p n ≤ top P n := by
  refine expect_le_expect fun q _ => ?_
  split
  · exact Erase.mark_nonneg _ _
  exact le_rfl

theorem other_eq (hp : p ∈ primes P) (n) :
    otherMark P p n = top P n - Erase.mark p n / (primes P).card := by
  have he (q : ℕ) : (if q = p then 0 else Erase.mark q n) =
      Erase.mark q n - (if q = p then Erase.mark p n else 0) := by
    split
    · rename_i h
      simp [h]
    simp
  unfold otherMark top markMean
  simp only [he, expect_sub_distrib]
  congr 1
  rw [expect_eq_sum_div_card]
  simp [hp]

theorem top_density (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    Density M M (top P) := by
  refine ⟨dvd_refl _, (top_flags P).depends hd, top_nonneg P, ?_⟩
  have he : Haar.mean M (top P) = 𝔼 p ∈ primes P, Haar.mean M (Erase.mark p) :=
    expect_comm univ (primes P) (fun z : ZMod M => fun q => Erase.mark q z.val)
  rw [he]
  exact (expect_congr rfl (fun q hq => mean_mark M (hd q hq))).trans (expect_const hne _)

theorem top_second (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (top P) ≤ 1 + (2 * P : ℝ) / (primes P).card := by
  let w (_ : primes P) : ℝ := ((primes P).card : ℝ)⁻¹
  have hpos : (0 : ℝ) < (primes P).card := by exact_mod_cast card_pos.mpr hne
  have hw : ∑ p, w p = 1 := by simp [w, nsmul_eq_mul, hpos.ne']
  have he (n) : top P n = ∑ p : primes P, w p * Erase.mark p.val n := by
    rw [sum_coe_sort (primes P) (fun p => ((primes P).card : ℝ)⁻¹ * Erase.mark p n),
      ← mul_sum, inv_mul_eq_div]
    exact expect_eq_sum_div_card _ _
  rw [add_comm, ← sub_le_iff_le_add, ← (top_density hne hd).variance]
  simp_rw [he]
  apply variance_primes M (fun _ h => (mem_primes.mp h).2) hd
    (fun _ => by unfold w; positivity) hw
  intro q
  unfold w
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_primes.mp q.property).1.2.le) hpos.le

theorem other_mean (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    Haar.mean M (otherMark P p) = 1 - 1 / ((primes P).card : ℝ) := by
  rw [funext (other_eq hp)]
  simp only [div_eq_mul_inv]
  rw [mean_sub, mean_mul_const, mean_mark M (hd p hp), (top_density ⟨p, hp⟩ hd).integral]

theorem other_second (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (otherMark P p) ≤ 1 + (2 * P : ℝ) / (primes P).card :=
  le_trans (mean_mono M fun _ =>
    pow_le_pow_left₀ (other_nonneg _ _ _) (other_le _ _ _) 2)
    (top_second ⟨p, hp⟩ hd)

end Chowla.Rows
