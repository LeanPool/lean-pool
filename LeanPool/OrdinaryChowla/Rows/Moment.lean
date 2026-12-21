/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Period
public import LeanPool.OrdinaryChowla.Rows.Single
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compensated single-site exponential moments -/

@[expose] public section
noncomputable section

/-! ## Row products over many primes

One prime is averaged out at a time by CRT translations. No independence
is needed between positions, or between tests picked at different rows.
-/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {ι : Type*} {M p : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}

theorem Flags.depends (hf : Flags S f) (hd : ∀ p ∈ S, p ∣ M) : Depends M f :=
  fun _ _ h => hf _ _ fun p hp => h.dvd_iff (hd p hp)

theorem Flags.modulus (hf : Flags S f) : Depends (Erase.modulus S) f :=
  fun _ _ h => hf _ _ fun _ hp => h.dvd_iff (Erase.dvd_modulus hp)

private def rep (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :=
  (Nat.chineseRemainder hc b x).val

private theorem rep_old {q : ℕ} (hc : p.Coprime (Erase.modulus S))
    (hq : q ∈ S) (b x : ℕ) : q ∣ rep hc b x ↔ q ∣ x :=
  (Nat.chineseRemainder hc b x).prop.2.dvd_iff (Erase.dvd_modulus hq)

private theorem rep_new (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :
    p ∣ rep hc b x ↔ p ∣ b :=
  (Nat.chineseRemainder hc b x).prop.1.dvd_iff (dvd_refl _)

private def omitFlag (hc : p.Coprime (Erase.modulus S)) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  f (rep hc 1 x) + (f (rep hc 0 x) - f (rep hc 1 x)) / p

private theorem omit_flags (hc : p.Coprime (Erase.modulus S))
    (hf : Flags (insert p S) f) : Flags S (omitFlag hc f) := by
  intro x y h
  have hh (b : ℕ) : f (rep hc b x) = f (rep hc b y) := by
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [rep_new, rep_new]
    · rw [rep_old hc hq, rep_old hc hq, h q hq]
  unfold omitFlag
  rw [hh, hh]

private theorem rep_shift (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x j : ℕ) :
    f (x + rep hc 1 0 * j) =
      if p ∣ x + j then f (rep hc 0 x) else f (rep hc 1 x) := by
  have he : p ∣ x + rep hc 1 0 * j ↔ p ∣ x + j := by
    have h := (((Nat.chineseRemainder hc 1 0).prop.1.mul_right j).add_left x)
    rw [one_mul] at h
    exact h.dvd_iff (dvd_refl _)
  have hold (q : ℕ) (hq : q ∈ S) (b : ℕ) :
      q ∣ x + rep hc 1 0 * j ↔ q ∣ rep hc b x := by
    rw [rep_old hc hq]
    exact Nat.dvd_add_left (dvd_mul_of_dvd_left ((rep_old hc hq _ _).mpr (dvd_zero q)) j)
  split
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha]
    exact hold _ hq _
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha, show q ≠ 1 by omega]
    exact hold _ hq _

private theorem omit_expect (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x : ℕ) :
    omitFlag hc f x = 𝔼 j ∈ range p, f (x + rep hc 1 0 * j) := by
  have he (j : ℕ) : f (x + rep hc 1 0 * j) =
      f (rep hc 1 x) + (if p ∣ x + j then f (rep hc 0 x) - f (rep hc 1 x) else 0) := by
    rw [rep_shift hc hp hf]
    split <;> simp
  simp_rw [he]
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
    mean_hit (by omega : 0 < p)]
  rfl

private theorem translate_average (M : ℕ) [NeZero M]
    (hf : Depends M f) (d : ℕ) (hp : 0 < p) :
    Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) = Haar.mean M f := by
  rw [show Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) =
      𝔼 j ∈ range p, Haar.mean M (fun x => f (x + d * j)) from expect_comm univ (range p) (fun z :
        ZMod M => fun j => f (z.val + d * j))]
  simp only [mean_shift M hf, expect_const (nonempty_range_iff.mpr hp.ne')]

private theorem omit_mean (M : ℕ) [NeZero M] (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hd : ∀ q ∈ insert p S, q ∣ M) (hf : Flags (insert p S) f) :
    Haar.mean M (omitFlag hc f) = Haar.mean M f := by
  rw [funext (omit_expect hc hp hf)]
  exact translate_average M (hf.depends hd) _ (by omega)

private theorem omit_bounds (hc : p.Coprime (Erase.modulus S)) (hp : 8 ≤ p)
    (hf : Flags (insert p S) f) (hb : ∀ x, 1 / 2 ≤ f x ∧ f x ≤ 2) (x : ℕ) :
    1 / 2 ≤ omitFlag hc f x ∧ omitFlag hc f x ≤ 2 := by
  rw [omit_expect hc hp hf]
  have hn : (range p).Nonempty := nonempty_range_iff.mpr (by omega)
  constructor
  · exact (expect_const hn _).symm.le.trans (expect_le_expect fun _ _ => (hb _).1)
  · exact (expect_le_expect fun _ _ => (hb _).2).trans (expect_const hn _).le

/-- Upper bound for a product along sites distinct modulo all contributing primes. -/
theorem product_moment (M : ℕ) [NeZero M] (s : Finset ι) (v : ι → ℕ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hl : ∀ p ∈ S, 8 ≤ p)
    (hd : ∀ p ∈ S, p ∣ M)
    (hu : ∀ p ∈ S, ∀ j, ∀ i ∈ s, p ∣ v i + j → ∀ k ∈ s, p ∣ v k + j → k = i)
    (F : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Flags S (F i))
    (hb : ∀ i ∈ s, ∀ x, 1 / 2 ≤ F i x ∧ F i x ≤ 2) :
    Haar.mean M (fun n => ∏ i ∈ s, F i (n + v i)) ≤
      exp (s.card * ∑ p ∈ S, 18 / (p : ℝ) ^ 2) * ∏ i ∈ s, Haar.mean M (F i) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he (i) (hi : i ∈ s) (n) : F i n = Haar.mean M (F i) := by
      have hh : F i = fun _ => F i n :=
        funext fun x => hf i hi x n (by simp)
      exact (congrArg (Haar.mean M) hh).trans (mean_const _ _) |>.symm
    have eq (n) : (∏ i ∈ s, F i (n + v i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => he i hi _
    simp only [eq, sum_empty, mul_zero, exp_zero, one_mul, mean_const, le_refl]
  | @insert p S hps ih =>
    have hp8 := hl p (mem_insert_self _ _)
    have hc : p.Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    let G (i) := omitFlag hc (F i)
    have hg (i) (hi : i ∈ s) : Flags S (G i) := omit_flags hc (hf i hi)
    have hgb (i) (hi : i ∈ s) := omit_bounds hc hp8 (hf i hi) (hb i hi)
    have hstep := ih (fun _ h => hp _ (mem_insert_of_mem h))
      (fun _ h => hl _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h))
      (fun _ h => hu _ (mem_insert_of_mem h)) G hg hgb
    have hmean : (∏ i ∈ s, Haar.mean M (G i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => omit_mean M hc hp8 hd (hf i hi)
    rw [hmean] at hstep
    have hm : Depends M (fun n => ∏ i ∈ s, F i (n + v i)) :=
      fun x y h => prod_congr rfl fun i hi => (hf i hi).depends hd _ _ (h.add_right _)
    let d := rep hc 1 0
    let C := exp (s.card * (18 / (p : ℝ) ^ 2))
    have hx (n) : (𝔼 j ∈ range p, ∏ i ∈ s, F i (n + d * j + v i)) ≤
        C * ∏ i ∈ s, G i (n + v i) := by
      have he (j) : (∏ i ∈ s, F i (n + d * j + v i)) =
          ∏ i ∈ s, if p ∣ n + v i + j then F i (rep hc 0 (n + v i)) else F i
            (rep hc 1 (n + v i)) := by
        refine prod_congr rfl fun i hi => ?_
        rw [Nat.add_right_comm]
        exact rep_shift hc hp8 (hf i hi) _ _
      simp_rw [he]
      refine single_moment hp8 (fun i => n + v i) ?_
        (fun i => F i (rep hc 0 (n + v i))) (fun i => F i (rep hc 1 (n + v i)))
        (fun i hi => hb i hi _) (fun i hi => hb i hi _)
      intro j i hi hei k hk hek
      exact hu p (mem_insert_self _ _) (n + j) i hi
        (by simpa [add_assoc, add_comm, add_left_comm] using hei)
        k hk (by simpa [add_assoc, add_comm, add_left_comm] using hek)
    rw [← translate_average M hm d (by omega : 0 < p)]
    apply le_trans (mean_mono M hx)
    rw [mean_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hstep (exp_pos _).le)
    rw [← mul_assoc, ← exp_add, sum_insert hps, mul_add]

end Chowla.Rows

end

/-! ## Integer sites on a divisibility row -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {N H e p : ℕ}

/-- Offsets in the block for which the position is divisible by `e`. -/
def sites (N e n : ℕ) : Finset (Fin N) := univ.filter (fun i => e ∣ n + i.val)

@[simp] theorem mem_sites {n : ℕ} {i : Fin N} : i ∈ sites N e n ↔ e ∣ n + i.val := by
  simp [sites]

theorem modEq_sites {n : ℕ} {i j : Fin N} (hi : i ∈ sites N e n) (hj : j ∈ sites N e n) :
    i.val ≡ j.val [MOD e] :=
  Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hi)).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hj)).symm)

theorem quotient_lt (he : 0 < e) (hn : N ≤ e * H) (i : Fin N) : i.val / e < H :=
  (Nat.div_lt_iff_lt_mul he).mpr ((i.isLt.trans_le hn).trans_eq (Nat.mul_comm _ _))

/-- Index obtained by dividing an offset by `e`. -/
def index (he : 0 < e) (hn : N ≤ e * H) (i : Fin N) : Fin H :=
  ⟨i.val / e, quotient_lt he hn i⟩

theorem injOn_index (he : 0 < e) (hn : N ≤ e * H) (n) :
    Set.InjOn (index he hn) (sites N e n) := by
  intro i hi j hj heq
  apply Fin.ext
  have ha : i.val / e = j.val / e := congrArg Fin.val heq
  have hb : i.val%e = j.val%e := modEq_sites hi hj
  exact (Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div])

theorem card_sites (he : 0 < e) (hn : N ≤ e * H) (n) : (sites N e n).card ≤ H := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin H))) (index he hn)
    (fun i _ => mem_univ _) (injOn_index he hn n)

theorem distinct_sites (hn : N ≤ e * H) (hp : H ≤ p) (hc : e.Coprime p)
    (n j : ℕ) (i : Fin N) (hi : i ∈ sites N e n) (hei : p ∣ i.val + j)
    (k : Fin N) (hk : k ∈ sites N e n) (hek : p ∣ k.val + j) : k = i := by
  have h : k.val ≡ i.val [MOD p] := Nat.ModEq.add_right_cancel' j
    ((Nat.modEq_zero_iff_dvd.mpr hek).trans (Nat.modEq_zero_iff_dvd.mpr hei).symm)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨modEq_sites hk hi, h⟩
  have hl := hn.trans (Nat.mul_le_mul_left e hp)
  exact Fin.ext (hm.eq_of_lt_of_lt (k.isLt.trans_le hl) (i.isLt.trans_le hl))

theorem sites_congr {x y : ℕ} (h : x ≡ y [MOD e]) :
    sites N e x = sites N e y := by
  ext i
  simp only [mem_sites]
  exact (h.add_right i.val).dvd_iff (dvd_refl _)

theorem expect_mark {N : ℕ} (e n : ℕ) (F : Fin N → ℝ) :
    (𝔼 i : Fin N, Erase.mark e (n + i.val) * F i) =
      ((e : ℝ) / N) * ∑ i ∈ sites N e n, F i := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, sites, sum_filter]
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [div_mul_eq_mul_div, mul_sum]
  simp only [mul_ite, mul_zero]

theorem inv_square_tail (S : Finset ℕ) (hH : 0 < H) (hp : ∀ p ∈ S, H < p) :
    ∑ p ∈ S, 18 / (p : ℝ) ^ 2 ≤ 18 / (H : ℝ) := by
  induction S using Finset.induction_on_max_value (fun n : ℕ => -(n : ℤ)) generalizing H with
  | empty => simp only [sum_empty]; positivity
  | insert p S hps hm ih =>
    have hh := hp p (mem_insert_self _ _)
    have hlt (q) (hq : q ∈ S) : p < q := by
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      have := hm q hq
      omega
    rw [sum_insert hps]
    apply le_trans (add_le_add le_rfl (ih (hH.trans hh) hlt))
    have h : (H : ℝ) + 1 ≤ p := by exact_mod_cast hh
    have hp' : (0 : ℝ) < p := by exact_mod_cast hH.trans hh
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp'.le]

theorem cost_sites {S : Finset ℕ} (hH : 0 < H) (he : 0 < e) (hn : N ≤ e * H)
    (hp : ∀ p ∈ S, H < p) (n : ℕ) :
    ((sites N e n).card : ℝ) * (∑ p ∈ S, 18 / (p : ℝ) ^ 2) ≤ 18 := by
  have hc : ((sites N e n).card : ℝ) ≤ H := by exact_mod_cast card_sites he hn n
  apply le_trans (mul_le_mul hc (inv_square_tail S hH hp) (by positivity) (by positivity))
  rw [mul_div_cancel₀ _ (show (H : ℝ) ≠ 0 by positivity)]

end Chowla.Rows

end

open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- Parameters for simultaneous row comparisons, before choosing the dictionary. -/
structure Rate (B R δ D t : ℝ) : Prop where
  small : 0 < δ
  unit : δ ≤ 1
  cutoff : 1 ≤ D
  tail : R ≤ D * δ
  pos : 0 < t
  slope : 160 * t * B * D ≤ δ

/-- The untruncated one-site estimates. A missing prime in the top row
may decrease the mean by at most δ. -/
structure Marginal (M : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ Z n
  lower : 1 - δ ≤ Haar.mean M Z
  upper : Haar.mean M Z ≤ 1
  second : Haar.mean M (fun n => Z n ^ 2) ≤ R

/-- Truncate the upper tail of the auxiliary observation at `D`. -/
def clip (D : ℝ) (Z : ℕ → ℝ) (n : ℕ) := min (Z n) D

/-- Weighted gain from predicting the centered value after deducting the error allowance. -/
def payoff (δ t w f z : ℝ) := t * w * (f * (z - 1) - 16 * δ)

variable {M : ℕ} [NeZero M] {Z : ℕ → ℝ} {B R δ D t w f : ℝ}

theorem Marginal.clip_tail (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Z n - clip D Z n) ≤ δ := by
  have hD : 0 < D := by linarith [hr.cutoff]
  rw [← mul_le_mul_iff_right₀ hD, ← mean_const_mul]
  refine (mean_mono M (g := fun n => Z n ^ 2) ?_).trans (hZ.second.trans hr.tail)
  intro n
  unfold clip
  rcases le_total (Z n) D with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    exact sq_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_nonneg (Z n - D)]

theorem Marginal.clip_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    |Haar.mean M (clip D Z) - 1| ≤ 2 * δ := by
  have ha := hZ.clip_tail hr
  rw [mean_sub] at ha
  have hb : Haar.mean M (clip D Z) ≤ Haar.mean M Z :=
    mean_mono M fun _ => min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [hZ.lower, hZ.upper, hr.small]

private theorem payoff_abs (hδ : 0 < δ) (ht : 0 < t) (hw : 0 ≤ w)
    (hf : |f| ≤ 4) (z : ℝ) :
    |payoff δ t w f z| ≤ t * w * (4*|z - 1| + 16 * δ) := by
  unfold payoff
  rw [abs_mul, abs_of_nonneg (show 0 ≤ t * w by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 16 * δ by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) le_rfl

omit [NeZero M] in
theorem payoff_small (hr : Rate B R δ D t) (hw : 0 ≤ w) (hb : w ≤ B)
    (hf : |f| ≤ 4) {z : ℝ} (hz : 0 ≤ z) (hd : z ≤ D) :
    |payoff δ t w f z| ≤ δ / 8 := by
  have ht := hr.pos
  have hD := hr.cutoff
  have hx : |z - 1| ≤ D := by rw [abs_le]; constructor <;> linarith
  apply le_trans (payoff_abs hr.small ht hw hf z)
  calc
    _ ≤ t * B * (20 * D) := mul_le_mul (mul_le_mul_of_nonneg_left hb ht.le)
      (by linarith [hr.unit]) (by have := hr.small; positivity) (by have := hw.trans hb; positivity)
    _ ≤ _ := by linarith only [hr.slope]

private theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1 / 8) :
    1 / 2 ≤ exp x ∧ exp x ≤ 2 := by
  have hm := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans (by norm_num)))).2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hv
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, add_one_le_exp x]

theorem Marginal.exp_bounds (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) (n : ℕ) :
    1 / 2 ≤ exp (payoff δ t w f (clip D Z n)) ∧ exp (payoff δ t w f (clip D Z n)) ≤ 2 :=
  Rows.exp_bounds <| (payoff_small hr hw hb hf
    (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)).trans
      (by linarith [hr.unit])

/-- The compensation is proportional to the actual old weight at a site,
so taking out a deterministic upper bound for the entire row is unnecessary. -/
theorem Marginal.exp_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) :
    Haar.mean M (fun n => exp (payoff δ t w f (clip D Z n))) ≤ 1 := by
  let F (n) := payoff δ t w f (clip D Z n)
  have hδ := hr.small
  have ht := hr.pos
  have hu (n) : exp (F n) ≤ F n + 1 + (δ / 8) * |F n| := by
    have hs : |F n| ≤ δ / 8 := payoff_small hr hw hb hf
      (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)
    have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hs.trans (by linarith [hr.unit])))).2
    have hg := mul_le_mul_of_nonneg_right hs (abs_nonneg (F n))
    rw [← sq, sq_abs] at hg
    linarith only [hx, hg]
  have hmean : Haar.mean M F ≤ t * w * (-8 * δ) := by
    unfold F payoff
    rw [mean_const_mul, mean_sub, mean_const_mul, mean_sub, mean_const, mean_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he := mul_le_mul hf (hZ.clip_mean hr) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  have hma : Haar.mean M (fun n => |F n|) ≤ t * w * 24 := by
    have hg : Haar.mean M (fun n => |clip D Z n - 1|) ≤ 2 := by
      have he (n) : |clip D Z n - 1| ≤ Z n + 1 := by
        have hlo : 0 ≤ clip D Z n := le_min (hZ.nonneg _) (zero_le_one.trans hr.cutoff)
        have hhi : clip D Z n ≤ Z n := min_le_left _ _
        rw [abs_le]; constructor <;> linarith [hZ.nonneg n]
      refine (mean_mono M he).trans ?_
      rw [mean_add, mean_const]
      linarith [hZ.upper]
    refine (mean_mono M (fun n => payoff_abs hδ ht hw hf (clip D Z n))).trans ?_
    rw [mean_const_mul, mean_add, mean_const_mul, mean_const]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.unit]) (by positivity)
  refine (mean_mono M hu).trans ?_
  rw [mean_add, mean_add, mean_const, mean_const_mul]
  linarith only [hmean, mul_le_mul_of_nonneg_left hma hδ.le,
    show 0 ≤ δ * t * w by positivity]

end Chowla.Rows
