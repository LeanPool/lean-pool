/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.Ordinary
public import LeanPool.OrdinaryChowla.Gram.Exponential
public import LeanPool.OrdinaryChowla.Gram.Harmonic
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime rows in blocks of arbitrary length

A prime much larger than the block gives a sparse row, while a prime
smaller than the block gives a row of bounded mass. The same estimate
covers both using the first moment and a pointwise bound.
-/

@[expose] public section
noncomputable section

/-! ## Arithmetic of a complete period

Separate an arbitrary second period from a prime band, so that all
other residues can be held fixed while applying a maximal inequality.
-/

section

open Finset Function

namespace Chowla.Gram
open Erase

variable {p q : ℕ} {f g : ℕ → ℝ}

lemma pm_nonneg (hf : ∀ i, 0 ≤ f i) : 0 ≤ periodMean q f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma pm_mono (h : ∀ i, f i ≤ g i) : periodMean q f ≤ periodMean q g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma pm_add (q : ℕ) (f g : ℕ → ℝ) :
    periodMean q (fun i => f i + g i) = periodMean q f + periodMean q g := by
  simp only [periodMean, sum_add_distrib, add_div]

lemma pm_mul (q : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    periodMean q (fun i => x * f i) = x * periodMean q f := by
  simp only [periodMean, ← mul_sum, mul_div_assoc]

lemma pm_mul' (q : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    periodMean q (fun i => f i * x) = periodMean q f * x := by
  simp only [periodMean, ← sum_mul, div_mul_eq_mul_div]

lemma pm_const (hq : 0 < q) (x : ℝ) : periodMean q (fun _ => x) = x := by
  rw [periodMean, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀]
  positivity

lemma pm_sum {ι : Type*} (q : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    periodMean q (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, periodMean q (F i) := by
  unfold periodMean
  rw [sum_comm, sum_div]

lemma pm_shift (hf : Periodic f q) (v : ℕ) :
    periodMean q (fun z => f (z + v)) = periodMean q f := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hper : Periodic (fun z => f (z + v)) q := by
      intro n
      dsimp only
      rw [Nat.add_right_comm, hf]
    have he := period_sum_shift hper
    change ∑ z ∈ range q, f (z + 1 + v) = ∑ z ∈ range q, f (z + v) at he
    simp only [Nat.add_assoc, Nat.add_comm 1 v] at he
    rw [← ih, periodMean, periodMean, he]

lemma pm_multiple (hq : 0 < q) (hpq : p ∣ q) (hf : Periodic f p) :
    periodMean q f = periodMean p f := by
  obtain ⟨k, rfl⟩ := hpq
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq
  have hh (l : ℕ) : ∑ z ∈ range (p * l), f z = l * ∑ z ∈ range p, f z := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
      have h (i : ℕ) : f (p + i) = f i := by rw [Nat.add_comm, hf]
      simp_rw [h]
      rw [ih, Nat.cast_succ]
      ring
  rw [periodMean, periodMean, hh, Nat.cast_mul, mul_comm (p : ℝ), mul_div_mul_left]
  positivity

lemma range_bound (hq : 0 < q) (hf : Periodic f q) (hn : ∀ i, 0 ≤ f i) (H : ℕ) :
    ∑ z ∈ range H, f z ≤ ((H : ℝ) + q) * periodMean q f := by
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    have he : (q : ℝ) * periodMean q f = ∑ z ∈ range q, f z := by
      rw [periodMean, mul_div_cancel₀ _ (by positivity)]
    by_cases hh : H ≤ q
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => hn i))
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (pm_nonneg hn)
    · have ht := ih (H - q) (by omega)
      have hadd : H = q + (H - q) := by omega
      conv_lhs => rw [hadd, sum_range_add]
      have h (i : ℕ) : f (q + i) = f i := by rw [Nat.add_comm, hf]
      simp_rw [h]
      rw [Nat.cast_sub (by omega : q ≤ H)] at ht
      linarith only [ht, he]

/-- The product law, including events depending jointly on the two residues. -/
lemma pm_split (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (F : ℕ → ℕ → ℝ)
    (hp' : ∀ y, Periodic (fun x => F x y) p) (hq' : ∀ x, Periodic (F x) q) :
    periodMean (p * q) (fun z => F z z) =
      periodMean q (fun y => periodMean p (fun x => F x y)) := by
  let r : Fin (p * q) → Fin q × Fin p := fun z =>
    (⟨z.val % q, Nat.mod_lt _ hq⟩, ⟨z.val % p, Nat.mod_lt _ hp⟩)
  have hr : Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.mul_comm]⟩
    intro a b h
    have he : a.val ≡ b.val [MOD p * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg (fun x : Fin q × Fin p => x.2.val) h,
          congrArg (fun x : Fin q × Fin p => x.1.val) h⟩
    exact Fin.ext (he.eq_of_lt_of_lt a.isLt b.isLt)
  have he : ∑ z ∈ range (p * q), F z z = ∑ y ∈ range q, ∑ x ∈ range p, F x y := by
    rw [← Fin.sum_univ_eq_sum_range (fun z => F z z)]
    calc
      _ = ∑ w : Fin q × Fin p, F w.2.val w.1.val := by
        refine Fintype.sum_bijective _ hr _ _ (fun z => ?_)
        change F z.val z.val = F (z.val % p) (z.val % q)
        exact ((hp' z.val).map_mod_nat z.val).symm.trans
          ((hq' (z.val % p)).map_mod_nat z.val).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        rw [← Fin.sum_univ_eq_sum_range (fun y => ∑ x ∈ range p, F x y)]
        exact sum_congr rfl fun y _ => Fin.sum_univ_eq_sum_range (fun x => F x y.val) p
  rw [periodMean, he, Nat.cast_mul]
  simp only [periodMean, ← sum_div]
  field_simp

lemma pm_independent (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hf : Periodic f p) (hg : Periodic g q) :
    periodMean (p * q) (fun z => f z * g z) = periodMean p f * periodMean q g := by
  rw [pm_split hp hq hc (fun x y => f x * g y)
    (fun y x => congrArg (fun t => t * g y) (hf x))
    (fun x y => congrArg (fun t => f x * t) (hg y))]
  simp only [pm_mul', pm_mul]

lemma coprime_moduli {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hd : Disjoint P Q) :
    (modulus P).Coprime (modulus Q) := by
  refine Nat.Coprime.prod_left fun p h => Nat.Coprime.prod_right fun q h' => ?_
  exact (Nat.coprime_primes (hp p h) (hq q h')).mpr
    (fun he => disjoint_left.mp hd h (he.symm ▸ h'))

end Chowla.Gram

end

/-! ## Complete-period mean and variance of a prime-divisor mark -/

section

open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels.Band

variable {p q : ℕ} {P : Finset ℕ}

/-- An unnormalized indicator for use in the reciprocal-mass convention. -/
def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma hit_nonneg (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> norm_num

lemma hit_periodic (p : ℕ) : Periodic (hit p) p := by
  intro n
  simp [hit]

lemma pm_hit (hp : 0 < p) : periodMean p (hit p) = 1 / (p : ℝ) := by
  rw [periodMean, sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [hit]
  · intro n hn hne
    exact ite_eq_right (fun h => (mem_range.mp hn).not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hne) h))

private lemma pm_hit_mul (hp : ∀ p ∈ P, Nat.Prime p) (h : p ∈ P) (k : q ∈ P) :
    periodMean (modulus P) (fun z => hit p z * hit q z) ≤
      (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then 1 / (p : ℝ) else 0) := by
  have hpos := (hp p h).pos
  by_cases he : p = q
  · subst q
    have heq : (fun z => hit p z * hit p z) = hit p := by
      funext z
      simp only [hit]
      split <;> simp
    rw [heq, pm_multiple (modulus_pos hp) (dvd_modulus h) (hit_periodic p), pm_hit hpos,
      ite_eq_left rfl]
    exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes (hp p h) (hp q k)).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => hit p z * hit q z) (p * q) := by
      intro z
      simp only [hit, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    have hq := (hp q k).pos
    rw [pm_multiple (modulus_pos hp) hd hh, pm_independent hpos hq hc
      (hit_periodic p) (hit_periodic q), pm_hit hpos, pm_hit hq, ite_eq_right he, add_zero]

lemma mark_periodic (P : Finset ℕ) : Periodic (mark P) (modulus P) := by
  intro z
  simp only [mark]
  congr 1
  exact sum_congr rfl fun p hp => by simp [← Nat.dvd_add_iff_left (dvd_modulus hp)]

lemma gap_periodic (P : Finset ℕ) : Periodic (gap P) (modulus P) := by
  intro z
  simp only [gap, mark_periodic P z]

lemma pm_mark (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (mark P) = 1 := by
  change periodMean (modulus P) (fun z => (mass P)⁻¹ * ∑ p ∈ P, hit p z) = _
  rw [pm_mul, pm_sum]
  have hh : (∑ p ∈ P, periodMean (modulus P) (hit p)) = mass P :=
    sum_congr rfl fun p h => (pm_multiple (modulus_pos hp) (dvd_modulus h)
      (hit_periodic p)).trans (pm_hit (hp p h).pos)
  rw [hh, inv_mul_cancel₀ (mass_pos hp hs).ne']

lemma pm_mark_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => mark P z ^ 2) ≤ 1 + 1 / mass P := by
  have hm := mass_pos hp hs
  have hx (z : ℕ) : mark P z ^ 2 =
      (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, hit p z * hit q z := by
    change ((mass P)⁻¹ * ∑ p ∈ P, hit p z) ^ 2 = _
    rw [mul_pow, sq (∑ p ∈ P, _), sum_mul_sum]
  simp_rw [hx]
  rw [pm_mul, pm_sum (modulus P) P (fun p z => ∑ q ∈ P, hit p z * hit q z)]
  calc
    _ ≤ (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, ((1 / (p : ℝ)) * (1 / (q : ℝ)) +
        (if p = q then 1 / (p : ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum (modulus P) P (fun q z => hit p z * hit q z)]
      exact sum_le_sum fun q k => pm_hit_mul hp h k
    _ = (mass P)⁻¹ ^ 2 * (mass P * mass P + mass P) := by
      simp only [mass, sum_add_distrib, sum_mul_sum]
      congr 2
      exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by field_simp

lemma pm_gap_abs (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => |gap P z|) ≤ 2 := by
  have h (z : ℕ) : |gap P z| ≤ mark P z + 1 := by
    rw [gap]
    simpa only [abs_of_nonneg (mark_nonneg P z), abs_one] using abs_sub (mark P z) 1
  refine (pm_mono h).trans ?_
  rw [pm_add _ (mark P) (fun _ => 1), pm_mark hp hs, pm_const (modulus_pos hp)]
  norm_num

lemma pm_gap_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => gap P z ^ 2) ≤ 1 / mass P := by
  have he (z : ℕ) : gap P z ^ 2 = mark P z ^ 2 + ((-2) * mark P z + 1) := by
    unfold gap
    ring
  simp_rw [he]
  rw [pm_add, pm_add, pm_mul, pm_const (modulus_pos hp), pm_mark hp hs]
  linarith only [pm_mark_sq hp hs]

end Chowla.Gram

end

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum row row_mod row_sum)
open Levels Levels.Band

variable {H p : ℕ} {P : Finset ℕ} {T α t : ℝ} {a : Word}

private lemma mark_total (hp : 0 < p) (H z : ℕ) :
    ∑ v ∈ range H, Erase.mark p (z + v) ≤ (H : ℝ) + p := by
  have hf : Periodic (fun i => Erase.mark p (z + i)) p := by
    intro i
    simp [Erase.mark, ← Nat.add_assoc]
  have hb := range_bound hp hf (fun i => Erase.mark_nonneg p _) H
  rwa [periodMean, Erase.sum_mark_comm hp, div_self (by positivity : (p : ℝ) ≠ 0), mul_one] at hb

private lemma row_majorant (hh : 0 < H) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (p z : ℕ) :
    ‖row H p a z‖ * (H : ℝ) ≤ ∑ v ∈ range H, (Erase.mark p (z + v) + 1) * T := by
  rw [row, norm_div, Complex.norm_natCast, div_mul_cancel₀ _ (by positivity)]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun v hv => ?_
  rw [norm_mul]
  apply mul_le_mul _ (ha v hv) (norm_nonneg _) (by have := Erase.mark_nonneg p (z + v); positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_of_nonneg (Erase.mark_nonneg p _), norm_one]

lemma row_uniform (hh : 0 < H) (hp : 0 < p) (ht : 0 ≤ T)
    (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (z : ℕ) :
    ‖row H p a z‖ ≤ (2 + (p : ℝ) / H) * T := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H : ℝ))
  apply (row_majorant hh ha p z).trans
  rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hle := mul_le_mul_of_nonneg_right
    (add_le_add_left (mark_total hp H z) (H : ℝ)) ht
  apply hle.trans
  exact le_of_eq (by field_simp; ring)

lemma row_first (hh : 0 < H) (hp : 0 < p) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) :
    ∑ z ∈ range p, ‖row H p a z‖ ≤ (p : ℝ) * (2 * T) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H : ℝ))
  rw [sum_mul]
  apply (sum_le_sum fun z _ => row_majorant hh ha p z).trans
  rw [sum_comm]
  simp only [← sum_mul, sum_add_distrib, Erase.sum_mark hp, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma gap_expansion (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (n : ℕ) :
    (gap P n : ℂ) =
      ∑ p ∈ P, (weight P p : ℂ) * ((Erase.mark p n : ℂ) - 1) := by
  have he (p : ℕ) (h : p ∈ P) :
      weight P p * Erase.mark p n = (mass P)⁻¹ * hit p n := by
    have hpos := (hp p h).pos
    simp only [weight, Erase.mark, hit]
    split
    · field_simp
    · simp
  have hr : (gap P n : ℝ) = ∑ p ∈ P, weight P p * (Erase.mark p n - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_weight hp hs, gap]
    rw [sum_congr rfl he, ← mul_sum]
    rfl
  exact_mod_cast hr

/-- An upper bound for the cost of changing one residue after averaging
over H positions. -/
def RowSize (P : Finset ℕ) (H : ℕ) (α : ℝ) : Prop :=
  ∀ p ∈ P, weight P p * (2 + (p : ℝ) / H) ≤ α

lemma rowSize_of_reciprocals (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : ∀ p ∈ P, (2 / (p : ℝ) + 1 / (H : ℝ)) / mass P ≤ α) :
    RowSize P H α := by
  intro p h
  have hh := (hp p h).pos
  apply le_trans _ (ha p h)
  unfold weight
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_add]
  have he : (mass P)⁻¹ * (p : ℝ)⁻¹ * ((p : ℝ) * (H : ℝ)⁻¹) = (mass P)⁻¹ * (H : ℝ)⁻¹ := by
    rw [mul_assoc, ← mul_assoc (p : ℝ)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]
  rw [he]
  exact le_of_eq (by ring)

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Price for a dictionary of cardinality d and a clipped coefficient of size T. -/
def rowPrice (d : ℕ) (α T t : ℝ) := 2 * Real.log (4 * (d : ℝ)) / t + 4 * t * α * T ^ 2

/-- Maximal unnormalized sum over a whole sliding block. -/
theorem gap_max (hh : 0 < H) (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t * (α * T) ≤ 1)
    (A : D → Word) (ha : ∀ d, ∀ v ∈ range H, ‖A d v‖ ≤ T) :
    periodMean (modulus P) (fun z =>
      maximum (fun d => ∑ v ∈ range H, (gap P (z + v) : ℂ) * A d v)) ≤
      H * rowPrice (Fintype.card D) α T t := by
  let F (d : D) (p z : ℕ) := (weight P p : ℂ) * row H p (A d) z
  have hf (d p z) : ‖F d p z‖ = weight P p * ‖row H p (A d) z‖ := by
    unfold F
    rw [norm_mul, Complex.norm_of_nonneg (weight_nonneg _ _)]
  have hb (d : D) (p : ℕ) (h : p ∈ P) (z : ℕ) : ‖F d p z‖ ≤ α * T := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (row_uniform hh (hp p h).pos hT (ha d) z)
      (weight_nonneg _ _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsize p h) hT
  have hm (d : D) (p : ℕ) (h : p ∈ P) :
      ∑ z ∈ range p, ‖F d p z‖ ≤ (p : ℝ) * (weight P p * (2 * T)) := by
    simp only [hf, ← mul_sum]
    rw [mul_left_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left (row_first hh (hp p h).pos (ha d)) (weight_nonneg _ _)
  have hx := maximal (b := fun p => weight P p * (2 * T)) hp (mul_nonneg hα hT) ht ht' F
    (fun d p _ z => by simp only [F, row_mod])
    (fun d p h => by simp only [F, ← mul_sum, row_sum H (hp p h).pos, mul_zero]) hb hm
  rw [← sum_mul, sum_weight hp hs, one_mul] at hx
  have he (z : ℕ) (d : D) : ∑ p ∈ P, F d p z =
      (∑ v ∈ range H, (gap P (z + v) : ℂ) * A d v) / (H : ℂ) := by
    simp only [F, row, gap_expansion hp hs, mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
    simp only [sum_mul, mul_assoc]
  simp_rw [he, Erase.maximum_div_nat] at hx
  rw [← sum_div, div_right_comm] at hx
  rw [periodMean, rowPrice, mul_comm (H : ℝ)]
  apply (div_le_iff₀ (by positivity : 0 < (H : ℝ))).mp
  exact hx.trans_eq (by ring)

end Chowla.Gram
