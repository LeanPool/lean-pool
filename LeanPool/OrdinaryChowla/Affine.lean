/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Statements
public import Mathlib.Tactic.Ring

/-! # Passing from shifted Liouville correlations to affine forms -/

@[expose] public section

open Filter
open scoped Topology

namespace Chowla
namespace Affine

/-- Restricting a mean to multiples of a positive integer. -/
theorem mean_multiples {D : ℕ} (hD : 0 < D) (N : ℕ) (f : ℕ → ℝ) :
    mean N (fun n => f (D * n)) =
      D * mean (D * N) (fun m => if D ∣ m then f m else 0) := by
  have hs : (∑ n ∈ Finset.range N, f (D * (n + 1))) =
      ∑ m ∈ Finset.range (D * N) with D ∣ m + 1, f (m + 1) := by
    refine Finset.sum_bij (fun n _ => D * (n + 1) - 1) ?_ ?_ ?_ ?_
    · intro n hn
      have hp : 0 < D * (n + 1) := Nat.mul_pos hD (Nat.succ_pos n)
      have hle : D * (n + 1) ≤ D * N := Nat.mul_le_mul_left D (Nat.succ_le_of_lt
        (Finset.mem_range.mp hn))
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hp]
      exact dvd_mul_right D _
    · intro n₁ _ n₂ _ heq
      have hp₁ : 0 < D * (n₁ + 1) := Nat.mul_pos hD (Nat.succ_pos n₁)
      have hp₂ : 0 < D * (n₂ + 1) := Nat.mul_pos hD (Nat.succ_pos n₂)
      have hprod : D * (n₁ + 1) = D * (n₂ + 1) := by omega
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hD hprod)
    · intro m hm
      obtain ⟨hm, k, hk⟩ := Finset.mem_filter.mp hm
      have hle : m + 1 ≤ D * N := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      rw [hk] at hle
      have hkn := Nat.le_of_mul_le_mul_left hle hD
      obtain _ | k := k
      · simp at hk
      · refine ⟨k, Finset.mem_range.mpr hkn, ?_⟩
        change m + 1 = D * (k + 1) at hk
        rw [← hk, Nat.add_sub_cancel]
    · intro n _
      rw [Nat.sub_add_cancel (Nat.mul_pos hD (Nat.succ_pos n))]
  unfold mean
  rw [hs, Finset.sum_filter, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left]
  exact Nat.cast_ne_zero.mpr hD.ne'

/-- Extending a periodic function by zero off the multiples. -/
theorem periodic_multiples {D d : ℕ} (hD : 0 < D) {c : ℕ → ℝ}
    (hc : Function.Periodic c d) :
    Function.Periodic (fun n => if D ∣ n then c (n / D) else 0) (D * d) := by
  intro n
  simp only [Nat.dvd_add_left (dvd_mul_right D d), Nat.add_mul_div_left n d hD, hc (n / D)]

/-- The integral shifts produced by clearing the slopes are distinct. -/
theorem shifts_injective {k D : ℕ} (hD : 0 < D) {a b q : Fin k → ℕ}
    (hq : ∀ i, q i * a i = D)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) :
    Function.Injective (fun i => q i * b i) := by
  intro i j he
  change q i * b i = q j * b j at he
  by_contra hne
  apply hab i j hne
  apply Nat.eq_of_mul_eq_mul_left hD
  calc
    D * (a i * b j) = a i * a j * (q j * b j) := by rw [← hq j]; ring
    _ = a i * a j * (q i * b i) := by rw [he]
    _ = D * (a j * b i) := by rw [← hq i]; ring

theorem L_mul (a b : ℕ) : L (a * b) = L a * L b := by
  simp only [L, ArithmeticFunction.liouville_apply_mul, Int.cast_mul]

theorem L_ne_zero {a : ℕ} (ha : 0 < a) : L a ≠ 0 := by
  exact Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero ha.ne')

theorem mean_mul_right (N : ℕ) (f : ℕ → ℝ) (A : ℝ) :
    mean N (fun n => f n * A) = mean N f * A := by
  simp only [mean, ← Finset.sum_mul]
  ring

end Affine

/-- Clear all slopes simultaneously by embedding the original average in the
    progression of multiples of their product. The factor from complete
    multiplicativity is a fixed nonzero scalar. -/
theorem affine_of_periodic (hper : PeriodicChowla) : AffineChowla := by
  intro k hk a b ha hab c d hd hc
  let D := ∏ i, a i
  let q : Fin k → ℕ := fun i => D / a i
  let h : Fin k → ℕ := fun i => q i * b i
  have hD : 0 < D := Finset.prod_pos fun i _ => ha i
  have hdvd : ∀ i, a i ∣ D := fun i => Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have hq : ∀ i, q i * a i = D := fun i => Nat.div_mul_cancel (hdvd i)
  have hqpos : ∀ i, 0 < q i := fun i =>
    Nat.div_pos (Nat.le_of_dvd hD (hdvd i)) (ha i)
  have hinj : Function.Injective h := Affine.shifts_injective hD hq hab
  let s := Finset.univ.image h
  have hs : s.Nonempty :=
    ⟨h ⟨0, hk⟩, Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩
  let A : ℝ := ∏ i, L (q i)
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Affine.L_ne_zero (hqpos i)
  have hprod (n : ℕ) : (∏ j ∈ s, L (D * n + j)) = (∏ i, L (a i * n + b i)) * A := by
    unfold s A
    rw [Finset.prod_image (Set.injOn_of_injective hinj), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    have he : D * n + h i = (a i * n + b i) * q i := by
      change D * n + q i * b i = _
      rw [← hq i]
      ring
    rw [he, Affine.L_mul]
  have htop : Tendsto (fun n : ℕ => D * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hD) tendsto_id
  have hp := hper s hs (fun m => if D ∣ m then c (m / D) else 0) (D * d)
    (Nat.mul_pos hD hd) (Affine.periodic_multiples hD hc)
  have hlim := ((hp.comp htop).const_mul (D : ℝ)).div_const A
  rw [mul_zero, zero_div] at hlim
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  change (D : ℝ) * mean (D * N)
    (fun m => (if D ∣ m then c (m / D) else 0) * ∏ j ∈ s, L (m + j)) / A = _
  simp only [ite_mul, zero_mul]
  rw [← Affine.mean_multiples hD N (fun m => c (m / D) * ∏ j ∈ s, L (m + j)),
    div_eq_iff hA, ← Affine.mean_mul_right]
  congr 1
  funext n
  rw [Nat.mul_div_cancel_left n hD, hprod, mul_assoc]

namespace Affine

/-- Recover an ordinary zero mean after restoring a fixed finite prefix.
    No boundedness hypothesis on the summand is needed. -/
theorem mean_zero_of_translate (t : ℕ) (f : ℕ → ℝ)
    (h : Tendsto (fun N => mean N (fun n => f (n + t))) atTop (𝓝 0)) :
    Tendsto (fun N => mean N f) atTop (𝓝 0) := by
  let B := ∑ i ∈ Finset.range t, f (i + 1)
  have hnum := (tendsto_const_div_atTop_nhds_zero_nat B).add h
  have hden := (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [add_zero] at hnum
  rw [zero_add] at hden
  have hquot := hnum.div hden one_ne_zero
  rw [zero_div] at hquot
  apply (tendsto_add_atTop_iff_nat t).mp
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  change (B / N + mean N (fun n => f (n + t))) / ((t : ℝ) / N + 1) = mean (N + t) f
  unfold mean
  rw [Nat.add_comm N t, Finset.sum_range_add, Nat.cast_add, ← div_div_div_cancel_right₀ hn
    (_ + _) ((t : ℝ) + N), ← add_div, add_div (t : ℝ), div_self hn]
  simp only [B, Nat.add_comm t, Nat.add_right_comm _ t]

end Affine

/-- Affine correlations with arbitrary integer intercepts. Each form is
    eventually positive. Its value is replaced by zero wherever negative. -/
def IntegerAffineChowla : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → ℕ) (b : Fin k → ℤ), (∀ i, 0 < a i) →
    (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i) →
    ∀ (c : ℕ → ℝ) (d : ℕ), 0 < d → Function.Periodic c d →
    Tendsto (fun N => mean N
      (fun n => c n * ∏ i, L (((a i : ℤ) * n + b i).toNat))) atTop (𝓝 0)

/-- Translate all forms simultaneously to make their intercepts nonnegative.
    The cross determinants are unchanged by this translation. -/
theorem int_affine_of_affine (haff : AffineChowla) : IntegerAffineChowla := by
  intro k hk a b ha hab c d hd hc
  let t := ∑ i, (b i).natAbs
  let b' : Fin k → ℕ := fun i => ((a i : ℤ) * t + b i).toNat
  have hb' (i : Fin k) : (b' i : ℤ) = (a i : ℤ) * t + b i := by
    apply Int.toNat_of_nonneg
    have hi : (b i).natAbs ≤ t :=
      Finset.single_le_sum (f := fun j => (b j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hp := hi.trans (Nat.le_mul_of_pos_left t (ha i))
    have hh : ((b i).natAbs : ℤ) ≤ (a i : ℤ) * t := by
      rw [← Nat.cast_mul]
      exact Int.ofNat_le.mpr hp
    omega
  have hab' (i j : Fin k) (hne : i ≠ j) : a i * b' j ≠ a j * b' i := by
    intro he
    have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    simp only [Nat.cast_mul, hb'] at he'
    apply hab i j hne
    apply add_left_cancel (a := (a i : ℤ) * a j * t)
    calc
      _ = (a i : ℤ) * (a j * (t : ℤ) + b j) := by ring
      _ = (a j : ℤ) * (a i * (t : ℤ) + b i) := he'
      _ = _ := by ring
  have hc' : Function.Periodic (fun n => c (n + t)) d := by
    intro n
    change c (n + d + t) = c (n + t)
    rw [Nat.add_right_comm]
    exact hc _
  apply Affine.mean_zero_of_translate t
  have he (n : ℕ) (i : Fin k) :
      ((a i : ℤ) * (n + t : ℕ) + b i).toNat = a i * n + b' i := by
    have hcast : (a i : ℤ) * (n + t : ℕ) + b i = (↑(a i * n + b' i) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hb']
      ring
    rw [hcast, Int.toNat_natCast]
  simp only [he]
  exact haff k hk a b' ha hab' (fun n => c (n + t)) d hd hc'

/-- The integer-intercept version follows from the periodic shifted case. -/
theorem int_affine_of_periodic (hper : PeriodicChowla) : IntegerAffineChowla :=
  int_affine_of_affine (affine_of_periodic hper)

/-- Setting every slope equal to one recovers the original periodic tests. -/
theorem periodic_of_affine (haff : AffineChowla) : PeriodicChowla := by
  intro s hs c d hd hc
  let b : Fin s.card → ℕ := fun i => (s.equivFin.symm i).val
  have hb : Function.Injective b := fun _ _ he =>
    s.equivFin.symm.injective (Subtype.ext he)
  have hab (i j : Fin s.card) (hne : i ≠ j) : 1 * b j ≠ 1 * b i := by
    rw [one_mul, one_mul]
    exact fun he => hne (hb he.symm)
  have hp := haff s.card (Finset.card_pos.mpr hs) (fun _ => 1) b
    (fun _ => Nat.zero_lt_one) hab c d hd hc
  have hprod (n : ℕ) : (∏ i, L (n + b i)) = ∏ j ∈ s, L (n + j) := by
    refine Finset.prod_bij (fun i _ => b i) (fun i _ => (s.equivFin.symm i).property)
      (fun _ _ _ _ he => hb he) ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨s.equivFin ⟨j, hj⟩, Finset.mem_univ _, by simp [b]⟩
  simpa only [one_mul, hprod] using hp

theorem affineChowla_iff_periodicChowla : AffineChowla ↔ PeriodicChowla :=
  ⟨periodic_of_affine, affine_of_periodic⟩

/-- Restrict the integer-intercept assertion to nonnegative intercepts. -/
theorem affine_of_int_affine (hint : IntegerAffineChowla) : AffineChowla := by
  intro k hk a b ha hab c d hd hc
  have hab' (i j : Fin k) (hne : i ≠ j) : (a i : ℤ) * b j ≠ (a j : ℤ) * b i := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact fun he => hab i j hne (Int.ofNat_inj.mp he)
  have hp := hint k hk a (fun i => b i) ha hab' c d hd hc
  simpa only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast] using hp

theorem integerAffineChowla_iff_affineChowla : IntegerAffineChowla ↔ AffineChowla :=
  ⟨affine_of_int_affine, int_affine_of_affine⟩

end Chowla
