/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
public import LeanPool.OrdinaryChowla.Law.Deduction
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
public import LeanPool.OrdinaryChowla.Sieve.Window
public import LeanPool.OrdinaryChowla.Sieve.Windows
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From ordinary windows to the wave detection criterion

A window threshold works for every sufficiently large prime scale. No
prime-counting hypothesis is needed. The order of the starting norm can
be increased to suit the choice of inverse theorem.
-/

@[expose] public section
noncomputable section

/-! ## The unmarked ordinary sample at one starting position -/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- A fixed multiple of P containing every integer argument of the sample. -/
def span (s : Finset ℕ) : ℕ := 4 + 2 * ∑ i ∈ s, i

lemma span_ge (s : Finset ℕ) : 4 ≤ span s := by unfold span; omega

/-- Enumeration of the shifts remaining after deleting zero. -/
def shifts (s : Finset ℕ) (i : Fin (s.erase 0).card) : ℕ := ((s.erase 0).equivFin.symm i).val

lemma shifts_mem (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ∈ s.erase 0 := ((s.erase 0).equivFin.symm i).property

lemma shifts_nonzero (s : Finset ℕ) (i : Fin (s.erase 0).card) : shifts s i ≠ 0 :=
  (mem_erase.mp (shifts_mem s i)).1

lemma shifts_bound (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ≤ ∑ h ∈ s, h :=
  single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _)
    (mem_erase.mp (shifts_mem s i)).2

lemma prod_shifts {s : Finset ℕ} (hs : 0 ∈ s) (F : ℕ → ℂ) :
    ∏ h ∈ s, F h = F 0 * ∏ i, F (shifts s i) := by
  rw [← mul_prod_erase _ _ hs]
  congr 1
  exact (prod_coe_sort (s.erase 0) F).symm.trans
    ((Equiv.prod_comp (s.erase 0).equivFin.symm (fun i => F i.val)).symm)

lemma fits_arguments {P N : ℕ} {s : Finset ℕ} (hP : 0 < P) (hN : span s * P < N) :
    (∀ p ∈ primes P, p.Prime ∧ P ≤ p ∧ p < N) ∧
    (∀ i, (shifts s i : ZMod N) ≠ 0) ∧
    (∀ p ∈ primes P, ∀ v ∈ range P, ∀ i, v + p * shifts s i < N) := by
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  unfold span at hN
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_primes.mp hp
    exact ⟨h₃, h₁, by omega⟩
  · intro i
    have hl := shifts_bound s i
    have hm := Nat.le_mul_of_pos_right (∑ h ∈ s, h) hP
    have hu : shifts s i < N := by nlinarith
    intro he
    exact shifts_nonzero s i ((ZMod.val_natCast_of_lt hu).symm.trans (by rw [he]; simp))
  · intro p hp v hv i
    have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le (shifts_bound s i)
    have := mem_range.mp hv
    nlinarith

/-- Intrinsic Gowers norm on the actual length-P starting word. -/
def wordNorm (j P : ℕ) (C : Obs) (X n : ℕ) : ℝ :=
  finiteSupportGowersNorm j (Ico 0 (P : ℤ)) (fun v => (C X (n + v.toNat) : ℂ))

private lemma lift_mean {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    (((𝔼 i ∈ T, f i) : ℝ) : ℂ) = 𝔼 i ∈ T, (f i : ℂ) := by
  simp [expect_eq_sum_div_card]

lemma unmarked_eq {s : Finset ℕ} (hs : 0 ∈ s) (P : ℕ) (C : Obs) (X n : ℕ) :
    (unmarked P s C X n : ℂ) =
      𝔼 p ∈ primes P, (factor P p X n : ℂ) * (𝔼 v ∈ range P, (C X (n + v) : ℂ) *
        ∏ i, (C X (n + (v + p * shifts s i)) : ℂ)) := by
  unfold unmarked
  rw [lift_mean]
  refine expect_congr rfl fun p _ => ?_
  rw [lift_mean, mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_mul, step, Complex.ofReal_prod, prod_shifts hs]
  simp [add_assoc]

theorem unmarked_field {s : Finset ℕ} (hs : 0 ∈ s) {P R N j : ℕ} [Fact N.Prime]
    (hj : s.card ≤ j) (hR : 0 < R) (hP : threshold j R ≤ P) (hN : span s * P < N)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    Real.log P * ((primes P).card / (N : ℝ)) *
        ((P / (N : ℝ)) * |unmarked P s C X n|) ^ 2 ≤
      loss j R * (wordNorm j P C X n +
        gowersNorm j (fluctuation j R P 0 N (N := N))) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  obtain ⟨hS, hne, harg⟩ := fits_arguments hP' hN
  let f (v : ℕ) : ℂ := C X (n + v)
  have hf (v) : ‖f v‖ ≤ 1 := by
    rw [show f v = (C X (n + v) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hC _ _
  have ha (p) (hp : p ∈ primes P) : ‖(factor P p X n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact unit_factor hp X n
  have hk : (s.erase 0).card + 1 ≤ j := (card_erase_add_one hs).le.trans hj
  have hz := integer_sample hk hR hP (fits_starts h4) (primes P) hS
    (fun p => (factor P p X n : ℂ)) ha (shifts s) hne harg f (fun _ => f) hf (fun _ => hf)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, unmarked_eq hs]
  exact hz

end Chowla.Sieve

end

/-! ## The unmarked sample is uniformly small on a uniform starting word

Fix a set of shifts containing zero. Quantifiers over the field, the
prime weights, X and n occur after the word threshold has been chosen.
The only remaining input on the primes is the dyadic lower bound.
-/

section

open Finset OAI.Erdos3 Filter
open scoped BigOperators Topology

namespace Chowla.Sieve
open Chowla.Law

/-- Normalization accounting for the test bound and the diameter of the shift set. -/
def normalization (s : Finset ℕ) (K : ℝ) : ℝ := max K 1 * (2 * (span s : ℝ)) ^ 3

lemma normalization_pos (s : Finset ℕ) (K : ℝ) : 0 < normalization s K := by
  have h := span_ge s
  have : 0 < span s := by omega
  unfold normalization
  positivity

private lemma normalize_square {p q ℓ c K A x y : ℝ} (hq : 0 < q)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hcnt : p ≤ K * ℓ * c) (hmax : q ≤ A * p)
    (h : ℓ * (c / q) * ((p / q) * x) ^ 2 ≤ y) :
    x ^ 2 ≤ K * A ^ 3 * y := by
  rw [show K * A ^ 3 = K * A * A ^ 2 by ring]
  exact normalize_window hq hA hK hcnt hmax hmax h

variable {s : Finset ℕ} {R P j : ℕ} {K η ε : ℝ}

/-- Use the uniform estimate at a prime characteristic between span P
and twice span P. This proof only invokes Bertrand's theorem to choose
the characteristic. -/
theorem unmarked_bound (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hR : 0 < R) (hP : threshold j R ≤ P)
    (hcnt : (P : ℝ) ≤ K * Real.log P * (primes P).card)
    (herr : ∀ {N : ℕ} [NeZero N], P ≤ N →
      loss j R * gowersNorm j (fluctuation j R P 0 N (N := N)) ≤ η)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    |unmarked P s C X n|^2 ≤ normalization s K * (loss j R * wordNorm j P C X n + η) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have hspan : 1 ≤ span s := (by decide : 1 ≤ 4).trans (span_ge s)
  have hspan' : 0 < span s := hspan
  obtain ⟨N, hn, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (span s * P) (by positivity)
  have : Fact N.Prime := ⟨hn⟩
  have hNp : P ≤ N := (Nat.le_mul_of_pos_left P hspan').trans hlo.le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP')
  have hcnt' : (P : ℝ) ≤ max K 1 * Real.log P * (primes P).card :=
    hcnt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) (Nat.cast_nonneg _))
  have hmax : (N : ℝ) ≤ 2 * (span s : ℝ) * P := by
    rw [mul_assoc]
    exact_mod_cast hhi
  have he := unmarked_field hs hj hR hP hlo hC X n
  rw [mul_add] at he
  have he' := he.trans (add_le_add_right (herr hNp) _)
  exact normalize_square (Nat.cast_pos.mpr hn.pos)
    (zero_le_one.trans (le_max_right _ _)) (by positivity) hcnt' hmax he'

/-- A single threshold works for all observations, shifts in time and
positions of the sliding window. The order j may be any positive
integer at least the number of shifts. -/
theorem unmarked_small_of_order (hs : 0 ∈ s) (hj : s.card ≤ j)
    (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P : ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  have hj' : 0 < j := (card_pos.mpr ⟨0, hs⟩).trans_le hj
  let D := normalization s K
  have hD : 0 < D := normalization_pos _ _
  let η := ε ^ 2 / (2 * D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, hR, hM⟩ := ((eventually_gt_atTop 0).and
    (eventually_loss_uniformity hj' hη)).exists
  refine ⟨η / loss j R, div_pos hη (loss_pos _ hR), ?_⟩
  filter_upwards [eventually_ge_atTop (threshold j R)] with P hP
  intro hcnt C hC X n hw
  have hval := unmarked_bound hs hj hR hP hcnt
    (fun hN => hM hP hN 0 _) hC X n
  have hw' : loss j R * wordNorm j P C X n ≤ η :=
    (le_div_iff₀' (loss_pos _ hR)).mp hw
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hε.le
  calc
    _ ≤ D * (η + η) := hval.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hw' _) hD.le)
    _ = ε ^ 2 := by unfold η; field_simp; ring

/-- The word and the sample are those in the ordinary-law reduction. -/
theorem unmarked_small (hs : 0 ∈ s) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P : ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n + v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_small_of_order hs (le_max_left s.card 2) K hε

end Chowla.Sieve

end

open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {j P : ℕ} {ε δ κ : ℝ} {C : Obs}

theorem elementary_prime_count : PrimeCount := eventually_prime_count

theorem unmarked_uniform_of_order (hs : 0 ∈ s) (hj : s.card ≤ j) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := unmarked_small_of_order hs hj 8 hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_prime_count] with P hP hc
  exact fun hC => hP hc hC

/-- The ordinary sample bound, with all time and observation parameters
quantified after the lower cutoff on P. -/
theorem unmarked_uniform (hs : 0 ∈ s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n + v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_uniform_of_order hs (le_max_left _ _) hε

private lemma abs_mean_le_one {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, |f i| ≤ 1) : |𝔼 i ∈ T, f i| ≤ 1 := by
  by_cases h : T.Nonempty
  · exact (abs_expect_le T f).trans ((expect_le_expect
      (g := fun _ => (1 : ℝ)) hf).trans_eq (expect_const h _))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem unit_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    UnitBound (unmarked P s C) := by
  intro X n
  refine abs_mean_le_one _ _ fun p hp => abs_mean_le_one _ _ fun v _ => ?_
  exact ((unit_factor hp).mul (hC.step s p v)) X n

/-- A pointwise inverse theorem only needs to exhibit a large wave sum
on the words above the threshold. -/
theorem unmarked_wave_bound {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hC : UnitBound C) (hε : 0 < ε) (hκ : 0 < κ)
    (hsmall : ∀ X n, wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε)
    (W : J → Fin P → ℂ)
    (hlarge : ∀ X n, δ < wordNorm j P C X n →
      κ * P ≤ waveMax W (fun _ _ => 1) C X n) :
    ∀ X n, |unmarked P s C X n| ≤ ε + κ⁻¹ / P * waveMax W (fun _ _ => 1) C X n := by
  intro X n
  rcases le_or_gt (wordNorm j P C X n) δ with h | h
  · exact (hsmall X n h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (waveMax_nonneg _ _ _ _ _)))
  · apply (unit_unmarked P s hC X n).trans
    apply le_add_of_nonneg_of_le hε.le
    calc
      (1 : ℝ) = κ⁻¹ / P * (κ * P) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlarge X n h) (by positivity)

/-- A large word norm forces a wave from a finite family. The family
can depend on the sliding dictionary. The marked pairing uses the same
family in the fixed law u. -/
def WaveDetection (u : Cut) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d + 1) → Fin P → ℂ),
          (∀ i m, ‖W i m‖ ≤ 1) ∧
          I u (2 * P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P ^ 2 ∧
          ∀ X n, δ < wordNorm j P C X n → κ * P ≤ waveMax W (fun _ _ => 1) C X n

theorem detection_of_waves {u : Cut} (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hw : WaveDetection u j) : Detection u s := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := unmarked_uniform_of_order hs hj hε
  obtain ⟨κ, hκ, h⟩ := hw δ hδ
  refine ⟨κ⁻¹, inv_pos.mpr hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsmall, h η hη] with P hP hlow hhigh
  intro C D hC hD
  obtain ⟨d, W, hW, hI, hlarge⟩ := hhigh C D hC hD
  exact ⟨d, W, hW, hI, unmarked_wave_bound hP hC hε hκ (hlow hC) W hlarge⟩

theorem shifted_of_recovery_waves (hr : ∀ u : Cut, Recovery u)
    (hw : ∀ (u : Cut) (j : ℕ), 2 ≤ j → WaveDetection u j) :
    ShiftChowla :=
  shifted_of_recovery_detection elementary_prime_count hr fun u s hs =>
    detection_of_waves hs (le_max_left s.card 2) (hw u _ (le_max_right _ _))

end Chowla.Sieve
