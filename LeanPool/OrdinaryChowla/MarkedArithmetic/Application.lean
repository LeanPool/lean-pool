/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Bands
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Direct
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Envelope
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Tests
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Application -/

@[expose] public section
noncomputable section

/-! ## Translate -/

section

open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels
open scoped BigOperators

/-- The conjugate of the word on the translated interval agrees with an allowed test. -/
def AllowedOn (d c M : ℕ) (p B : ℝ) (x : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ g, Allowed d c M p B g ∧ ∀ i ∈ range M, g i = star (f (x + i))

lemma allowed_zero (d c M : ℕ) {p B : ℝ} (_hp : 0 ≤ p) (_hB : 0 ≤ B) (x : ℕ) :
    AllowedOn d c M p B x (fun _ => 0) := by
  refine ⟨fun _ => 0, ⟨fun _ => 0, ?_, fun _ => by simp, 1, inferInstance, fun _ => 0,
    fun _ => by simp, ?_, 0, 0, le_rfl, Nat.zero_le _, ?_⟩, fun _ _ => by simp⟩
  · intro N _ f hf hl
    simp [finiteCorrelation, not_le.mpr (exp_pos _)] at hl
  · simp only [univ_unique, norm_zero, sum_const_zero]
    positivity
  · simp

lemma allowed_one (M : ℕ) {p : ℝ} (_hp : 0 ≤ p) (x : ℕ) :
    AllowedOn 1 1 M p 0 x (fun _ => 1) := by
  refine ⟨finiteIndicator (Ico 0 (M : ℤ)), ⟨fun _ => 1, ?_, fun _ => by simp, 1, inferInstance,
    fun _ => 1, fun _ => by simp, ?_, 0, M, Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · intro N _ f hf hl
    have hh : exp (-((p + 8 + (↑(1 : ℕ) : ℝ)) ^ 1)) ≤ exp (-(p + 8)) := by
      rw [exp_le_exp, pow_one, Nat.cast_one]
      linarith
    simp only [finiteCorrelation, star_one, mul_one] at hl
    exact hh.trans (hl.trans (norm_expect_le_gowersNorm _ _))
  · simp
  · simp
  · intro i hi
    have hi' : (i : ℤ) ∈ Ico 0 (M : ℤ) :=
      mem_Ico.mpr ⟨by omega, by exact_mod_cast mem_range.mp hi⟩
    simp [finiteIndicator, hi']

lemma sum_Ico_nat (M : ℕ) (w : ℤ → ℂ) :
    (∑ x ∈ Ico 0 (M : ℤ), w x) = ∑ i ∈ range M, w i := by
  symm
  apply sum_bij (fun (i : ℕ) _ => (i : ℤ))
  · intro i hi
    exact mem_Ico.mpr ⟨by omega, by exact_mod_cast mem_range.mp hi⟩
  · intro i _ j _ e
    exact_mod_cast e
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hx
    exact ⟨x.toNat, mem_range.mpr (by omega), by omega⟩
  · exact fun _ _ => rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

lemma corr_eq (A : ι → Finset ℕ) (x M : ℕ) (f : ℕ → ℂ) (g : ℤ → ℂ)
    (he : ∀ i ∈ range M, g i = star (f (x + i))) :
    (M : ℝ) * corr M (v A x) g =
      ‖∑ i ∈ range M, ((ρ A (↑(x + i) : ℤ) - 1 : ℝ) : ℂ) * f (x + i)‖ := by
  have hsize : #(Ico 0 (M : ℤ)) = M := by simp
  unfold corr finiteCorrelation
  rw [← show ‖(M : ℂ)‖ = M by simp, ← norm_mul,
    ← show (↑(#(Ico 0 (M : ℤ))) : ℂ) = M by rw [hsize], card_mul_expect, sum_Ico_nat]
  apply congrArg norm
  apply sum_congr rfl
  intro i hi
  simp only [he i hi, star_star, v, centered, Nat.cast_add]

end Chowla.MarkedArithmetic

end

/-! ## Windows -/

section

open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N Y Z : ℝ} {S T : Finset ℕ}

theorem Data.windows (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a + n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a + n), ‖∑ i ∈ range M, ((ρ A (↑(x + i) : ℤ) - 1 : ℝ) : ℂ) * f x (x + i)‖)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := h.direct d hd c
  refine ⟨C, hC, ?_⟩
  intro K M D n k _ _ p B L hF a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a + j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet hF a g hg
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  calc
    _ = (M : ℝ) * ∑ j ∈ range n, corr M (v A (a + j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5 * n * exp (-p / 16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem BandBounds.window_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C j K M D n k p B P 2 H (2 * Y) L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a + n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a + n), ‖∑ i ∈ range M, ((Band.ν S j (x + i) - 1 : ℝ) : ℂ) * f x (x + i)‖)
        ≤ 5 * n * M * exp (-p / 16) := by
  simpa only [Fintype.card_fin, ρ_repeat] using! (h.repeat j).windows d hd c

theorem BandBounds.window_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p L : ℝ},
      Feasible 1 C (j + 1) K M D n k p 0 P 2 H (2 * Z) L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a + n),
        |∑ i ∈ range M, (Band.ν S j (x + i) * Band.mark T (x + i) - 1)|)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := (h.pair hT hyz j 1).windows 1 le_rfl 1
  refine ⟨C, hC, ?_⟩
  intro K M D n k _ _ p L hF a
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdet
  have hh := hdet hF a (fun _ _ => 1) (fun x _ => allowed_one M hF.sizes.p_pos.le x)
  simpa only [ρ_joint h.prime hT.prime hd, mul_one, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic

end

/-! ## Criteria -/

section

open Finset
namespace Chowla.MarkedArithmetic

open Real

variable {T i n M k d C : ℕ} {P U H N L p B : ℝ}

/-- Arithmetic bounds suffice with the short cyclic group of size 2*M. -/
theorem Envelope.feasible (e : Envelope T i n P U H N L p)
    (hc : 2 ≤ C) (hb : 0 ≤ B)
    (hM : P ≤ M) (hm : (M : ℝ) ≤ exp L)
    (hP : exp (5 * (↑(2 ^ (d + 1) : ℕ) : ℝ) * ((p + C) ^ C + B)) ≤ P)
    (hT : 2 ^ (d + 1) + k ≤ T) (hk : 4 * (↑(2 ^ (d + 1) : ℕ) : ℝ) * ((p + C) ^ C + B) ≤ p * k) :
    Feasible d C i (2 ^ (d + 1) * i) M (2 * M) n k p B P U H N L := by
  let q := (p + C) ^ C + B
  let R : ℕ := 2 ^ (d + 1)
  have hq : p ≤ q := by
    have hp : 1 ≤ p + C := by linarith only [e.big, Nat.cast_nonneg C (α:=ℝ)]
    exact ((le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ hp (by omega : C ≠ 0))).trans (le_add_of_nonneg_right hb)
  have hpp : 8 ≤ p := by linarith only [e.big]
  have hR : 2 ≤ R := by
    unfold R
    rw [pow_succ]
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hk' : R ≤ k := by
    have he : (R : ℝ) * p ≤ R * q := mul_le_mul_of_nonneg_left hq (by positivity)
    have hz : 0 ≤ (R : ℝ) * p := mul_nonneg (by positivity) (by linarith)
    have hk0 : 4 * (R : ℝ) * q ≤ p * k := hk
    have hrk : (R : ℝ) ≤ k := le_of_mul_le_mul_left
      (by linarith only [he, hz, hk0]) (by linarith only [hpp] : 0 < p)
    exact_mod_cast hrk
  have h1 : 1 ≤ M := by exact_mod_cast e.PP.trans hM
  have h2 : (2 : ℝ) ≤ exp q := by linarith only [hpp, hq, add_one_le_exp q]
  have hs : Scales M (2 * M) R k p q :=
    ⟨hpp, hq, by omega, hk, by omega, by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]⟩
  refine ⟨le_rfl, le_rfl, e.LL, hm, hs, e.second (by omega), e.high hT hR hk', ?_⟩
  have hv := e.cube (show R ≤ T by omega) (show 1 ≤ R by omega) hq hP
    (hM.trans (Nat.cast_le.mpr (show M ≤ 2 * M by omega)))
  rw [show (R : ℝ) = (2 : ℝ) ^ (d + 1) by simp [R]] at hv
  simpa only [R, q, powerCost, cubeCost, Nat.cast_pow, Nat.cast_ofNat] using! hv

end Chowla.MarkedArithmetic

end

open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

variable {i n M d C : ℕ} {P U H N L r p B : ℝ}

/-- In the original range the caller may use D=2*M and this automatic
choice of higher moment. -/
theorem Range.feasible (w : Range i n P U H N L r)
    (ht : Tests (2 ^ (d + 1)) C p B r)
    (hP : exp (exp r / r) ≤ P) (hpM : P ≤ M) (hm : (M : ℝ) ≤ exp L) :
    Feasible d C i (2 ^ (d + 1) * i) M (2 * M) n (highOrder (2 ^ (d + 1)) C p B) p B P U H N L := by
  exact (w.test_envelope ht).feasible ht.exponent ht.period hpM hm
    ((exp_le_exp.mpr ht.power_bound).trans hP) le_rfl ht.high

variable {S T : Finset ℕ} {Y Z : ℝ}

theorem BandBounds.slide_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2 * Y) L r → Tests (2 ^ (d + 1)) C p B r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a + n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a + n), ‖∑ i ∈ range M, ((Band.ν S j (x + i) - 1 : ℝ) : ℂ) * f x (x + i)‖)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := h.window_nu j d hd c
  refine ⟨C, hC, ?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

theorem BandBounds.slide_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p L r : ℝ},
      Range (j + 1) n P 2 H (2 * Z) L r → Tests 4 C p 0 r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a + n), |∑ i ∈ range M,
        (Band.ν S j (x + i) * Band.mark T (x + i) - 1)|)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := h.window_joint hT hyz hd j
  refine ⟨C, hC, ?_⟩
  intro M n p L r w ht hP hpM hm a
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible (d:=1) ht hP hpM hm) a

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

theorem Data.slide (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2 ^ (d + 1)) C p B r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a + j)) (f j)) ≤ 5 * n * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := h.direct d hd c
  refine ⟨C, hC, ?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

end Chowla.MarkedArithmetic
