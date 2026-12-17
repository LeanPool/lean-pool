/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Short
public import LeanPool.OrdinaryChowla.Ladder.Moments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the original band at the longer length -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H h B : ℕ} {W : Waves} {a : Word} {X Y r δ : ℝ}

theorem weighted_sign {p : ℕ} (hp : p.Prime) (h : p < H) (n : ℕ) :
    weighted H (p * n) = -weighted H n := by
  have he : markMean H 0 (p * n) = markMean H 0 n := by
    simp only [markMean, expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hh, _⟩, hpr⟩ := mem_primes.mp hq
    have hd : ¬ q ∣ p := fun hh' => by have := Nat.le_of_dvd hp.pos hh'; omega
    simp [Erase.mark, hpr.dvd_mul, hd]
  rw [weighted, weighted, he, L_mul_prime hp]
  simp

lemma singleton_mark {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    mark {p} n = Erase.mark p n := by
  by_cases h : p ∣ n <;> simp [mark, mass, Erase.mark, h, Finset.filter_singleton]

theorem weighted_average (H : ℕ) (ha : Function.HasFiniteSupport a) :
    (ip (weighted H) a).re = 𝔼 p ∈ primes H, (ip plain (U {p} a)).re := by
  let f : ℕ → Word := fun p n => plain n * (Erase.mark p n : ℂ)
  have he (p) (hp : p ∈ primes H) : ip (f p) a = ip plain (U {p} a) := by
    have hh : ∀ t ∈ ({p} : Finset ℕ), t.Prime := by simpa using primes_prime p hp
    have hf : ∀ t ∈ ({p} : Finset ℕ), ∀ n, plain (t * n) = -plain n := by
      intro t ht n
      simp [plain, L_mul_prime (hh t ht)]
    rw [← ip_mark hh ha hf]
    simp only [f, singleton_mark (primes_prime _ hp)]
  let S := (show (Function.support a).Finite from ha).toFinset
  have eq (g : Word) : (ip g a).re = ∑ n ∈ S, (g n * conj (a n) / (n : ℂ)).re := by
    rw [ip, tsum_eq_sum (s:=S) (fun n hn => ?_), Complex.re_sum]
    have he : a n = 0 := by simpa [S] using hn
    simp [he]
  rw [expect_eq_sum_div_card, ← sum_congr (s₂ := primes H) rfl
    (fun p hp => congrArg Complex.re (he p hp)), eq]
  simp_rw [eq]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [weighted, markMean, expect_eq_sum_div_card, f, plain,
    Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_natCast_re,
    zero_mul, mul_zero, sub_zero, add_zero]
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem exit_single (hH : 0 < H) (hh : 0 < h) (hb : 2 * h ≤ B) (hy : 0 < Y)
    (ha : InWindow Y 2 a) (hc : W.Aligned (B * H) 1 a) (p) (hp : p ∈ primes H) :
    (ip plain (U {p} a)).re ≤ 2 * best W plain (Y / H) h 3 := by
  obtain ⟨⟨h₁, h₂⟩, hpr⟩ := mem_primes.mp hp
  have hf : ∀ t ∈ ({p} : Finset ℕ), t.Prime := by simpa
  have hr : ∀ t ∈ ({p} : Finset ℕ), Y ≤ (t : ℝ) * (Y / H) ∧
      (t : ℝ) * (Y / H) ≤ Y * (2 : ℝ) ^ (1 : ℝ) := by
    intro t ht
    obtain rfl := (mem_singleton.mp ht).symm
    have h₁' : (H : ℝ) ≤ p := by exact_mod_cast h₁
    have h₂' : (p : ℝ) ≤ 2 * H := by exact_mod_cast h₂.le
    rw [Real.rpow_one]
    constructor <;> field_simp <;> nlinarith
  have hw := ha.lower hf hr (by positivity) (by norm_num)
  have hlB : 0 < B := by omega
  have hlen : 0 < B * H := by positivity
  have hb' : ∀ t ∈ ({p} : Finset ℕ), 0 < t ∧ t * h ≤ B * H := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr.pos, calc
      p * h ≤ 2 * H * h := Nat.mul_le_mul_right h h₂.le
      _ = 2 * h * H := by ring
      _ ≤ B * H := Nat.mul_le_mul_right H hb⟩
  have hlow := hc.lower_two hlen (fun p _ => weight_nonneg _ _)
    (sum_weight hf (singleton_nonempty _)) hb'
  rw [lowerAverage_band, mul_one] at hlow
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hw
  exact ip_le_cost_mul_best hh hw hlow

theorem exit_bound (hH : 0 < H) (hh : 0 < h) (hb : 2 * h ≤ B) (hy : 0 < Y)
    (hp : (primes H).Nonempty) (hr : r ≤ 2) :
    best W (weighted H) Y (B * H) r ≤ 2 * best W plain (Y / H) h 3 := by
  apply best_le
  intro a ha hc
  rw [weighted_average H ha.finite]
  exact expect_le hp (fun p hp => exit_single hH hh hb hy (ha.mono hy hr) hc p hp)

/-- Only one sufficiently good unweighted length is needed at each tolerance. -/
def PlainDecay (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    ∀ᶠ Z : ℝ in atTop, best A.system plain Z h 3 ≤ ε

/-- The weighted raising step at any fixed length ratio. -/
def Change (A : Source) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ B : ℕ, 2 ≤ B →
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ ∀ᶠ X : ℝ in atTop,
      δ ≤ best A.system (weighted H) X H 1 →
        goal δ ≤ best A.system (weighted H) (B * X) (B * H) (target 1 δ)

theorem marked_of_plain {A : Source} (h : PlainDecay A) (hc : Change A) :
    MarkedDecay A := by
  intro ε hε
  let δ : ℝ := min ε (1 / 1000)
  have hd : Small δ := ⟨by unfold δ; positivity, min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n, hn, hn'⟩ := h (goal δ / 4) (by positivity)
  let B := 2 * n
  have hb : 2 ≤ B := by unfold B; omega
  filter_upwards [hc δ hd B hb, eventually_gt_atTop 0] with H hH hH'
  have hb' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have ht : Tendsto (fun X : ℝ => B * X / H) atTop atTop :=
    (tendsto_id.const_mul_atTop hb').atTop_div_const (by positivity)
  filter_upwards [hH.2, ht.eventually hn', eventually_gt_atTop 0] with X hx hx' hx₀
  by_contra! hf
  have hin := hx ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) hH' hn (B := B) (le_refl (2 * n))
    (show 0 < (B : ℝ) * X by positivity) hH.1
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  change best A.system plain (B * X / H) n 3 ≤ _ at hx'
  linarith

end Chowla.Wave
