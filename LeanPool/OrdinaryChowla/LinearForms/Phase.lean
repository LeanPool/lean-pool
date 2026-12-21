/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.BooleanCubeProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Local phases and the normalization of interval Gowers norms

A unit phase on a subset suffices if its derivative is constant on each
family of parallel pairs in the subset. The phase need not extend to
a character of the ambient group.
-/

@[expose] public section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

variable {G : Type*} [AddCommGroup G]

/-- Unit phases with constant increments along parallel pairs in Q. -/
structure IsFreimanPhase (Q : Finset G) (χ : G → ℂ) : Prop where
  unit : ∀ x ∈ Q, ‖χ x‖ = 1
  parallel : ∀ h x y, x ∈ Q → x + h ∈ Q → y ∈ Q → y + h ∈ Q →
    χ x * star (χ (x + h)) = χ y * star (χ (y + h))

private theorem unit_mul_star {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  change c * starRingEnd ℂ c = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- Pull back any character by a map preserving equal pair sums on Q. -/
theorem phase_of_pair_sums {A : Type*} [AddCommMonoid A]
    (Q : Finset G) (L : G → A)
    (hL : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q,
      x + y = z + w → L x + L y = L z + L w)
    (e : A → ℂ) (he : ∀ u v, e (u + v) = e u * e v) (hu : ∀ u, ‖e u‖ = 1) :
    IsFreimanPhase Q (fun x => e (L x)) := by
  refine ⟨fun x _ => hu _, ?_⟩
  intro h x y hx hxh hy hyh
  have heq : e (L x) * e (L (y + h)) = e (L y) * e (L (x + h)) := by
    rw [← he, ← he, hL x hx (y + h) hyh y hy (x + h) hxh (by abel)]
  calc
    _ = e (L x) * star (e (L (x + h))) * (e (L (y + h)) * star (e (L (y + h)))) := by
      rw [unit_mul_star (hu _), mul_one]
    _ = (e (L x) * e (L (y + h))) * (star (e (L (x + h))) * star (e (L (y + h)))) :=
      mul_mul_mul_comm _ _ _ _
    _ = e (L y) * star (e (L (y + h))) * (e (L (x + h)) * star (e (L (x + h)))) := by
      rw [heq]
      ring
    _ = _ := by rw [unit_mul_star (hu _), mul_one]

theorem IsFreimanPhase.derivative {Q : Finset G} {χ : G → ℂ}
    (hp : IsFreimanPhase Q χ) (h : G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ Q, x + h ∈ Q → χ x * star (χ (x + h)) = c := by
  by_cases he : ∃ x ∈ Q, x + h ∈ Q
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨χ y * star (χ (y + h)), ?_, fun x hx hxh => hp.parallel h x y hx hxh hy hyh⟩
    rw [norm_mul, norm_star, hp.unit _ hy, hp.unit _ hyh, mul_one]
  · exact ⟨1, by simp, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

variable [Fintype G]

/-- A supported function may be multiplied by a Freiman phase without
    changing its Gowers norm at any order at least two. -/
theorem gowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) (hf : ∀ x ∉ Q, f x = 0) :
    gowersNorm s (fun x => χ x * f x) = gowersNorm s f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hs
  apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _) (gowersNorm_nonneg (j + 1) _)
    (pow_ne_zero (j + 2) (by decide : (2 : ℕ) ≠ 0))).mp
  rw [gowersNorm_derivative, gowersNorm_derivative]
  apply Finset.expect_congr rfl
  intro h _
  obtain ⟨c, hc, hd⟩ := hp.derivative h
  have hder : multiplicativeDerivative (fun x => χ x * f x) h =
      fun x => c * multiplicativeDerivative f h x := by
    funext x
    simp only [multiplicativeDerivative, star_mul]
    by_cases hx : x ∈ Q
    · by_cases hxh : x + h ∈ Q
      · rw [← hd x hx hxh]
        ring
      · simp [hf _ hxh]
    · simp [hf _ hx]
  rw [hder, gowersNorm_const_mul, hc, one_mul]

variable [DecidableEq G]

theorem restrictedGowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) :
    restrictedGowersNorm s Q (fun x => χ x * f x) = restrictedGowersNorm s Q f := by
  have he : restrictTo Q (fun x => χ x * f x) = fun x => χ x * restrictTo Q f x := by
    funext x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  unfold restrictedGowersNorm
  rw [he, gowersNorm_mul_phase hs hp _ (by intro x hx; simp [restrictTo, hx])]

/-- The ambient norm of the zero extension is at most the relative norm. -/
theorem gowersNorm_le_restricted {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    gowersNorm s (restrictTo Q f) ≤ restrictedGowersNorm s Q f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · unfold restrictedGowersNorm
    apply (le_div_iff₀ (gowersNorm_restrict_one_pos j hQ)).mpr
    apply mul_le_of_le_one_right (gowersNorm_nonneg _ _)
    apply gowersNorm_le_one
    intro x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he, restrictedGowersNorm]

/-- The reverse comparison costs at most the reciprocal density of Q. -/
theorem density_mul_restricted_le {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    (Q.card : ℝ) / Fintype.card G * restrictedGowersNorm s Q f ≤
      gowersNorm s (restrictTo Q f) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · have hden := norm_expect_le_gowersNorm j (restrictTo Q (fun _ => 1))
    rw [norm_expect_restrict_one] at hden
    refine (mul_le_mul_of_nonneg_right hden (restrictedGowersNorm_nonneg j Q f)).trans_eq ?_
    rw [restrictedGowersNorm, mul_div_cancel₀ _ (gowersNorm_restrict_one_pos j hQ).ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he]

/-- A real-frequency wave, with frequency in radians. -/
noncomputable def wave (β : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((↑(β * n) : ℂ) * Complex.I)

theorem wave_add (β : ℝ) (m n : ℕ) : wave β (m + n) = wave β m * wave β n := by
  rw [wave, Nat.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem norm_wave (β : ℝ) (n : ℕ) : ‖wave β n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

section Window

variable {q a N : ℕ} [NeZero q]

/-- Pair sums on a window of length at most half the period lift to ℕ.
    The individual sums may lie beyond the first period. -/
theorem window_pair_sums {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) :
    ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, x + y = z + w →
      x.val + y.val = z.val + w.val := by
  have lift (u v : ZMod q) :
      u.val + v.val = (u + v).val ∨ u.val + v.val = (u + v).val + q := by
    rcases lt_or_ge (u.val + v.val) q with h | h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  intro x hx y hy z hz w hw he
  have hxy := lift x y
  rw [he] at hxy
  have hzw := lift z w
  have hx' := hQ x hx
  have hy' := hQ y hy
  have hz' := hQ z hz
  have hw' := hQ w hw
  omega

/-- Arbitrary real frequencies give Freiman phases on short windows.
    The frequency may be unrelated to q. -/
theorem phase_of_window {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) (β : ℝ) :
    IsFreimanPhase Q (fun x => wave β x.val) :=
  phase_of_pair_sums Q ZMod.val (window_pair_sums hq hQ) (wave β) (wave_add β) (norm_wave β)

theorem restrictedGowersNorm_wave {s : ℕ} (hs : 2 ≤ s) {Q : Finset (ZMod q)}
    (hq : 2 * N ≤ q) (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N)
    (β : ℝ) (f : ZMod q → ℂ) :
    restrictedGowersNorm s Q (fun x => wave β x.val * f x) = restrictedGowersNorm s Q f :=
  restrictedGowersNorm_mul_phase hs (phase_of_window hq hQ β) f

end Window

end Chowla.LinearForms
