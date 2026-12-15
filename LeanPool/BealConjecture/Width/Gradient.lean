/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Width.Algebra

/-! # Gradient in the Width development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open Real

/-- The ig for the width estimate, given by `2 * s * wi n a`. -/
def ig (n : ℕ) (s : ℝ) (a : ℕ) := 2 * s * wi n a

/-- The og for the width estimate, given by `2 * s * wo n r + H`. -/
def og (n : ℕ) (s H : ℝ) (r : ℕ) := 2 * s * wo n r + H

/-- The widen for the width estimate, given by `(1 + 2 * g.η) * x`. -/
def widen (g : Angle) (x : ℝ) := (1 + 2 * g.η) * x

/-- The capacity for the width estimate, given by `widen g (ig n (2 * H) a + H)`. -/
def cap (g : Angle) (n : ℕ) (H : ℝ) (a : ℕ) := widen g (ig n (2 * H) a + H)

/-- Height at middle degree. -/
def center (n : ℕ) (s : ℝ) := 2 * s * n

variable {n : ℕ} {s H : ℝ}

theorem ig_nonneg (hs : 0 ≤ s) (n a : ℕ) : 0 ≤ ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ wi n a by unfold wi; omega))

theorem ig_high {a : ℕ} (ha : n ≤ a) : ig n s a = 0 := by
  rw [ig, show wi n a = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem og_nonneg (hs : 0 ≤ s) (hH : 0 ≤ H) (n r : ℕ) : 0 ≤ og n s H r := by
  unfold og; positivity

theorem center_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ center n s := by
  unfold center; positivity

theorem ig_rev (s) (a : Fin n) :
    ig n s a + ig n s a.rev = 2 * center n s := by
  have h : wi n a + wi n a.rev = 2 * n := by
    unfold wi
    rw [Fin.val_rev]
    omega
  rw [ig, ig, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center]
  ring

theorem og_rev (s H) (r : Fin (2 * n - 1)) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  have h : wo n r + wo n r.rev = 2 * n := by
    unfold wo
    rw [Fin.val_rev]
    omega
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat,
    center]
  ring

@[simp] theorem og_zero (n : ℕ) (H : ℝ) (r : ℕ) : og n 0 H r = H := by simp [og]

@[simp] theorem ig_zero (n a : ℕ) : ig n 0 a = 0 := by simp [ig]

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r : ℕ}
    (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  have h' : (2 : ℝ) * wo n r + 1 ≤ wi n a + (wi n b : ℝ) := by exact_mod_cast h
  unfold og ig
  linarith only [hs', mul_le_mul_of_nonneg_left h' hs]

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq (s H) (a b : Fin n) :
    2 * og n s H (a.val + b.val) = (ig n s a + H) + (ig n s b + H) := by
  have h : wi n a + wi n b = 2 * wo n (a.val + b.val) := by unfold wi wo; omega
  rw [og, ig, ig, add_add_add_comm _ H, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable (g : Angle)

@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _

theorem widen_mono : Monotone (widen g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (by have := g.pos; positivity)

theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s :=
  le_mul_of_one_le_left hx (by linarith [g.pos])

/-- Widening compensates for angular loss. -/
theorem widen_compensates (hx : 0 ≤ s) :
    s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith only [mul_nonneg g.pos.le (show 0 ≤ 1 - 2 * g.η by linarith [g.small])]

theorem le_cap (hH : 0 ≤ H) (n a : ℕ) : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g (le_add_of_nonneg_right hH)

theorem cap_nonneg (hH : 0 ≤ H) (n a : ℕ) : 0 ≤ cap g n H a := by
  rw [← widen_zero g]
  exact (widen_mono g (ig_nonneg (by positivity) n a)).trans (le_cap g hH n a)

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin (2 * n - 1)) :
    Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  unfold Segre.coeff
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_))
  have e : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  simp only [e]
  rfl

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) (H h : ℝ) :=
  H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)))

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val (n : ℕ) (H h : ℝ) :=
  seg g n H h + center n H * g.ω * (2 * n * h)

/-- Budget for the input taps at the right endpoint. -/
def spent (n : ℕ) (H h : ℝ) :=
  ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain (n : ℕ) (H h : ℝ) :=
  2 * val g n H h - spent g n H h

private theorem sum_ig (n : ℕ) (s : ℝ) :
    ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  calc
    _ = (∑ a : Fin n, ig n s a) + ∑ a : Fin n, ig n s a.rev := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a : Fin n => ig n s a.rev)
        (fun a => ig n s a) (fun _ => rfl)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem spent_eq (n : ℕ) (H h : ℝ) :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  unfold center
  ring

/-- The two losses, square-root and angular. -/
def loss (u : ℝ) := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u

theorem gain_eq (n : ℕ) (H h : ℝ) :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg (n : ℕ) {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) :
    gain g n H h ≤ seg g n H h := by
  have e : 2 * (n : ℝ) - loss g (2 * n) ≤
      2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)) := by
    have hp := g.pos
    unfold loss
    linarith only [show 0 ≤ (12 * g.η + 4 * (g.η * (2 * n))) * (2 * n) + √(2 * (n : ℝ))
      by positivity]
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc, seg]
  exact mul_le_mul_of_nonneg_left e (by have := g.omega_pos; positivity)

/-! ### Price target -/

open NumberField WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- The total gain for the width estimate, given by `∑ i, gain P.angle (P.N i) H (log (Nat.card
  (P.L.k i)))`. -/
def Setup.totalGain (P : Setup K D) (H : ℝ) :=
  ∑ i, gain P.angle (P.N i) H (log (Nat.card (P.L.k i)))

/-- Parameters for the width step. -/
structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  /-- The `H` parameter of `Run`, of type `ℝ`. -/
  H : ℝ
  nonneg : 0 ≤ H
  /-- The l of `Run`, of type `A → Leaf K P.q`. -/
  l : A → Leaf K P.q
  /-- The `B` parameter of `Run`, of type `Matrix A A (𝓞 K`. -/
  B : Matrix A A (𝓞 K)
  unit : IsUnit B
  /-- The `h` parameter of `Run`, of type `A → ℝ`. -/
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  /-- The `s` parameter of `Run`, of type `A → Multiset (Slot K`. -/
  s : A → Multiset (Slot K)
  /-- The top level of `Run`, of type `ℝ`. -/
  top : ℝ
  top_le : top ≤ H

namespace Run

variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

/-- The old for the width estimate, given by `P.packet r.l`. -/
def old := P.packet r.l
/-- The large for the width estimate, given by `P.packet (fun a => P.expand (r.l a))`. -/
def large := P.packet (fun a => P.expand (r.l a))

/-- The base object for the width estimate, given by `r.old.markers r.s r.top + r.old.taps r.B
  r.h`. -/
def base := r.old.markers r.s r.top + r.old.taps r.B r.h
/-- The core for the width estimate, given by `r.large.markers r.s r.top + r.large.taps r.B
  r.h`. -/
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
/-- The reserve for the width estimate, given by `r.large.taps r.B (fun _ => r.H) (D ^ 2)`. -/
def reserve := r.large.taps r.B (fun _ => r.H) (D ^ 2)

end Run

/-- Claims about the genuine cold budgets; the remaining reduction
to the width API is elementary. -/
structure Pricing (c : Cost K) : Prop where
  launch {D : ℕ} (P : Setup K D) (t : ℝ) (ht : 0 ≤ t) :
    seg P.angle P.S.d t (log (Nat.card (Res P.aux))) ≤
      c ((P.packet (fun _ : Unit => P.S.leaf)).taps 1 (fun _ => t))
  step {D : ℕ} {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A) :
    c r.base + Fintype.card A * P.totalGain r.H ≤ c (r.core + r.reserve)
  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

end OAI.NumberTheory.Beal.Width
