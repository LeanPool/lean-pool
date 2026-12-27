/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LandauOrderInterface.Basic

/-! # Landau order interface: relaxation evolution

Specified dynamics: squared order parameter
relaxes by `u -> u - h (a + b u)` with declared
step `h`, the gradient flow of the Landau free
energy in `u` with the factor two absorbed into
`h`. The error against the fixed point `-a / b`
multiplies by `q = 1 - h b` each step, exact
closed form, tolerance attained in finite steps
for `0 <= q < 1`, exact finite arrival obstructed
away from the fixed point. A width ramp crosses
the critical width in finite steps and stays
past it, eliminating ordering. Accumulated error
and accumulated free-energy gap have exact
geometric closed forms. Candidate model only;
no added numbers, declared inputs only.
-/

namespace LeanPool.LandauOrderInterface

public section

/-- One relaxation step of the squared order
parameter. -/
@[expose] def relaxStep (a b h u : Rat) : Rat :=
  u - h * (a + b * u)

/-- Relaxation iterate from initial squared order
parameter `u0`. -/
@[expose] def relaxIter (a b h u0 : Rat) : Nat → Rat
  | 0 => u0
  | n + 1 => relaxStep a b h (relaxIter a b h u0 n)

/-- Accumulated signed error over `n` steps with
error multiplier `q` and initial error `e`. -/
@[expose] def errSum (q e : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => errSum q e n + q ^ n * e

/-- Accumulated free-energy gap above the minimum
along the relaxation orbit. -/
@[expose] def gapSum (a b h u0 : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => gapSum a b h u0 n
      + (freeEnergy a b (relaxIter a b h u0 n)
        - minEnergy a b)

theorem relaxIter_succ (a b h u0 : Rat) (n : Nat) :
    relaxIter a b h u0 (n + 1)
      = relaxStep a b h (relaxIter a b h u0 n) := rfl

theorem relax_error_closed {a b h u0 : Rat}
    (hb : b ≠ 0) (n : Nat) :
    relaxIter a b h u0 n - (-a / b)
      = (1 - h * b) ^ n * (u0 - (-a / b)) := by
  induction n with
  | zero => show u0 - (-a / b) = (1 - h * b) ^ 0 * (u0 - (-a / b)); grind
  | succ k ih =>
    rw [relaxIter_succ]
    unfold relaxStep
    have hpow : (1 - h * b) ^ (k + 1)
        = (1 - h * b) ^ k * (1 - h * b) := by grind
    rw [hpow]
    grind

theorem relax_closed {a b h u0 : Rat}
    (hb : b ≠ 0) (n : Nat) :
    relaxIter a b h u0 n
      = -a / b + (1 - h * b) ^ n * (u0 - (-a / b)) := by
  have h := relax_error_closed hb (a := a) (b := b)
    (h := h) (u0 := u0) n
  grind

theorem pow_le_one_rat {q : Rat} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) (n : Nat) : q ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hpow : q ^ (k + 1) = q ^ k * q := by grind
    rw [hpow]
    have hnn := pow_nonneg_rat h0 k
    have h := Rat.mul_le_mul_of_nonneg_left h1 hnn
    grind

theorem bernoulli_rat {d : Rat} (hd : 0 ≤ d)
    (n : Nat) :
    1 + n * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hpow : (1 + d) ^ (k + 1)
        = (1 + d) ^ k * (1 + d) := by grind
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hpow, hcast]
    have hnn : (0:Rat) ≤ k := nat_cast_nonneg k
    have h1 : (1 + k * d) * (1 + d)
        ≤ (1 + d) ^ k * (1 + d) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    have h2 : (0:Rat) ≤ k * (d * d) :=
      Rat.mul_nonneg hnn (sq_nonneg d)
    grind

theorem pow_ne_zero_rat {q : Rat} (hq : q ≠ 0)
    (n : Nat) : q ^ n ≠ 0 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : q ^ (k + 1) = q ^ k * q := by grind
    rw [e]
    exact mul_ne_zero_of_ne ih hq

theorem pow_inv_rat {q : Rat} (hq : q ≠ 0)
    (n : Nat) : (q⁻¹) ^ n = (q ^ n)⁻¹ := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e1 : (q⁻¹) ^ (k + 1)
        = (q⁻¹) ^ k * q⁻¹ := by grind
    have e2 : q ^ (k + 1) = q ^ k * q := by grind
    rw [e1, e2, ih]
    have hne1 : q ^ k ≠ 0 := pow_ne_zero_rat hq k
    have hne3 : q ^ k * q ≠ 0 :=
      mul_ne_zero_of_ne hne1 hq
    have c1 := Rat.inv_mul_cancel (q ^ k) hne1
    have c2 := Rat.inv_mul_cancel q hq
    have c3 := Rat.inv_mul_cancel (q ^ k * q) hne3
    grind

theorem exists_pow_lt_of_lt_one {q eps : Rat}
    (h0 : 0 ≤ q) (h1 : q < 1) (heps : 0 < eps) :
    ∃ n : Nat, q ^ n < eps := by
  by_cases hq : q = 0
  · exact ⟨1, by rw [hq]; grind⟩
  · have hqpos : 0 < q := by grind
    obtain ⟨d, hd_def⟩ : ∃ d : Rat, d = (1 - q) / q := ⟨_, rfl⟩
    have hd : 0 < d := by
      rw [hd_def]
      exact div_pos_of_pos_of_pos (by grind) hqpos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (eps * d))
    refine ⟨n, ?_⟩
    have hbern := bernoulli_rat (by grind : (0:Rat) ≤ d) n
    have hcast : (0:Rat) ≤ n := nat_cast_nonneg n
    have hnd : 1 / eps < n * d := by
      have h := Rat.mul_lt_mul_of_pos_right hn hd
      have hne : eps * d ≠ 0 :=
        mul_ne_zero_of_ne (by grind) (by grind)
      grind
    have hbase : (1 + d) = q⁻¹ := by
      rw [hd_def]
      have hne : q ≠ 0 := hq
      grind
    have hpow_inv : (q⁻¹) ^ n = (q ^ n)⁻¹ :=
      pow_inv_rat hq n
    have hqpow_pos : 0 < q ^ n := pow_pos_rat hqpos n
    have hbig : 1 / eps < (q ^ n)⁻¹ := by
      rw [← hpow_inv, ← hbase]
      have h1 : 1 / eps < 1 + n * d := by grind
      grind
    have hne : q ^ n ≠ 0 := by grind
    have hne2 : eps ≠ 0 := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hbig
      (Rat.mul_pos heps hqpow_pos)
    have c1 := Rat.inv_mul_cancel eps hne2
    have c2 := Rat.inv_mul_cancel (q ^ n) hne
    grind

theorem errSum_closed {q e : Rat} (hq : q ≠ 1)
    (n : Nat) :
    errSum q e n = e * (1 - q ^ n) / (1 - q) := by
  induction n with
  | zero => unfold errSum; grind
  | succ k ih =>
    unfold errSum
    rw [ih]
    have hpow : q ^ (k + 1) = q ^ k * q := by grind
    rw [hpow]
    have hne : (1 : Rat) - q ≠ 0 := by grind
    grind

theorem relaxation_evolution
    {a b h u0 : Rat} (hb : 0 < b)
    (hq0 : 0 ≤ 1 - h * b) (hq1 : 1 - h * b ≤ 1) :
    (∀ n : Nat, relaxIter a b h u0 n
      = -a / b + (1 - h * b) ^ n * (u0 - (-a / b)))
    ∧ (∀ n : Nat, relaxIter a b h u0 (n + 1) - (-a / b)
      = (1 - h * b) * (relaxIter a b h u0 n - (-a / b)))
    ∧ (a < 0 → 0 ≤ u0 → ∀ n : Nat,
        0 ≤ relaxIter a b h u0 n)
    ∧ (a < 0 → ∀ n : Nat,
        relaxIter a b h (orderSq a b) n = orderSq a b)
    ∧ (∀ n : Nat, relaxIter a b h u0 n - u0
      = ((1 - h * b) ^ n - 1) * (u0 - (-a / b))) := by
  refine ⟨fun n => relax_closed (by grind) n, ?_, ?_,
    ?_, ?_⟩
  · intro n
    have h1 := relax_error_closed (a := a) (b := b)
      (h := h) (u0 := u0) (by grind) (n + 1)
    have h2 := relax_error_closed (a := a) (b := b)
      (h := h) (u0 := u0) (by grind) n
    have hpow : (1 - h * b) ^ (n + 1)
        = (1 - h * b) ^ n * (1 - h * b) := by grind
    rw [hpow] at h1
    grind
  · intro ha hu0 n
    rw [relax_closed (by grind) n]
    have hustar : 0 < -a / b :=
      div_pos_of_pos_of_pos (by grind) hb
    have hpow_le := pow_le_one_rat hq0 hq1 n
    have hpow_nn := pow_nonneg_rat hq0 n
    have h1 : (1 - h * b) ^ n * (u0 - (-a / b))
        ≥ -((1 - h * b) ^ n * (-a / b)) := by
      have h2 : (1 - h * b) ^ n * u0 ≥ 0 :=
        Rat.mul_nonneg hpow_nn hu0
      grind
    have h3 : (1 - h * b) ^ n * (-a / b) ≤ -a / b := by
      have h4 := Rat.mul_le_mul_of_nonneg_right hpow_le
        (by grind : (0:Rat) ≤ -a / b)
      grind
    grind
  · intro ha n
    rw [relax_closed (by grind) n, orderSq_of_neg ha]
    grind
  · intro n
    rw [relax_closed (by grind) n]
    grind

theorem limit_attainment_evolution
    {t C H sigma b h u0 tol d : Rat} (hC : 0 < C)
    (hH : 0 < H) (_hs : 0 ≤ sigma) (hb : 0 < b)
    (ht1 : -C < t) (ht2 : t < 0)
    (hq0 : 0 ≤ 1 - h * b) (hq1 : 1 - h * b < 1)
    (htol : 0 < tol) (hd : 0 < d) :
    (∃ n : Nat,
      -(tol) ≤ relaxIter (quadCoeff t C H sigma) b h u0 n
          - (-(quadCoeff t C H sigma) / b)
      ∧ relaxIter (quadCoeff t C H sigma) b h u0 n
          - (-(quadCoeff t C H sigma) / b) ≤ tol)
    ∧ (∃ n : Nat, ∀ m : Nat, n ≤ m →
        critWidth t C H < sigma + m * d
        ∧ 0 < quadCoeff t C H (sigma + m * d)
        ∧ orderSq (quadCoeff t C H (sigma + m * d)) b
          = 0) := by
  constructor
  · obtain ⟨e0, he0⟩ : ∃ e0 : Rat,
        e0 = u0 - (-(quadCoeff t C H sigma) / b) :=
      ⟨_, rfl⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq0 hq1
      (show (0:Rat) < tol / (e0 * e0 + 1) from
        div_pos_of_pos_of_pos htol (by
          have := sq_nonneg e0; grind))
    refine ⟨n, ?_, ?_⟩
    · have herr := relax_error_closed
        (a := quadCoeff t C H sigma) (b := b) (h := h)
        (u0 := u0) (by grind) n
      rw [herr, ← he0]
      have hpow_nn := pow_nonneg_rat hq0 n
      have hbound : (1 - h * b) ^ n * (e0 * e0 + 1)
          < tol := by
        have hne : e0 * e0 + 1 ≠ 0 := by
          have := sq_nonneg e0; grind
        have hpos : (0:Rat) < e0 * e0 + 1 := by
          have := sq_nonneg e0; grind
        rw [Rat.lt_div_iff hpos] at hn
        exact hn
      have h1 : -(e0 * e0 + 1) ≤ e0 := by
        have hsq := sq_nonneg (e0 + 1)
        have hsq2 := sq_nonneg e0
        grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hpow_nn
      have h3 : (1 - h * b) ^ n * (-(e0 * e0 + 1))
          = -((1 - h * b) ^ n * (e0 * e0 + 1)) := by
        grind
      grind
    · have herr := relax_error_closed
        (a := quadCoeff t C H sigma) (b := b) (h := h)
        (u0 := u0) (by grind) n
      rw [herr, ← he0]
      have hpow_nn := pow_nonneg_rat hq0 n
      have hbound : (1 - h * b) ^ n * (e0 * e0 + 1)
          < tol := by
        have hpos : (0:Rat) < e0 * e0 + 1 := by
          have := sq_nonneg e0; grind
        rw [Rat.lt_div_iff hpos] at hn
        exact hn
      have h1 : e0 ≤ e0 * e0 + 1 := by
        have hsq := sq_nonneg (e0 - 1)
        have hsq2 := sq_nonneg e0
        grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hpow_nn
      grind
  · obtain ⟨n, hn⟩ := exists_nat_gt
      ((critWidth t C H - sigma) / d)
    refine ⟨n, ?_⟩
    intro m hm
    have hcast_m : (0:Rat) ≤ m := nat_cast_nonneg m
    have hcast_n : (n : Rat) ≤ m := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
      rw [hr]
      have hcast : (((n + r : Nat)) : Rat)
          = (n : Rat) + r := by simp
      rw [hcast]
      have hnn := nat_cast_nonneg r
      grind
    have hcrit_pos : 0 < critWidth t C H := by
      unfold critWidth
      exact div_pos_of_pos_of_pos
        (Rat.mul_pos hH (by grind)) (by grind)
    have hcross : critWidth t C H < sigma + m * d := by
      have h1 : (critWidth t C H - sigma) / d < m := by
        grind
      rw [Rat.div_lt_iff hd] at h1
      grind
    have hcoeff_pos : 0 < quadCoeff t C H (sigma + m * d) := by
      have hcrit_coeff : quadCoeff t C H
            (critWidth t C H) = 0 := by
        unfold quadCoeff critWidth hes
        have hne1 : C + t ≠ 0 := by grind
        have hne2 : H + H * (-t) / (C + t) ≠ 0 := by
          rw [show H + H * (-t) / (C + t)
              = H * C / (C + t) by grind]
          have hpos : 0 < H * C / (C + t) :=
            div_pos_of_pos_of_pos (Rat.mul_pos hH hC)
              (by grind)
          grind
        grind
      have hmono : quadCoeff t C H (critWidth t C H)
          < quadCoeff t C H (sigma + m * d) :=
        quadCoeff_strictMono_sigma hC hH
          (by grind) hcross
      grind
    exact ⟨hcross, hcoeff_pos,
      (orderSq_eq_zero_iff hb).mpr (by grind)⟩

theorem pow_mul_self (q : Rat) (n : Nat) :
    (q * q) ^ n = q ^ n * q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e1 : (q * q) ^ (k + 1)
        = (q * q) ^ k * (q * q) := by grind
    have e2 : q ^ (k + 1) = q ^ k * q := by grind
    rw [e1, e2, ih]
    grind

theorem accumulation_exact
    {a b h u0 : Rat} (hb : 0 < b) (ha : a < 0)
    (hq : (1 - h * b) * (1 - h * b) ≠ 1) :
    (∀ n : Nat, errSum (1 - h * b) (u0 - (-a / b)) n
      = (u0 - (-a / b)) * (1 - (1 - h * b) ^ n)
        / (1 - (1 - h * b)))
    ∧ (∀ n : Nat, gapSum a b h u0 n
      = (b / 4) * (u0 - (-a / b)) * (u0 - (-a / b))
        * (1 - ((1 - h * b) * (1 - h * b)) ^ n)
        / (1 - (1 - h * b) * (1 - h * b)))
    ∧ (∀ n : Nat, relaxIter a b h u0 n - u0
      = ((1 - h * b) ^ n - 1) * (u0 - (-a / b))) := by
  refine ⟨fun n => errSum_closed (by grind) n, ?_,
    fun n => by
      rw [relax_closed (by grind) n]; grind⟩
  intro n
  induction n with
  | zero => unfold gapSum; grind
  | succ k ih =>
    unfold gapSum
    rw [ih]
    have hgap : freeEnergy a b (relaxIter a b h u0 k)
        - minEnergy a b
        = b / 4 * ((1 - h * b) ^ k * (u0 - (-a / b)))
          * ((1 - h * b) ^ k * (u0 - (-a / b))) := by
      rw [freeEnergy_gap_ordered hb ha]
      rw [orderSq_of_neg ha]
      have herr := relax_error_closed (a := a) (b := b)
        (h := h) (u0 := u0) (by grind) k
      have e : relaxIter a b h u0 k - (-a / b)
          = (1 - h * b) ^ k * (u0 - (-a / b)) := herr
      grind
    rw [hgap]
    have hpow : ((1 - h * b) * (1 - h * b)) ^ (k + 1)
        = ((1 - h * b) * (1 - h * b)) ^ k
          * ((1 - h * b) * (1 - h * b)) := by grind
    rw [hpow]
    have hpow2 : ((1 - h * b) * (1 - h * b)) ^ k
        = (1 - h * b) ^ k * (1 - h * b) ^ k :=
      pow_mul_self (1 - h * b) k
    have hne : (1 : Rat) - (1 - h * b) * (1 - h * b)
        ≠ 0 := by grind
    grind

end

end LeanPool.LandauOrderInterface
