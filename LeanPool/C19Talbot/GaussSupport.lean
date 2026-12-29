/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.Rational
public import Mathlib.Data.ZMod.Units

/-! # Autocorrelation of the finite quadratic phase -/

@[expose] public section

open Complex ComplexConjugate

namespace C19Talbot
noncomputable section

private theorem addChar_conj {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by rw [ZMod.stdAddChar_apply]; simp
  have hc : ZMod.stdAddChar x * conj (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hn, one_pow, ofReal_one]
  have hv : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) (hc.trans hv.symm)

private theorem addChar_orthogonality {q : ℕ} [NeZero q] (t : ZMod q) :
    ∑ i : ZMod q, ZMod.stdAddChar (t*i) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- The unnormalized coefficient is the additive character of a single
quadratic polynomial summed over all residues. -/
def rawGauss (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) : ℂ :=
  ∑ s : ZMod q, ZMod.stdAddChar ((p : ZMod q)*s^2 - r*s)

theorem gaussWeight_eq_raw (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) :
    gaussWeight p q r = (q : ℂ)⁻¹ * rawGauss p q r := by
  rw [gaussWeight_sum, rawGauss]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [chirp, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private def differencePair (α : Type*) [AddGroup α] : α × α ≃ α × α where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The only terms that survive the squared Gauss sum come from the kernel
of multiplication by twice the numerator. This includes nonreduced fractions. -/
theorem rawGauss_autocorrelation (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) :
    rawGauss p q r * conj (rawGauss p q r) =
      ∑ d : ZMod q, ZMod.stdAddChar ((p : ZMod q)*d^2 - r*d) *
        (if (2 : ZMod q)*(p : ZMod q)*d = 0 then (q : ℂ) else 0) := by
  classical
  let f (s : ZMod q) := (p : ZMod q)*s^2 - r*s
  let F (x : ZMod q × ZMod q) :=
    ZMod.stdAddChar (f x.1) * ZMod.stdAddChar (-f x.2)
  have hreindex : (∑ x, F x) = ∑ x, F (differencePair (ZMod q) x) := by
    exact ((differencePair (ZMod q)).sum_comp F).symm
  calc
    _ = ∑ x, F x := by
      rw [rawGauss, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum, addChar_conj]
      rfl
    _ = ∑ x, F (differencePair (ZMod q) x) := hreindex
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      rw [← addChar_orthogonality, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      change ZMod.stdAddChar (f (d+s)) * ZMod.stdAddChar (-f s) = _
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      dsimp [f]
      ring

/-- The real squared magnitude follows by normalizing the autocorrelation. -/
theorem gaussWeight_normSq_cast (p : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) :
    (normSq (gaussWeight p q r) : ℂ) =
      ((q : ℂ)^2)⁻¹ *
        ∑ d : ZMod q, ZMod.stdAddChar ((p : ZMod q)*d^2 - r*d) *
          (if (2 : ZMod q)*(p : ZMod q)*d = 0 then (q : ℂ) else 0) := by
  rw [← Complex.mul_conj, gaussWeight_eq_raw, map_mul, map_inv₀]
  simp only [Complex.conj_natCast]
  rw [show ∀ a b : ℂ, a⁻¹ * b * (a⁻¹ * conj b) = (a^2)⁻¹ * (b * conj b) by
    intro a b; rw [← inv_pow]; ring, rawGauss_autocorrelation]

private theorem reduced_kernel {p : ℤ} {q : ℕ}
    (hp : IsCoprime p (q : ℤ)) (d : ZMod q) :
    (2 : ZMod q)*(p : ZMod q)*d = 0 ↔ 2*d = 0 := by
  have hu := (ZMod.isUnit_intCast_iff_isCoprime p q).2 hp.symm
  rw [show (2 : ZMod q)*(p : ZMod q)*d = (p : ZMod q)*(2*d) by ring,
    ← mul_zero (p : ZMod q), hu.mul_right_inj, mul_zero]

/-- At reduced odd denominator, each translated copy has squared modulus
the reciprocal of the denominator. -/
theorem gaussWeight_odd_normSq {p : ℤ} {q : ℕ} [NeZero q]
    (hp : IsCoprime p (q : ℤ)) (hq : Odd q) (r : ZMod q) :
    normSq (gaussWeight p q r) = (q : ℝ)⁻¹ := by
  have hu : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 hq.coprime_two_left
  have hz (d : ZMod q) : (2 : ZMod q)*d = 0 ↔ d = 0 := by
    rw [← mul_zero (2 : ZMod q), hu.mul_right_inj, mul_zero]
  apply Complex.ofReal_injective
  rw [gaussWeight_normSq_cast]
  simp_rw [reduced_kernel hp, hz, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  push_cast
  simp
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

private theorem halfResidue_val (k : ℕ) [NeZero (2 * k)] :
    (k : ZMod (2 * k)).val = k :=
  ZMod.val_natCast_of_lt (by have := NeZero.ne (2 * k); omega)

private theorem two_kernel_even (k : ℕ) [NeZero (2 * k)] (d : ZMod (2 * k)) :
    (2 : ZMod (2 * k))*d = 0 ↔ d = 0 ∨ d = (k : ZMod (2 * k)) := by
  rw [(show (2 : ZMod (2 * k))*d = d+d by ring), ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_iff]
  have hv : d = (k : ZMod (2 * k)) ↔ d.val = k := by
    rw [← (ZMod.val_injective (2 * k)).eq_iff, halfResidue_val]
  exact or_congr Iff.rfl ((show 2 * d.val = 2 * k ↔ d.val = k by omega).trans hv.symm)

private theorem halfResidue_phase (p : ℤ) (k : ℕ) [NeZero (2 * k)]
    (r : ZMod (2 * k)) :
    ZMod.stdAddChar ((p : ZMod (2 * k))*(k : ZMod (2 * k))^2 - r*(k : ZMod (2 * k))) =
      C19Wigner.unitPhase (Real.pi * (((p * (k : ℤ) - r.val : ℤ)) : ℝ)) := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := NeZero.ne (2 * k); omega)
  rw [show (p : ZMod (2 * k))*(k : ZMod (2 * k))^2 - r*(k : ZMod (2 * k)) =
    ((p * (k : ℤ)^2 - (r.val : ℤ)*k : ℤ) : ZMod (2 * k)) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
  unfold C19Wigner.unitPhase
  push_cast
  congr 1
  field_simp

private theorem halfTurn (m : ℤ) :
    C19Wigner.unitPhase (Real.pi * (m : ℝ)) = if m % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · rw [show Real.pi * (m : ℝ) = 0 + 2*Real.pi*((m/2 : ℤ) : ℝ) by
        have hm : m = 2*(m/2) := by omega
        conv_lhs => rw [hm]
        push_cast; ring,
      unitPhase_int_period]
    simp [C19Wigner.unitPhase]
  · rw [show Real.pi * (m : ℝ) = Real.pi + 2*Real.pi*((m/2 : ℤ) : ℝ) by
        have hm : m = 2*(m/2)+1 := by omega
        conv_lhs => rw [hm]
        push_cast; ring,
      unitPhase_int_period]
    unfold C19Wigner.unitPhase
    rw [mul_comm, Complex.exp_pi_mul_I]

private theorem numerator_odd {p : ℤ} {k : ℕ} (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) :
    p % 2 = 1 := by
  obtain ⟨a, b, h⟩ := hp
  by_contra hn
  have hh : p = 2*(p/2) := by omega
  rw [hh] at h
  push_cast at h
  have he : (2 : ℤ) * (a*(p/2) + b*k) = 1 := by linarith only [h,
    show a*(2*(p/2)) + b*((2 : ℤ)*k) = 2*(a*(p/2) + b*k) by ring]
  omega

private theorem halfTurn_parity {p : ℤ} {k : ℕ} (hp : p % 2 = 1) (r : ℕ) :
    (p*(k : ℤ)-(r : ℤ)) % 2 = 0 ↔ r % 2 = k % 2 := by
  rw [Int.sub_emod, Int.mul_emod, hp]
  simp only [one_mul, Int.emod_emod]
  omega

/-- At reduced even denominator, half of the residues cancel. The survivor
parity is the parity of half the denominator, including odd half-denominators. -/
theorem gaussWeight_even_normSq {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) (r : ZMod (2 * k)) :
    normSq (gaussWeight p (2 * k) r) =
      if r.val % 2 = k % 2 then 2 / ((2 * k : ℕ) : ℝ) else 0 := by
  classical
  let z : ZMod (2 * k) := k
  have hz : z ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    change (k : ZMod (2 * k)).val = (0 : ZMod (2 * k)).val at hv
    rw [halfResidue_val, ZMod.val_zero] at hv
    have := NeZero.ne (2 * k)
    omega
  let f (d : ZMod (2 * k)) := ZMod.stdAddChar ((p : ZMod (2 * k))*d^2 - r*d)
  have hsplit (d : ZMod (2 * k)) :
      f d * (if d = 0 ∨ d = z then ((2 * k : ℕ) : ℂ) else 0) =
        (if d = 0 then f 0 * ((2 * k : ℕ) : ℂ) else 0) +
          (if d = z then f z * ((2 * k : ℕ) : ℂ) else 0) := by
    rcases eq_or_ne d 0 with rfl | h0
    · simp [Ne.symm hz]
    rcases eq_or_ne d z with rfl | h1
    · simp [hz]
    · simp [h0, h1]
  apply Complex.ofReal_injective
  rw [gaussWeight_normSq_cast]
  simp_rw [reduced_kernel hp, two_kernel_even]
  change _ * (∑ d : ZMod (2 * k), f d * (if d = 0 ∨ d = z then ((2 * k : ℕ) : ℂ) else 0)) = _
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f z = if r.val % 2 = k % 2 then 1 else -1 := by
    change ZMod.stdAddChar ((p : ZMod (2 * k))*(k : ZMod (2 * k))^2 - r*(k : ZMod (2 * k))) = _
    rw [halfResidue_phase, halfTurn]
    simp only [halfTurn_parity (numerator_odd hp)]
  rw [h0, h1]
  have hn : ((2 * k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (2 * k))
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- The support labels in a reduced even revival are explicitly enumerated
by the integers below half the denominator. -/
def evenSurvivors (k : ℕ) [NeZero (2 * k)] :
    Fin k ≃ {r : ZMod (2 * k) // r.val % 2 = k % 2} where
  toFun j := ⟨(2*j.val+k%2 : ℕ), by
    rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]
    omega⟩
  invFun r := ⟨r.1.val/2, by have := ZMod.val_lt r.1; omega⟩
  left_inv j := by
    apply Fin.ext
    change (↑(2*j.val+k%2 : ℕ) : ZMod (2 * k)).val / 2 = j.val
    rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]
    omega
  right_inv r := by
    apply Subtype.ext
    apply ZMod.val_injective (2 * k)
    have hb := r.2
    have hl := ZMod.val_lt r.1
    change (↑(2*(r.1.val/2)+k%2 : ℕ) : ZMod (2 * k)).val = r.1.val
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

/-- The parity rule as a nonvanishing criterion usable by translation sums. -/
theorem even_weight_ne_zero_iff {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) (r : ZMod (2 * k)) :
    gaussWeight p (2 * k) r ≠ 0 ↔ r.val % 2 = k % 2 := by
  have hn : normSq (gaussWeight p (2 * k) r) ≠ 0 ↔ gaussWeight p (2 * k) r ≠ 0 :=
    Complex.normSq_eq_zero.not
  rw [← hn, gaussWeight_even_normSq hp]
  have hq : 0 < (((2 * k : ℕ) : ℝ)) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2 * k))
  split_ifs with hh
  · exact iff_of_true (ne_of_gt (div_pos (by norm_num) hq)) hh
  · simp [hh]

/-- A reduced even denominator gives exactly half as many nonzero weights,
with the other half vanishing by cancellation. -/
theorem even_nonzero_weight_count {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) :
    Nat.card {r : ZMod (2 * k) // gaussWeight p (2 * k) r ≠ 0} = k := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (even_weight_ne_zero_iff hp)),
    ← Nat.card_congr (evenSurvivors k), Nat.card_fin]

end
end C19Talbot
