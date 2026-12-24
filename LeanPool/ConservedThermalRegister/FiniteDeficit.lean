/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ChargeEntropy
public import LeanPool.ConservedThermalRegister.ResidueLaw

/-! # Quantitative finite-volume C200 entropy loss from actual one-site laws -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial

/-- Relative entropy in nats of the actual N-site charge law to its uniform reference. -/
noncomputable def deficit (n : ℕ) (q : ℤ → ℝ) : ℝ :=
  n * Real.log 2 + ∑ g, registerLaw n q g * Real.log (registerLaw n q g)

/-- Infinitely supported digits enter only through their actual characteristic function. -/
theorem mean_from_energy {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1) (c : ℝ)
    (floor : ∀ t, Real.exp (-c * torDist t ^ 2) ≤ ‖infiniteMean q t‖)
    (p : Polynomial ℤ) (n : ℕ) :
    Real.exp (-c * coreEnergy p n) ≤ ‖∑ g : U3.G n, (registerLaw n q g : ℂ) * groupChar p.coeff g‖
      := by
  rw [register_character_product n h norm, norm_prod, coreEnergy, ← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro _ _; positivity
  · intro _ _; exact floor _

/-- At arbitrarily large actual register lengths, the loss against uniform is at least
sqrt(N)/9 nats. A positive limiting rate still needs the block-boundary inequality.
No localization, large-deviation event, Haar joint moment, or actual-law independence
of the canonical bits is an input to this theorem. -/
theorem arbitrary_large_finite_deficit {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1)
    {c : ℝ} (hc : 0 ≤ c) (floor : ∀ t, Real.exp (-c * torDist t ^ 2) ≤ ‖infiniteMean q t‖)
    (minimum : ℕ) : ∃ N : ℕ, minimum ≤ N ∧ 0 < N ∧ Real.sqrt N ≤ 9 * deficit N q := by
  let δ : ℝ := 1 / (4 * (c + 1))
  have pd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, L, p, ge, pN, _, _, one, _, localEnergy⟩ := exists_low_energy_pulse pd minimum
  refine ⟨N, ge, pN, ?_⟩
  have lp : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have bud := native_entropy_budget (registerLaw N q) (iidCharge_nonneg _ (period_nonneg h))
    (registerLaw_one N h norm) p one
  let S := fun i : Fin N => ‖∑ g : U3.G N, (registerLaw N q g : ℂ) * groupChar (X ^ i.rev.val *
    p).coeff g‖ ^ 2
  have dc : c * δ ≤ 1 / 4 := by
    dsimp [δ]; rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (c + 1))]; linarith
  have lower (i : Fin N) : Real.exp (-(Real.log (N : ℝ)) / 2) ≤ S i := by
    have m := mean_from_energy h norm c floor (X ^ i.rev.val * p) N
    have en := localEnergy i.rev.val i.rev.isLt.le
    have ub := mul_le_mul_of_nonneg_left en hc
    have ub' := mul_le_mul_of_nonneg_right dc lp
    have ex : Real.exp (-(Real.log (N : ℝ)) / 2) ≤ (Real.exp (-c * coreEnergy (X ^ i.rev.val * p)
      N)) ^ 2 := by
      rw [sq, ←Real.exp_add, Real.exp_le_exp]; linarith
    exact ex.trans (pow_le_pow_left₀ (Real.exp_pos _).le m 2)
  have ss := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin N) _ => lower i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ss
  have x : (N : ℝ) > 0 := by exact_mod_cast pN
  have ident : (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
    calc
      _ = Real.exp (Real.log (N : ℝ)) * Real.exp (-Real.log (N : ℝ) / 2) := by rw [Real.exp_log x]
      _ = Real.sqrt (N : ℝ) := by
        rw [←Real.exp_add, show Real.log (N : ℝ) + -Real.log (N : ℝ) / 2 = Real.log (N : ℝ) / 2 by
        ring, Real.exp_half, Real.exp_log x]
  rw [ident] at ss
  exact ss.trans bud

/-- Any fixed logarithmic terminal cost is strictly paid at a sufficiently large block length. -/
theorem pays_logarithmic_cost {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1)
    {c : ℝ} (hc : 0 ≤ c) (floor : ∀ t, Real.exp (-c * torDist t ^ 2) ≤ ‖infiniteMean q t‖)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (minimum : ℕ) :
    ∃ N : ℕ, minimum ≤ N ∧ 0 < N ∧ A * Real.log N + B < deficit N q := by
  let K := 100 * (A + B + 1)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp K)
  obtain ⟨N, large, pos, bd⟩ := arbitrary_large_finite_deficit h norm hc floor (max minimum m)
  have ho : Real.exp K < (N : ℝ) := lt_of_lt_of_le hm (by
    exact_mod_cast (le_trans (le_max_right _ _) large))
  have hN : (0 : ℝ) < N := by exact_mod_cast pos
  have L : K < Real.log N := by rw [← Real.exp_lt_exp, Real.exp_log hN]; exact ho
  have pL : 0 ≤ Real.log (N : ℝ) / 2 := by dsimp [K] at L; linarith
  have qd := Real.quadratic_le_exp_of_nonneg pL
  rw [Real.exp_half, Real.exp_log hN] at qd
  refine ⟨N, le_trans (le_max_left _ _) large, pos, ?_⟩
  dsimp [K] at L
  nlinarith [mul_pos (sub_pos.mpr L) (show 0 < Real.log (N : ℝ) by
    linarith), mul_nonneg hB (show 0 ≤ Real.log (N : ℝ) - 1 by linarith)]
end C200.Entropy.Pulse
