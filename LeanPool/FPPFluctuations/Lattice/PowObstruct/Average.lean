/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore.Huber
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Costs
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Summation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The averaged terminal correction and endpoint payments (power.tex, lines 542–565). -/

public section

open MeasureTheory
open scoped BigOperators

namespace FPPLattice

/-- Average the Taylor correction over the consecutive pin centers by summation by parts. -/
theorem pow_obstruct_terminal_sum_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F G : ℤ → Ω → ℝ} {W : Ω → ℝ}
    (hF : ∀ a, Integrable (F a) P) (hG : ∀ a, Integrable (G a) P)
    (hW : Integrable W P) {H d : ℝ} (hH : 0 ≤ H)
    (b : ℤ) (m R : ℕ)
    (hmono : ∀ᵐ ω ∂P, Monotone fun a => F a ω - G a ω)
    (hshift : ∀ᵐ ω ∂P, ∀ a : ℤ, |F (a - (m : ℤ)) ω - F a ω| ≤ d)
    (hdom : ∀ᵐ ω ∂P, 0 ≤ W ω ∧ ∀ a : ℤ, b - m ≤ a → a < b + R → |F a ω| ≤ W ω) :
    (∑ q ∈ Finset.range R,
        ((∫ ω, powHuber H (F (b + (q : ℤ) - m) ω - G (b + q) ω) ∂P) -
         (∫ ω, powHuber H (F (b + (q : ℤ)) ω - G (b + q) ω) ∂P))) ≤
      6 * H * m * (∫ ω, W ω ∂P) + (R : ℝ) * (d ^ 2 / 2) := by
  let D (q : ℕ) (ω : Ω) := F (b + (q : ℤ)) ω - G (b + q) ω
  let Z (q : ℕ) (ω : Ω) := F (b + (q : ℤ) - m) ω - F (b + (q : ℤ)) ω
  let A (q : ℕ) (ω : Ω) := powHuber H (F (b + (q : ℤ) - m) ω - G (b + q) ω)
  let B (q : ℕ) (ω : Ω) := powHuber H (D q ω)
  have hAi (q : ℕ) : Integrable (A q) P :=
    pow_obstruct_huber_integrable ((hF _).sub (hG _)) hH
  have hBi (q : ℕ) : Integrable (B q) P :=
    pow_obstruct_huber_integrable ((hF _).sub (hG _)) hH
  change (∑ q ∈ Finset.range R, ((∫ ω, A q ω ∂P) - ∫ ω, B q ω ∂P)) ≤ _
  simp_rw [← integral_sub (hAi _) (hBi _)]
  change (∑ q ∈ Finset.range R, ∫ ω, (A q - B q) ω ∂P) ≤ _
  rw [← integral_finsetSum _ (fun q _ => (hAi q).sub (hBi q))]
  have hi := (hW.const_mul (6 * H * (m : ℝ))).add (integrable_const ((R : ℝ) * (d ^ 2 / 2)))
  calc
    _ ≤ ∫ ω, (6 * H * (m : ℝ)) * W ω + (R : ℝ) * (d ^ 2 / 2) ∂P := by
      apply integral_mono_ae (integrable_finsetSum _ (fun q _ => (hAi q).sub (hBi q))) hi
      filter_upwards [hmono, hshift, hdom] with ω hmono hshift hdom
      let g q := powClippedSlope H (D q ω)
      have hg : Monotone g := (pow_obstruct_clipped_mono H).comp
        (hmono.comp fun x y hxy => by
          exact add_le_add_right (show (x : ℤ) ≤ y by exact_mod_cast hxy) b)
      have hp (s : ℕ) (hs : s ≤ R) :
          |∑ q ∈ Finset.range s, Z q ω| ≤ 2 * m * W ω :=
        pow_obstruct_abs_sum_shift_le (fun a => F a ω) b m s (W ω)
          (fun a ha hb => hdom.2 a ha (hb.trans_le (add_le_add_right (show (s : ℤ) ≤
            R by exact_mod_cast hs) b)))
      have hab := pow_obstruct_abs_sum_mul_le (r := R)
        (mul_nonneg (by positivity) hdom.1 : 0 ≤ 2 * (m : ℝ) * W ω)
        hg (fun q => pow_obstruct_clipped_abs_le hH _) hp
      have ht (q : ℕ) : A q ω - B q ω ≤ g q * Z q ω + d ^ 2 / 2 := by
        have h := pow_huber_add_le H (D q ω) (Z q ω) hH
        have he : D q ω + Z q ω = F (b + (q : ℤ) - m) ω - G (b + q) ω := by
          dsimp [D, Z]
          ring
        rw [he] at h
        have hz : |Z q ω| ≤ d := hshift (b + q)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
        rw [sq_abs] at hsq
        change A q ω - B q ω ≤ g q * Z q ω + (Z q ω) ^ 2 / 2 at h
        linarith only [h, hsq]
      change (∑ q ∈ Finset.range R, (A q ω - B q ω)) ≤
        6 * H * (m : ℝ) * W ω + (R : ℝ) * (d ^ 2 / 2)
      refine (Finset.sum_le_sum (fun q _ => ht q)).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h := (le_abs_self _).trans hab
      convert add_le_add_right h ((R : ℝ) * (d ^ 2 / 2)) using 1 <;> ring
    _ = _ := by
      rw [integral_add (hW.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]

theorem pow_obstruct_huber_mean_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X W : Ω → ℝ} (hX : Integrable X P) (hW : Integrable W P)
    {H : ℝ} (hH : 0 ≤ H) (hdom : ∀ᵐ ω ∂P, |X ω| ≤ W ω) :
    |∫ ω, powHuber H (X ω) ∂P| ≤ H * ∫ ω, W ω ∂P := by
  have hi := pow_obstruct_huber_integrable hX hH
  rw [← integral_const_mul]
  refine ((by simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := P) (f := fun ω => powHuber H (X ω)))) :
    |∫ ω, powHuber H (X ω) ∂P| ≤ ∫ ω, |powHuber H (X ω)| ∂P).trans ?_
  apply integral_mono_ae hi.abs (hW.const_mul H)
  filter_upwards [hdom] with ω hω
  exact (pow_obstruct_huber_abs_le hH _).trans (mul_le_mul_of_nonneg_left hω hH)

/-- Telescope the gains after adding the bound for each terminal correction. -/
theorem pow_obstruct_telescope_le (N R : ℕ) (A B : ℕ → ℕ → ℝ) (c E Q : ℝ)
    (hGain : ∀ r < N, ∀ q < R, A r q + c ≤ B r q)
    (hShift : ∀ r < N, (∑ q ∈ Finset.range R, (B r q - A (r + 1) q)) ≤ E)
    (hEnd : ∀ q < R, A N q - A 0 q ≤ Q) :
    (N : ℝ) * (R : ℝ) * c ≤ (N : ℝ) * E + (R : ℝ) * Q := by
  let T r := ∑ q ∈ Finset.range R, A r q
  have hrow (r : ℕ) (hr : r < N) : (R : ℝ) * c - E ≤ T (r + 1) - T r := by
    have hg := Finset.sum_le_sum (s := Finset.range R)
      (fun q hq => hGain r hr q (Finset.mem_range.mp hq))
    have hs := hShift r hr
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hg
    rw [Finset.sum_sub_distrib] at hs
    dsimp [T]
    linarith only [hg, hs]
  have hs := Finset.sum_le_sum (s := Finset.range N)
    (fun r hr => hrow r (Finset.mem_range.mp hr))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub] at hs
  have h := Finset.sum_le_sum (s := Finset.range R)
    (fun q hq => hEnd q (Finset.mem_range.mp hq))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  change T N - T 0 ≤ _ at h
  linarith only [hs, h, show (N : ℝ) * ((R : ℝ) * c - E) = N * R * c - N * E by ring]

end FPPLattice
