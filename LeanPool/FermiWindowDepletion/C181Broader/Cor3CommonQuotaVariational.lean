/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fixed absolute quota: the variational and equal-field parts of C181 Corollary 3.
These statements do not assume or conclude the native count asymptotics.
-/
@[expose] public section
noncomputable section
open Set

namespace C181Broader

/-- All nonnegative-field values of the depletion objective at one absolute quota. -/
def commonQuotaValues (P : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  (fun u ↦ P u - u * x) '' Ici 0

/-- If the original pressure is continuous up to a finite saturation field,
the positive dual value at a nonnegative quota is attained at a positive
finite field. The conclusion includes the zero quota. -/
theorem common_quota_positive_field_attained {P : ℝ → ℝ} {x I L : ℝ}
    (hx : 0 ≤ x) (hI : 0 < I) (hL : 0 < L) (h0 : P 0 = 0)
    (hcont : ContinuousOn P (Icc 0 L))
    (hsat : ∀ u ≥ L, P u = P L)
    (hdual : IsLUB (commonQuotaValues P x) I) :
    ∃ u ∈ Ioc 0 L, I = P u-u * x := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hL.le)
    (hcont.sub ((continuous_id.mul continuous_const).continuousOn :
      ContinuousOn (fun u : ℝ ↦ u * x) (Icc 0 L)))
  have hbest : ∀ v ≥ 0, P v-v * x ≤ P u-u * x := by
    intro v hv
    by_cases hvL : v ≤ L
    · exact hm ⟨hv, hvL⟩
    · calc
        P v-v * x ≤ P L-L * x := by
          rw [hsat v (le_of_not_ge hvL)]
          exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_of_not_ge hvL) hx) _
        _ ≤ P u-u * x := hm ⟨hL.le, le_rfl⟩
  have he : I = P u-u * x :=
    le_antisymm (hdual.2 (by rintro _ ⟨v, hv, rfl⟩; exact hbest v hv))
      (hdual.1 ⟨u, hu.1, rfl⟩)
  have hup : 0 < u := by
    by_contra! hn
    have hz : u = 0 := le_antisymm hn hu.1
    rw [hz, h0, zero_mul, sub_zero] at he
    exact hI.ne' he
  exact ⟨u, ⟨hup, hu.2⟩, he⟩

/-- Reusing the positive maximizing field of the original at the very same
absolute quota transfers strict pressure improvement to strict rate
improvement; no comparison of relative mean fractions is used. -/
theorem strict_common_quota_of_pressure {P Q : ℝ → ℝ} {x I J L : ℝ}
    (hx : 0 ≤ x) (hI : 0 < I) (hL : 0 < L) (h0 : P 0 = 0)
    (hcont : ContinuousOn P (Icc 0 L))
    (hsat : ∀ u ≥ L, P u = P L)
    (hdual : IsLUB (commonQuotaValues P x) I)
    (hdualQ : IsLUB (commonQuotaValues Q x) J)
    (hstrict : ∀ u ∈ Ioc (0 : ℝ) L, P u < Q u) : I < J := by
  obtain ⟨u, hu, he⟩ := common_quota_positive_field_attained hx hI hL h0 hcont hsat hdual
  calc
    I = P u-u * x := he
    _ < Q u-u * x := sub_lt_sub_right (hstrict u hu) _
    _ ≤ J := hdualQ.1 ⟨u, hu.1.le, rfl⟩

/-- The equal-field use of strict (21) and the half-body/half-field scaling
(22) imply strict pressure improvement. Here p,pminus are the pressures
of F,−F at u; psum is the pressure of F+(-F) at 2u; and psym is the pressure
of the central symmetral at u. The reflected pressure equality is explicit. -/
theorem strict_symmetral_pressure_of_root {d : ℕ} {p pminus psum psym : ℝ}
    (hp : 0 ≤ p) (hsum : 0 ≤ psum) (hreflect : pminus = p)
    (hscale : psym = ((1 / 2 : ℝ) ^ (d + 1)) * psum)
    (hroot : p ^ (((d : ℝ) + 1)⁻¹) + pminus ^ (((d : ℝ) + 1)⁻¹) < psum ^ (((d : ℝ) + 1)⁻¹)) :
    p < psym := by
  let r := ((d : ℝ) + 1)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hh : 0 < (1 / 2 : ℝ)^(d + 1) := by positivity
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have htwo : (((2 : ℝ)^(d + 1)) * p)^r = 2 * p^r := by
    rw [Real.mul_rpow (by positivity) hp, ← Real.rpow_natCast_mul (by positivity)]
    have he : ((d + 1 : ℕ) : ℝ) * r = 1 := by
      push_cast
      dsimp [r]
      field_simp
    rw [he, Real.rpow_one]
  have hprod : ((1 / 2 : ℝ)^(d + 1)) * (2 : ℝ)^(d + 1) = 1 := by
    rw [← mul_pow, show (1 / 2 : ℝ) * 2=1 by norm_num, one_pow]
  rw [hreflect] at hroot
  by_contra! hn
  have he : psum ≤ (2 : ℝ)^(d + 1) * p := by
    apply le_of_mul_le_mul_left _ hh
    calc
      ((1 / 2 : ℝ)^(d + 1)) * psum = psym := hscale.symm
      _ ≤ p := hn
      _ = ((1 / 2 : ℝ)^(d + 1)) * ((2 : ℝ)^(d + 1) * p) := by rw [← mul_assoc, hprod, one_mul]
  have hmono := Real.rpow_le_rpow hsum he hr
  rw [htwo] at hmono
  linarith only [hroot, hmono]

/-- The exact scalar Corollary 3 transfer from strict equal-field roots.
The arguments `Pminus u` and `Psum (2*u)` keep the reflected sea and the
doubled field separate. Actual pressure, reflection, scaling and dual
identification must be supplied by their native theorems. -/
theorem strict_common_quota_via_symmetral_root {d : ℕ}
    {P Pminus Psum Psym : ℝ → ℝ} {x I J L : ℝ}
    (hx : 0 ≤ x) (hI : 0 < I) (hL : 0 < L) (h0 : P 0 = 0)
    (hcont : ContinuousOn P (Icc 0 L)) (hsat : ∀ u ≥ L, P u = P L)
    (hdual : IsLUB (commonQuotaValues P x) I)
    (hdualSym : IsLUB (commonQuotaValues Psym x) J)
    (hnonneg : ∀ u ∈ Ioc (0 : ℝ) L, 0 ≤ P u ∧ 0 ≤ Psum (2 * u))
    (hreflection : ∀ u ∈ Ioc (0 : ℝ) L, Pminus u = P u)
    (hscaling : ∀ u ∈ Ioc (0 : ℝ) L, Psym u = ((1 / 2 : ℝ) ^ (d + 1)) * Psum (2 * u))
    (hroot : ∀ u ∈ Ioc (0 : ℝ) L, (P u) ^ (((d : ℝ) + 1)⁻¹) + (Pminus u) ^ (((d : ℝ) + 1)⁻¹) <
      (Psum (2 * u)) ^ (((d : ℝ) + 1)⁻¹)) : I < J := by
  apply strict_common_quota_of_pressure hx hI hL h0 hcont hsat hdual hdualSym
  intro u hu
  exact strict_symmetral_pressure_of_root (hnonneg u hu).1 (hnonneg u hu).2
    (hreflection u hu) (hscaling u hu) (hroot u hu)

end C181Broader
