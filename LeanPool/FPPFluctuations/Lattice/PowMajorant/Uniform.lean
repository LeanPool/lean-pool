/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import all LeanPool.FPPFluctuations.Lattice.PowMajorant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The contact recurrence majorant with a cutoff uniform in the function
being bounded, as required in power.tex, lines 172–198. -/

public section

open Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

/-- The contact majorant cutoff depends only on the parameter schedules and
the common starting height of the recurrence. -/
theorem pow_contact_majorant_uniform
    (a C c : ℝ) (ha : 0 < a) (hC : 1 ≤ C) (hc : 0 < c)
    (b L : ℝ → ℝ) (R : ℝ → ℕ)
    (hsize : ∀ᶠ h : ℝ in atTop, 1 ≤ L h ∧ powDyadic (R h) ∧
      b h = (Real.log (2 + h)) ^ (-a) ∧
      Real.exp (b h * h) ≤ (R h : ℝ) ∧ (R h : ℝ) < 2 * Real.exp (b h * h))
    (hsep : Tendsto (fun h => L h ^ C / (Real.log (2 + C * R h)) ^ a) atTop (𝓝 0))
    (H₀ : ℝ) :
    ∃ H₁ : ℝ, ∀ J : ℝ → ℝ≥0∞, MonotoneOn J (Set.Ici 1) →
      (∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ h : ℝ, 1 ≤ h → J h ≤ ENNReal.ofReal (A * h ^ d)) →
      (∀ h : ℝ, H₀ ≤ h →
        J h ≤ ENNReal.ofReal (Real.exp (C * b h * h)) +
          ENNReal.ofReal (C * Real.exp (-(c * R h / L h ^ C))) *
            (ENNReal.ofReal ((R h : ℝ) ^ 3) + J (C * R h)) +
          ∑' j : ℕ, if R h ≤ 2 ^ j then
            ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ j))) *
              (ENNReal.ofReal (((2 : ℝ) ^ j) ^ 3) + J (C * (2 : ℝ) ^ j)) else 0) →
      ∀ h : ℝ, H₁ ≤ h → J h ≤ ENNReal.ofReal (2 * Real.exp ((C + 2) * h / (Real.log (2 + h)) ^ a))
      := by
  let D := C + 2
  let f (x : ℝ) := Real.exp (D * contactRate a x)
  have hD : 0 < D := by dsimp [D]; linarith
  have hC0 : 0 < C := by linarith
  have hfpos (x : ℝ) : 0 < f x := Real.exp_pos _
  have hf1 {x : ℝ} (hx : 0 ≤ x) : 1 ≤ f x :=
    Real.one_le_exp (mul_nonneg hD.le (contact_rate_nonneg hx))
  have hb := hsize.mono fun _ h => h.2.2.1
  have hR := contact_tendsto_radius (hsize.mono fun _ h => ⟨h.2.2.1, h.2.2.2.1⟩)
  have hRt : Tendsto R atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).1 hR
  -- A radius dominates its original height eventually. This lets a single cutoff
  -- apply both to the recurrence and to all arguments at which it uses J.
  have hRx : ∀ᶠ x : ℝ in atTop, x ≤ (R x : ℝ) := by
    filter_upwards [contact_rpow_le_exp_rate a 1 1 zero_lt_one, hsize,
      eventually_ge_atTop (0 : ℝ)] with x he ⟨_, _, hbx, hRx, _⟩ hx
    have hbx' : b x * x = contactRate a x := by
      rw [hbx, Real.rpow_neg (contact_log_pos hx).le, contactRate, div_eq_mul_inv, mul_comm]
    rw [hbx'] at hRx
    simp only [Real.rpow_one, one_mul] at he
    exact he.trans hRx
  have hCr : Tendsto (fun r : ℝ => C * r) atTop atTop := tendsto_id.const_mul_atTop hC0
  have hcubic : ∀ᶠ r : ℝ in atTop, r ^ (3 : ℕ) ≤ f (C * r) := by
    filter_upwards [hCr.eventually (contact_rpow_le_exp_rate a 3 D hD),
      eventually_ge_atTop (0 : ℝ)] with r hr hr0
    have hrC : r ≤ C * r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hr0
    have hr' : (C * r) ^ (3 : ℕ) ≤ f (C * r) := by
      simpa only [Real.rpow_ofNat] using hr
    exact (pow_le_pow_left₀ hr0 hrC _).trans hr'
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hcubic.and (contact_far_exponent a C c D ha hC hc))
  have hfirst := contact_eventually_div_le a C b hb
  have hnear := contact_near_coefficient a C c D hC hc hD L R hR
    (hsize.mono fun _ h => h.1) hsep
  have hfar := hRt.eventually (contact_far_bound C c hC0.le hc)
  obtain ⟨H, hH⟩ := eventually_atTop.1
    ((eventually_ge_atTop H₀).and (hRx.and ((hR.eventually_ge_atTop T).and
      (hfirst.and (hnear.and (hfar.and (eventually_ge_atTop (1 : ℝ))))))))
  have hH1 : 1 ≤ H := (hH H le_rfl).2.2.2.2.2.2
  refine ⟨H, ?_⟩
  intro J hmono hpoly hrec
  -- The preliminary estimate bounds the ratios on this same cutoff.
  let ratios := (fun x => (J x).toReal / f x) '' Set.Ici H
  let M := sSup ratios
  have hbdd : BddAbove ratios := contact_bdd_ratios J hmono hpoly a D H hD hH1
  have hmem {x : ℝ} (hx : H ≤ x) : (J x).toReal / f x ∈ ratios := ⟨x, hx, rfl⟩
  have hM : 0 ≤ M := (div_nonneg ENNReal.toReal_nonneg (hfpos H).le).trans
    (le_csSup hbdd (hmem (x := H) le_rfl))
  have hfinite {x : ℝ} (hx : H ≤ x) : J x ≠ ⊤ := by
    obtain ⟨A, d, _, _, hbound⟩ := hpoly
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound x (hH1.trans hx))
  have hmajor {x : ℝ} (hx : H ≤ x) : J x ≤ ENNReal.ofReal (M * f x) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (hfinite hx) (by positivity)).2
    exact (div_le_iff₀ (hfpos x)).1 (le_csSup hbdd (hmem hx))
  -- Each error costs at most (1 + M) / 4, including its cubic term.
  have hcontract (x : ℝ) (hx : H ≤ x) : J x ≤ ENNReal.ofReal ((1 + M / 2) * f x) := by
    obtain ⟨hx₀, hRx, hRT, hfirstx, hnearx, hfarx, hx1⟩ := hH x hx
    have harg {r : ℝ} (hr : (R x : ℝ) ≤ r) : H ≤ C * r := by
      have hr0 : 0 ≤ r := (Nat.cast_nonneg (R x)).trans hr
      have hrC : r ≤ C * r := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hr0
      exact hx.trans (hRx.trans (hr.trans hrC))
    have hratio {r v : ℝ} (hr : (R x : ℝ) ≤ r) (hv : 0 ≤ v) :
        ENNReal.ofReal v * (ENNReal.ofReal (r ^ 3) + J (C * r)) ≤
          ENNReal.ofReal (v * f (C * r)) * ENNReal.ofReal (1 + M) :=
      contact_weighted_sum_le hv
        (hfpos _).le hM (hT r (hRT.trans hr)).1 (hmajor (harg hr))
    have hnear' : ENNReal.ofReal (C * Real.exp (-(c * R x / L x ^ C))) *
        (ENNReal.ofReal ((R x : ℝ) ^ 3) + J (C * R x)) ≤
          ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 + M) := by
      apply (hratio (r := (R x : ℝ)) le_rfl
        (mul_nonneg hC0.le (Real.exp_nonneg _))).trans
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hnearx) _
    have hfar' : (∑' j : ℕ, if R x ≤ 2 ^ j then
        ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ j))) *
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ 3) + J (C * (2 : ℝ) ^ j)) else 0) ≤
            ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 + M) := by
      calc
        _ ≤ ∑' j : ℕ, (if R x ≤ 2 ^ j then
            ENNReal.ofReal (C * Real.exp (-(c / 2 * (2 : ℝ) ^ j))) else 0) *
              ENNReal.ofReal (1 + M) := by
          apply tsum_le_tsum
          intro j
          dsimp only
          split_ifs with hj
          · have hj' : (R x : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hj
            apply (hratio hj' (mul_nonneg hC0.le (Real.exp_nonneg _))).trans
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (contact_far_weight_le hC0.le (hT _ (hRT.trans hj')).2)) _
          · rw [zero_mul]
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul_left hfarx _
    have hfx : 1 ≤ f x := hf1 (by linarith)
    have hquarter : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hMp : 0 ≤ 1 + M := by linarith only [hM]
    calc
      J x ≤ ENNReal.ofReal (f x / 2) +
          ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 + M) +
          ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 + M) :=
        (hrec x hx₀).trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hfirstx) hnear') hfar')
      _ = ENNReal.ofReal (f x / 2 + (1 / 4) * (1 + M) + (1 / 4) * (1 + M)) := by
        rw [← ENNReal.ofReal_mul hquarter,
          ← ENNReal.ofReal_add (div_nonneg (hfpos x).le (by norm_num)) (mul_nonneg hquarter hMp),
          ← ENNReal.ofReal_add
            (add_nonneg (div_nonneg (hfpos x).le (by norm_num)) (mul_nonneg hquarter hMp))
            (mul_nonneg hquarter hMp)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hprod := mul_le_mul_of_nonneg_left hfx (show 0 ≤ (1 + M) / 2 by positivity)
        linarith only [hprod]
  have hsup : M ≤ 1 + M / 2 := by
    apply csSup_le ⟨_, hmem (x := H) le_rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : H ≤ x := hx
    have ht : 0 ≤ (1 + M / 2) * f x := by positivity
    exact (div_le_iff₀ (hfpos x)).2
      ((ENNReal.le_ofReal_iff_toReal_le (hfinite hx') ht).1 (hcontract x hx'))
  have hM2 : M ≤ 2 := by linarith only [hsup]
  intro x hx
  refine (hmajor hx).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hfx : f x = Real.exp ((C + 2) * x / Real.log (2 + x) ^ a) := by
    unfold f contactRate D
    rw [mul_div_assoc]
  rw [← hfx]
  exact mul_le_mul_of_nonneg_right hM2 (hfpos x).le

end FPPLattice
