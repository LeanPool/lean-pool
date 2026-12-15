/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The contact recurrence majorant of power.tex, lines 187–198 and 735–740,
and the supremum argument of corridors.tex, lines 497–520. -/

public section

open Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

private noncomputable def contactRate (a x : ℝ) : ℝ :=
  x / (Real.log (2 + x)) ^ a

private theorem contact_log_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.log (2 + x) :=
  Real.log_pos (by linarith)

private theorem contact_rate_nonneg {a x : ℝ} (hx : 0 ≤ x) : 0 ≤ contactRate a x :=
  div_nonneg hx (Real.rpow_nonneg (contact_log_pos hx).le _)

private theorem contact_sqrt_le_rate (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 / 2 : ℝ) / 2 ≤ contactRate a x := by
  have hadd : Tendsto (fun x : ℝ => 2 + x) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x ≤ 2 + x; linarith) tendsto_id
  have hlog := (isLittleO_log_rpow_rpow_atTop a
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hadd.eventually hlog, eventually_ge_atTop (2 : ℝ)] with x he hx
  have hx0 : 0 ≤ x := by linarith
  have he' : Real.log (2 + x) ^ a ≤ (2 + x) ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (contact_log_pos hx0).le a),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 2 + x) _), one_mul] using he
  have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx0]
  have hs : (2 + x) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := calc
    (2 + x) ^ (1 / 2 : ℝ) ≤ (4 * x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx0]
      norm_num [← Real.sqrt_eq_rpow]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (contact_log_pos hx0) _)).2
  calc
    _ ≤ (x ^ (1 / 2 : ℝ) / 2) * (2 * x ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (he'.trans hs) (by positivity)
    _ = (x ^ (1 / 2 : ℝ)) ^ 2 := by ring
    _ = x := hsq

private theorem contact_tendsto_rate (a : ℝ) : Tendsto (contactRate a) atTop atTop := by
  apply tendsto_atTop_mono' _ (contact_sqrt_le_rate a)
  exact (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).atTop_div_const
    (by norm_num)

private theorem contact_rpow_le_exp_rate (a d D : ℝ) (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop, x ^ d ≤ Real.exp (D * contactRate a x) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (2 * d) (D / 2)
    (div_pos hD (by norm_num))).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [ht.eventually_ge_atTop 1, contact_sqrt_le_rate a,
    eventually_gt_atTop (0 : ℝ)] with x he hs hx
  have hxpow : (x ^ (1 / 2 : ℝ)) ^ (2 * d) = x ^ d := by
    rw [← Real.rpow_mul hx.le]
    congr 1
    ring
  change 1 ≤ Real.exp (D / 2 * x ^ (1 / 2 : ℝ)) / (x ^ (1 / 2 : ℝ)) ^ (2 * d) at he
  rw [hxpow, le_div_iff₀ (Real.rpow_pos_of_pos hx d), one_mul] at he
  apply he.trans
  apply Real.exp_le_exp.mpr
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hs hD.le

private theorem contact_tendsto_log_pow (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log (2 + x) ^ a) atTop atTop := by
  exact (tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun x : ℝ => by change x ≤ 2 + x; linarith) tendsto_id))

private theorem contact_tendsto_radius {a : ℝ} {b : ℝ → ℝ} {R : ℝ → ℕ}
    (hsize : ∀ᶠ x : ℝ in atTop, b x = Real.log (2 + x) ^ (-a) ∧
      Real.exp (b x * x) ≤ (R x : ℝ)) :
    Tendsto (fun x => (R x : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Real.tendsto_exp_atTop.comp (contact_tendsto_rate a))
  filter_upwards [hsize, eventually_ge_atTop (0 : ℝ)] with x ⟨hb, hR⟩ hx
  change Real.exp (contactRate a x) ≤ (R x : ℝ)
  rw [contactRate, div_eq_mul_inv, mul_comm, ← Real.rpow_neg (contact_log_pos hx).le, ← hb]
  exact hR

private theorem contact_near_coefficient
    (a C c D : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (hD : 0 < D)
    (L : ℝ → ℝ) (R : ℝ → ℕ)
    (hR : Tendsto (fun x => (R x : ℝ)) atTop atTop)
    (hL : ∀ᶠ x in atTop, 1 ≤ L x)
    (hsep : Tendsto (fun x => L x ^ C / Real.log (2 + C * R x) ^ a) atTop (𝓝 0)) :
    ∀ᶠ x in atTop,
      C * Real.exp (-(c * R x / L x ^ C)) * Real.exp (D * contactRate a (C * R x)) ≤ 1 / 4 := by
  have hC0 : 0 < C := by linarith
  have hCR : Tendsto (fun x => C * (R x : ℝ)) atTop atTop :=
    hR.const_mul_atTop hC0
  have ht : Tendsto (fun x => -(D * contactRate a (C * R x))) atTop atBot := by
    simpa only [Function.comp_apply, neg_mul] using ((contact_tendsto_rate a).comp
      hCR).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hD)
  have hlim : Tendsto (fun x => C * Real.exp (-(D * contactRate a (C * R x)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul C
  have hε : 0 < c / (2 * D * C) := by positivity
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    hsep.eventually_lt_const hε, hL] with x hsmall hclose hl
  have hlpos : 0 < L x ^ C := Real.rpow_pos_of_pos (by linarith) _
  have hclose' : (2 * D * C) * (L x ^ C / Real.log (2 + C * R x) ^ a) ≤ c := by
    have hh := (lt_div_iff₀ (show 0 < 2 * D * C by positivity)).mp hclose
    simpa only [mul_comm] using hh.le
  have habs : 2 * (D * contactRate a (C * R x)) ≤ c * R x / L x ^ C := by
    apply (le_div_iff₀ hlpos).2
    have hm := mul_le_mul_of_nonneg_right hclose' (Nat.cast_nonneg (R x))
    calc
      _ = ((2 * D * C) * (L x ^ C / Real.log (2 + C * R x) ^ a)) * R x := by
        unfold contactRate
        ring
      _ ≤ _ := hm
  calc
    _ = C * Real.exp (-(c * R x / L x ^ C) + D * contactRate a (C * R x)) := by
      rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (-(D * contactRate a (C * R x))) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [habs])) hC0.le
    _ ≤ _ := hsmall.le

private theorem contact_far_exponent (a C c D : ℝ) (ha : 0 < a)
    (hC : 1 ≤ C) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, D * contactRate a (C * r) ≤ c / 2 * r := by
  have hC0 : 0 < C := by linarith
  have ht := (contact_tendsto_log_pow a ha).comp
    (tendsto_id.const_mul_atTop hC0)
  filter_upwards [ht.eventually_ge_atTop (2 * D * C / c), eventually_ge_atTop (0 : ℝ)]
    with r hl hr
  have hp : 0 < Real.log (2 + C * r) ^ a :=
    Real.rpow_pos_of_pos (contact_log_pos (by positivity)) _
  change 2 * D * C / c ≤ Real.log (2 + C * r) ^ a at hl
  have h := (div_le_iff₀ hc).1 hl
  have h' : D * C ≤ c / 2 * Real.log (2 + C * r) ^ a := by
    linarith only [h]
  have h'' := (div_le_iff₀ hp).2 h'
  unfold contactRate
  calc
    _ = (D * C / Real.log (2 + C * r) ^ a) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h'' hr


private theorem contact_dyadic_exp_le (c : ℝ) (hc : 0 < c) (R j : ℕ)
    (hj : R ≤ 2 ^ j) :
    Real.exp (-(c / 2 * (2 : ℝ) ^ j)) ≤
      Real.exp (-(c / 4 * (R : ℝ))) * Real.exp (-(c / 4) * (j : ℝ)) := by
  have hj' : (R : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hj
  have hj'' : (j : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast j.lt_two_pow_self.le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hj' (show 0 ≤ c / 4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hj'' (show 0 ≤ c / 4 by positivity)
  linarith only [h₁, h₂]

-- Split the exponential into a factor at the cutoff and a geometric sequence in j.
private theorem contact_far_sum_le (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (R : ℕ) :
    (∑' j : ℕ, if R ≤ 2 ^ j then
      ENNReal.ofReal (C * Real.exp (-(c / 2 * (2 : ℝ) ^ j))) else 0) ≤
        ENNReal.ofReal (C * Real.exp (-(c / 4 * (R : ℝ))) *
          ∑' j : ℕ, Real.exp (-(c / 4) * (j : ℝ))) := by
  let e (j : ℕ) : ℝ := Real.exp (-(c / 4) * (j : ℝ))
  let q := C * Real.exp (-(c / 4 * (R : ℝ)))
  have he (j : ℕ) : 0 ≤ e j := Real.exp_nonneg _
  have hq : 0 ≤ q := mul_nonneg hC (Real.exp_nonneg _)
  have hc' : -(c / 4) < 0 := by linarith
  have hs : Summable e := by
    simpa only [e, mul_comm (-(c / 4))] using Real.summable_exp_nat_mul_iff.mpr hc'
  change _ ≤ ENNReal.ofReal (q * ∑' j, e j)
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal q * ENNReal.ofReal (e j) := by
      apply tsum_le_tsum
      intro j
      dsimp only
      split_ifs with hj
      · have hb : C * Real.exp (-(c / 2 * (2 : ℝ) ^ j)) ≤ q * e j := by
          exact (mul_le_mul_of_nonneg_left (contact_dyadic_exp_le c hc R j hj) hC).trans_eq
            (mul_assoc _ _ _).symm
        exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ENNReal.ofReal_mul hq)
      · exact zero_le
    _ = ENNReal.ofReal q * ∑' j : ℕ, ENNReal.ofReal (e j) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (q * ∑' j, e j) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg he hs, ENNReal.ofReal_mul hq]

private theorem contact_far_bound
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop,
      (∑' j : ℕ, if R ≤ 2 ^ j then
        ENNReal.ofReal (C * Real.exp (-(c / 2 * (2 : ℝ) ^ j))) else 0) ≤
          ENNReal.ofReal (1 / 4) := by
  let S : ℝ := ∑' j : ℕ, Real.exp (-(c / 4) * (j : ℝ))
  have hu : Tendsto (fun R : ℕ => -(c / 4 * (R : ℝ))) atTop atBot := by
    simpa only [neg_mul] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
      (show -(c / 4) < 0 by linarith)
  have ht : Tendsto (fun R : ℕ => C * Real.exp (-(c / 4 * (R : ℝ))) * S) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp hu).const_mul C).mul_const S
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with R hR
  exact (contact_far_sum_le C c hC hc R).trans (ENNReal.ofReal_le_ofReal hR.le)

private theorem contact_far_weight_le {a C c D r : ℝ} (hC : 0 ≤ C)
    (h : D * contactRate a (C * r) ≤ c / 2 * r) :
    C * Real.exp (-(c * r)) * Real.exp (D * contactRate a (C * r)) ≤
      C * Real.exp (-(c / 2 * r)) := by
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hC

private theorem contact_eventually_div_le (a C : ℝ) (b : ℝ → ℝ)
    (hb : ∀ᶠ x in atTop, b x = Real.log (2 + x) ^ (-a)) :
    ∀ᶠ x in atTop, Real.exp (C * b x * x) ≤ Real.exp ((C + 2) * contactRate a x) / 2 := by
  have ht := (contact_tendsto_rate a).const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop 2, hb,
    eventually_ge_atTop (0 : ℝ)] with x he hbx hx
  have hbx' : b x * x = contactRate a x := by
    rw [hbx, Real.rpow_neg (contact_log_pos hx).le, contactRate, div_eq_mul_inv, mul_comm]
  rw [mul_assoc C, hbx', le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  change 2 ≤ Real.exp (2 * contactRate a x) at he
  have he' := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (C * contactRate a x))
  rw [← Real.exp_add] at he'
  rwa [← add_mul] at he'

private theorem contact_bdd_ratios
    (J : ℝ → ℝ≥0∞) (hmono : MonotoneOn J (Set.Ici 1))
    (hpoly : ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ x : ℝ, 1 ≤ x →
      J x ≤ ENNReal.ofReal (A * x ^ d))
    (a D H : ℝ) (hD : 0 < D) (hH : 1 ≤ H) :
    BddAbove ((fun x => (J x).toReal / Real.exp (D * contactRate a x)) '' Set.Ici H) := by
  obtain ⟨A, d, hA, _, hpoly⟩ := hpoly
  obtain ⟨B, hB⟩ := eventually_atTop.1 (contact_rpow_le_exp_rate a d D hD)
  let U := max H B
  have hU : 1 ≤ U := hH.trans (le_max_left _ _)
  refine ⟨max A (A * U ^ d), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : 1 ≤ x := hH.trans hx
  have hx0 : 0 ≤ x := by linarith
  by_cases hxU : U ≤ x
  · have hh := hB x ((le_max_right H B).trans hxU)
    have hJ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpoly x hx1)
    rw [ENNReal.toReal_ofReal (by positivity)] at hJ
    exact ((div_le_iff₀ (Real.exp_pos _)).2
      (hJ.trans (mul_le_mul_of_nonneg_left hh hA.le))).trans (le_max_left _ _)
  · have hJ := (hmono hx1 hU (le_of_not_ge hxU)).trans (hpoly U hU)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
    have hU0 : 0 ≤ U := by linarith
    have hA0 : 0 ≤ A * U ^ d := by positivity
    rw [ENNReal.toReal_ofReal hA0] at hreal
    have hf := Real.one_le_exp (mul_nonneg hD.le (contact_rate_nonneg (a := a) hx0))
    refine ((div_le_iff₀ (Real.exp_pos _)).2 (hreal.trans ?_)).trans (le_max_right _ _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hA0


private theorem contact_weighted_sum_le {u v w M : ℝ} {Y : ℝ≥0∞}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hM : 0 ≤ M)
    (huw : u ≤ w) (hY : Y ≤ ENNReal.ofReal (M * w)) :
    ENNReal.ofReal v * (ENNReal.ofReal u + Y) ≤
      ENNReal.ofReal (v * w) * ENNReal.ofReal (1 + M) := by
  calc
    _ ≤ ENNReal.ofReal v * (ENNReal.ofReal w + ENNReal.ofReal (M * w)) :=
      mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal huw) hY) _
    _ = _ := by
      rw [← ENNReal.ofReal_add hw (mul_nonneg hM hw), ← ENNReal.ofReal_mul hv,
        ← ENNReal.ofReal_mul (mul_nonneg hv hw)]
      congr 1
      ring

/-- A polynomially bounded solution of the contact recurrence admits the stretched
exponential majorant on a tail. -/
theorem pow_contact_majorant_of_recurrence
    (J : ℝ → ℝ≥0∞) (hmono : MonotoneOn J (Set.Ici 1))
    (hpoly : ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ h : ℝ, 1 ≤ h →
      J h ≤ ENNReal.ofReal (A * h ^ d))
    (a C c : ℝ) (ha : 0 < a) (hC : 1 ≤ C) (hc : 0 < c)
    (b L : ℝ → ℝ) (R : ℝ → ℕ)
    (hsize : ∀ᶠ h : ℝ in atTop, 1 ≤ L h ∧ powDyadic (R h) ∧
      b h = (Real.log (2 + h)) ^ (-a) ∧
      Real.exp (b h * h) ≤ (R h : ℝ) ∧ (R h : ℝ) < 2 * Real.exp (b h * h))
    (hsep : Tendsto (fun h => L h ^ C / (Real.log (2 + C * R h)) ^ a) atTop (𝓝 0))
    (hrec : ∀ᶠ h : ℝ in atTop,
      J h ≤ ENNReal.ofReal (Real.exp (C * b h * h)) +
        ENNReal.ofReal (C * Real.exp (-(c * R h / L h ^ C))) *
          (ENNReal.ofReal ((R h : ℝ) ^ 3) + J (C * R h)) +
        ∑' j : ℕ, if R h ≤ 2 ^ j then
          ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ j))) *
            (ENNReal.ofReal (((2 : ℝ) ^ j) ^ 3) + J (C * (2 : ℝ) ^ j)) else 0) :
    ∀ᶠ h : ℝ in atTop, J h ≤ ENNReal.ofReal (2 * Real.exp ((C + 2) * h / (Real.log (2 + h)) ^ a)) :=
    by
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
    (hrec.and (hRx.and ((hR.eventually_ge_atTop T).and
      (hfirst.and (hnear.and (hfar.and (eventually_ge_atTop (1 : ℝ))))))))
  have hH1 : 1 ≤ H := (hH H le_rfl).2.2.2.2.2.2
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
    obtain ⟨hrecx, hRx, hRT, hfirstx, hnearx, hfarx, hx1⟩ := hH x hx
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
        hrecx.trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hfirstx) hnear') hfar')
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
  refine (eventually_ge_atTop H).mono fun x hx => (hmajor hx).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hfx : f x = Real.exp ((C + 2) * x / Real.log (2 + x) ^ a) := by
    unfold f contactRate D
    rw [mul_div_assoc]
  rw [← hfx]
  exact mul_le_mul_of_nonneg_right hM2 (hfpos x).le

end FPPLattice
