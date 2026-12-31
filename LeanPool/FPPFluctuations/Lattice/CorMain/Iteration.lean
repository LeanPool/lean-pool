/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorMain.Scales
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Numerical bounds and the finite-supremum argument for the contact recurrence. -/

public section

open Filter Set
open scoped ENNReal Topology

namespace FPPLattice

private theorem cor_main_ceil_le_dyadic {C D L b h r : ℝ} (hC : 2 ≤ C) (hD : 1 ≤ D)
    (hL : 2 ≤ L) (hb : 0 < b) (hb1 : b ≤ 1) (hh : 1 ≤ h)
    (hsize : 2 * C * (L / b) ^ D ≤ h) (hr : h ^ 2 ≤ r) :
    C * (⌈L * h⌉₊ : ℝ) ≤ r := by
  have hC₀ : 0 ≤ C := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hLb : L ≤ L / b :=
    (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hL₀ hb1)
  have hLD : L ≤ (L / b) ^ D := hLb.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L / b by linarith) hD)
  have hCL : 2 * C * L ≤ h :=
    (mul_le_mul_of_nonneg_left hLD (by positivity)).trans hsize
  have hCh : 2 * C ≤ h := (le_mul_of_one_le_right (by positivity) (by linarith)).trans hCL
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hL₀ hh₀)).le
  apply le_trans (mul_le_mul_of_nonneg_left hceil hC₀)
  apply le_trans _ hr
  nlinarith only [mul_le_mul_of_nonneg_right hCL hh₀,
    hCh, mul_le_mul_of_nonneg_left hh hh₀]

private theorem cor_main_first_le_majorant {θ C h r : ℝ} (hC : 0 < C)
    (hv : 0 ≤ corMainB θ h * h) (hr₀ : 0 ≤ r)
    (hr : r ≤ 2 * Real.exp (corMainB θ h * h))
    (hlarge : 64 * C ≤ Real.exp (corMainB θ h * h)) :
    C * r ^ 6 * Real.exp ((6 / 5 : ℝ) * corMainB θ h * h) ≤ corMainMajorant θ h := by
  let v := corMainB θ h * h
  have hp := pow_le_pow_left₀ hr₀ hr 6
  calc
    _ ≤ C * (2 * Real.exp v) ^ 6 * Real.exp (2 * v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le)
        (Real.exp_le_exp.mpr (by rw [mul_assoc]; linarith)) (Real.exp_nonneg _) (by positivity)
    _ = (64 * C) * Real.exp (8 * v) := by
      have he : Real.exp v ^ 6 * Real.exp (2 * v) = Real.exp (8 * v) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_pow]
      calc
        _ = (64 * C) * (Real.exp v ^ 6 * Real.exp (2 * v)) := by ring
        _ = _ := by rw [he]
    _ ≤ Real.exp v * Real.exp (8 * v) :=
      mul_le_mul_of_nonneg_right hlarge (Real.exp_nonneg _)
    _ ≤ corMainMajorant θ h := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by change v + 8 * v ≤ 10 * v; linarith)

private theorem cor_main_eventually_kernel_bound {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop, C * Real.exp (-(c / 2 * Real.sqrt r)) ≤ r⁻¹ := by
  let K := max 1 (Real.log C / (c / 4))
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_sqrt_atTop.eventually_ge_atTop K,
    cor_main_eventually_log_le_mul_sqrt (show 0 < c / 4 by positivity)] with r hr hs hl
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hlogC : Real.log C ≤ c / 4 * Real.sqrt r :=
    (div_le_iff₀ (show 0 < c / 4 by positivity)).mp
      ((le_max_right _ _).trans hs) |>.trans_eq (mul_comm _ _)
  apply (Real.log_le_log_iff (mul_pos hC (Real.exp_pos _)) (inv_pos.mpr hr₀)).mp
  rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_inv]
  linarith

private theorem cor_main_kernel_mul_majorant_le {θ c C Q r : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hr : 0 < r)
    (hQ : 1 ≤ Q) (hQr : Q ≤ Real.sqrt r)
    (hsep : corMainB θ (C * r) * Q ≤ c / (20 * C)) (hCpos : 0 < C) :
    C * Real.exp (-(c * r / Q)) * corMainMajorant θ (C * r) ≤
      C * Real.exp (-(c / 2 * Real.sqrt r)) := by
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hstep : Real.sqrt r ≤ r / Q := (le_div_iff₀ hQ₀).mpr (by
    calc
      _ ≤ Real.sqrt r * Real.sqrt r :=
        mul_le_mul_of_nonneg_left hQr (Real.sqrt_nonneg _)
      _ = r := Real.mul_self_sqrt hr.le)
  have hb : 10 * (corMainB θ (C * r) * (C * r)) ≤ c / 2 * (r / Q) := by
    have h := (le_div_iff₀ (show 0 < 20 * C by positivity)).mp hsep
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hQ₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h hr.le]
  rw [mul_assoc, corMainMajorant, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  rw [mul_div_assoc]
  have hmon := mul_le_mul_of_nonneg_left hstep (show 0 ≤ c / 2 by positivity)
  linarith only [hb, hmon]

theorem cor_main_eventually_dyadic_bounds {p θ C D c b₀ : ℝ}
    (hp : 1 < p) (hθ : θ = (4 * p)⁻¹) (hC : 2 ≤ C) (hD : 1 ≤ D)
    (hc : 0 < c) (hb₀ : 0 < b₀) :
    ∀ᶠ h : ℝ in atTop, ∃ j : ℕ,
      let b := corMainB θ h
      let L := corMainL p θ h
      let R := (2 : ℝ) ^ j
      0 < b ∧ b ≤ b₀ ∧ b ≤ 1 ∧ 2 ≤ L ∧ C * (L / b) ^ D ≤ h ∧
      C * (⌈L * h⌉₊ : ℝ) ≤ R ∧
      C * R ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h) ≤ corMainMajorant θ h ∧
      ∀ r ≥ R, h ≤ r ∧
        C * Real.exp (-(c * r / L ^ D)) * corMainMajorant θ (C * r) ≤ r⁻¹ ∧
        C * Real.exp (-(c * r)) * corMainMajorant θ (C * r) ≤ r⁻¹ := by
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hC₀ : 0 < C := by linarith
  have hsmall : ∀ᶠ h in atTop, corMainB θ h < b₀ :=
    (cor_main_tendsto_b hθ₀).eventually (gt_mem_nhds hb₀)
  have hδ : 0 < c / (20 * C) := by positivity
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (cor_main_eventually_kernel_bound hc hC₀)
  have hlarge := Real.tendsto_sqrt_atTop.eventually_ge_atTop (Real.log (64 * C))
  filter_upwards [cor_main_eventually_scales hp hθ hC hD, hsmall,
    cor_main_eventually_separation hp hθ hC hD hδ, eventually_ge_atTop r₀, hlarge]
    with h hs hbsmall hsep hh₀ hlarge
  obtain ⟨hh, hb, hb1, hL, hsize, hLsmall, hbh, hhlog⟩ := hs
  let b := corMainB θ h
  let L := corMainL p θ h
  have hv : 0 ≤ b * h := mul_nonneg hb.le (zero_le_one.trans hh)
  obtain ⟨j, hj, hj'⟩ := cor_main_exists_dyadic _ (Real.one_le_exp hv)
  let R := (2 : ℝ) ^ j
  have hR : h ^ 2 ≤ R := by
    apply le_trans _ hj
    calc
      h ^ 2 = Real.exp (2 * Real.log h) := by
        rw [show (2 : ℝ) * Real.log h = (2 : ℕ) * Real.log h by norm_num,
          Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hh)]
      _ ≤ _ := Real.exp_le_exp.mpr hhlog
  have hbudget : C * (L / b) ^ D ≤ h := by
    have : 0 ≤ C * (L / b) ^ D := by positivity
    linarith only [hsize, this]
  have hR₀ : 0 < R := by positivity
  have hexp : 64 * C ≤ Real.exp (b * h) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (hlarge.trans hbh)
  refine ⟨j, hb, hbsmall.le, hb1, hL, hbudget, cor_main_ceil_le_dyadic hC hD hL hb hb1 hh hsize hR,
    cor_main_first_le_majorant hC₀ hv hR₀.le hj'.le hexp, ?_⟩
  intro r hr
  have hhr : h ≤ r :=
    (by nlinarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hh)] : h ≤ h ^ 2)
      |>.trans (hR.trans hr)
  have hQ : 1 ≤ L ^ D := Real.one_le_rpow (by linarith) (by linarith)
  have hQr : L ^ D ≤ Real.sqrt r := hLsmall.trans (Real.sqrt_le_sqrt hhr)
  have hrpos : 0 < r := hR₀.trans_le hr
  have hsingle := (cor_main_kernel_mul_majorant_le hC₀.le hc hrpos hQ hQr
    (hsep r (hj.trans hr)) hC₀).trans (hr₀ r (hh₀.trans hhr))
  refine ⟨hhr, hsingle, le_trans ?_ hsingle⟩
  have hdiv : c * r / L ^ D ≤ c * r := div_le_self (by positivity) hQ
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdiv)) hC₀.le)
    (Real.exp_nonneg _)

theorem cor_main_le_two_of_contract (J W : ℝ → ℝ≥0∞) (h₀ : ℝ)
    (hW₀ : ∀ h ≥ h₀, W h ≠ 0) (hWfin : ∀ h ≥ h₀, W h ≠ ⊤)
    (hproxy : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ h ≥ h₀, J h ≤ B * W h)
    (hstep : ∀ Q : ℝ≥0∞, 1 ≤ Q → (∀ h ≥ h₀, J h ≤ Q * W h) →
      ∀ h ≥ h₀, J h ≤ (1 + Q / 2) * W h) :
    ∀ h ≥ h₀, J h ≤ 2 * W h := by
  let Q : ℝ≥0∞ := 1 ⊔ ⨆ h : Ici h₀, J h / W h
  obtain ⟨B, hB, hJB⟩ := hproxy
  have hratio (h : ℝ) (hh : h₀ ≤ h) (K : ℝ≥0∞) :
      J h / W h ≤ K ↔ J h ≤ K * W h :=
    ENNReal.div_le_iff (hW₀ h hh) (hWfin h hh)
  have hQfin : Q ≠ ⊤ := ne_top_of_le_ne_top (by simp [hB] : 1 ⊔ B ≠ ⊤)
    (sup_le_sup_left (iSup_le fun h : Ici h₀ => (hratio h h.property B).mpr (hJB h h.property)) 1)
  have hQone : 1 ≤ Q := le_sup_left
  have hbound (h : ℝ) (hh : h₀ ≤ h) : J h ≤ Q * W h :=
    (hratio h hh Q).mp ((le_iSup (fun u : Ici h₀ => J u / W u) ⟨h, hh⟩).trans le_sup_right)
  have hself : Q ≤ 1 + Q / 2 :=
    sup_le le_self_add
      (iSup_le fun h => (hratio h h.property _).mpr (hstep Q hQone hbound h h.property))
  have hr := (ENNReal.toReal_le_toReal hQfin
    (ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.div_ne_top hQfin (by norm_num)⟩)).mpr hself
  rw [ENNReal.toReal_add (by norm_num) (ENNReal.div_ne_top hQfin (by norm_num)),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr
  have hQ2 : Q ≤ 2 :=
    (ENNReal.toReal_le_toReal hQfin (by norm_num)).mp (by
      rw [ENNReal.toReal_ofNat]
      linarith)
  exact fun h hh => (hbound h hh).trans (mul_le_mul' hQ2 le_rfl)

theorem cor_main_dyadic_tsum (j : ℕ) (Q : ℝ≥0∞) :
    (∑' i : ℕ, (2 * Q) * ((2 : ℝ≥0∞) ^ (j + i))⁻¹) =
      (2 * Q) * ((2 : ℝ≥0∞) ^ j)⁻¹ * 2 := by
  simp only [pow_add, ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ENNReal.inv_pow,
    ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]

end FPPLattice
