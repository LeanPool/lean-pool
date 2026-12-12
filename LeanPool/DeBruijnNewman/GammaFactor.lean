/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.BDefs
public import LeanPool.DeBruijnNewman.Digamma
public import LeanPool.DeBruijnNewman.PhiDecay
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The gamma factor in the upper half-plane (milestone B3)

The gamma factor `γξ(s) = s(s−1)/2 · Γℝ(s)` in the upper half-plane:
* `γξ` is holomorphic and zero-free on `Im s > 0`;
* `Lξ = γξ'/γξ = 1/s + 1/(s−1) − (log π)/2 + ψ(s/2)/2`, by the digamma series;
* tools for the series `Σ 1/|n+w|²` and `Σ 1/((n+1)|n+w|)` (dominated convergence);
* `Re Jξ(s) → ∞` in a vertical strip (`re_Jξ_large'`);
* `s ↦ Ξ_κ(Jξ(s))/γt(s)` is holomorphic on `Im s > 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace DBN

local notation "γE" => Real.eulerMascheroniConstant

/-! ### Holomorphy and nonvanishing -/

/-- The upper half-plane. -/
def UHP : Set ℂ := {s | 0 < s.im}

lemma isOpen_UHP : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im

lemma half_mem_slitPlane {s : ℂ} (hs : 0 < s.im) : s / 2 ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inr ?_)
  have : (s / 2).im = s.im / 2 := by simp
  rw [this]; linarith

lemma half_ne_neg_nat {s : ℂ} (hs : 0 < s.im) (m : ℕ) : s / 2 ≠ -m :=
  not_mem_nonpos_of_mem_slitPlane (half_mem_slitPlane hs) m

lemma ne_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) : s ≠ 0 := by
  rintro rfl; simp at hs

lemma sub_one_ne_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) : s - 1 ≠ 0 := by
  intro h; have : (s - 1).im = 0 := by rw [h]; simp
  simp at this; linarith

lemma differentiableAt_cpow_pi {s : ℂ} :
    DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) s :=
  (differentiableAt_id.neg.div_const 2).const_cpow
    (Or.inl (by exact_mod_cast Real.pi_ne_zero))

lemma differentiableAt_Gamma_half {s : ℂ} (hs : 0 < s.im) :
    DifferentiableAt ℂ (fun s : ℂ ↦ Gamma (s / 2)) s :=
  (differentiableAt_Gamma _ (half_ne_neg_nat hs)).comp s (differentiableAt_id.div_const 2)

lemma differentiableAt_Gammaℝ_of_im_pos {s : ℂ} (hs : 0 < s.im) :
    DifferentiableAt ℂ Gammaℝ s := by
  have : Gammaℝ = fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := funext Gammaℝ_def
  rw [this]
  exact differentiableAt_cpow_pi.mul (differentiableAt_Gamma_half hs)

lemma Gammaℝ_ne_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) : Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  rw [hn] at hs
  simp at hs

lemma differentiableAt_poly {s : ℂ} : DifferentiableAt ℂ (fun s : ℂ ↦ s * (s - 1) / 2) s :=
  ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).div_const 2)

lemma differentiableAt_γξ {s : ℂ} (hs : 0 < s.im) : DifferentiableAt ℂ γξ s := by
  have : γξ = fun s ↦ s * (s - 1) / 2 * Gammaℝ s := rfl
  rw [this]
  exact differentiableAt_poly.mul (differentiableAt_Gammaℝ_of_im_pos hs)

lemma γξ_ne_zero {s : ℂ} (hs : 0 < s.im) : γξ s ≠ 0 := by
  unfold γξ
  refine mul_ne_zero (div_ne_zero (mul_ne_zero (ne_zero_of_im_pos hs)
    (sub_one_ne_zero_of_im_pos hs)) two_ne_zero) (Gammaℝ_ne_zero_of_im_pos hs)

lemma differentiableOn_γξ : DifferentiableOn ℂ γξ UHP :=
  fun _ hs ↦ (differentiableAt_γξ hs).differentiableWithinAt

lemma differentiableOn_Lξ : DifferentiableOn ℂ Lξ UHP := by
  have hd := (differentiableOn_γξ.deriv isOpen_UHP)
  intro s hs
  have : Lξ = fun s ↦ deriv γξ s / γξ s := rfl
  rw [this]
  exact (hd s hs).div (differentiableOn_γξ s hs) (γξ_ne_zero hs)

/-! ### The formula for `Lξ` -/

lemma logDeriv_poly {s : ℂ} (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) :
    logDeriv (fun s : ℂ ↦ s * (s - 1) / 2) s = 1 / s + 1 / (s - 1) := by
  have hd : HasDerivAt (fun s : ℂ ↦ s * (s - 1) / 2) ((1 * (s - 1) + s * 1) / 2) s :=
    ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).div_const 2
  rw [logDeriv_apply, hd.deriv]
  field_simp

lemma logDeriv_cpow_pi {s : ℂ} :
    logDeriv (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) s = -((Real.log Real.pi : ℝ) : ℂ) / 2 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun s : ℂ ↦ -s / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg.div_const 2)
    exact h1.const_cpow (Or.inl hπ)
  rw [logDeriv_apply, hd.deriv]
  have hne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  rw [← Complex.ofReal_log Real.pi_pos.le]
  field_simp

lemma logDeriv_Gamma_half {s : ℂ} (hs : 0 < s.im) :
    logDeriv (fun s : ℂ ↦ Gamma (s / 2)) s = digamma (s / 2) / 2 := by
  have hg : DifferentiableAt ℂ (fun s : ℂ ↦ s / 2) s := differentiableAt_id.div_const 2
  have hf : DifferentiableAt ℂ Gamma ((fun s : ℂ ↦ s / 2) s) :=
    differentiableAt_Gamma _ (half_ne_neg_nat hs)
  change logDeriv (Gamma ∘ fun s : ℂ ↦ s / 2) s = _
  rw [logDeriv_comp (g := fun s : ℂ ↦ s / 2) (x := s) hf hg]
  have hd2 : deriv (fun s : ℂ ↦ s / 2) s = 1 / 2 := by
    simp
  rw [hd2, digamma_def]
  ring

lemma logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.im) :
    logDeriv Gammaℝ s = -((Real.log Real.pi : ℝ) : ℂ) / 2 + digamma (s / 2) / 2 := by
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    tauto
  have hG : Gamma (s / 2) ≠ 0 := Gamma_ne_zero (half_ne_neg_nat hs)
  have hfun : Gammaℝ = (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) *
      (fun s : ℂ ↦ Gamma (s / 2)) := funext Gammaℝ_def
  rw [hfun, logDeriv_mul s hpow hG differentiableAt_cpow_pi (differentiableAt_Gamma_half hs),
    logDeriv_cpow_pi, logDeriv_Gamma_half hs]

/-- `Lξ(s) = 1/s + 1/(s−1) − (log π)/2 + ψ(s/2)/2` on `Im s > 0`. -/
theorem Lξ_eq {s : ℂ} (hs : 0 < s.im) :
    Lξ s = 1 / s + 1 / (s - 1) - ((Real.log Real.pi : ℝ) : ℂ) / 2 + digamma (s / 2) / 2 := by
  have h0 := ne_zero_of_im_pos hs
  have h1 := sub_one_ne_zero_of_im_pos hs
  have hP : s * (s - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero h0 h1) two_ne_zero
  have hR : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_im_pos hs
  have hγ : γξ = fun z ↦ (fun s : ℂ ↦ s * (s - 1) / 2) z * Gammaℝ z := rfl
  have e1 : Lξ s = logDeriv (fun s : ℂ ↦ s * (s - 1) / 2) s + logDeriv Gammaℝ s := by
    rw [Lξ, hγ]
    exact logDeriv_mul s hP hR differentiableAt_poly (differentiableAt_Gammaℝ_of_im_pos hs)
  rw [e1, logDeriv_Gammaℝ hs, logDeriv_poly h0 h1]
  ring

/-! ### Uniform bounds for the series -/

/-- `|n + w| ≥ (n+1)/(2A+2)` when `Re w ≥ −A` and `Im w ≥ 1`. -/
lemma norm_nat_add_ge_of {w : ℂ} {A : ℝ} (hA : 0 ≤ A) (hre : -A ≤ w.re) (him : 1 ≤ w.im)
    (n : ℕ) : ((n : ℝ) + 1) / (2 * A + 2) ≤ ‖(n : ℂ) + w‖ := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hpos : (0 : ℝ) < 2 * A + 2 := by linarith
  rw [div_le_iff₀ hpos]
  by_cases hn : 2 * A + 1 ≤ n
  · have h1 : (n : ℝ) + w.re ≤ ‖(n : ℂ) + w‖ := by
      have := Complex.re_le_norm ((n : ℂ) + w)
      simpa using this
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ‖(n : ℂ) + w‖ - ((n : ℝ) + 1) / 2) hpos.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1) hA]
  · push Not at hn
    have h1 : w.im ≤ ‖(n : ℂ) + w‖ := by
      have := Complex.im_le_norm ((n : ℂ) + w)
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_right (him.trans h1) hpos.le]

/-- The lower bound `max((n+1)/(2A+2), Y)` for `‖n + w‖`. -/
def mj (A Y : ℝ) (n : ℕ) : ℝ := max (((n : ℝ) + 1) / (2 * A + 2)) Y

lemma mj_pos {A Y : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 < mj A Y n :=
  lt_max_of_lt_left (by positivity)

lemma mj_le_norm {w : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hre : -A ≤ w.re) (hY : 1 ≤ Y)
    (him : Y ≤ w.im) (n : ℕ) : mj A Y n ≤ ‖(n : ℂ) + w‖ := by
  refine max_le (norm_nat_add_ge_of hA hre (hY.trans him) n) (him.trans ?_)
  have := Complex.im_le_norm ((n : ℂ) + w)
  simpa using this

lemma one_div_mj_sq_le {A Y : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    1 / mj A Y n ^ 2 ≤ (2 * A + 2) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
  have h1 : ((n : ℝ) + 1) / (2 * A + 2) ≤ mj A Y n := le_max_left _ _
  have h0 : 0 < ((n : ℝ) + 1) / (2 * A + 2) := by positivity
  calc 1 / mj A Y n ^ 2 ≤ 1 / (((n : ℝ) + 1) / (2 * A + 2)) ^ 2 := by gcongr
    _ = (2 * A + 2) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

lemma one_div_mul_mj_le {A Y : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    1 / (((n : ℝ) + 1) * mj A Y n) ≤ (2 * A + 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have h1 : ((n : ℝ) + 1) / (2 * A + 2) ≤ mj A Y n := le_max_left _ _
  have h0 : 0 < ((n : ℝ) + 1) / (2 * A + 2) := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc 1 / (((n : ℝ) + 1) * mj A Y n) ≤ 1 / (((n : ℝ) + 1) * (((n : ℝ) + 1) / (2 * A + 2))) := by
        gcongr
    _ = (2 * A + 2) * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

/-- `T₂(Y) = Σ 1/mj²`. -/
def T2 (A Y : ℝ) : ℝ := ∑' n : ℕ, 1 / mj A Y n ^ 2

/-- `T₁(Y) = Σ 1/((n+1) mj)`. -/
def T1 (A Y : ℝ) : ℝ := ∑' n : ℕ, 1 / (((n : ℝ) + 1) * mj A Y n)

lemma summable_mj_sq {A Y : ℝ} (hA : 0 ≤ A) : Summable (fun n : ℕ ↦ 1 / mj A Y n ^ 2) :=
  (summable_one_div_succ_sq.mul_left _).of_nonneg_of_le
    (fun (n : ℕ) ↦ by have := mj_pos (Y := Y) hA n; positivity) (one_div_mj_sq_le hA)

lemma summable_mul_mj {A Y : ℝ} (hA : 0 ≤ A) :
    Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * mj A Y n)) :=
  (summable_one_div_succ_sq.mul_left _).of_nonneg_of_le
    (fun (n : ℕ) ↦ by have := mj_pos (Y := Y) hA n; positivity) (one_div_mul_mj_le hA)

lemma tendsto_mj {A : ℝ} (n : ℕ) : Tendsto (fun Y ↦ mj A Y n) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_max_right _ _) tendsto_id

lemma tendsto_T2 {A : ℝ} (hA : 0 ≤ A) : Tendsto (T2 A) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun (Y : ℝ) (n : ℕ) ↦ 1 / mj A Y n ^ 2)
    (g := fun _ ↦ (0 : ℝ)) (bound := fun (n : ℕ) ↦ (2 * A + 2) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_succ_sq.mul_left _)
    (fun (n : ℕ) ↦ by
      have := ((tendsto_pow_atTop two_ne_zero).comp (tendsto_mj (A := A) n)).inv_tendsto_atTop
      simpa [one_div, Function.comp_def, Pi.inv_def] using this)
    (Eventually.of_forall fun (Y : ℝ) (n : ℕ) ↦ by
      have := mj_pos (Y := Y) hA n
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_mj_sq_le hA n)
  have e : T2 A = fun Y ↦ ∑' n : ℕ, 1 / mj A Y n ^ 2 := rfl
  rw [e]
  simpa using h

lemma tendsto_T1 {A : ℝ} (hA : 0 ≤ A) : Tendsto (T1 A) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (Y : ℝ) (n : ℕ) ↦ 1 / (((n : ℝ) + 1) * mj A Y n))
    (g := fun _ ↦ (0 : ℝ)) (bound := fun (n : ℕ) ↦ (2 * A + 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_succ_sq.mul_left _)
    (fun (n : ℕ) ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := ((tendsto_mj (A := A) n).const_mul_atTop hn).inv_tendsto_atTop
      simpa [one_div, Pi.inv_def] using this)
    (Eventually.of_forall fun (Y : ℝ) (n : ℕ) ↦ by
      have := mj_pos (Y := Y) hA n
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_mul_mj_le hA n)
  have e : T1 A = fun Y ↦ ∑' n : ℕ, 1 / (((n : ℝ) + 1) * mj A Y n) := rfl
  rw [e]
  simpa using h

lemma T2_nonneg {A Y : ℝ} (hA : 0 ≤ A) : 0 ≤ T2 A Y :=
  tsum_nonneg fun (n : ℕ) ↦ by have := mj_pos (Y := Y) hA n; positivity

lemma T1_nonneg {A Y : ℝ} (hA : 0 ≤ A) : 0 ≤ T1 A Y :=
  tsum_nonneg fun (n : ℕ) ↦ by have := mj_pos (Y := Y) hA n; positivity

/-! ### Terms of the digamma series -/

lemma natCast_add_ne_zero_of_im {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) : (n : ℂ) + w ≠ 0 := by
  intro h; apply hw; have := congrArg Complex.im h; simpa using this

lemma dgT_eq' {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) :
    dgT w n = (w - 1) / (((n : ℂ) + 1) * ((n : ℂ) + w)) := by
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 := natCast_add_ne_zero_of_im hw n
  unfold dgT; field_simp; ring

lemma norm_natCast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast; ring

lemma norm_dgT_le_mj {w : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hre : -A ≤ w.re) (hY : 1 ≤ Y)
    (him : Y ≤ w.im) (n : ℕ) :
    ‖dgT w n‖ ≤ ‖w - 1‖ * (1 / (((n : ℝ) + 1) * mj A Y n)) := by
  have hw : w.im ≠ 0 := by linarith
  have hmj := mj_le_norm hA hre hY him n
  have hpos := mj_pos (Y := Y) hA n
  rw [dgT_eq' hw, norm_div, norm_mul, norm_natCast_add_one, div_eq_mul_one_div]
  gcongr

lemma summable_dgT {w : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hre : -A ≤ w.re) (hY : 1 ≤ Y)
    (him : Y ≤ w.im) : Summable (fun n ↦ ‖dgT w n‖) :=
  ((summable_mul_mj (Y := Y) hA).mul_left ‖w - 1‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_dgT_le_mj hA hre hY him)

/-- `|Σ (1/(n+1) − 1/(n+w))| ≤ |w − 1| T₁(Y)`. -/
lemma norm_dgS_le {w : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hre : -A ≤ w.re) (hY : 1 ≤ Y)
    (him : Y ≤ w.im) : ‖dgS w‖ ≤ ‖w - 1‖ * T1 A Y := by
  have hs := summable_dgT hA hre hY him
  calc ‖dgS w‖ ≤ ∑' n, ‖dgT w n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖w - 1‖ * (1 / (((n : ℝ) + 1) * mj A Y n)) :=
        Summable.tsum_le_tsum (norm_dgT_le_mj hA hre hY him) hs
          ((summable_mul_mj hA).mul_left _)
    _ = ‖w - 1‖ * T1 A Y := by rw [tsum_mul_left]; rfl

/-! ### `Re ψ(w) → ∞` -/

lemma re_dgT_ge {w : ℂ} {Y : ℝ} (hY : 0 < Y) (him : Y ≤ w.im) (n : ℕ) :
    1 / ((n : ℝ) + 1) - ((n : ℝ) + |w.re|) / Y ^ 2 ≤ (dgT w n).re := by
  set z := (n : ℂ) + w
  have hzre : z.re = n + w.re := by simp [z]
  have hzim : z.im = w.im := by simp [z]
  have hns : Y ^ 2 ≤ normSq z := by
    rw [normSq_apply]; nlinarith [mul_self_nonneg z.re]
  have hnpos : 0 < normSq z := lt_of_lt_of_le (by positivity) hns
  have h1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have h2 : (1 / z).re ≤ ((n : ℝ) + |w.re|) / Y ^ 2 := by
    rw [one_div, inv_re, hzre]
    have habs : (n : ℝ) + w.re ≤ (n : ℝ) + |w.re| := by linarith [le_abs_self w.re]
    have hnn : 0 ≤ (n : ℝ) + |w.re| := by positivity
    calc ((n : ℝ) + w.re) / normSq z ≤ ((n : ℝ) + |w.re|) / normSq z :=
          div_le_div_of_nonneg_right habs hnpos.le
      _ ≤ ((n : ℝ) + |w.re|) / Y ^ 2 := div_le_div_of_nonneg_left hnn (by positivity) hns
  have : (dgT w n).re = (1 / ((n : ℂ) + 1)).re - (1 / z).re := by simp [dgT, z]
  rw [this, h1]
  linarith

lemma re_dgT_ge_tail {w : ℂ} {A : ℝ} (hA : 0 ≤ A) (hre : -A ≤ w.re) (n : ℕ)
    (hn : 2 * A + 1 ≤ n) :
    -(2 * (|w.re| + 1)) * (1 / ((n : ℝ) + 1) ^ 2) ≤ (dgT w n).re := by
  set z := (n : ℂ) + w
  have hzre : z.re = n + w.re := by simp [z]
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hpos : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + w.re := by linarith
  have hpos' : 0 < (n : ℝ) + w.re := by linarith
  have hns : ((n : ℝ) + w.re) ^ 2 ≤ normSq z := by
    rw [normSq_apply, hzre]; nlinarith [mul_self_nonneg z.im]
  have h1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have h2 : (1 / z).re ≤ 1 / ((n : ℝ) + w.re) := by
    rw [one_div, inv_re, hzre]
    calc ((n : ℝ) + w.re) / normSq z ≤ ((n : ℝ) + w.re) / ((n : ℝ) + w.re) ^ 2 :=
          div_le_div_of_nonneg_left hpos'.le (by positivity) hns
      _ = 1 / ((n : ℝ) + w.re) := by field_simp
  have : (dgT w n).re = (1 / ((n : ℂ) + 1)).re - (1 / z).re := by simp [dgT, z]
  rw [this, h1]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have key : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + w.re) =
      (w.re - 1) / (((n : ℝ) + 1) * ((n : ℝ) + w.re)) := by field_simp; ring
  have hb : -(2 * (|w.re| + 1)) * (1 / ((n : ℝ) + 1) ^ 2) ≤
      (w.re - 1) / (((n : ℝ) + 1) * ((n : ℝ) + w.re)) := by
    rw [neg_mul, neg_le, ← neg_div]
    have hden : ((n : ℝ) + 1) ^ 2 / 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + w.re) := by nlinarith
    have hnum : -(w.re - 1) ≤ |w.re| + 1 := by linarith [neg_abs_le w.re]
    calc -(w.re - 1) / (((n : ℝ) + 1) * ((n : ℝ) + w.re))
        ≤ (|w.re| + 1) / (((n : ℝ) + 1) * ((n : ℝ) + w.re)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (|w.re| + 1) / (((n : ℝ) + 1) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * (|w.re| + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  linarith

/-- `Re Σ(1/(n+1) − 1/(n+w)) → ∞` as `Im w → ∞` in a vertical strip. -/
lemma re_dgS_large {A B : ℝ} (hA : 0 ≤ A) (M : ℝ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ w : ℂ, -A ≤ w.re → w.re ≤ B → Y₀ ≤ w.im → M ≤ (dgS w).re := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max A |B| := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ le_max_of_le_left hA
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun (n : ℕ) ↦ by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = M + 2 * (E + 1) * S + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max ⌈2 * A + 1⌉₊ ⌈Real.exp K⌉₊ := ⟨_, rfl⟩
  have hN1 : 2 * A + 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by rw [hN]; exact_mod_cast le_max_left _ _)
  have hNK : K ≤ (harmonic N : ℝ) := by
    have h1 : Real.exp K ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hN]; exact_mod_cast le_max_right _ _)
    have h2 : Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
      have := log_add_one_le_harmonic N
      push_cast at this
      exact this
    have h3 : K ≤ Real.log ((N : ℝ) + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.sqrt ((N : ℝ) * ((N : ℝ) + E)) + 1 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hY]; linarith [Real.sqrt_nonneg ((N : ℝ) * ((N : ℝ) + E))]
  refine ⟨Y, hY1, fun w hre hreB him ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  have hY2 : (N : ℝ) * ((N : ℝ) + E) ≤ Y ^ 2 := by
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + E))
    rw [hY]
    nlinarith [Real.sqrt_nonneg ((N : ℝ) * ((N : ℝ) + E))]
  have hw : w.im ≠ 0 := by linarith
  have habs : |w.re| ≤ E := by
    rw [abs_le, hE]; constructor
    · linarith [le_max_left A |B|]
    · linarith [le_abs_self B, le_max_right A |B|]
  have hsum : Summable (fun n ↦ dgT w n) := (summable_dgT hA hre hY1 him).of_norm
  have hsumre : Summable (fun n ↦ (dgT w n).re) := Complex.reCLM.summable hsum
  rw [dgS, Complex.re_tsum hsum, ← hsumre.sum_add_tsum_nat_add N]
  -- the finite part
  have hfin : (harmonic N : ℝ) - 1 ≤ ∑ n ∈ Finset.range N, (dgT w n).re := by
    have hle : ∀ n ∈ Finset.range N,
        1 / ((n : ℝ) + 1) - ((N : ℝ) + E) / Y ^ 2 ≤ (dgT w n).re := by
      intro n hn
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
      have := re_dgT_ge hY0 him n
      have h2 : ((n : ℝ) + |w.re|) / Y ^ 2 ≤ ((N : ℝ) + E) / Y ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hsum1 := Finset.sum_le_sum hle
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
    have hharm : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) = (harmonic N : ℝ) := by
      simp [harmonic, one_div]
    rw [hharm] at hsum1
    have : (N : ℝ) * (((N : ℝ) + E) / Y ^ 2) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by positivity)]; exact hY2
    linarith
  -- the tail
  have htail : -(2 * (E + 1)) * S ≤ ∑' n, (dgT w (n + N)).re := by
    have hle : ∀ n : ℕ, -(2 * (E + 1)) * (1 / ((n : ℝ) + 1) ^ 2) ≤ (dgT w (n + N)).re := by
      intro n
      have h1 := re_dgT_ge_tail hA hre (n + N) (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
      have h2 : 1 / (((n + N : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; nlinarith [N.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
      have h3 : -(2 * (E + 1)) * (1 / ((n : ℝ) + 1) ^ 2) ≤
          -(2 * (|w.re| + 1)) * (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := by
        have : 0 ≤ 1 / (((n + N : ℕ) : ℝ) + 1) ^ 2 := by positivity
        have : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
        nlinarith
      linarith
    have hS' : -(2 * (E + 1)) * S = ∑' n : ℕ, -(2 * (E + 1)) * (1 / ((n : ℝ) + 1) ^ 2) := by
      rw [tsum_mul_left, hS]
    rw [hS']
    have htl : Summable (fun n : ℕ ↦ (dgT w (n + N)).re) :=
      hsumre.comp_injective (add_left_injective N)
    exact Summable.tsum_le_tsum hle (summable_one_div_succ_sq.mul_left _) htl
  linarith

/-! ### `Re Jξ → ∞` -/

lemma re_one_div_ge {z : ℂ} (hz : 1 ≤ z.im) : -1 ≤ (1 / z).re := by
  have hn : 1 ≤ ‖z‖ := hz.trans (Complex.im_le_norm z)
  have h1 : |(1 / z).re| ≤ ‖1 / z‖ := Complex.abs_re_le_norm _
  have h2 : ‖1 / z‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_one (by linarith)).mpr hn
  linarith [neg_abs_le (1 / z).re]

lemma re_Lξ_eq {s : ℂ} (hs : 0 < s.im) :
    (Lξ s).re = (1 / s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
      (-γE + (dgS (s / 2)).re) / 2 := by
  rw [Lξ_eq hs, digamma_eq_dgS (half_mem_slitPlane hs)]
  simp [Complex.div_ofNat_re]

/-- **B3**: `Re J(s) → ∞` in a vertical strip. -/
theorem re_Jξ_large' {κ : ℝ} (hκ : 0 < κ) (a b M : ℝ) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im → M ≤ (Jξ κ s).re := by
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = 2 * (M - a) / κ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, M₂ = 2 * (M₁ + 2 + |Real.log Real.pi| / 2 + |γE| / 2) :=
    ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀, hY⟩ := re_dgS_large (A := |a| / 2) (B := b / 2) (by positivity) M₂
  refine ⟨2 * Y₀, fun s hsa hsb hsy ↦ ?_⟩
  have hs : 0 < s.im := by linarith
  have hs1 : 1 ≤ s.im := by linarith
  have hw := hY (s / 2) (by simp [Complex.div_ofNat_re]; linarith [neg_abs_le a])
    (by simp [Complex.div_ofNat_re]; linarith) (by simp [Complex.div_ofNat_im]; linarith)
  have h1 := re_one_div_ge hs1
  have h2 := re_one_div_ge (z := s - 1) (by simpa using hs1)
  have hlog := le_abs_self (Real.log Real.pi)
  have hγ := neg_abs_le γE
  have hReL : M₁ ≤ (Lξ s).re := by
    rw [re_Lξ_eq hs]
    rw [hM₂] at hw
    linarith [le_abs_self γE]
  have hJ : (Jξ κ s).re = s.re + κ / 2 * (Lξ s).re := by
    simp [Jξ, Complex.mul_re]
  rw [hJ]
  have : κ / 2 * M₁ = M - a := by rw [hM₁]; field_simp
  nlinarith

/-! ### Holomorphy of `Ξ_κ(J(s))/γt(s)` -/

lemma differentiable_Ξ (κ : ℝ) : Differentiable ℂ (Ξ κ) := by
  intro s
  have h : DifferentiableAt ℂ (fun s : ℂ ↦ -I * (2 * s - 1)) s := by fun_prop
  exact ((differentiable_H (-κ)).differentiableAt.comp s h).const_mul 8

lemma differentiableOn_Jξ (κ : ℝ) : DifferentiableOn ℂ (Jξ κ) UHP := fun s hs ↦
  differentiableWithinAt_id.add ((differentiableWithinAt_const _).mul (differentiableOn_Lξ s hs))

lemma differentiableOn_γt (κ : ℝ) : DifferentiableOn ℂ (γt κ) UHP := fun s hs ↦
  (differentiableOn_γξ s hs).mul ((((differentiableWithinAt_id.sub
    (differentiableOn_Jξ κ s hs)).pow 2).div_const _).cexp)

lemma γt_ne_zero (κ : ℝ) {s : ℂ} (hs : 0 < s.im) : γt κ s ≠ 0 :=
  mul_ne_zero (γξ_ne_zero hs) (Complex.exp_ne_zero _)

/-- **B3**: `s ↦ Ξ_κ(J(s))/γt(s)` is holomorphic on the upper half-plane. -/
theorem differentiableOn_Ξ_J_div' (κ : ℝ) :
    DifferentiableOn ℂ (fun s ↦ Ξ κ (Jξ κ s) / γt κ s) {s : ℂ | 0 < s.im} :=
  ((differentiable_Ξ κ).comp_differentiableOn (differentiableOn_Jξ κ)).div
    (differentiableOn_γt κ) (fun _ hs ↦ γt_ne_zero κ hs)

end DBN
