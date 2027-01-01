/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import LeanPool.MandelbrotLocalConnectivity.Record
public import LeanPool.MandelbrotLocalConnectivity.Shrink

/-! # Sections 2.2 to 2.4 of [Jas26b]: the multiplier chart, the strip, the copy near its root

Deductions of Lemmas 2.2 to 2.7 from: Theorem 2.1, Lemma 5.3(a),(b), Proposition 3.1(b),
Proposition A.9 (NEW), the Koebe growth and distortion theorems and facts on wakes from [Mil00b]
(ACCEPTED). All inputs are hypotheses. The constants `r₁, C₀, R_T, r₀` are explicit functions of
`κ` and
`C₁`; the others are quantified before the components. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Chart

/-! ## Koebe -/

/-- PROVED (`koebe`; textbook): the growth and distortion theorems for univalent functions on the
unit disk. -/
def Koebe : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
  ∀ z : ℂ, ‖z‖ < 1 →
    ‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 2 ∧
    ‖deriv f z‖ ≤ ‖deriv f 0‖ * (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ∧
    ‖deriv f 0‖ * (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖

lemma Koebe.deriv_pos (hK : Koebe) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) : 0 < ‖deriv f 0‖ := by
  by_contra h
  have h0 : ‖deriv f 0‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
  have h2 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h1 := (hK f hf hi (1 / 2) h2).1
  rw [h0, zero_mul, zero_div] at h1
  have h3 := hi (by simpa using h2) (mem_ball_self one_pos)
    (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
  norm_num at h3

lemma hasDerivAt_invFunOn {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hi : InjOn f D) {z : ℂ} (hz : z ∈ D) (h0 : deriv f z ≠ 0) :
    HasDerivAt (Function.invFunOn f D) (deriv f z)⁻¹ (f z) := by
  have hs : HasStrictDerivAt f (deriv f z) z :=
    (hf.analyticAt (hD.mem_nhds hz)).hasStrictDerivAt
  refine (hs.to_local_left_inverse h0 ?_).hasDerivAt
  filter_upwards [hD.mem_nhds hz] with x hx using hi.leftInvOn_invFunOn hx

/-- Koebe's quarter theorem, from the lower distortion bound. -/
lemma Koebe.quarter_unit (hK : Koebe) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) : ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 := by
  set D : Set ℂ := ball 0 1
  have hD : IsOpen D := isOpen_ball
  have hs := hK.deriv_pos hf hi
  set s := ‖deriv f 0‖
  have hlow : ∀ z ∈ D, s * (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ := fun z hz =>
    (hK f hf hi z (by simpa [D] using hz)).2.2
  have hd0 : ∀ z ∈ D, deriv f z ≠ 0 := fun z hz => by
    have h1 : ‖z‖ < 1 := by simpa [D] using hz
    have : 0 < s * (1 - ‖z‖) / (1 + ‖z‖) ^ 3 := by
      have := norm_nonneg z
      have : 0 < 1 - ‖z‖ := by linarith
      positivity
    exact norm_pos_iff.1 (this.trans_le (hlow z hz))
  have hop : IsOpen (f '' D) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hs' : HasStrictDerivAt f (deriv f z) z := (hf.analyticAt (hD.mem_nhds hz)).hasStrictDerivAt
    rw [← hs'.map_nhds_eq (hd0 z hz)]
    exact image_mem_map (hD.mem_nhds hz)
  intro w hw
  by_contra hwn
  obtain ⟨y, hy, hyd⟩ := hop.isClosed_compl.exists_infDist_eq_dist ⟨w, hwn⟩ (f 0)
  set d := dist (f 0) y
  have hd : d < s / 4 := by
    rw [← hyd]
    refine (infDist_le_dist_of_mem hwn).trans_lt ?_
    rw [dist_comm]; exact hw
  have hball : ball (f 0) d ⊆ f '' D := by
    rw [← hyd]; exact disjoint_compl_right_iff_subset.1 disjoint_ball_infDist
  have hd' : ‖y - f 0‖ = d := by rw [← dist_eq_norm, dist_comm]
  obtain ⟨c, hc1, hc2⟩ := exists_between (show d / s < 1 / 4 by rw [div_lt_iff₀ hs]; linarith)
  have hc0 : 0 < c := (div_nonneg dist_nonneg hs.le).trans_lt hc1
  set g := Function.invFunOn f D
  set γ : ℝ → ℂ := fun t => f 0 + t * (y - f 0)
  have hγ : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 → γ t ∈ f '' D := fun t ht => by
    rcases eq_or_ne d 0 with h0 | h0
    · have : y = f 0 := by rw [h0, norm_eq_zero, sub_eq_zero] at hd'; exact hd'
      exact absurd ⟨0, mem_ball_self one_pos, this.symm⟩ hy
    · refine hball ?_
      rw [mem_ball_iff_norm]
      simp only [γ, add_sub_cancel_left, norm_mul, hd', Complex.norm_real, Real.norm_of_nonneg ht.1]
      have : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      nlinarith [ht.2]
  set S : ℝ → ℝ := fun t => √(1 - 4 * (c * t))
  have hSpos : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 0 < 1 - 4 * (c * t) := fun t ht => by nlinarith [ht.1,
      ht.2]
  set B : ℝ → ℝ := fun t => (1 - S t) / (1 + S t)
  have hSd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt S (-(4 * c) / (2 * S t)) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - 4 * (c * t)) (-(4 * c)) t := by
      simpa using (((hasDerivAt_id t).const_mul c).const_mul 4).const_sub 1
    exact h1.sqrt (hSpos t ht).ne'
  have hBd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt B (c * (4 / (S t * (1 + S t) ^ 2))) t := fun t ht => by
    have hS0 : 0 < S t := Real.sqrt_pos.2 (hSpos t ht)
    have h1 := ((hSd t ht).const_sub 1).div ((hSd t ht).const_add 1) (by positivity)
    refine h1.congr_deriv ?_
    field_simp; ring
  have hh : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt (fun t => g (γ t)) ((y - f 0) * (deriv f (g (γ t)))⁻¹)
      t := by
    intro t ht
    have h1 : HasDerivAt γ (y - f 0) t := by
      have := ((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const (y - f 0)).const_add (f 0)
      rw [one_mul] at this
      exact this
    have h2 := hasDerivAt_invFunOn hD hf hi (Function.invFunOn_mem (hγ t ht)) (hd0 _
        (Function.invFunOn_mem (hγ t ht)))
    rw [Function.invFunOn_eq (hγ t ht)] at h2
    rw [mul_comm]
    exact h2.comp_of_eq (h := γ) t h1 rfl
  have hkey : ∀ T ∈ Ico (0 : ℝ) 1, ‖g (γ T)‖ ≤ B T := by
    intro T hT
    have hsub : ∀ t ∈ Icc 0 T, t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := 0) (b := T)
      (f := fun t => g (γ t)) (f' := fun t => (y - f 0) * (deriv f (g (γ t)))⁻¹)
      (B := B) (B' := fun t => c * (4 / (S t * (1 + S t) ^ 2)))
      (fun t ht => (hh t (hsub t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (hsub t (Ico_subset_Icc_self ht))).hasDerivWithinAt) ?_
      (fun t ht => (hBd t (Ico_subset_Icc_self (hsub t ht))).continuousAt.continuousWithinAt)
      (fun t ht => (hBd t (Ico_subset_Icc_self (hsub t (Ico_subset_Icc_self ht)))).hasDerivWithinAt)
      ?_ (right_mem_Icc.2 hT.1)
    · have : g (γ 0) = 0 := by
        simp only [γ, ofReal_zero, zero_mul, add_zero]
        exact hi.leftInvOn_invFunOn (mem_ball_self one_pos)
      simp [this, B, S]
    · intro t ht hteq
      have ht1 := hsub t (Ico_subset_Icc_self ht)
      have hS0 : 0 < S t := Real.sqrt_pos.2 (hSpos t (Ico_subset_Icc_self ht1))
      have hl := hlow _ (Function.invFunOn_mem (hγ t ht1))
      change s * (1 - ‖g (γ t)‖) / (1 + ‖g (γ t)‖) ^ 3 ≤ ‖deriv f (g (γ t))‖ at hl
      have e1 : (1 - B t) / (1 + B t) ^ 3 = S t * (1 + S t) ^ 2 / 4 := by
        simp only [B]; field_simp; ring
      change ‖g (γ t)‖ = B t at hteq
      rw [hteq, mul_div_assoc, e1] at hl
      rw [norm_mul, norm_inv, hd']
      have hq : 0 < S t * (1 + S t) ^ 2 / 4 := by positivity
      calc d * ‖deriv f (g (γ t))‖⁻¹ ≤ d * (s * (S t * (1 + S t) ^ 2 / 4))⁻¹ := by
            gcongr
        _ = d / s * (4 / (S t * (1 + S t) ^ 2)) := by field_simp
        _ < _ := by gcongr
  -- the limit point `y` is in the image
  have hS1 : 0 < S 1 := Real.sqrt_pos.2 (hSpos 1 (by simp))
  have hB1 : B 1 < 1 := by simp only [B]; rw [div_lt_one (by positivity)]; linarith
  have hBmono : ∀ t ∈ Ico (0 : ℝ) 1, B t ≤ B 1 := fun t ht => by
    have h1 : S 1 ≤ S t := Real.sqrt_le_sqrt (by nlinarith [ht.2])
    simp only [B]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsubD : closedBall (0 : ℂ) (B 1) ⊆ D := closedBall_subset_ball hB1
  have hcomp : IsClosed (f '' closedBall 0 (B 1)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hf.continuousOn.mono hsubD)).isClosed
  have hγc : Tendsto γ (𝓝[<] 1) (𝓝 y) := by
    have : ContinuousAt γ 1 := by fun_prop
    have h1 : γ 1 = y := by simp [γ]
    rw [← h1]; exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hyin : y ∈ f '' closedBall 0 (B 1) := by
    refine hcomp.mem_of_tendsto hγc ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    exact ⟨g (γ t), by simpa using (hkey t ht).trans (hBmono t ht), Function.invFunOn_eq (hγ t ht)⟩
  exact hy (image_mono hsubD hyin)

section scaled
variable {f : ℂ → ℂ} {a : ℂ} {R : ℝ}

lemma scale_mem (hR : 0 < R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : a + R * z ∈ ball a R := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      hR.le]
  have : ‖z‖ < 1 := by simpa using hz
  nlinarith

lemma scale_diff (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R)) :
    DifferentiableOn ℂ (fun z => f (a + R * z)) (ball 0 1) :=
  hf.comp (by fun_prop) fun _ hz => scale_mem hR hz

lemma scale_inj (hR : 0 < R) (hi : InjOn f (ball a R)) :
    InjOn (fun z => f (a + R * z)) (ball 0 1) := fun x hx y hy h => by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  exact mul_left_cancel₀ hR' (add_left_cancel (hi (scale_mem hR hx) (scale_mem hR hy) h))

lemma scale_deriv (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun z => f (a + R * z)) z = R * deriv f (a + R * z) := by
  have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds (scale_mem hR hz))).hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => a + R * z) R z := by
    simpa using ((hasDerivAt_id z).const_mul (R : ℂ)).const_add a
  exact (h1.comp z h2).deriv.trans (mul_comm _ _)

/-- Koebe's quarter theorem in a disk of radius `R`. -/
lemma Koebe.quarter (hK : Koebe) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hi : InjOn f (ball a R)) : ball (f a) (R * ‖deriv f a‖ / 4) ⊆ f '' ball a R := by
  have h := hK.quarter_unit (scale_diff hR hf) (scale_inj hR hi)
  rw [scale_deriv hR hf (mem_ball_self one_pos)] at h
  simp only [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
  refine h.trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, scale_mem hR hz, rfl⟩

lemma Koebe.deriv_ne (hK : Koebe) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hi : InjOn f (ball a R)) : 0 < ‖deriv f a‖ := by
  have h := hK.deriv_pos (scale_diff hR hf) (scale_inj hR hi)
  rw [scale_deriv hR hf (mem_ball_self one_pos)] at h
  simp only [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
  exact pos_of_mul_pos_right h hR.le

/-- Distortion with a crude constant on the disk of radius `ρ R`. -/
lemma Koebe.dist (hK : Koebe) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hi : InjOn f (ball a R)) {ρ : ℝ} (hρ : ρ < 1) {w : ℂ} (hw : ‖w - a‖ ≤ ρ * R) :
    ‖deriv f w‖ ≤ 8 / (1 - ρ) ^ 3 * ‖deriv f a‖ ∧ ‖deriv f a‖ ≤ 8 / (1 - ρ) ^ 3 * ‖deriv f w‖ := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set z : ℂ := (w - a) / R
  have hzn : ‖z‖ ≤ ρ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; exact hw
  have hz1 : ‖z‖ < 1 := hzn.trans_lt hρ
  have hz : z ∈ ball (0 : ℂ) 1 := by simpa using hz1
  have hzw : a + R * z = w := by simp only [z]; field_simp; ring
  obtain ⟨-, h2, h3⟩ := hK _ (scale_diff hR hf) (scale_inj hR hi) z hz1
  rw [scale_deriv hR hf hz, scale_deriv hR hf (mem_ball_self one_pos), hzw] at h2 h3
  simp only [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at h2 h3
  have h0 := norm_nonneg z
  have hx := norm_nonneg (deriv f a)
  have hy := norm_nonneg (deriv f w)
  have p1 : 0 < 1 - ρ := by linarith
  have p2 : 0 < 1 - ‖z‖ := by linarith
  have h2' : ‖deriv f w‖ ≤ ‖deriv f a‖ * ((1 + ‖z‖) / (1 - ‖z‖) ^ 3) := by
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) hR; ring
  have h3' : ‖deriv f a‖ * ((1 - ‖z‖) / (1 + ‖z‖) ^ 3) ≤ ‖deriv f w‖ := by
    refine le_of_mul_le_mul_left (Eq.trans_le ?_ h3) hR; ring
  have q1 : (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ≤ 8 / (1 - ρ) ^ 3 := by gcongr; linarith
  have q2 : (1 - ρ) ^ 3 / 8 ≤ (1 - ‖z‖) / (1 + ‖z‖) ^ 3 := by
    have c1 : (1 - ρ) ^ 3 ≤ 1 - ‖z‖ := by
      have : (1 - ρ) ^ 3 ≤ (1 - ‖z‖) ^ 3 := by gcongr
      nlinarith [mul_nonneg h0 p2.le, mul_nonneg (mul_nonneg h0 p2.le) p2.le]
    have c2 : (1 + ‖z‖) ^ 3 ≤ 8 := by
      calc (1 + ‖z‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
        _ = 8 := by norm_num
    gcongr
  refine ⟨h2'.trans ?_, ?_⟩
  · rw [mul_comm]; gcongr
  · have q3 : ‖deriv f a‖ * ((1 - ρ) ^ 3 / 8) ≤ ‖deriv f w‖ := le_trans (by gcongr) h3'
    calc ‖deriv f a‖ = 8 / (1 - ρ) ^ 3 * (‖deriv f a‖ * ((1 - ρ) ^ 3 / 8)) := by field_simp
      _ ≤ _ := by gcongr

end scaled

/-! ## Theorem 2.1 as a hypothesis, and Lemma 2.2 -/

/-- `ψ` is the multiplier chart of a satellite component `H = ψ(𝔻)`. `diff`, `inj_circle`: [Jas26b,
Theorem 2.1], NEW. `inj`: `ψ` is the inverse of the multiplier map on `H` (Douady-Hubbard),
ACCEPTED.
PROVED where used (`SatChart.theorem_2_1`); the labels give the origin. -/
structure IsChart (κ : ℝ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 (1 + κ))
  inj : InjOn ψ (ball 0 1)
  inj_circle : ∀ ξ : ℂ, ‖ξ‖ = 1 → InjOn ψ (ball ξ κ)

/-- The chart of the main cardioid. -/
noncomputable def cardioid (μ : ℂ) : ℂ := μ / 2 - μ ^ 2 / 4

/-- The chart of the main cardioid or of a satellite component. -/
def IsChart' (κ : ℝ) (ψ : ℂ → ℂ) : Prop := IsChart κ ψ ∨ ψ = cardioid

lemma cardioid_deriv (μ : ℂ) : deriv cardioid μ = (1 - μ) / 2 := by
  have : HasDerivAt cardioid (1 / 2 - 2 * μ / 4) μ := by
    simpa [cardioid] using! ((hasDerivAt_id μ).div_const 2).sub ((hasDerivAt_pow 2 μ).div_const 4)
  rw [this.deriv]; ring

lemma cardioid_diff : Differentiable ℂ cardioid := by unfold cardioid; fun_prop

lemma IsChart'.diff {κ : ℝ} {ψ : ℂ → ℂ} (h : IsChart' κ ψ) : DifferentiableOn ℂ ψ (ball 0 (1 + κ))
    := by
  rcases h with h | rfl
  exacts [h.diff, cardioid_diff.differentiableOn]

lemma IsChart'.inj {κ : ℝ} {ψ : ℂ → ℂ} (h : IsChart' κ ψ) : InjOn ψ (ball 0 1) := by
  rcases h with h | rfl
  · exact h.inj
  · intro x hx y hy hxy
    have hx' : ‖x‖ < 1 := by simpa using hx
    have hy' : ‖y‖ < 1 := by simpa using hy
    have h1 : (x - y) * (2 - (x + y)) = 0 := by
      simp only [cardioid] at hxy; linear_combination 4 * hxy
    rcases mul_eq_zero.1 h1 with h | h
    · exact sub_eq_zero.1 h
    · have h2 : ‖x + y‖ = 2 := by rw [← sub_eq_zero.1 h]; norm_num
      linarith [norm_add_le x y]

/-- A bound for the derivative on `D(0, 1 + κ/2)` bounds increments. -/
lemma incr_le {κ A : ℝ} (hκ : 0 < κ) {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 (1 + κ)))
    (hA : ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 → ‖deriv ψ μ‖ ≤ A) {x y : ℂ} (hx : ‖x‖ < 1 + κ / 2)
    (hy : ‖y‖ < 1 + κ / 2) : ‖ψ y - ψ x‖ ≤ A * ‖y - x‖ := by
  refine (convex_ball (0 : ℂ) (1 + κ / 2)).norm_image_sub_le_of_norm_deriv_le (fun μ hμ => ?_)
    (fun μ hμ => hA μ (by simpa using hμ)) (by simpa using hx) (by simpa using hy)
  refine hd.differentiableAt (isOpen_ball.mem_nhds ?_)
  exact ball_subset_ball (by linarith) hμ

/-- The derivative bounds of Lemma 2.2(a), with their constant `A`. -/
lemma chart_deriv (hK : Koebe) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ψ : ℂ → ℂ, IsChart κ ψ → ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 →
      ‖deriv ψ μ‖ ≤ A * ‖deriv ψ 0‖ ∧ ‖deriv ψ 0‖ ≤ A * ‖deriv ψ μ‖ := by
  obtain ⟨h0, h1⟩ := hκ
  set K₁ : ℝ := 8 / (1 - (1 - κ / 8)) ^ 3
  set K₂ : ℝ := 8 / (1 - 3 / 4) ^ 3
  have hK₁ : 1 ≤ K₁ := by
    simp only [K₁]
    rw [one_le_div (by norm_num; positivity)]
    have : (1 - (1 - κ / 8)) ^ 3 ≤ 1 ^ 3 := by gcongr <;> linarith
    linarith
  have hK₂ : 1 ≤ K₂ := by norm_num [K₂]
  refine ⟨K₂ * K₂ * K₁, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK₂ hK₂) hK₁,
    fun ψ hψ μ hμ => ?_⟩
  have hs := norm_nonneg (deriv ψ 0)
  have hm := norm_nonneg (deriv ψ μ)
  have hin : ∀ w : ℂ, ‖w‖ ≤ 1 - κ / 8 →
      ‖deriv ψ w‖ ≤ K₁ * ‖deriv ψ 0‖ ∧ ‖deriv ψ 0‖ ≤ K₁ * ‖deriv ψ w‖ := fun w hw =>
    hK.dist one_pos (hψ.diff.mono (ball_subset_ball (by linarith))) hψ.inj (by linarith)
      (by simpa using hw)
  have hK₂' : 1 ≤ K₂ * K₂ := one_le_mul_of_one_le_of_one_le hK₂ hK₂
  by_cases hc : ‖μ‖ ≤ 1 - κ / 8
  · obtain ⟨a1, a2⟩ := hin μ hc
    refine ⟨a1.trans ?_, a2.trans ?_⟩ <;>
    · gcongr
      exact le_mul_of_one_le_left (by linarith) hK₂'
  · push Not at hc
    have hμ0 : 0 < ‖μ‖ := by linarith
    have hμ0' : (‖μ‖ : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
    set ξ : ℂ := μ / ‖μ‖
    have hξ : ‖ξ‖ = 1 := by simp [ξ, div_self hμ0.ne']
    have hballξ : ball ξ κ ⊆ ball 0 (1 + κ) := fun w hw => by
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖w - ξ + ξ‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - ξ‖ + ‖ξ‖ := norm_add_le _ _
        _ < _ := by rw [hξ]; linarith
    have hnear : ∀ w : ℂ, ‖w - ξ‖ ≤ 3 / 4 * κ →
        ‖deriv ψ w‖ ≤ K₂ * ‖deriv ψ ξ‖ ∧ ‖deriv ψ ξ‖ ≤ K₂ * ‖deriv ψ w‖ := fun w hw =>
      hK.dist h0 (hψ.diff.mono hballξ) (hψ.inj_circle ξ hξ) (by norm_num) hw
    have hray : ∀ x : ℝ, ‖(x : ℂ) * ξ - ξ‖ = |x - 1| := fun x => by
      have : (x : ℂ) * ξ - ξ = ((x - 1 : ℝ) : ℂ) * ξ := by push_cast; ring
      rw [this, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hμξ : μ = (‖μ‖ : ℂ) * ξ := by simp only [ξ]; field_simp
    obtain ⟨b1, b2⟩ := hnear μ (by
      rw [hμξ, hray, abs_le]; constructor <;> linarith)
    obtain ⟨c1, c2⟩ := hnear (((1 - κ / 8 : ℝ) : ℂ) * ξ) (by
      rw [hray, abs_le]; constructor <;> linarith)
    obtain ⟨d1, d2⟩ := hin (((1 - κ / 8 : ℝ) : ℂ) * ξ) (by
      rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)])
    have hK0 : 0 ≤ K₂ := by linarith
    have hK1 : 0 ≤ K₁ := by linarith
    constructor
    · calc ‖deriv ψ μ‖ ≤ K₂ * (K₂ * (K₁ * ‖deriv ψ 0‖)) := b1.trans (by gcongr; exact c2.trans (by
        gcongr))
        _ = _ := by ring
    · calc ‖deriv ψ 0‖ ≤ K₁ * (K₂ * (K₂ * ‖deriv ψ μ‖)) := d2.trans (by gcongr; exact c1.trans (by
        gcongr))
        _ = _ := by ring

/-- `s_H` for the main cardioid. -/
lemma cardioid_s : ‖deriv cardioid 0‖ = 1 / 2 := by rw [cardioid_deriv]; norm_num

/-- **Lemma 2.2.** `s = ‖deriv ψ 0‖`. In (b) the formula (2.1) (Proposition A.9, NEW) is the last
hypothesis
and `ψ' 1 = ψ ξ` says that `H'` is attached at `ψ ξ`. `s > 0` is added to the conclusion. -/
theorem lemma_2_2 (hK : Koebe) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ C : ℝ, 1 ≤ C ∧
    -- (a), satellite components
    (∀ ψ : ℂ → ℂ, IsChart κ ψ → 0 < ‖deriv ψ 0‖ ∧
      (∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 → ‖deriv ψ 0‖ / C ≤ ‖deriv ψ μ‖ ∧ ‖deriv ψ μ‖ ≤ C * ‖deriv ψ 0‖ ∧
        ‖ψ μ - ψ 0‖ ≤ C * ‖deriv ψ 0‖) ∧
      (∀ ξ μ : ℂ, ‖ξ‖ = 1 → ‖μ - ξ‖ ≤ κ / 2 → ‖μ - ξ‖ ≤ C * ‖ψ μ - ψ ξ‖ / ‖deriv ψ 0‖) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → ball (ψ ξ) (‖deriv ψ 0‖ / C) ⊆ ψ '' ball ξ (κ / 2)) ∧
      ball (ψ 0) (‖deriv ψ 0‖ / 4) ⊆ ψ '' ball 0 1) ∧
    -- (a), the main cardioid
    (∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 → ‖deriv cardioid μ‖ ≤ C * ‖deriv cardioid 0‖ ∧
      ‖cardioid μ - cardioid 0‖ ≤ C * ‖deriv cardioid 0‖) ∧
    -- (b)
    (∀ (ψ ψ' : ℂ → ℂ) (q : ℕ) (ξ : ℂ), IsChart' κ ψ → IsChart κ ψ' → 2 ≤ q → IsPrimitiveRoot ξ q →
      ψ' 1 = ψ ξ → deriv ψ' 1 = -(ξ * deriv ψ ξ) / q ^ 2 →
      ‖deriv ψ' 0‖ ≤ C * ‖deriv ψ 0‖ / q ^ 2 ∧
      ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 → ψ' μ ∈ ball (ψ ξ) (C * ‖deriv ψ 0‖ / q ^ 2)) := by
  obtain ⟨A₀, hA₀, hd₀⟩ := chart_deriv hK hκ
  obtain ⟨h0, h1⟩ := hκ
  -- one constant for all derivative bounds
  set A : ℝ := max A₀ 3
  have hA3 : 3 ≤ A := le_max_right _ _
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hd : ∀ ψ : ℂ → ℂ, IsChart κ ψ → ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 →
      ‖deriv ψ μ‖ ≤ A * ‖deriv ψ 0‖ ∧ ‖deriv ψ 0‖ ≤ A * ‖deriv ψ μ‖ := fun ψ hψ μ hμ => by
    obtain ⟨a, b⟩ := hd₀ ψ hψ μ hμ
    exact ⟨a.trans (by gcongr; exact le_max_left _ _), b.trans (by gcongr; exact le_max_left _ _)⟩
  have hcard : ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 → ‖deriv cardioid μ‖ ≤ A * ‖deriv cardioid 0‖ := by
    intro μ hμ
    rw [cardioid_s, cardioid_deriv, norm_div]
    have := norm_sub_le (1 : ℂ) μ
    rw [norm_one] at this
    norm_num
    linarith
  have hd' : ∀ ψ : ℂ → ℂ, IsChart' κ ψ → ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 →
      ‖deriv ψ μ‖ ≤ A * ‖deriv ψ 0‖ := fun ψ hψ μ hμ => by
    rcases hψ with hψ | rfl
    exacts [(hd ψ hψ μ hμ).1, hcard μ hμ]
  have hpos : ∀ ψ : ℂ → ℂ, IsChart' κ ψ → 0 < ‖deriv ψ 0‖ := fun ψ hψ =>
    hK.deriv_pos (hψ.diff.mono (ball_subset_ball (by linarith))) hψ.inj
  have hκ0 : ‖(0 : ℂ)‖ < 1 + κ / 2 := by simp; linarith
  have hincr0 : ∀ ψ : ℂ → ℂ, IsChart' κ ψ → ∀ μ : ℂ, ‖μ‖ < 1 + κ / 2 →
      ‖ψ μ - ψ 0‖ ≤ 2 * A * ‖deriv ψ 0‖ := fun ψ hψ μ hμ => by
    have h2 := incr_le h0 hψ.diff (hd' ψ hψ) hκ0 hμ
    rw [sub_zero] at h2
    have := (hpos ψ hψ).le
    calc _ ≤ A * ‖deriv ψ 0‖ * ‖μ‖ := h2
      _ ≤ A * ‖deriv ψ 0‖ * 2 := by gcongr; linarith
      _ = _ := by ring
  set C : ℝ := 8 * A ^ 3 / κ
  have hA13 : A ≤ A ^ 3 := le_self_pow₀ hA1 (by norm_num)
  have hC8 : 16 * A ^ 3 ≤ C := by
    simp only [C]; rw [le_div_iff₀ h0]; nlinarith [pow_pos hA0 3]
  have hCA : 2 * A ≤ C := by nlinarith
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hCκ : 8 * A / κ ≤ C := by simp only [C]; gcongr
  -- the quarter theorem about a point of the circle
  have hcov : ∀ ψ : ℂ → ℂ, IsChart κ ψ → ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ κ →
      ball (ψ ξ) (r * ‖deriv ψ 0‖ / (4 * A)) ⊆ ψ '' ball ξ r := by
    intro ψ hψ ξ hξ r hr hrκ
    have hsub : ball ξ r ⊆ ball 0 (1 + κ) := fun w hw => by
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖w - ξ + ξ‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - ξ‖ + ‖ξ‖ := norm_add_le _ _
        _ < _ := by rw [hξ]; linarith
    refine (ball_subset_ball ?_).trans (hK.quarter hr (hψ.diff.mono hsub)
      ((hψ.inj_circle ξ hξ).mono (ball_subset_ball hrκ)))
    have := (hd ψ hψ ξ (by rw [hξ]; linarith)).2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc r * ‖deriv ψ 0‖ * 4 ≤ r * (A * ‖deriv ψ ξ‖) * 4 := by gcongr
      _ = _ := by ring
  refine ⟨C, hC1, fun ψ hψ => ⟨hpos ψ (.inl hψ), fun μ hμ => ⟨?_, ?_, ?_⟩, fun ξ μ hξ hμ => ?_,
    fun ξ hξ => ?_, ?_⟩, fun μ hμ => ⟨?_, ?_⟩, fun ψ ψ' q ξ hψ hψ' hq hξ hroot hder => ?_⟩
  · rw [div_le_iff₀ hC0, mul_comm]
    exact (hd ψ hψ μ hμ).2.trans (by gcongr; linarith)
  · exact (hd ψ hψ μ hμ).1.trans (by gcongr; linarith)
  · exact (hincr0 ψ (.inl hψ) μ hμ).trans (by gcongr)
  · -- inverse Lipschitz bound: `ψ μ` is not covered by the smaller disk about `ξ`
    have hs := hpos ψ (.inl hψ)
    rcases eq_or_ne μ ξ with rfl | hne
    · simp
    have hr : 0 < ‖μ - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have key : ‖μ - ξ‖ * ‖deriv ψ 0‖ / (4 * A) ≤ ‖ψ μ - ψ ξ‖ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨w, hw, hwμ⟩ := hcov ψ hψ ξ hξ _ hr (by linarith) (mem_ball_iff_norm.2 hcon)
      have hwb := mem_ball_iff_norm.1 hw
      have := hψ.inj_circle ξ hξ (mem_ball_iff_norm.2 (by linarith)) (mem_ball_iff_norm.2 (by
          linarith)) hwμ
      rw [this] at hwb
      exact lt_irrefl _ hwb
    rw [div_le_iff₀ (by positivity)] at key
    rw [le_div_iff₀ hs]
    refine key.trans ?_
    rw [mul_comm]
    gcongr
    nlinarith
  · refine (ball_subset_ball ?_).trans (hcov ψ hψ ξ hξ (κ / 2) (by linarith) (by linarith))
    have e : κ / 2 * ‖deriv ψ 0‖ / (4 * A) = ‖deriv ψ 0‖ / (8 * A / κ) := by field_simp; ring
    rw [e]
    gcongr
  · exact hK.quarter_unit (hψ.diff.mono (ball_subset_ball (by linarith))) hψ.inj
  · exact (hcard μ hμ).trans (by gcongr; linarith)
  · exact (hincr0 _ (.inr rfl) μ hμ).trans (by gcongr)
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
    have hs := hpos ψ hψ
    have hs' := hpos ψ' (.inl hψ')
    have h11 : ‖(1 : ℂ)‖ < 1 + κ / 2 := by rw [norm_one]; linarith
    have e1 : ‖deriv ψ' 1‖ = ‖deriv ψ ξ‖ / q ^ 2 := by
      rw [hder, norm_div, norm_neg, norm_mul, hξ1, one_mul]; simp
    have e2 : ‖deriv ψ' 0‖ ≤ A ^ 2 * ‖deriv ψ 0‖ / q ^ 2 := by
      calc ‖deriv ψ' 0‖ ≤ A * (‖deriv ψ ξ‖ / q ^ 2) := e1 ▸ (hd ψ' hψ' 1 h11).2
        _ ≤ A * (A * ‖deriv ψ 0‖ / q ^ 2) := by gcongr; exact hd' ψ hψ ξ (by rw [hξ1]; linarith)
        _ = _ := by ring
    have hA23 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
    have hA3p : 0 < A ^ 3 := by positivity
    refine ⟨e2.trans (by gcongr; linarith), fun μ hμ => ?_⟩
    rw [mem_ball_iff_norm, ← hroot]
    have h2 := incr_le h0 hψ'.diff (fun w hw => (hd ψ' hψ' w hw).1) h11 hμ
    have h3 : ‖μ - 1‖ ≤ 3 := by
      have := norm_sub_le μ 1
      rw [norm_one] at this; linarith
    calc _ ≤ A * ‖deriv ψ' 0‖ * ‖μ - 1‖ := h2
      _ ≤ A * (A ^ 2 * ‖deriv ψ 0‖ / q ^ 2) * 3 := by gcongr
      _ = 3 * A ^ 3 * ‖deriv ψ 0‖ / q ^ 2 := by ring
      _ < C * ‖deriv ψ 0‖ / q ^ 2 := by gcongr; linarith

/-! ## Section 2.3: the strip -/

/-- `H = ψ(𝔻)` is attached to `H⁻ = ψp(𝔻)` at the point `ψp ξ`, with `ξ` of order `k`. `m c` is
the multiplier
at `c` of the cycle that is attracting in `H⁻`, on `H⁻`, near the root `ψ 1` and on the wake `W`
of `H`. -/
structure Attached (κ C₁ : ℝ) (ψp ψ : ℂ → ℂ) (k : ℕ) (ξ : ℂ) (Z m : ℂ → ℂ) (W : Set ℂ) : Prop where
  /-- Theorem 2.1 (NEW) for the parent, or the parent is the main cardioid -/
  parent : IsChart' κ ψp
  /-- Theorem 2.1 (NEW) for `H` -/
  chart : IsChart κ ψ
  two_le : 2 ≤ k
  prim : IsPrimitiveRoot ξ k
  /-- `H` is attached at `ψp ξ` (definition) -/
  root : ψ 1 = ψp ξ
  /-- Lemma 5.3(a) (NEW): `Z = k² log (μ₋ / ξ)` is holomorphic on `D(0, 1 + 1/C₁)` -/
  Z_diff : DifferentiableOn ℂ Z (ball 0 (1 + 1 / C₁))
  /-- normalization of the logarithm -/
  Z_one : Z 1 = 0
  /-- (2.2), Lemma 5.3(b) (NEW) -/
  Z_near : ∀ μ : ℂ, ‖μ - 1‖ < 1 / C₁ → ‖Z μ - (1 - μ)‖ ≤ C₁ * ‖1 - μ‖ ^ 2
  /-- (2.2), Lemma 5.3(a) (NEW) -/
  Z_bdd : ∀ μ : ℂ, ‖μ‖ < 1 + 1 / C₁ → ‖Z μ‖ ≤ C₁
  /-- near `μ = 1`, `μ₋(μ) = ξ exp (Z μ / k²)` is the multiplier of the same cycle at `ψ μ`:
  definition of `Z`
  in Lemma 5.3(a) (NEW), and uniqueness of the cycle near the root since `ξ ≠ 1` (ACCEPTED) -/
  mult : ∀ᶠ μ in 𝓝 (1 : ℂ), m (ψ μ) = ξ * exp (Z μ / k ^ 2)
  /-- the cycle continues holomorphically near the root of `H` [Mil00b, Cor. 9.2] (ACCEPTED) -/
  m_an : AnalyticAt ℂ m (ψ 1)
  /-- in `H⁻` the cycle is attracting and `ψp` is the inverse of its multiplier (ACCEPTED) -/
  m_parent : ∀ c ∈ ψp '' ball 0 1, ‖m c‖ < 1 ∧ ψp (m c) = c
  /-- the wake of `H` is open (definition) and contains `H` (ACCEPTED) -/
  wake_open : IsOpen W
  sub_wake : ψ '' ball 0 1 ⊆ W
  /-- in the wake of `H` the cycle that is attracting in `H⁻` is repelling [Mil00b, Cor. 9.2]
  (ACCEPTED) -/
  m_wake : ∀ c ∈ W, 1 < ‖m c‖

/-- `r₁` of the paper. -/
noncomputable def r₁ (κ C₁ : ℝ) : ℝ := min κ (1 / C₁) / 2
/-- `C₀` of Lemma 2.3. -/
noncomputable def C₀ (C₁ : ℝ) : ℝ := 2 * π * (4 * C₁ + 1)
/-- `R_T` of Lemma 2.3. -/
noncomputable def RT (κ C₁ : ℝ) : ℝ := max (2 * C₀ C₁) (4 * π / r₁ κ C₁ + 1)

section constants
variable {κ C₁ : ℝ}

lemma r₁_pos (hκ : 0 < κ) (hC : 0 < C₁) : 0 < r₁ κ C₁ := by unfold r₁; positivity
lemma r₁_le (κ C₁ : ℝ) : 2 * r₁ κ C₁ ≤ κ ∧ 2 * r₁ κ C₁ ≤ 1 / C₁ := by
  unfold r₁; constructor
  · linarith [min_le_left κ (1 / C₁)]
  · linarith [min_le_right κ (1 / C₁)]
lemma C₀_pos (hC : 0 < C₁) : 0 < C₀ C₁ := by unfold C₀; positivity
lemma RT_pos (hC : 0 < C₁) : 0 < RT κ C₁ :=
  lt_max_of_lt_left (by have := C₀_pos hC; positivity)

/-- `|v| < 2π/R_T` in usable form. -/
lemma small_v (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁) {v : ℂ} (hv : ‖v‖ < 2 * π / RT κ C₁) :
    2 * ‖v‖ < r₁ κ C₁ ∧ C₀ C₁ * ‖v‖ / (2 * π) ≤ 1 / 2 ∧ ‖v‖ ≤ 1 := by
  have hr := r₁_pos hκ.1 hC
  have h0 := C₀_pos hC
  have hR := RT_pos (κ := κ) hC
  have hvR : ‖v‖ * RT κ C₁ < 2 * π := by rwa [lt_div_iff₀ hR] at hv
  have hn := norm_nonneg v
  have h1 : 2 * ‖v‖ < r₁ κ C₁ := by
    have h2 : ‖v‖ * (4 * π / r₁ κ C₁) < 2 * π := by
      refine lt_of_le_of_lt ?_ hvR
      gcongr
      exact (by linarith : 4 * π / r₁ κ C₁ ≤ 4 * π / r₁ κ C₁ + 1).trans (le_max_right _ _)
    rw [mul_div_assoc', div_lt_iff₀ hr] at h2
    nlinarith [Real.pi_pos]
  refine ⟨h1, ?_, by have := (r₁_le κ C₁).1; linarith [hκ.2]⟩
  have h3 : ‖v‖ * (2 * C₀ C₁) ≤ 2 * π :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hn).trans hvR.le
  rw [div_le_iff₀ (by positivity)]
  linarith

end constants

lemma T_re_im (v : ℂ) : (2 * π * I / v).re = 2 * π * v.im / ‖v‖ ^ 2 ∧
    (2 * π * I / v).im = 2 * π * v.re / ‖v‖ ^ 2 := by
  simp only [Complex.div_re, Complex.div_im, ← Complex.normSq_eq_norm_sq]
  constructor <;> simp

/-- An injective chart maps the disk to an open set. -/
lemma isOpen_image_disk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0
    1)) :
    IsOpen (f '' ball 0 1) := by
  rcases (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with
    ⟨w, hw⟩ | h
  · have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    have := hi h2 (mem_ball_self one_pos) ((hw _ h2).trans (hw _ (mem_ball_self one_pos)).symm)
    norm_num at this
  · exact h _ subset_rfl isOpen_ball

lemma mem_closure_disk {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ξ ∈ closure (ball (0 : ℂ) 1) := by
  rw [closure_ball _ one_ne_zero]; simp [hξ]

lemma image_mem_closure {κ : ℝ} (hκ : 0 < κ) {ψ : ℂ → ℂ} (h : DifferentiableOn ℂ ψ (ball 0 (1 +
    κ))) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) : ψ ξ ∈ closure (ψ '' ball 0 1) := by
  have hc : ContinuousAt ψ ξ := (h.differentiableAt (isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, hξ]; linarith))).continuousAt
  exact hc.continuousWithinAt.mem_closure_image (mem_closure_disk hξ)

namespace Attached
variable {κ C₁ : ℝ} {ψp ψ : ℂ → ℂ} {k : ℕ} {ξ : ℂ} {Z m : ℂ → ℂ} {W : Set ℂ}

lemma norm_xi (A : Attached κ C₁ ψp ψ k ξ Z m W) : ‖ξ‖ = 1 :=
  A.prim.norm'_eq_one (by have := A.two_le; omega)

lemma m_root (A : Attached κ C₁ ψp ψ k ξ Z m W) : m (ψ 1) = ξ := by
  have := A.mult.self_of_nhds
  rwa [A.Z_one, zero_div, exp_zero, mul_one] at this

/-- (2.4), on any connected open set `U ∋ 1` where `|μ₋| < 1 + κ`: `ψp (μ₋ μ) = ψ μ`. -/
theorem chart_comp (hκ : 0 < κ) (A : Attached κ C₁ ψp ψ k ξ Z m W) {U : Set ℂ}
    (hU : IsOpen U)
    (hUc : IsPreconnected U) (h1 : (1 : ℂ) ∈ U) (hUκ : U ⊆ ball 0 (1 + κ)) (hUC : U ⊆ ball 0 (1 +
        1 / C₁))
    (hm : ∀ μ ∈ U, ‖ξ * exp (Z μ / k ^ 2)‖ < 1 + κ) :
    EqOn (fun μ => ψp (ξ * exp (Z μ / k ^ 2))) ψ U := by
  have hξ := A.norm_xi
  have hξb : ξ ∈ ball (0 : ℂ) (1 + κ) := by rw [mem_ball_zero_iff, hξ]; linarith
  have hψ1 : AnalyticAt ℂ ψ 1 :=
    A.chart.diff.analyticAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, norm_one]; linarith))
  -- near the root, `ψp ∘ m = id`: it holds on `H⁻`, which accumulates at the root
  have hnear : ∀ᶠ c in 𝓝 (ψ 1), ψp (m c) = c := by
    have hanp : AnalyticAt ℂ ψp (m (ψ 1)) := by
      rw [A.m_root]; exact A.parent.diff.analyticAt (isOpen_ball.mem_nhds hξb)
    refine ((hanp.comp A.m_an).frequently_eq_iff_eventually_eq analyticAt_id).1 ?_
    have hcl : ψ 1 ∈ closure (ψp '' ball 0 1) := by
      rw [A.root]; exact image_mem_closure hκ A.parent.diff hξ
    have hnot : ψ 1 ∉ ψp '' ball 0 1 := fun h => by
      have := (A.m_parent _ h).1
      rw [A.m_root, hξ] at this
      exact lt_irrefl _ this
    rw [frequently_nhdsWithin_iff]
    refine (mem_closure_iff_frequently.1 hcl).mono fun c hc => ⟨(A.m_parent c hc).2, ?_⟩
    rintro rfl; exact hnot hc
  have hev : (fun μ => ψp (ξ * exp (Z μ / k ^ 2))) =ᶠ[𝓝 1] ψ := by
    filter_upwards [A.mult, hψ1.continuousAt.eventually hnear] with μ h2 h3
    rw [← h2]; exact h3
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ hUc h1 hev
  · refine DifferentiableOn.analyticOnNhd (A.parent.diff.comp ?_ fun μ hμ => ?_) hU
    · exact (((A.Z_diff.mono hUC).div_const _).cexp).const_mul ξ
    · simpa using hm μ hμ
  · exact (A.chart.diff.mono hUκ).analyticOnNhd hU

/-- `|exp (Z/k²)| < 1 + κ` when `|Z| ≤ κ`. -/
lemma norm_mult_lt (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (A : Attached κ C₁ ψp ψ k ξ Z m W) {z : ℂ}
    (hz : ‖z‖ ≤ κ) :
    ‖ξ * exp (z / k ^ 2)‖ < 1 + κ := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast A.two_le
  rw [norm_mul, A.norm_xi, one_mul]
  have h1 : ‖z / (k : ℂ) ^ 2‖ ≤ κ / 4 := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact div_le_div₀ hκ.1.le hz (by norm_num) this
  have h2 := Complex.norm_exp_sub_one_le (h1.trans (by linarith [hκ.2]))
  have h3 := norm_sub_norm_le (exp (z / (k : ℂ) ^ 2)) 1
  rw [norm_one] at h3
  linarith [hκ.1]

/-- `|Z| ≤ 2|1 - μ|` on `D(1, 1/C₁)`. -/
lemma Z_le (hC : 0 < C₁) (A : Attached κ C₁ ψp ψ k ξ Z m W) {μ : ℂ} (hμ : ‖μ - 1‖ < 1 / C₁) :
    ‖Z μ‖ ≤ 2 * ‖1 - μ‖ := by
  have h1 := A.Z_near μ hμ
  have h2 := norm_add_le (Z μ - (1 - μ)) (1 - μ)
  rw [sub_add_cancel] at h2
  rw [norm_sub_rev, lt_div_iff₀ hC] at hμ
  nlinarith [norm_nonneg (1 - μ)]

/-- (2.4) as stated in the paper. -/
theorem eq_2_4 (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁) (A : Attached κ C₁ ψp ψ k ξ Z m W)
    {μ : ℂ}
    (hμ : ‖μ - 1‖ < r₁ κ C₁) : ψp (ξ * exp (Z μ / k ^ 2)) = ψ μ := by
  obtain ⟨a1, a2⟩ := r₁_le κ C₁
  have hr := r₁_pos hκ.1 hC
  have hb : ∀ w ∈ ball (1 : ℂ) (r₁ κ C₁), ‖w‖ < 1 + r₁ κ C₁ := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have := norm_add_le (w - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  refine A.chart_comp hκ.1 (U := ball 1 (r₁ κ C₁)) isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self hr) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (mem_ball_iff_norm.2 hμ)
  · rw [mem_ball_zero_iff]; linarith [hb w hw]
  · rw [mem_ball_zero_iff]; linarith [hb w hw]
  · rw [mem_ball_iff_norm] at hw
    refine A.norm_mult_lt hκ ((A.Z_le hC (by linarith)).trans ?_)
    rw [norm_sub_rev]; linarith

end Attached

/-- **Lemma 2.3.** The constants `RT κ C₁` and `C₀ C₁` do not depend on the component. The
inequalities are
stated with `v = 2πi/T`, `c = ψ (exp v)`. -/
theorem lemma_2_3 {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 2 ≤ C₁) {ψp ψ : ℂ → ℂ} {k : ℕ}
    {ξ : ℂ} {Z m : ℂ → ℂ} {W : Set ℂ} (A : Attached κ C₁ ψp ψ k ξ Z m W) :
    (∀ T : ℂ, RT κ C₁ < ‖T‖ → exp (2 * π * I / T) ∈ ball (1 : ℂ) (r₁ κ C₁)) ∧
    -- (a)
    InjOn (fun T : ℂ => ψ (exp (2 * π * I / T))) {T | RT κ C₁ < ‖T‖} ∧
    (∀ T v c : ℂ, RT κ C₁ < ‖T‖ → v = 2 * π * I / T → c = ψ (exp v) →
      ‖Z (exp v) + v‖ ≤ C₀ C₁ * ‖v‖ ^ 2 / (2 * π) ∧
      -- (b)
      (T.im < 0 → c ∈ ψ '' ball 0 1) ∧
      (C₀ C₁ < T.im → c ∈ ψp '' ball 0 1 ∧ c ∉ closure W) ∧
      -- (c)
      (c ∉ ψ '' ball 0 1 ∪ ψp '' ball 0 1 → 0 ≤ T.im ∧ T.im ≤ C₀ C₁ ∧ v.im ≠ 0 ∧
        0 ≤ v.re ∧ v.re ≤ C₀ C₁ / (2 * π) * ‖v‖ ^ 2 ∧ v.re ≤ C₀ C₁ / π * v.im ^ 2)) ∧
    -- the root of the component attached at `t`
    (∀ t ∈ Ioo (0 : ℝ) (1 / RT κ C₁), RT κ C₁ < ‖((1 / t : ℝ) : ℂ)‖ ∧
      ψ (exp (2 * π * I / ((1 / t : ℝ) : ℂ))) = ψ (exp (2 * π * I * t))) := by
  have hC0 : 0 < C₁ := by linarith
  have hR := RT_pos (κ := κ) hC0
  have hc0 := C₀_pos hC0
  obtain ⟨a1, a2⟩ := r₁_le κ C₁
  have hnv : ∀ T : ℂ, RT κ C₁ < ‖T‖ → ‖(2 * π * I / T : ℂ)‖ < 2 * π / RT κ C₁ := fun T hT => by
    have : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [norm_div, this]
    exact div_lt_div_of_pos_left Real.two_pi_pos hR hT
  have hball : ∀ T : ℂ, RT κ C₁ < ‖T‖ → ‖exp (2 * π * I / T) - 1‖ < r₁ κ C₁ := fun T hT => by
    obtain ⟨b1, -, b3⟩ := small_v hκ hC0 (hnv T hT)
    exact (Complex.norm_exp_sub_one_le b3).trans_lt b1
  refine ⟨fun T hT => mem_ball_iff_norm.2 (hball T hT), ?_, ?_, ?_⟩
  · intro T hT T' hT' h
    have hT0 : T ≠ 0 := norm_pos_iff.1 (hR.trans hT)
    have hT0' : T' ≠ 0 := norm_pos_iff.1 (hR.trans hT')
    have h1 := A.chart.inj_circle 1 norm_one (mem_ball_iff_norm.2 ((hball T hT).trans (by
        linarith [r₁_pos hκ.1 hC0])))
      (mem_ball_iff_norm.2 ((hball T' hT').trans (by linarith [r₁_pos hκ.1 hC0]))) h
    have him : ∀ S : ℂ, RT κ C₁ < ‖S‖ → -π < (2 * π * I / S : ℂ).im ∧ (2 * π * I / S : ℂ).im ≤
        π := by
      intro S hS
      have := (small_v hκ hC0 (hnv S hS)).2.2
      have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans this)
      constructor <;> linarith [Real.pi_gt_three]
    have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (him T hT).1 (him T hT).2 (him T' hT').1
        (him T' hT').2 h1
    have h3 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    field_simp at h2
    exact h2.symm
  · rintro T v c hT rfl rfl
    set v : ℂ := 2 * π * I / T
    have hT0 : T ≠ 0 := norm_pos_iff.1 (hR.trans hT)
    have h3 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hv0 : v ≠ 0 := div_ne_zero h3 hT0
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hTv : T = 2 * π * I / v := by simp only [v]; field_simp
    have him : T.im = 2 * π * v.re / ‖v‖ ^ 2 := by rw [hTv]; exact (T_re_im v).2
    obtain ⟨b1, b2, b3⟩ := small_v hκ hC0 (hnv T hT)
    change 2 * ‖v‖ < _ at b1
    change C₀ C₁ * ‖v‖ / (2 * π) ≤ _ at b2
    change ‖v‖ ≤ 1 at b3
    have hb := hball T hT
    change ‖exp v - 1‖ < _ at hb
    have ha : ‖Z (exp v) + v‖ ≤ C₀ C₁ * ‖v‖ ^ 2 / (2 * π) := by
      have e1 : Z (exp v) + v = (Z (exp v) - (1 - exp v)) - (exp v - 1 - v) := by ring
      have e2 := A.Z_near (exp v) (by linarith [r₁_pos hκ.1 hC0])
      have e3 := Complex.norm_exp_sub_one_sub_id_le b3
      have e4 := Complex.norm_exp_sub_one_le b3
      rw [norm_sub_rev 1] at e2
      calc _ ≤ C₁ * ‖exp v - 1‖ ^ 2 + ‖v‖ ^ 2 := by
            rw [e1]; exact (norm_sub_le _ _).trans (add_le_add e2 e3)
        _ ≤ C₁ * (2 * ‖v‖) ^ 2 + ‖v‖ ^ 2 := by gcongr
        _ = _ := by unfold C₀; field_simp; ring
    have hbH : T.im < 0 → ψ (exp v) ∈ ψ '' ball 0 1 := fun h => by
      refine mem_image_of_mem _ ?_
      rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
      by_contra hcon
      push Not at hcon
      rw [him] at h
      exact absurd h (not_lt.2 (by positivity))
    have hbP : C₀ C₁ < T.im → ψ (exp v) ∈ ψp '' ball 0 1 := fun h => by
      rw [← A.eq_2_4 hκ hC0 hb]
      refine mem_image_of_mem _ ?_
      have hk : (0 : ℝ) < (k : ℝ) ^ 2 := by
        have : 0 < k := by have := A.two_le; omega
        positivity
      rw [mem_ball_zero_iff, norm_mul, A.norm_xi, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
      have e1 : (Z (exp v) / (k : ℂ) ^ 2).re = (Z (exp v)).re / (k : ℝ) ^ 2 := by
        have : ((k : ℂ) ^ 2) = (((k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.div_ofReal_re]
      rw [e1]
      refine div_neg_of_neg_of_pos ?_ hk
      have e2 := (Complex.re_le_norm (Z (exp v) + v)).trans ha
      rw [add_re] at e2
      rw [him, lt_div_iff₀ (by positivity)] at h
      have e3 : C₀ C₁ * ‖v‖ ^ 2 / (2 * π) < v.re := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    refine ⟨ha, hbH, fun h => ⟨hbP h, fun hcl => ?_⟩, fun h => ?_⟩
    · have hop := isOpen_image_disk (A.parent.diff.mono (ball_subset_ball (by linarith
        [hκ.1]))) A.parent.inj
      obtain ⟨c, hc1, hc2⟩ := mem_closure_iff.1 hcl _ hop (hbP h)
      exact lt_asymm (A.m_parent c hc1).1 (A.m_wake c hc2)
    · have h1 : 0 ≤ T.im := not_lt.1 fun hh => h (.inl (hbH hh))
      have h2 : T.im ≤ C₀ C₁ := not_lt.1 fun hh => h (.inr (hbP hh))
      have hre : 0 ≤ v.re := by
        rw [him] at h1
        by_contra hcon
        push Not at hcon
        exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos])
            (by positivity)))
      have hre2 : v.re ≤ C₀ C₁ / (2 * π) * ‖v‖ ^ 2 := by
        rw [him, div_le_iff₀ (by positivity)] at h2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      have hsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hre3 : v.re ≤ C₀ C₁ / π * v.im ^ 2 := by
        have e1 : C₀ C₁ / (2 * π) * v.re ^ 2 ≤ 1 / 2 * v.re := by
          have e2 : v.re ≤ ‖v‖ := Complex.re_le_norm v
          calc _ = C₀ C₁ * v.re / (2 * π) * v.re := by ring
            _ ≤ C₀ C₁ * ‖v‖ / (2 * π) * v.re := by gcongr
            _ ≤ _ := by gcongr
        rw [hsq, mul_add] at hre2
        have e3 : C₀ C₁ / π * v.im ^ 2 = 2 * (C₀ C₁ / (2 * π) * v.im ^ 2) := by field_simp
        rw [e3]; linarith
      refine ⟨h1, h2, fun hi => hv0 ?_, hre, hre2, hre3⟩
      rw [hi] at hre3
      exact Complex.ext (le_antisymm (by simpa using hre3) hre) hi
  · intro t ht
    refine ⟨?_, ?_⟩
    · have := ht.1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), lt_one_div hR ht.1]
      exact ht.2
    · congr 2
      push_cast
      rw [div_div_eq_mul_div, div_one]

lemma geom_two {N w : ℂ} (h : 1 + w ≠ 0) : -(N * w) / (1 + w) = -(N * w) + N * w ^ 2 / (1 + w) := by
  field_simp; ring
/-- **Lemma 2.4.** `H = ψ(𝔻)`, `S_N = ψN(𝔻)` attached to `H` at `e(1/N)`. Needs `1/C₁ ≤ κ`, which
the paper
leaves implicit (`ψN` must be defined on `D(0, 1 + 1/C₁)`; there `1/C₁ ≤ c_V`). -/
theorem lemma_2_4 {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 2 ≤ C₁) (hCκ : 1 / C₁ ≤ κ) :
    ∃ Nmin : ℕ, ∃ C : ℝ, ∀ (ψ ψN : ℂ → ℂ) (N : ℕ) (ZN mN : ℂ → ℂ) (WN : Set ℂ), Nmin ≤ N →
      Attached κ C₁ ψ ψN N (exp (2 * π * I / N)) ZN mN WN →
      ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (1 + 1 / C₁)) ∧ T 1 = N ∧
        (∀ η : ℂ, ‖η‖ < 1 + 1 / C₁ →
          RT κ C₁ < ‖T η‖ ∧ ψN η = ψ (exp (2 * π * I / T η)) ∧ ‖T η - N‖ ≤ C) ∧
        ∀ η : ℂ, ‖η - 1‖ < 1 / C₁ → ‖T η - N - (η - 1) / (2 * π * I)‖ ≤ C * ‖η - 1‖ ^ 2 := by
  have hC0 : 0 < C₁ := by linarith
  have hR := RT_pos (κ := κ) hC0
  have hπ := Real.pi_gt_three
  refine ⟨⌈(2 * π + C₁) * RT κ C₁⌉₊ + ⌈C₁⌉₊ + 1, C₁ + 1, fun ψ ψN N ZN mN WN hN A => ?_⟩
  have hN1 : (2 * π + C₁) * RT κ C₁ + C₁ + 1 ≤ N := by
    have h1 := Nat.le_ceil ((2 * π + C₁) * RT κ C₁)
    have h2 := Nat.le_ceil C₁
    have h3 : ((⌈(2 * π + C₁) * RT κ C₁⌉₊ + ⌈C₁⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h3; linarith
  have hprod : 0 < (2 * π + C₁) * RT κ C₁ := by positivity
  have hNpos : (0 : ℝ) < N := by linarith
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have h2π : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hn2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  -- `w = Z / (2πi N)`
  set w : ℂ → ℂ := fun η => ZN η / (2 * π * I * N)
  have hwn : ∀ η, ‖w η‖ = ‖ZN η‖ / (2 * π * N) := fun η => by
    simp only [w]; rw [norm_div, norm_mul, hn2π, Complex.norm_natCast]
  have hw : ∀ η : ℂ, ‖η‖ < 1 + 1 / C₁ → ‖w η‖ ≤ 1 / 2 := fun η hη => by
    rw [hwn, div_le_iff₀ (by positivity)]
    have := A.Z_bdd η hη
    nlinarith
  have hw1 : ∀ η : ℂ, ‖η‖ < 1 + 1 / C₁ → 1 / 2 ≤ ‖1 + w η‖ := fun η hη => by
    have := norm_sub_norm_le (1 : ℂ) (-w η)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith [hw η hη]
  have hw0 : ∀ η : ℂ, ‖η‖ < 1 + 1 / C₁ → 1 + w η ≠ 0 := fun η hη =>
    norm_pos_iff.1 (by linarith [hw1 η hη])
  -- the logarithm `v` of the multiplier
  have hv : ∀ η : ℂ, 2 * π * I / N * (1 + w η) = 2 * π * I / N + ZN η / N ^ 2 := fun η => by
    simp only [w]; field_simp
  have hvn : ∀ η : ℂ, ‖η‖ < 1 + 1 / C₁ → ‖2 * π * I / N * (1 + w η)‖ < 2 * π / RT κ C₁ :=
      fun η hη => by
    have h1 : ‖2 * π * I / N * (1 + w η)‖ ≤ (2 * π + C₁) / N := by
      rw [hv, add_div]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, hn2π, Complex.norm_natCast]
      · rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_div₀ hC0.le (A.Z_bdd η hη) hNpos (by nlinarith)
    refine h1.trans_lt ?_
    rw [div_lt_div_iff₀ hNpos hR]
    nlinarith
  have hsub : ball (0 : ℂ) (1 + 1 / C₁) ⊆ ball 0 (1 + κ) := ball_subset_ball (by linarith)
  have hmulteq : ∀ η : ℂ, exp (2 * π * I / N) * exp (ZN η / N ^ 2) = exp (2 * π * I / N * (1 + w
      η)) :=
    fun η => by rw [← exp_add, hv]
  have hkey := A.chart_comp hκ.1 (U := ball 0 (1 + 1 / C₁)) isOpen_ball
    (convex_ball _ _).isPreconnected
    (by rw [mem_ball_zero_iff, norm_one]; linarith [one_div_pos.2 hC0])
    hsub subset_rfl fun η hη => by
      rw [hmulteq]
      obtain ⟨b1, -, b3⟩ := small_v hκ hC0 (hvn η (by simpa using hη))
      have h1 := Complex.norm_exp_sub_one_le b3
      have h2 := norm_sub_norm_le (exp (2 * π * I / N * (1 + w η))) 1
      rw [norm_one] at h2
      linarith [(r₁_le κ C₁).1, r₁_pos hκ.1 hC0]
  have hT : ∀ η : ℂ, 2 * π * I / (N / (1 + w η)) = 2 * π * I / N * (1 + w η) := fun η => by
    rw [div_div_eq_mul_div]; ring
  have hTN : ∀ η : ℂ, ‖η‖ < 1 + 1 / C₁ → (N : ℂ) / (1 + w η) - N = -(N * w η) / (1 + w η) :=
      fun η hη => by
    have := hw0 η hη
    field_simp; ring
  have hNw : ∀ η : ℂ, (N : ℂ) * w η = ZN η / (2 * π * I) := fun η => by simp only [w]; field_simp
  refine ⟨fun η => N / (1 + w η), ?_, ?_, fun η hη => ⟨?_, ?_, ?_⟩, fun η hη => ?_⟩
  · exact (differentiableOn_const _).div ((A.Z_diff.div_const _).const_add 1) fun η hη =>
      hw0 η (by simpa using hη)
  · simp [w, A.Z_one]
  · have h1 := hvn η hη
    rw [← hT, norm_div, hn2π] at h1
    have h2 : 0 < ‖(N : ℂ) / (1 + w η)‖ := norm_pos_iff.2 (div_ne_zero hNC (hw0 η hη))
    rwa [div_lt_div_iff_of_pos_left Real.two_pi_pos h2 hR] at h1
  · rw [hT, ← hmulteq]
    exact (hkey (by simpa using hη)).symm
  · rw [hTN η hη, hNw, norm_div, norm_neg, norm_div, hn2π]
    have h1 := hw1 η hη
    have h2 := A.Z_bdd η hη
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 3 ≤ 2 * π * ‖1 + w η‖ := by nlinarith
    nlinarith
  · have hη' : ‖η‖ < 1 + 1 / C₁ := by
      have := norm_add_le (η - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have e1 : (N : ℂ) / (1 + w η) - N - (η - 1) / (2 * π * I)
        = -(ZN η - (1 - η)) / (2 * π * I) + N * w η ^ 2 / (1 + w η) := by
      rw [hTN η hη']
      have e2 := hw0 η hη'
      rw [geom_two e2, hNw]; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have hzn := A.Z_near η hη
    have hzl := A.Z_le hC0 hη
    rw [norm_sub_rev 1 η] at hzn hzl
    have hx := norm_nonneg (η - 1)
    have f1 : ‖-(ZN η - (1 - η)) / (2 * π * I)‖ ≤ C₁ * ‖η - 1‖ ^ 2 := by
      rw [norm_div, norm_neg, hn2π, div_le_iff₀ (by positivity)]
      have : 0 ≤ C₁ * ‖η - 1‖ ^ 2 := by positivity
      nlinarith
    have f2 : ‖(N : ℂ) * w η ^ 2 / (1 + w η)‖ ≤ ‖η - 1‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, hwn, div_le_iff₀ (by
          linarith [hw1 η hη'])]
      have g1 : (N : ℝ) * (‖ZN η‖ / (2 * π * N)) ^ 2 = ‖ZN η‖ ^ 2 / (4 * π ^ 2 * N) := by
        field_simp; ring
      rw [g1, div_le_iff₀ (by positivity)]
      have g2 : ‖ZN η‖ ^ 2 ≤ 4 * ‖η - 1‖ ^ 2 := by
        calc _ ≤ (2 * ‖η - 1‖) ^ 2 := by gcongr
          _ = _ := by ring
      have g3 : 4 ≤ ‖1 + w η‖ * (4 * π ^ 2 * N) := by
        have : 1 ≤ (N : ℝ) := by linarith
        have g4 : 9 ≤ π ^ 2 := by nlinarith
        have g5 : 9 * 1 ≤ π ^ 2 * N := mul_le_mul g4 this (by norm_num) (by positivity)
        nlinarith [hw1 η hη']
      nlinarith [sq_nonneg ‖η - 1‖]
    linarith

/-! ## Section 2.4: the copy near its root -/

/-- **Lemma 2.5**, for a compact connected metric space; `r ≤ max g` is written `∃ x, r ≤ g x`. -/
theorem lemma_2_5 {K : Type*} [MetricSpace K] [CompactSpace K] [PreconnectedSpace K] {g : K → ℝ}
    (hg : Continuous g) {x₀ : K} {r : ℝ} (h0 : g x₀ < r) (hr : ∃ x, r ≤ g x) :
    ∃ x ∈ connectedComponentIn {x | g x ≤ r} x₀, g x = r := by
  by_contra hcon
  push Not at hcon
  set S : Set K := {x | g x ≤ r}
  have hS : IsCompact S := (isClosed_le hg continuous_const).isCompact
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hxS : x₀ ∈ S := h0.le
  have hgS : Continuous fun x : S => g x := hg.comp continuous_subtypeVal
  obtain ⟨F, hF, hxF, hFr⟩ : ∃ F : Set S, IsClopen F ∧ (⟨x₀, hxS⟩ : S) ∈ F ∧ ∀ x ∈ F, g x ≠ r := by
    have hinter : Disjoint {x : S | g x = r}
        (⋂ s : {s : Set S // IsClopen s ∧ (⟨x₀, hxS⟩ : S) ∈ s}, (s : Set S)) := by
      rw [← connectedComponent_eq_iInter_isClopen, Set.disjoint_left]
      intro x hx hxc
      refine hcon x ?_ hx
      rw [connectedComponentIn_eq_image hxS]
      exact mem_image_of_mem _ hxc
    obtain ⟨T, hT⟩ := (isClosed_eq hgS continuous_const).isCompact.elim_finite_subfamily_closed
      (fun s : {s : Set S // IsClopen s ∧ (⟨x₀, hxS⟩ : S) ∈ s} => (s : Set S))
      (fun s => s.property.1.isClosed) hinter
    refine ⟨⋂ s ∈ T, (s : Set S), isClopen_biInter_finset fun s _ => s.property.1,
      mem_iInter₂.2 fun s _ => s.property.2, fun x hx hxB => ?_⟩
    exact Set.disjoint_left.1 hT hxB hx
  have hGc : IsClosed (Subtype.val '' F : Set K) :=
    (hF.isClosed.isCompact.image continuous_subtypeVal).isClosed
  have hGo : IsOpen (Subtype.val '' F : Set K) := by
    obtain ⟨O, hO, hOF⟩ := isOpen_induced_iff.1 hF.isOpen
    have h2 : (Subtype.val '' F : Set K) = O ∩ {x | g x < r} := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by rw [← hOF] at hy; exact hy, lt_of_le_of_ne y.property (hFr y hy)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x, show g x ≤ r from le_of_lt h2⟩, by rw [← hOF]; exact h1, rfl⟩
    rw [h2]; exact hO.inter (isOpen_lt hg continuous_const)
  obtain ⟨x, hx⟩ := hr
  have hu := IsClopen.eq_univ ⟨hGc, hGo⟩ ⟨x₀, ⟨x₀, hxS⟩, hxF, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hu.symm ▸ mem_univ x
  have h3 := lt_of_le_of_ne y.property (hFr y hy)
  rw [hyx] at h3
  exact absurd hx (not_le.2 h3)

/-- The point `e(t)` of the unit circle. -/
noncomputable def e (t : ℝ) : ℂ := exp (2 * π * I * t)

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, Complex.norm_exp]; simp

/-- **Lemma 2.6**, from the facts on wakes. `H'` is attached to `H` at `e(t)`, `W'` is its wake.
`hN`: the
copy lies in the closed wake of `H'` and the two rays that bound it lie outside `M` [Mil00b, §8],
[Haï98]
(ACCEPTED). `hWW`: the wake of `H` contains that of `H'` (ACCEPTED). -/
theorem lemma_2_6 {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {ψ ψ' : ℂ → ℂ} {q : ℕ} {t : ℝ}
    {Z' m' : ℂ → ℂ} {W' N : Set ℂ} (A' : Attached κ C₁ ψ ψ' q (e t) Z' m' W')
    (hroot : ψ (e t) ∈ N) (hN : N ⊆ insert (ψ (e t)) W') :
    N ⊆ closure W' ∧ N ∩ closure (ψ '' ball 0 1) = {ψ (e t)} ∧
    ∀ {ψp : ℂ → ℂ} {k : ℕ} {ξ : ℂ} {Z m : ℂ → ℂ} {W : Set ℂ}, Attached κ C₁ ψp ψ k ξ Z m W → W' ⊆
        W →
      Disjoint N (ψp '' ball 0 1) := by
  have hcl : ψ (e t) ∈ closure (ψ '' ball 0 1) := image_mem_closure hκ.1 A'.parent.diff (norm_e t)
  refine ⟨fun c hc => ?_, ?_, fun {ψp k ξ Z m W} A hWW => ?_⟩
  · rcases hN hc with rfl | h
    · rw [← A'.root]
      exact closure_mono A'.sub_wake (image_mem_closure hκ.1 A'.chart.diff norm_one)
    · exact subset_closure h
  · refine subset_antisymm ?_ (by rintro _ rfl; exact ⟨hroot, hcl⟩)
    rintro c ⟨hc, hc'⟩
    rcases hN hc with rfl | h
    · rfl
    · obtain ⟨c', h1, h2⟩ := mem_closure_iff.1 hc' _ A'.wake_open h
      exact absurd (A'.m_wake c' h1) (not_lt.2 (A'.m_parent c' h2).1.le)
  · rw [Set.disjoint_left]
    intro c hc hcp
    rcases hN hc with rfl | h
    · have hop := isOpen_image_disk (A.parent.diff.mono (ball_subset_ball (by linarith [hκ.1])))
        A.parent.inj
      obtain ⟨c', h1, h2⟩ := mem_closure_iff.1 hcl _ hop hcp
      exact lt_asymm (A.m_parent c' h1).1 (A.m_wake c' (A.sub_wake h2))
    · exact lt_asymm (A.m_parent c hcp).1 (A.m_wake c (hWW h))

/-- The satellite copy `N` attached to `H = ψ(𝔻)` at internal angle `t`, and the multiplier `μ` of
the
continued cycle. -/
structure SatCopy (ψ : ℂ → ℂ) (t : ℝ) (N : Set ℂ) (μ : ℂ → ℂ) (U : Set ℂ) : Prop where
  /-- copies are compact and connected, and contain their root (Douady-Hubbard, ACCEPTED) -/
  compact : IsCompact N
  conn : IsPreconnected N
  root_mem : ψ (e t) ∈ N
  /-- Proposition 3.1(b) (NEW): the cycle continues holomorphically to a neighborhood `U` of `N` -/
  U_open : IsOpen U
  sub : N ⊆ U
  diff : DifferentiableOn ℂ μ U
  /-- its multiplier at the root of `N` is `e(t)` (ACCEPTED) -/
  μ_root : μ (ψ (e t)) = e t
  /-- in `H` near the root it is the attracting cycle of `H`, whose multiplier is inverted by `ψ`
  (uniqueness of the continuation, since `e(t) ≠ 1`; ACCEPTED) -/
  inv : ∀ᶠ c in 𝓝 (ψ (e t)), c ∈ ψ '' ball 0 1 → ψ (μ c) = c

/-- `Q` of Lemma 2.7. -/
noncomputable def Q (N : Set ℂ) (μ : ℂ → ℂ) (ζ : ℂ) (r : ℝ) (a : ℂ) : Set ℂ :=
  connectedComponentIn {c ∈ N | ‖μ c - ζ‖ ≤ r} a

lemma mem_of_mem_Q {N : Set ℂ} {μ : ℂ → ℂ} {ζ a c : ℂ} {r : ℝ} (h : c ∈ Q N μ ζ r a) :
    c ∈ N ∧ ‖μ c - ζ‖ ≤ r := connectedComponentIn_subset _ _ h

lemma norm_add_lt {ζ : ℂ} {r R : ℝ} (hr : 0 < r) (h : closedBall ζ r ⊆ ball 0 R) : ‖ζ‖ + r < R := by
  rcases eq_or_ne ζ 0 with rfl | h0
  · have := h (show (r : ℂ) ∈ closedBall 0 r by simp [abs_of_pos hr])
    simpa [abs_of_pos hr] using this
  · have hn : 0 < ‖ζ‖ := norm_pos_iff.2 h0
    have hn' : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : ζ + (r / ‖ζ‖ : ℝ) * ζ ∈ closedBall ζ r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have h2 := h h1
    have e1 : ζ + (r / ‖ζ‖ : ℝ) * ζ = ((1 + r / ‖ζ‖ : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [mem_ball_zero_iff, e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      add_mul, one_mul, div_mul_cancel₀ _ hn.ne'] at h2
    exact h2

/-- **Lemma 2.7(a)**, first part, for `H` a satellite component or the main cardioid. -/
theorem lemma_2_7_a {κ : ℝ} (hκ : 0 < κ) {ψ : ℂ → ℂ} (hψ : IsChart' κ ψ) {t : ℝ} {N U : Set ℂ}
    {μ : ℂ → ℂ}
    (S : SatCopy ψ t N μ U) {ζ : ℂ} {r : ℝ} (hζ : ‖e t - ζ‖ < r)
    (hD : closedBall ζ r ⊆ ball 0 (1 + κ / 2)) : ∀ c ∈ Q N μ ζ r (ψ (e t)), c = ψ (μ c) := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hζ
  have hζr := norm_add_lt hr hD
  set V : Set ℂ := U ∩ μ ⁻¹' ball ζ (r + κ / 2)
  have hV : IsOpen V := S.diff.continuousOn.isOpen_inter_preimage S.U_open isOpen_ball
  have haV : ψ (e t) ∈ V := ⟨S.sub S.root_mem, by
    rw [mem_preimage, S.μ_root, mem_ball_iff_norm]; linarith⟩
  set U₀ := connectedComponentIn V (ψ (e t))
  have hU₀ : IsOpen U₀ := hV.connectedComponentIn
  have hU₀V : U₀ ⊆ V := connectedComponentIn_subset _ _
  have haQ : ψ (e t) ∈ {c ∈ N | ‖μ c - ζ‖ ≤ r} := ⟨S.root_mem, by rw [S.μ_root]; exact hζ.le⟩
  have hQU : Q N μ ζ r (ψ (e t)) ⊆ U₀ := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn haQ) fun c hc => ?_
    obtain ⟨h1, h2⟩ := mem_of_mem_Q hc
    exact ⟨S.sub h1, by rw [mem_preimage, mem_ball_iff_norm]; linarith⟩
  have hH := isOpen_image_disk (hψ.diff.mono (ball_subset_ball (by linarith))) hψ.inj
  -- a point of `H` near the root
  obtain ⟨c₁, hc₁H, hc₁U, hc₁⟩ := ((mem_closure_iff_frequently.1
    (image_mem_closure hκ hψ.diff (norm_e t))).and_eventually
      ((hU₀.eventually_mem (mem_connectedComponentIn haV)).and S.inv.eventually_nhds)).exists
  have heq : (fun c => ψ (μ c)) =ᶠ[𝓝 c₁] id := by
    filter_upwards [hc₁, hH.mem_nhds hc₁H] with c h1 h2 using h1 h2
  have han : AnalyticOnNhd ℂ (fun c => ψ (μ c)) U₀ := by
    refine DifferentiableOn.analyticOnNhd (hψ.diff.comp (S.diff.mono fun c hc => (hU₀V hc).1)
      fun c hc => ?_) hU₀
    have h1 := (hU₀V hc).2
    rw [mem_preimage, mem_ball_iff_norm] at h1
    rw [mem_ball_zero_iff]
    have h2 := norm_add_le (μ c - ζ) ζ
    rw [sub_add_cancel] at h2
    linarith
  have hid := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    isPreconnected_connectedComponentIn hc₁U heq
  exact fun c hc => (hid (hQU hc)).symm

/-- **Lemma 2.7(c)**; the constant comes before the component. -/
theorem lemma_2_7_c (hK : Koebe) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ψ : ℂ → ℂ) (t : ℝ) (N U : Set ℂ) (μ : ℂ → ℂ), IsChart' κ ψ → SatCopy ψ t N μ U →
    ∀ (ζ : ℂ) (r : ℝ), ‖e t - ζ‖ < r → closedBall ζ r ⊆ ball 0 (1 + κ / 2) →
      ((∃ c ∈ N, r ≤ ‖μ c - ζ‖) → ∃ c ∈ Q N μ ζ r (ψ (e t)), ‖μ c - ζ‖ = r) ∧
      ((¬ ∃ c ∈ N, r ≤ ‖μ c - ζ‖) → Q N μ ζ r (ψ (e t)) = N ∧
        N ⊆ closedBall (ψ (e t)) (C * ‖deriv ψ 0‖ * (r + ‖ζ - e t‖))) := by
  obtain ⟨C, hC, h1, h2, -⟩ := lemma_2_2 hK hκ
  refine ⟨C, hC, fun ψ t N U μ hψ S ζ r hζ hD => ?_⟩
  have hd : ∀ w : ℂ, ‖w‖ < 1 + κ / 2 → ‖deriv ψ w‖ ≤ C * ‖deriv ψ 0‖ := fun w hw => by
    rcases hψ with hψ | rfl
    exacts [((h1 ψ hψ).2.1 w hw).2.1, (h2 w hw).1]
  have hu : ContinuousOn (fun c => ‖μ c - ζ‖) N :=
    ((S.diff.continuousOn.mono S.sub).sub continuousOn_const).norm
  have hu0 : ‖μ (ψ (e t)) - ζ‖ < r := by rw [S.μ_root]; exact hζ
  constructor
  · rintro ⟨c, hc, hcr⟩
    by_contra hcon
    push Not at hcon
    exact absurd ((Record.lt_of_component S.compact S.conn hu S.root_mem hu0.le hcon).1 c hc)
      (not_lt.2 hcr)
  · intro hcon
    push Not at hcon
    have hQ : Q N μ ζ r (ψ (e t)) = N := by
      have : {c ∈ N | ‖μ c - ζ‖ ≤ r} = N := by
        ext c; exact ⟨fun h => h.1, fun h => ⟨h, (hcon c h).le⟩⟩
      rw [Q, this]; exact S.conn.connectedComponentIn S.root_mem
    refine ⟨hQ, fun c hc => ?_⟩
    have hc1 := lemma_2_7_a hκ.1 hψ S hζ hD c (hQ.symm ▸ hc)
    have hin : ∀ w : ℂ, ‖w - ζ‖ < r → ‖w‖ < 1 + κ / 2 := fun w hw => by
      simpa using hD (mem_closedBall_iff_norm.2 hw.le)
    have h3 := incr_le hκ.1 hψ.diff hd (hin (e t) hζ) (hin (μ c) (hcon c hc))
    rw [← hc1] at h3
    rw [mem_closedBall_iff_norm]
    refine h3.trans ?_
    have h4 := norm_add_le (μ c - ζ) (ζ - e t)
    rw [sub_add_sub_cancel] at h4
    gcongr
    linarith [hcon c hc]

/-- `r₀` of Lemma 2.7. -/
noncomputable def r₀ (κ C₁ : ℝ) : ℝ := min (r₁ κ C₁) (2 * π / RT κ C₁) / 4

lemma r₀_le {κ C₁ : ℝ} : r₀ κ C₁ ≤ κ / 8 := by
  have h1 := (r₁_le κ C₁).1
  have h2 : r₀ κ C₁ ≤ r₁ κ C₁ / 4 := by unfold r₀; gcongr; exact min_le_left _ _
  linarith

/-- "For `ζ = 1` the condition on the disk holds whenever `r ≤ r₀`." -/
lemma closedBall_one_sub {κ C₁ r : ℝ} (hκ : 0 < κ) (hr : r ≤ r₀ κ C₁) :
    closedBall (1 : ℂ) r ⊆ ball 0 (1 + κ / 2) := fun w hw => by
  rw [mem_closedBall_iff_norm] at hw
  have := norm_add_le (w - 1) 1
  rw [sub_add_cancel, norm_one] at this
  rw [mem_ball_zero_iff]
  linarith [r₀_le (κ := κ) (C₁ := C₁)]

/-- **Lemma 2.7(a)**, second part: the coordinate `T = 2πi / log μ(c)` on `Q`, for `ζ = 1`, `r ≤
r₀`. That
`μ(c) ≠ 1`, so that `T` is finite, uses Lemma 2.6, which the paper does not say. -/
theorem lemma_2_7_a' {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 0 < C₁) {ψ ψ' : ℂ → ℂ}
    {q : ℕ} {t : ℝ}
    {Z' m' : ℂ → ℂ} {W' N U : Set ℂ} {μ : ℂ → ℂ}
    (A' : Attached κ C₁ ψ ψ' q (e t) Z' m' W') (hN : N ⊆ insert (ψ (e t)) W') (S : SatCopy ψ t N μ
        U)
    {r : ℝ} (hr : r ≤ r₀ κ C₁) (ht : ‖e t - 1‖ < r) {c : ℂ} (hc : c ∈ Q N μ 1 r (ψ (e t))) :
    log (μ c) ≠ 0 ∧ exp (log (μ c)) = μ c ∧ RT κ C₁ < ‖2 * π * I / log (μ c)‖ ∧
      c = ψ (exp (2 * π * I / (2 * π * I / log (μ c)))) := by
  have hR := RT_pos (κ := κ) hC
  have hcψ := lemma_2_7_a hκ.1 A'.parent S ht (closedBall_one_sub hκ.1 hr) c hc
  obtain ⟨hcN, hcr⟩ := mem_of_mem_Q hc
  have hr0 := r₀_le (κ := κ) (C₁ := C₁)
  have hμ1 : μ c ≠ 1 := fun h => by
    have hcl : c ∈ closure (ψ '' ball 0 1) := by
      rw [hcψ, h]; exact image_mem_closure hκ.1 A'.parent.diff norm_one
    have h1 : c = ψ (e t) := by
      exact (lemma_2_6 hκ A' S.root_mem hN).2.1.subset ⟨hcN, hcl⟩
    rw [h1, S.μ_root] at h
    have h2 := A'.prim.ne_one (by have := A'.two_le; omega)
    exact h2 h
  have hsm : ‖μ c - 1‖ ≤ 1 / 2 := by linarith [hκ.2]
  have hμ0 : μ c ≠ 0 := fun h => by rw [h] at hsm; norm_num at hsm
  have hexp := Complex.exp_log hμ0
  have hl0 : log (μ c) ≠ 0 := fun h => hμ1 (by rw [← hexp, h, exp_zero])
  have hln : ‖log (μ c)‖ < 2 * π / RT κ C₁ := by
    have h1 := Complex.norm_log_one_add_half_le_self hsm
    rw [add_sub_cancel] at h1
    have h2 : r₀ κ C₁ ≤ 2 * π / RT κ C₁ / 4 := by unfold r₀; gcongr; exact min_le_right _ _
    have h3 : 0 < 2 * π / RT κ C₁ := by positivity
    linarith
  refine ⟨hl0, hexp, ?_, ?_⟩
  · have hn : 0 < ‖log (μ c)‖ := norm_pos_iff.2 hl0
    have : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [norm_div, this, lt_div_iff₀ hn]
    rw [lt_div_iff₀ hR] at hln
    linarith
  · rw [div_div_cancel₀ Complex.two_pi_I_ne_zero, hexp]; exact hcψ

/-- **Lemma 2.7(b)**. -/
theorem lemma_2_7_b {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 2 ≤ C₁) {ψp ψ ψ' : ℂ → ℂ}
    {k q : ℕ}
    {ξ : ℂ} {t : ℝ} {Z m Z' m' : ℂ → ℂ} {W W' N U : Set ℂ} {μ : ℂ → ℂ} (A : Attached κ C₁ ψp ψ k ξ
        Z m W)
    (A' : Attached κ C₁ ψ ψ' q (e t) Z' m' W') (hWW : W' ⊆ W) (hN : N ⊆ insert (ψ (e t)) W')
    (S : SatCopy ψ t N μ U) {r : ℝ} (hr : r ≤ r₀ κ C₁) (htr : ‖e t - 1‖ < r) (ht : t ∈ Ioo (0 : ℝ)
        (1 / 2))
    {c : ℂ} (hc : c ∈ Q N μ 1 r (ψ (e t))) :
    0 < (2 * π * I / log (μ c)).re ∧ 0 ≤ (2 * π * I / log (μ c)).im ∧
      (2 * π * I / log (μ c)).im ≤ C₀ C₁ := by
  have hC0 : 0 < C₁ := by linarith
  have hdH : Disjoint N (ψ '' ball 0 1) := by
    rw [Set.disjoint_left]
    intro c hc hcH
    have h1 : c = ψ (e t) := by
      exact (lemma_2_6 hκ A' S.root_mem hN).2.1.subset ⟨hc, subset_closure hcH⟩
    have h2 := (A'.m_parent c hcH).1
    have h3 := A'.m_root
    rw [A'.root, ← h1] at h3
    rw [h3, norm_e] at h2
    exact lt_irrefl _ h2
  have hdP := (lemma_2_6 hκ A' S.root_mem hN).2.2 A hWW
  have key : ∀ c ∈ Q N μ 1 r (ψ (e t)), (log (μ c)).im ≠ 0 ∧ 0 ≤ (2 * π * I / log (μ c)).im ∧
      (2 * π * I / log (μ c)).im ≤ C₀ C₁ := by
    intro c hc
    obtain ⟨-, -, h3, h4⟩ := lemma_2_7_a' hκ hC0 A' hN S hr htr hc
    have hcN := (mem_of_mem_Q hc).1
    have h5 := ((lemma_2_3 hκ hC A).2.2.1 _ _ c h3 rfl h4).2.2.2 (by
      rintro (h | h)
      exacts [Set.disjoint_left.1 hdH hcN h, Set.disjoint_left.1 hdP hcN h])
    rw [div_div_cancel₀ Complex.two_pi_I_ne_zero] at h5
    exact ⟨h5.2.2.1, h5.1, h5.2.1⟩
  obtain ⟨-, k2, k3⟩ := key c hc
  refine ⟨?_, k2, k3⟩
  have hr0 := r₀_le (κ := κ) (C₁ := C₁)
  have haQ : ψ (e t) ∈ Q N μ 1 r (ψ (e t)) :=
    mem_connectedComponentIn ⟨S.root_mem, by rw [S.μ_root]; exact htr.le⟩
  have hcont : ContinuousOn (fun c => (log (μ c)).im) (Q N μ 1 r (ψ (e t))) := by
    refine Complex.continuous_im.comp_continuousOn (ContinuousOn.clog ?_ fun c hc => ?_)
    · exact S.diff.continuousOn.mono fun c hc => S.sub (mem_of_mem_Q hc).1
    · have h1 := (mem_of_mem_Q hc).2
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
      rw [sub_re, one_re] at h2
      exact Or.inl (by linarith [hκ.2])
  have hpre := isPreconnected_connectedComponentIn.image _ hcont
  have hroot : 0 < (log (μ (ψ (e t)))).im := by
    rw [S.μ_root, e, Complex.log_exp] <;> simp <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have hpos : 0 < (log (μ c)).im := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c', hc', h0⟩ := hpre.Icc_subset (mem_image_of_mem _ hc) (mem_image_of_mem _ haQ)
      ⟨hcon, hroot.le⟩
    exact (key c' hc').1 h0
  rw [(T_re_im _).1]
  have : 0 < ‖log (μ c)‖ := norm_pos_iff.2 fun h => by rw [h] at hpos; simp at hpos
  positivity

/-! ## The two items of `NewClaims.firstStep` -/

/-- Two uniformizations with the same center: `s_H` does not depend on the choice. -/
lemma deriv_le_of_unif (hK : Koebe) {ψ Ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a)
    (h' : Unif Ψ H a) :
    ‖deriv ψ 0‖ ≤ ‖deriv Ψ 0‖ := by
  set D : Set ℂ := ball 0 1
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set g := Function.invFunOn Ψ D
  have hmem : ∀ z ∈ D, ψ z ∈ Ψ '' D := fun z hz => by
    rw [h'.image, ← h.image]; exact mem_image_of_mem _ hz
  have hne : ∀ w ∈ D, deriv Ψ w ≠ 0 := fun w hw => by
    have hw' : 0 < 1 - ‖w‖ := by simpa [D] using hw
    have hsub : ball w (1 - ‖w‖) ⊆ D := ball_subset_ball' (by simp [dist_zero_right])
    exact norm_pos_iff.1 (hK.deriv_ne hw' (h'.diff.mono hsub) (h'.inj.mono hsub))
  have hd : ∀ z ∈ D, HasDerivAt (fun z => g (ψ z)) ((deriv Ψ (g (ψ z)))⁻¹ * deriv ψ z) z :=
      fun z hz => by
    have h1 := hasDerivAt_invFunOn isOpen_ball h'.diff h'.inj (Function.invFunOn_mem (hmem z hz))
      (hne _ (Function.invFunOn_mem (hmem z hz)))
    rw [Function.invFunOn_eq (hmem z hz)] at h1
    exact h1.comp z (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg0 : g (ψ 0) = 0 := by rw [h.zero, ← h'.zero]; exact h'.inj.leftInvOn_invFunOn h0
  have hs : ‖deriv (fun z => g (ψ z)) 0‖ ≤ 1 := by
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (f := fun z => g (ψ z)) (c := 0) (R₁ := 1)
        (R₂ := 1)
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        change g (ψ z) ∈ closedBall (g (ψ 0)) 1
        rw [hg0]; exact ball_subset_closedBall (Function.invFunOn_mem (hmem z hz))) one_pos
    simpa using this
  rw [(hd 0 h0).deriv, hg0, norm_mul, norm_inv] at hs
  have hp : 0 < ‖deriv Ψ 0‖ := norm_pos_iff.2 (hne 0 h0)
  rwa [inv_mul_le_iff₀ hp, mul_one] at hs

/-- **The two chart items of `NewClaims.firstStep`** (`MLC/Frontier.lean`), with `ζ = e(t)`: for
`p ≥ p₀` the
derivative bound on the closed disk of radius `p^{-1/4}/2` about `ζ`, and `c = ψ(μ c)` on the part
of the copy
connected to the root. `C` and `p₀` depend only on `κ`. `Ψ₀` is any uniformization of `H`, as
there. -/
theorem firstStep_chart (hK : Koebe) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ C : ℝ, ∃ p₀ : ℕ,
    1 ≤ C ∧
    ∀ (ψ : ℂ → ℂ) (t : ℝ) (N U : Set ℂ) (μ : ℂ → ℂ), IsChart' κ ψ → SatCopy ψ t N μ U →
    ∀ Ψ₀ : ℂ → ℂ, Unif Ψ₀ (ψ '' ball 0 1) (ψ 0) → ∀ p : ℕ, p₀ ≤ p →
      ContinuousOn μ N ∧ μ (ψ (e t)) = e t ∧
      (∀ w ∈ closedBall (e t) ((p : ℝ) ^ (-(1 / 4) : ℝ) / 2), DifferentiableAt ℂ ψ w ∧
        ‖deriv ψ w‖ ≤ C * ‖deriv Ψ₀ 0‖) ∧
      ∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - e t‖ ≤ (p : ℝ) ^ (-(1 / 4) : ℝ) / 2} (ψ (e t)),
        c = ψ (μ c) := by
  obtain ⟨C, hC, h1, h2, -⟩ := lemma_2_2 hK hκ
  have hlim : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hκ.1))
  refine ⟨C, max p₀ 1, hC, fun ψ t N U μ hψ S Ψ₀ hΨ p hp => ?_⟩
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (le_max_right _ _).trans hp
  have hsm := hp₀ p ((le_max_left _ _).trans hp)
  have hq : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hp1 _
  set ρ : ℝ := (p : ℝ) ^ (-(1 / 4) : ℝ) / 2
  have hρ : 0 < ρ := by positivity
  have hρκ : ρ < κ / 2 := by simp only [ρ]; linarith
  have hD : closedBall (e t) ρ ⊆ ball 0 (1 + κ / 2) := fun w hw => by
    rw [mem_closedBall_iff_norm] at hw
    have := norm_add_le (w - e t) (e t)
    rw [sub_add_cancel, norm_e] at this
    rw [mem_ball_zero_iff]; linarith
  have hs : ‖deriv ψ 0‖ ≤ ‖deriv Ψ₀ 0‖ :=
    deriv_le_of_unif hK ⟨hψ.diff.mono (ball_subset_ball (by linarith [hκ.1])), hψ.inj, rfl, rfl⟩ hΨ
  refine ⟨S.diff.continuousOn.mono S.sub, S.μ_root, fun w hw => ⟨?_, ?_⟩,
    lemma_2_7_a hκ.1 hψ S (by simpa using hρ) hD⟩
  · exact hψ.diff.differentiableAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith [hκ.1]) (hD hw)))
  · have hw' : ‖w‖ < 1 + κ / 2 := by simpa using hD hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by linarith))
    rcases hψ with hψ | rfl
    exacts [((h1 ψ hψ).2.1 w hw').2.1, (h2 w hw').1]

/-! ## The hypotheses are satisfiable

A model: `H⁻` is the main cardioid, `H` the disk `|c + 1| < 1/4` of period 2 (its true chart), and
`H'` is
replaced by an explicit domain attached to `H` at `e(1/q)`, for every `q ≥ 3`. `H'` and its copy
are not the
dynamical ones; the model only shows that the structures, and the hypotheses of Lemmas 2.3 to 2.7
together,
are consistent. -/

namespace Model

/-- principal square root -/
noncomputable def sq (z : ℂ) : ℂ := exp (log z / 2)

attribute [local irreducible] sq

end Model

end MLC.Chart
