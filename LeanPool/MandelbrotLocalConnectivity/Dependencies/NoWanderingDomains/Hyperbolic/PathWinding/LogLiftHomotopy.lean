/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Order.ProjIcc
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Hyperbolic.PathWinding.WindingInvariance
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Hyperbolic.ModularFunction.GammaTwoInvariance

/-! # Log lifts and the homotopy of the image curve to a circle

Continuous logarithmic lifts for the universal cover `z ↦ exp z` of `ℂ \\ {0}` and the
homotopy of the `F_Y` image curve to a circle. Contains the FTC bridge for the
piecewise-C¹ image curve `λ ∘ ∂F_Y` (telescoping the six smooth boundary pieces), the
1D log lift on a closed real interval and its jointly continuous 2D-parametric
extension over a rectangle, and the explicit log-space homotopy taking `λ ∘ ∂F_Y` to a
small counterclockwise circle around any `w ∈ ℍ`. Concludes with the winding-integer
extraction lemmas: a closed lift differs by `K · 2πi`, an integer-valued affine
function on `[0, 1]` forces `K = 1` (via irrationality of `1/π`), and the explicit
homotopy closes at every intermediate `s` when `K = 1`.
-/

@[expose] public section

namespace NoWanderingDomains
open Complex MeasureTheory intervalIntegral

private lemma boundary_piece_integral {δ Y R₀ : ℝ} {w : ℂ}
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w ≠ 0)
    (L : ℝ → ℂ) (hL_cont : Continuous L)
    (hL_exp : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      Complex.exp (L t) = modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w) :
    let u := fun t =>
      (modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w)⁻¹ *
        deriv (fun s => modularLambdaH (truncatedDomainBoundary δ Y R₀ s)) t
    ∀ (a b : ℝ) (formula formula' : ℝ → ℂ),
      (0 : ℝ) ≤ a → a ≤ b → b ≤ 6 →
      (∀ t : ℝ, HasDerivAt formula (formula' t) t) →
      Continuous formula' →
      (∀ t ∈ Set.Icc a b, 0 < (formula t).im) →
      (∀ t ∈ Set.Icc a b, truncatedDomainBoundary δ Y R₀ t = formula t) →
      (∫ t in a..b, u t) = L b - L a ∧
        IntervalIntegrable u MeasureTheory.volume a b := by
  intro u
  -- λ facts on ℍ.
  have hH_open : IsOpen {τ : ℂ | 0 < τ.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have h_lam_deriv_cont : ContinuousOn (deriv modularLambdaH) {τ : ℂ | 0 < τ.im} :=
    (modularLambdaH_differentiableOn.analyticOnNhd hH_open).deriv.continuousOn
  have hst : IsScalarTower ℝ ℂ ℂ := IsScalarTower.right
  intro a b formula formula' ha_lb hab hb_ub h_form_d h_form'_cont h_im_pos h_F_eq
  have h_form_cont : Continuous formula :=
    continuous_iff_continuousAt.mpr fun t => (h_form_d t).continuousAt
  set V : Set ℝ := {t : ℝ | 0 < (formula t).im} with hV_def
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (Complex.continuous_im.comp h_form_cont)
  have h_Icc_V : Set.Icc a b ⊆ V := h_im_pos
  -- Chain rule on V via scomp with explicit scalar-tower instance.
  have h_chain : ∀ t ∈ V, HasDerivAt (fun s => modularLambdaH (formula s))
      (formula' t • deriv modularLambdaH (formula t)) t := by
    intro t ht
    have h_im : 0 < (formula t).im := ht
    have h_lam_d : HasDerivAt modularLambdaH
        (deriv modularLambdaH (formula t)) (formula t) :=
      (modularLambdaH_differentiableAt_of_im_pos h_im).hasDerivAt
    exact @HasDerivAt.scomp ℝ _ ℂ _ _ t ℂ _ _ _ hst _ _ _ _ h_lam_d (h_form_d t)
  have h_g_cont : ContinuousOn
      (fun t => formula' t • deriv modularLambdaH (formula t)) V := by
    refine ContinuousOn.smul h_form'_cont.continuousOn ?_
    refine h_lam_deriv_cont.comp h_form_cont.continuousOn ?_
    intro t ht; exact ht
  have h_diff_on : DifferentiableOn ℝ (fun s => modularLambdaH (formula s)) V :=
    fun t ht => (h_chain t ht).differentiableAt.differentiableWithinAt
  have h_deriv_eqOn : Set.EqOn (deriv (fun s => modularLambdaH (formula s)))
      (fun t => formula' t • deriv modularLambdaH (formula t)) V :=
    fun t ht => (h_chain t ht).deriv
  have h_deriv_cont : ContinuousOn
      (deriv (fun s => modularLambdaH (formula s))) V :=
    h_g_cont.congr h_deriv_eqOn
  have h_comp_cdiff : ContDiffOn ℝ 1 (fun s => modularLambdaH (formula s)) V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_deriv_of_isOpen hV_open]
    refine ⟨h_diff_on, ?_, ?_⟩
    · intro h_absurd; exact absurd h_absurd (by simp)
    · rw [contDiffOn_zero]; exact h_deriv_cont
  -- Nonvanishing and log-lift transfer for the formula curve.
  have h_piece_ne : ∀ t ∈ Set.Icc a b, modularLambdaH (formula t) ≠ w := by
    intro t ht h_eq_w
    have h_ht_06 : t ∈ Set.Icc (0 : ℝ) 6 :=
      ⟨le_trans ha_lb ht.1, le_trans ht.2 hb_ub⟩
    apply hγ_ne t h_ht_06
    rw [h_F_eq t ht, h_eq_w, sub_self]
  have h_piece_exp : ∀ t ∈ Set.Icc a b,
      Complex.exp (L t) = modularLambdaH (formula t) - w := by
    intro t ht
    have h_ht_06 : t ∈ Set.Icc (0 : ℝ) 6 :=
      ⟨le_trans ha_lb ht.1, le_trans ht.2 hb_ub⟩
    rw [hL_exp t h_ht_06, h_F_eq t ht]
  -- FTC for the formula curve.
  have h_FTC := pathContourIntegral_inv_eq_log_lift_diff_of_contDiffOn
    hab (fun t => modularLambdaH (formula t)) hV_open h_Icc_V h_comp_cdiff
    h_piece_ne L hL_cont h_piece_exp
  -- The formula integrand.
  set v : ℝ → ℂ := fun t =>
    (modularLambdaH (formula t) - w)⁻¹ *
      deriv (fun s => modularLambdaH (formula s)) t with hv_def
  have h_FTC_v : (∫ t in a..b, v t) = L b - L a := by
    rw [← h_FTC]
    unfold Complex.pathContourIntegral
    rfl
  -- v is continuous on the closed piece, hence interval-integrable.
  have h_v_cont : ContinuousOn v (Set.Icc a b) := by
    intro t ht
    have htV : t ∈ V := h_Icc_V ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun s => modularLambdaH (formula s)) t :=
      (h_chain t htV).continuousAt
    have h2 : ContinuousAt (deriv (fun s => modularLambdaH (formula s))) t :=
      h_deriv_cont.continuousAt (hV_open.mem_nhds htV)
    refine ContinuousAt.fun_mul ?_ h2
    refine ContinuousAt.fun_inv₀ (h1.fun_sub continuousAt_const) ?_
    exact sub_ne_zero.mpr (h_piece_ne t ht)
  have h_v_ii : IntervalIntegrable v MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]; exact h_v_cont
  -- u = v a.e. on uIoc a b: they can differ only at the corner b.
  have h_ae_imp : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      x ∈ Set.uIoc a b → u x = v x := by
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (t := {b}) ?_
      (MeasureTheory.measure_singleton b)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨hx_ioc, hx_ne⟩ := hx
    rw [Set.uIoc_of_le hab] at hx_ioc
    rw [Set.mem_singleton_iff]
    by_contra h_xb
    apply hx_ne
    have hx_oo : x ∈ Set.Ioo a b := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 h_xb⟩
    have hx_icc : x ∈ Set.Icc a b := ⟨le_of_lt hx_oo.1, le_of_lt hx_oo.2⟩
    have h_eq_nbhd :
        (fun s => modularLambdaH (truncatedDomainBoundary δ Y R₀ s)) =ᶠ[nhds x]
        (fun s => modularLambdaH (formula s)) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx_oo, fun y hy => ?_⟩
      change modularLambdaH (truncatedDomainBoundary δ Y R₀ y) =
        modularLambdaH (formula y)
      rw [h_F_eq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩]
    have h_deriv_eq :
        deriv (fun s => modularLambdaH (truncatedDomainBoundary δ Y R₀ s)) x =
        deriv (fun s => modularLambdaH (formula s)) x := h_eq_nbhd.deriv_eq
    change (modularLambdaH (truncatedDomainBoundary δ Y R₀ x) - w)⁻¹ *
        deriv (fun s => modularLambdaH (truncatedDomainBoundary δ Y R₀ s)) x =
      (modularLambdaH (formula x) - w)⁻¹ *
        deriv (fun s => modularLambdaH (formula s)) x
    rw [h_F_eq x hx_icc, h_deriv_eq]
  have h_int_eq : (∫ t in a..b, u t) = ∫ t in a..b, v t :=
    intervalIntegral.integral_congr_ae h_ae_imp
  have h_uv_ae : u =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] v :=
    (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr h_ae_imp
  have h_u_ii : IntervalIntegrable u MeasureTheory.volume a b :=
    h_v_ii.congr_ae h_uv_ae.symm
  exact ⟨h_int_eq.trans h_FTC_v, h_u_ii⟩

private lemma integral_eq_sub_of_unit_pieces {u L : ℝ → ℂ} {n : ℕ}
    (h : ∀ k : ℕ, k < n → (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), u t) =
      L (k + 1 : ℕ) - L k ∧ IntervalIntegrable u volume k (k + 1 : ℕ)) :
    (∫ t in (0 : ℝ)..(n : ℝ), u t) = L n - L 0 := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
    (fun k hk => (h k hk).2)
  calc
    (∫ t in (0 : ℝ)..(n : ℝ), u t) = ∑ k ∈ Finset.range n,
      (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), u t) := by simpa only [Nat.cast_zero] using hsum.symm
    _ = ∑ k ∈ Finset.range n, (L (k + 1 : ℕ) - L k) :=
      Finset.sum_congr rfl fun k hk => (h k (Finset.mem_range.mp hk)).1
    _ = _ := by simpa only [Nat.cast_zero] using Finset.sum_range_sub (fun k : ℕ => L k) n

/-- **FTC bridge for the F_Y image curve (piecewise C¹).** For
`γ := λ ∘ truncatedDomainBoundary δ Y R₀`, which is piecewise C¹
on `Icc 0 6` (with corners at `t = 1, 2, 3, 4, 5`), the path contour
integral equals the log-lift boundary difference:
`Complex.pathContourIntegral γ 0 6 ((z − w)⁻¹) = L 6 − L 0`.

Proof outline: split `Icc 0 6` into the six smooth pieces; on each
piece `[i, i+1]`, the piece formula maps to `ℍ` on an open neighborhood
where `λ ∘ formula_i` is `ContDiffOn ℝ 1`; apply the `ContDiffOn` FTC
bridge per piece and telescope. -/
theorem pathContourIntegral_inv_eq_log_lift_diff_F_Y_image_curve
    {δ Y R₀ : ℝ} (hδ : 0 < δ) (hδY : δ < Y) (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1 / 2)
    {w : ℂ}
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w ≠ 0)
    (L : ℝ → ℂ) (hL_cont : Continuous L)
    (hL_exp : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      Complex.exp (L t) =
      modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w) :
    Complex.pathContourIntegral
      (fun t => modularLambdaH (truncatedDomainBoundary δ Y R₀ t))
      0 6 (fun z => (z - w)⁻¹) = L 6 - L 0 := by
  -- The γ_full integrand.
  set u : ℝ → ℂ := fun t =>
    (modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w)⁻¹ *
      deriv (fun s => modularLambdaH (truncatedDomainBoundary δ Y R₀ s)) t with hu_def
  have h_piece (a b : ℝ) (formula formula' : ℝ → ℂ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 6)
      (hd : ∀ t, HasDerivAt formula (formula' t) t) (hc : Continuous formula')
      (he : ∀ t ∈ Set.Icc a b, truncatedDomainBoundary δ Y R₀ t = formula t) :
      (∫ t in a..b, u t) = L b - L a ∧ IntervalIntegrable u volume a b :=
    boundary_piece_integral hγ_ne L hL_cont hL_exp a b formula formula' ha hab hb hd hc
      (fun t ht => he t ht ▸ truncatedDomainBoundary_im_pos hδ hδY hR₀_pos hR₀_lt t
        ⟨ha.trans ht.1, ht.2.trans hb⟩) he
  -- Piece 0: bottom-left edge.
  have h0_d : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (t * (1 / 2 - R₀) : ℂ) + (δ : ℂ) * Complex.I)
      ((1 / 2 - R₀ : ℂ)) t := by
    intro t
    have h1 := Complex.ofRealCLM.hasDerivAt (x := t)
    simpa using (h1.mul_const ((1 / 2 - R₀ : ℂ))).add_const ((δ : ℂ) * Complex.I)
  have h0_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      truncatedDomainBoundary δ Y R₀ t =
      (t * (1 / 2 - R₀) : ℂ) + (δ : ℂ) * Complex.I := by
    intro t ht
    unfold truncatedDomainBoundary
    rw [ite_eq_left ht.2]
  obtain ⟨hI0, hII0⟩ := h_piece 0 1
    (fun t : ℝ => (t * (1 / 2 - R₀) : ℂ) + (δ : ℂ) * Complex.I)
    (fun _ : ℝ => (1 / 2 - R₀ : ℂ))
    (le_refl 0) (by norm_num) (by norm_num)
    h0_d continuous_const h0_eq
  -- Piece 1: semicircular arc.
  have h1_d : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => _root_.circleMap ((1 / 2 : ℂ) + (δ : ℂ) * Complex.I) R₀
        (Real.pi * (2 - t)))
      ((Real.pi * -1 : ℝ) •
        (_root_.circleMap 0 R₀ (Real.pi * (2 - t)) * Complex.I)) t := by
    intro t
    have h_inner : HasDerivAt (fun s : ℝ => Real.pi * (2 - s)) (Real.pi * -1) t := by
      have h := ((hasDerivAt_id t).const_sub (2 : ℝ)).const_mul Real.pi
      simpa using h
    have h_outer := hasDerivAt_circleMap ((1 / 2 : ℂ) + (δ : ℂ) * Complex.I) R₀
      (Real.pi * (2 - t))
    have h_comp := HasDerivAt.scomp (h := fun s : ℝ => Real.pi * (2 - s)) t h_outer h_inner
    simpa [Function.comp_def] using! h_comp
  have h1_cont : Continuous (fun t : ℝ => (Real.pi * -1 : ℝ) •
      (_root_.circleMap 0 R₀ (Real.pi * (2 - t)) * Complex.I)) := by
    refine Continuous.fun_const_smul ?_ _
    refine Continuous.fun_mul ?_ continuous_const
    exact (continuous_circleMap 0 R₀).comp (by fun_prop)
  have h1_eq : ∀ t ∈ Set.Icc (1 : ℝ) 2,
      truncatedDomainBoundary δ Y R₀ t =
      _root_.circleMap ((1 / 2 : ℂ) + (δ : ℂ) * Complex.I) R₀ (Real.pi * (2 - t)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    unfold truncatedDomainBoundary
    rcases eq_or_lt_of_le ht1 with h_eq | h_lt
    · -- t = 1: junction with piece 0.
      rw [← h_eq]
      rw [ite_eq_left (le_refl 1)]
      unfold _root_.circleMap
      have h_angle : ((Real.pi * (2 - 1) : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [h_angle, Complex.exp_pi_mul_I]
      push_cast; ring
    · rw [ite_eq_right (not_le.mpr h_lt), ite_eq_left ht2]
  obtain ⟨hI1, hII1⟩ := h_piece 1 2
    (fun t : ℝ => _root_.circleMap ((1 / 2 : ℂ) + (δ : ℂ) * Complex.I) R₀
      (Real.pi * (2 - t)))
    (fun t : ℝ => (Real.pi * -1 : ℝ) •
      (_root_.circleMap 0 R₀ (Real.pi * (2 - t)) * Complex.I))
    (by norm_num) (by norm_num) (by norm_num)
    h1_d h1_cont h1_eq
  -- Piece 2: bottom-right edge.
  have h2_d : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (((1 / 2 + R₀) + (t - 2) * (1 / 2 - R₀)) : ℂ) + (δ : ℂ) * Complex.I)
      ((1 / 2 - R₀ : ℂ)) t := by
    intro t
    have h1 := Complex.ofRealCLM.hasDerivAt (x := t)
    have h2 := (((h1.sub_const (2 : ℂ)).mul_const ((1 / 2 - R₀ : ℂ))).const_add
      ((1 / 2 + R₀ : ℂ))).add_const ((δ : ℂ) * Complex.I)
    simpa using h2
  have h2_eq : ∀ t ∈ Set.Icc (2 : ℝ) 3,
      truncatedDomainBoundary δ Y R₀ t =
      (((1 / 2 + R₀) + (t - 2) * (1 / 2 - R₀)) : ℂ) + (δ : ℂ) * Complex.I := by
    intro t ht
    obtain ⟨ht2, ht3⟩ := ht
    unfold truncatedDomainBoundary
    have h_not1 : ¬ t ≤ 1 := by linarith
    rcases eq_or_lt_of_le ht2 with h_eq | h_lt
    · -- t = 2: junction with the arc piece.
      rw [← h_eq]
      rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ≤ 1), ite_eq_left (le_refl (2 : ℝ))]
      unfold _root_.circleMap
      have h_angle : ((Real.pi * (2 - 2) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h_angle, Complex.exp_zero]
      push_cast; ring
    · rw [ite_eq_right h_not1, ite_eq_right (not_le.mpr h_lt), ite_eq_left ht3]
  obtain ⟨hI2, hII2⟩ := h_piece 2 3
    (fun t : ℝ => (((1 / 2 + R₀) + (t - 2) * (1 / 2 - R₀)) : ℂ) + (δ : ℂ) * Complex.I)
    (fun _ : ℝ => (1 / 2 - R₀ : ℂ))
    (by norm_num) (by norm_num) (by norm_num)
    h2_d continuous_const h2_eq
  -- Piece 3: right edge.
  have h3_d : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (1 : ℂ) + ((δ + (t - 3) * (Y - δ)) : ℂ) * Complex.I)
      (((Y - δ : ℂ)) * Complex.I) t := by
    intro t
    have h1 := Complex.ofRealCLM.hasDerivAt (x := t)
    have h2 := ((((h1.sub_const (3 : ℂ)).mul_const ((Y - δ : ℂ))).const_add
      ((δ : ℂ))).mul_const Complex.I).const_add (1 : ℂ)
    simpa using h2
  have h3_eq : ∀ t ∈ Set.Icc (3 : ℝ) 4,
      truncatedDomainBoundary δ Y R₀ t =
      (1 : ℂ) + ((δ + (t - 3) * (Y - δ)) : ℂ) * Complex.I := by
    intro t ht
    obtain ⟨ht3, ht4⟩ := ht
    unfold truncatedDomainBoundary
    have h_not1 : ¬ t ≤ 1 := by linarith
    have h_not2 : ¬ t ≤ 2 := by linarith
    rcases eq_or_lt_of_le ht3 with h_eq | h_lt
    · -- t = 3: junction with the bottom-right edge.
      rw [← h_eq]
      rw [ite_eq_right (by norm_num : ¬ (3 : ℝ) ≤ 1), ite_eq_right (by norm_num : ¬ (3 : ℝ) ≤ 2),
        ite_eq_left (le_refl (3 : ℝ))]
      push_cast; ring
    · rw [ite_eq_right h_not1, ite_eq_right h_not2, ite_eq_right (not_le.mpr h_lt), ite_eq_left ht4]
  obtain ⟨hI3, hII3⟩ := h_piece 3 4
    (fun t : ℝ => (1 : ℂ) + ((δ + (t - 3) * (Y - δ)) : ℂ) * Complex.I)
    (fun _ : ℝ => ((Y - δ : ℂ)) * Complex.I)
    (by norm_num) (by norm_num) (by norm_num)
    h3_d continuous_const h3_eq
  -- Piece 4: top edge.
  have h4_d : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ((5 - t : ℝ) : ℂ) + (Y : ℂ) * Complex.I)
      (((-1 : ℝ) : ℂ)) t := by
    intro t
    have h_inner : HasDerivAt (fun s : ℝ => 5 - s) (-1) t :=
      (hasDerivAt_id t).const_sub 5
    exact (h_inner.ofReal_comp).add_const ((Y : ℂ) * Complex.I)
  have h4_eq : ∀ t ∈ Set.Icc (4 : ℝ) 5,
      truncatedDomainBoundary δ Y R₀ t =
      ((5 - t : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
    intro t ht
    obtain ⟨ht4, ht5⟩ := ht
    unfold truncatedDomainBoundary
    have h_not1 : ¬ t ≤ 1 := by linarith
    have h_not2 : ¬ t ≤ 2 := by linarith
    have h_not3 : ¬ t ≤ 3 := by linarith
    rcases eq_or_lt_of_le ht4 with h_eq | h_lt
    · -- t = 4: junction with the right edge.
      rw [← h_eq]
      rw [ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 1), ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 2),
        ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 3), ite_eq_left (le_refl (4 : ℝ))]
      push_cast; ring
    · rw [ite_eq_right h_not1, ite_eq_right h_not2, ite_eq_right h_not3, ite_eq_right (not_le.mpr
        h_lt),
        ite_eq_left ht5]
  obtain ⟨hI4, hII4⟩ := h_piece 4 5
    (fun t : ℝ => ((5 - t : ℝ) : ℂ) + (Y : ℂ) * Complex.I)
    (fun _ : ℝ => ((-1 : ℝ) : ℂ))
    (by norm_num) (by norm_num) (by norm_num)
    h4_d continuous_const h4_eq
  -- Piece 5: left edge.
  have h5_d : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ((Y - (t - 5) * (Y - δ) : ℝ) : ℂ) * Complex.I)
      (((-(Y - δ) : ℝ) : ℂ) * Complex.I) t := by
    intro t
    have h_inner : HasDerivAt (fun s : ℝ => Y - (s - 5) * (Y - δ)) (-(Y - δ)) t := by
      have h := (((hasDerivAt_id t).sub_const (5 : ℝ)).mul_const (Y - δ)).const_sub Y
      simpa using h
    exact (h_inner.ofReal_comp).mul_const Complex.I
  have h5_eq : ∀ t ∈ Set.Icc (5 : ℝ) 6,
      truncatedDomainBoundary δ Y R₀ t =
      ((Y - (t - 5) * (Y - δ) : ℝ) : ℂ) * Complex.I := by
    intro t ht
    obtain ⟨ht5, ht6⟩ := ht
    unfold truncatedDomainBoundary
    have h_not1 : ¬ t ≤ 1 := by linarith
    have h_not2 : ¬ t ≤ 2 := by linarith
    have h_not3 : ¬ t ≤ 3 := by linarith
    have h_not4 : ¬ t ≤ 4 := by linarith
    rcases eq_or_lt_of_le ht5 with h_eq | h_lt
    · -- t = 5: junction with the top edge.
      rw [← h_eq]
      rw [ite_eq_right (by norm_num : ¬ (5 : ℝ) ≤ 1), ite_eq_right (by norm_num : ¬ (5 : ℝ) ≤ 2),
        ite_eq_right (by norm_num : ¬ (5 : ℝ) ≤ 3), ite_eq_right (by norm_num : ¬ (5 : ℝ) ≤ 4),
        ite_eq_left (le_refl (5 : ℝ))]
      push_cast; ring
    · rw [ite_eq_right h_not1, ite_eq_right h_not2, ite_eq_right h_not3, ite_eq_right h_not4,
        ite_eq_right (not_le.mpr h_lt), ite_eq_left ht6]
  obtain ⟨hI5, hII5⟩ := h_piece 5 6
    (fun t : ℝ => ((Y - (t - 5) * (Y - δ) : ℝ) : ℂ) * Complex.I)
    (fun _ : ℝ => ((-(Y - δ) : ℝ) : ℂ) * Complex.I)
    (by norm_num) (by norm_num) (le_refl 6)
    h5_d continuous_const h5_eq
  unfold Complex.pathContourIntegral
  change (∫ t in (0 : ℝ)..6, u t) = L 6 - L 0
  apply integral_eq_sub_of_unit_pieces (n := 6)
  intro k hk
  interval_cases k <;> norm_num <;> first
    | exact ⟨hI0, hII0⟩
    | exact ⟨hI1, hII1⟩
    | exact ⟨hI2, hII2⟩
    | exact ⟨hI3, hII3⟩
    | exact ⟨hI4, hII4⟩
    | exact ⟨hI5, hII5⟩

/-- On a simply connected, locally path-connected space, a continuous nonvanishing
complex function has a continuous logarithm. -/
lemma continuous_log_of_ne_zero {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x₀ : X) {u : X → ℂ}
    (hu : Continuous u) (hne : ∀ x, u x ≠ 0) :
    ∃ L : X → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = u x := by
  let f : C(X, ℂ) := ⟨u, hu⟩
  have h₀ : Complex.exp (Complex.log (u x₀)) = f x₀ := Complex.exp_log (hne x₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f h₀
    (fun x => hne x)
  exact ⟨L, L.continuous, fun x => congrFun hL x⟩

/-- A continuous nonvanishing function on a closed real interval has a globally continuous lift
along the complex exponential. -/
theorem continuous_log_lift_of_continuous_ne_zero_Icc
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℂ)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_ne : ∀ t ∈ Set.Icc a b, u t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      ∀ t ∈ Set.Icc a b, Complex.exp (L t) = u t := by
  let retract : ℝ → ℝ := fun t => Set.projIcc a b hab t
  have hcont : Continuous retract := continuous_subtype_val.comp continuous_projIcc
  have hmem (t : ℝ) : retract t ∈ Set.Icc a b := (Set.projIcc a b hab t).2
  have hu : Continuous (u ∘ retract) :=
    continuousOn_univ.mp (hu_cont.comp hcont.continuousOn (fun t _ => hmem t))
  obtain ⟨L, hLc, hL⟩ := continuous_log_of_ne_zero 0 hu (fun t => hu_ne _ (hmem t))
  refine ⟨L, hLc, fun t ht => (hL t).trans ?_⟩
  simp only [Function.comp_apply, retract, Set.projIcc_of_mem hab ht]

/-- A jointly continuous nonvanishing function on a closed rectangle has a jointly continuous
lift along the complex exponential. -/
theorem continuous_log_lift_param_of_continuous_ne_zero
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (u : ℝ → ℝ → ℂ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc a b ×ˢ Set.Icc c d))
    (hu_ne : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, u s t ≠ 0) :
    ∃ L : ℝ → ℝ → ℂ, Continuous (Function.uncurry L) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, Complex.exp (L s t) = u s t := by
  let retract : ℝ × ℝ → ℝ × ℝ := fun p => (Set.projIcc a b hab p.1, Set.projIcc c d hcd p.2)
  have hleft : Continuous (fun t : ℝ => (Set.projIcc a b hab t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hright : Continuous (fun t : ℝ => (Set.projIcc c d hcd t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hcont : Continuous retract := hleft.prodMap hright
  have hmem (p : ℝ × ℝ) : retract p ∈ Set.Icc a b ×ˢ Set.Icc c d :=
    ⟨(Set.projIcc a b hab p.1).2, (Set.projIcc c d hcd p.2).2⟩
  have hu : Continuous (Function.uncurry u ∘ retract) :=
    continuousOn_univ.mp (hu_cont.comp hcont.continuousOn (fun p _ => hmem p))
  obtain ⟨L, hLc, hL⟩ :=
    continuous_log_of_ne_zero (0, 0) hu (fun p => hu_ne _ (hmem p).1 _ (hmem p).2)
  refine ⟨Function.curry L, hLc, fun s hs t ht => (hL (s, t)).trans ?_⟩
  simp only [Function.comp_apply, retract, Function.uncurry_apply_pair,
    Set.projIcc_of_mem hab hs, Set.projIcc_of_mem hcd ht]

private lemma eq_of_exp_one_on_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (h_cont : Continuous f) (h_exp : ∀ t ∈ Set.Icc a b, Complex.exp (f t) = 1) :
    f a = f b := by
  classical
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdK : ∀ t ∈ Set.Icc a b,
      ∃ K : ℤ, f t = (K : ℂ) * (2 * Real.pi * Complex.I) := fun t ht =>
    (Complex.exp_eq_one_iff).mp (h_exp t ht)
  set wfun : ℝ → ℤ :=
    fun t => if h : t ∈ Set.Icc a b then (hdK t h).choose else 0 with hwf
  have hwf_spec : ∀ t ∈ Set.Icc a b,
      f t = ((wfun t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    intro t ht; simp only [hwf, dite_eq_left ht]; exact (hdK t ht).choose_spec
  have hwf_cont : ContinuousOn (fun t => ((wfun t : ℤ) : ℂ)) (Set.Icc a b) := by
    have heq : Set.EqOn (fun t => ((wfun t : ℤ) : ℂ))
        (fun t => f t / (2 * Real.pi * Complex.I)) (Set.Icc a b) := by
      intro t ht
      simp only
      rw [hwf_spec t ht, mul_div_assoc, div_self h2pi_ne, mul_one]
    exact ContinuousOn.congr (h_cont.continuousOn.div_const _) heq
  have hwf_int_cont : ContinuousOn wfun (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict] at hwf_cont ⊢
    have hemb : Topology.IsClosedEmbedding (fun n : ℤ => (n : ℂ)) := isClosedEmbedding_intCast
    exact hemb.isEmbedding.continuous_iff.mpr hwf_cont
  have hconst : wfun a = wfun b :=
    (isPreconnected_Icc.image _ hwf_int_cont).subsingleton
      (Set.mem_image_of_mem _ ⟨le_refl _, hab⟩)
      (Set.mem_image_of_mem _ ⟨hab, le_refl _⟩)
  rw [hwf_spec a ⟨le_refl _, hab⟩, hwf_spec b ⟨hab, le_refl _⟩, hconst]

/-- Continuous logarithms of the same path have the same endpoint increment. -/
theorem log_increment_eq {a b : ℝ} (hab : a ≤ b) (L₁ L₂ : ℝ → ℂ)
    (hL₁ : Continuous L₁) (hL₂ : Continuous L₂)
    (hexp : ∀ t ∈ Set.Icc a b, Complex.exp (L₁ t) = Complex.exp (L₂ t)) :
    L₁ b - L₁ a = L₂ b - L₂ a := by
  have h := eq_of_exp_one_on_Icc hab (hL₁.sub hL₂) (fun t ht => by
    simp only [Pi.sub_apply, Complex.exp_sub, hexp t ht, div_self (Complex.exp_ne_zero _)])
  change L₁ a - L₂ a = L₁ b - L₂ b at h
  linear_combination -h

/-- Endpoint increments of continuous logarithms agree under a homotopy of closed loops
through nonzero complex numbers. -/
theorem log_increment_eq_of_homotopy {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : ℝ → ℝ → ℂ) (hUc : ContinuousOn (Function.uncurry U) (Set.Icc a b ×ˢ Set.Icc c d))
    (hUne : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, U s t ≠ 0)
    (hUclosed : ∀ s ∈ Set.Icc a b, U s c = U s d)
    (La Lb : ℝ → ℂ) (hLac : Continuous La) (hLbc : Continuous Lb)
    (hLae : ∀ t ∈ Set.Icc c d, Complex.exp (La t) = U a t)
    (hLbe : ∀ t ∈ Set.Icc c d, Complex.exp (Lb t) = U b t) :
    La d - La c = Lb d - Lb c := by
  obtain ⟨L, hLc, hLe⟩ := continuous_log_lift_param_of_continuous_ne_zero hab hcd U hUc hUne
  have hd : Continuous fun s => L s d := hLc.comp (continuous_id.prodMk continuous_const)
  have hc : Continuous fun s => L s c := hLc.comp (continuous_id.prodMk continuous_const)
  have hinc := eq_of_exp_one_on_Icc hab (hd.sub hc) (fun s hs => by
    simp only [Pi.sub_apply, Complex.exp_sub, hLe s hs d ⟨hcd, le_rfl⟩, hLe s hs c ⟨le_rfl, hcd⟩,
      ← hUclosed s hs, div_self (hUne s hs c ⟨le_rfl, hcd⟩)])
  have hLa := log_increment_eq hcd La (L a) hLac (hLc.comp (continuous_const.prodMk continuous_id))
    (fun t ht => (hLae t ht).trans (hLe a ⟨le_rfl, hab⟩ t ht).symm)
  have hLb := log_increment_eq hcd Lb (L b) hLbc (hLc.comp (continuous_const.prodMk continuous_id))
    (fun t ht => (hLbe t ht).trans (hLe b ⟨hab, le_rfl⟩ t ht).symm)
  exact hLa.trans (hinc.trans hLb.symm)

/-- **F_Y image-curve homotopy to a small CCW circle (with explicit
log-lift exposure).** For `w ∈ ℍ` and valid F_Y parameters with
`λ ≠ w` on each of the six boundary pieces, the composite image curve
`λ ∘ truncatedDomainBoundary` is homotopic in `ℂ \ {w}` to a
CCW unit circle around `w` (parameterized over the same `[0, 6]`
range, going once around with angular speed `π/3`).

The statement exposes the 1D continuous log lift `L` of `γ_image - w`
and the explicit log-space form
`H s t = w + exp((1 - s) · L t + s · i · t · π/3)`. Downstream code
uses the explicit form to translate the homotopy's intermediate-`s`
closure into a linear-algebra constraint on the winding integer.

Construction (log-space homotopy): let `u(t) := λ(γ(t)) - w` be the
shifted image curve (continuous on `Icc 0 6` and nonzero by the F_Y
boundary helpers, via `F_Y_image_curve_continuousOn` and
`F_Y_image_curve_ne_zero`). Apply
`continuous_log_lift_of_continuous_ne_zero_Icc` to obtain a continuous
`L : ℝ → ℂ` with `exp(L t) = u t` on `Icc 0 6`. Define
`H s t := w + exp((1 - s) · L t + s · i · t · π/3)`. At `s = 0`:
`H = w + exp(L t) = w + u(t) = λ(γ(t))`. At `s = 1`:
`H = w + exp(i · t · π/3) = circleMap w 1 (t · π/3)`. Avoidance is
automatic because `exp ≠ 0` everywhere. Continuity follows from
joint continuity of the exponential and the continuous lift. -/
theorem image_curve_lambda_F_Y_homotopic_to_circle
    {w : ℂ} (_hw : 0 < w.im) {δ Y R₀ : ℝ}
    (hδ : 0 < δ) (hδY : δ < Y) (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1 / 2)
    (_h_δR_lt_Y : δ + R₀ < Y)
    (hg_bot_left : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2 - R₀),
      modularLambdaH ((x : ℂ) + (δ : ℂ) * Complex.I) - w ≠ 0)
    (hg_bot_right : ∀ x ∈ Set.Icc (1 / 2 + R₀ : ℝ) 1,
      modularLambdaH ((x : ℂ) + (δ : ℂ) * Complex.I) - w ≠ 0)
    (hg_top : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      modularLambdaH ((x : ℂ) + (Y : ℂ) * Complex.I) - w ≠ 0)
    (hg_right : ∀ y ∈ Set.Icc δ Y,
      modularLambdaH ((1 : ℂ) + (y : ℂ) * Complex.I) - w ≠ 0)
    (hg_left : ∀ y ∈ Set.Icc δ Y,
      modularLambdaH ((0 : ℂ) + (y : ℂ) * Complex.I) - w ≠ 0)
    (hg_arc : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      modularLambdaH (_root_.circleMap ((1 / 2 : ℂ) + (δ : ℂ) * Complex.I) R₀ θ) - w ≠ 0) :
    ∃ (ε : ℝ) (L : ℝ → ℂ) (H : ℝ → ℝ → ℂ),
      0 < ε ∧
      Continuous L ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 6,
        Complex.exp (L t) =
        modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w) ∧
      (∀ s t : ℝ, H s t = w +
        Complex.exp ((1 - (s : ℂ)) * L t + (s : ℂ) *
          (((t * Real.pi / 3 : ℝ) : ℂ) * Complex.I))) ∧
      ContinuousOn (Function.uncurry H)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 6) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 6,
        H 0 t = modularLambdaH (truncatedDomainBoundary δ Y R₀ t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 6,
        H 1 t = _root_.circleMap w ε (t * Real.pi / 3)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 6, H s t ≠ w) := by
  -- Image curve is continuous on Icc 0 6.
  have h_u_cont : ContinuousOn
      (fun t : ℝ => modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w)
      (Set.Icc (0 : ℝ) 6) :=
    F_Y_image_curve_continuousOn w hδ hδY hR₀_pos hR₀_lt
  -- Image curve is nonzero on Icc 0 6.
  have h_u_ne : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w ≠ 0 :=
    F_Y_image_curve_ne_zero hR₀_pos hR₀_lt hδY.le
      hg_bot_left hg_bot_right hg_top hg_right hg_left hg_arc
  -- Continuous log lift.
  obtain ⟨L, hL_cont, hL_exp⟩ :=
    continuous_log_lift_of_continuous_ne_zero_Icc
      (by norm_num : (0 : ℝ) ≤ 6)
      (fun t => modularLambdaH (truncatedDomainBoundary δ Y R₀ t) - w)
      h_u_cont h_u_ne
  -- Construct the homotopy.
  refine ⟨1, L,
    fun s t => w +
      Complex.exp ((1 - (s : ℂ)) * L t + (s : ℂ) *
        (((t * Real.pi / 3 : ℝ) : ℂ) * Complex.I)),
    zero_lt_one, hL_cont, hL_exp, ?_, ?_, ?_, ?_, ?_⟩
  · -- H s t equals the explicit form.
    intro s t
    rfl
  · -- ContinuousOn (uncurry H) (Icc 0 1 ×ˢ Icc 0 6).
    refine Continuous.continuousOn ?_
    refine continuous_const.add ?_
    refine Complex.continuous_exp.comp ?_
    refine Continuous.add ?_ ?_
    · refine Continuous.mul ?_ (hL_cont.comp continuous_snd)
      exact continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)
    · refine Continuous.mul (Complex.continuous_ofReal.comp continuous_fst) ?_
      refine Continuous.fun_mul ?_ continuous_const
      refine Complex.continuous_ofReal.comp ?_
      refine Continuous.div_const ?_ 3
      exact continuous_snd.mul continuous_const
  · -- H 0 t = λ(γ(t)).
    intro t ht
    have h_exp := hL_exp t ht
    change w + Complex.exp ((1 - ((0 : ℝ) : ℂ)) * L t + ((0 : ℝ) : ℂ) *
      (((t * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
      modularLambdaH (truncatedDomainBoundary δ Y R₀ t)
    push_cast
    rw [show (1 - 0 : ℂ) = 1 from by ring, one_mul, zero_mul, add_zero, h_exp]
    ring
  · -- H 1 t = circleMap w 1 (t * π / 3).
    intro t _
    change w + Complex.exp ((1 - ((1 : ℝ) : ℂ)) * L t + ((1 : ℝ) : ℂ) *
      (((t * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
      _root_.circleMap w 1 (t * Real.pi / 3)
    push_cast
    rw [show (1 - 1 : ℂ) = 0 from by ring, zero_mul, zero_add, one_mul]
    unfold _root_.circleMap
    push_cast; ring
  · -- H s t ≠ w (since exp ≠ 0).
    intro s _ t _ h_eq
    have h_exp_ne : Complex.exp ((1 - (s : ℂ)) * L t + (s : ℂ) *
      (((t * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
    apply h_exp_ne
    linear_combination h_eq

/-- **Winding-integer extraction from a closed continuous log lift.**
For a continuous `L : ℝ → ℂ` with `exp(L a) = exp(L b)`, there is an
integer `K` such that `L b - L a = K · 2πi`.

This packages `Complex.exp_eq_one_iff`: a complex number with `exp = 1`
is `n · 2πi` for some `n : ℤ`. -/
theorem winding_lift_integer_coeff
    (L : ℝ → ℂ) {a b : ℝ} (hL_closed : Complex.exp (L a) = Complex.exp (L b)) :
    ∃ K : ℤ, L b - L a = (K : ℂ) * (2 * Real.pi * Complex.I) := by
  have h_exp_eq_one : Complex.exp (L b - L a) = 1 := by
    rw [Complex.exp_sub, hL_closed, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h_exp_eq_one
  obtain ⟨n, hn⟩ := h_exp_eq_one
  exact ⟨n, hn⟩

/-- **Linear-algebra core: integer-valued affine function on `[0, 1]`
forces slope zero.** For `K : ℤ`, if the affine real function
`s ↦ K + s · (1 - K)` takes integer values at every `s ∈ [0, 1]`,
then `K = 1` (which makes the slope `1 - K = 0`).

Proof: apply the hypothesis at the irrational `s₀ := 1 / π ∈ (0, 1)`
(since `π > 3`). From `K + s₀ · (1 - K) = n` for some `n ∈ ℤ`, isolate
`s₀ · (1 - K) = n - K`. If `K ≠ 1`, the slope `1 - K` is a nonzero
integer; dividing yields `s₀ = (n - K) / (1 - K) ∈ ℚ`, contradicting
the irrationality of `1 / π` (Mathlib's `irrational_pi.inv`).

This is the load-bearing topological → algebraic translation: in the
hH_closed proof chain, the input "the H closure relation
`(L 6 − L 0) · (1 − s) + s · 2πi ∈ 2πi · ℤ` holds at every `s ∈ [0,1]`"
becomes "the affine map `s ↦ K + s(1 − K)` is integer-valued at every
`s`", and this lemma collapses it to `K = 1`. -/
theorem K_eq_one_of_affine_int_valued_on_unit_interval
    {K : ℤ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, (K : ℝ) + s * (1 - K) = n) :
    K = 1 := by
  have hπ_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hπ_gt_3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ_ne : Real.pi ≠ 0 := ne_of_gt hπ_pos
  have hπ_inv_mem : (1 / Real.pi : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · positivity
    · rw [div_le_one hπ_pos]; linarith
  obtain ⟨n, hn⟩ := h (1 / Real.pi) hπ_inv_mem
  by_contra hK_ne_one
  -- Multiply through by π: K · π + (1 − K) = n · π,
  -- i.e., π · (n − K) = 1 − K.
  have h_mul : Real.pi * ((n : ℝ) - K) = 1 - K := by
    have h_step : (Real.pi : ℝ) * ((K : ℝ) + 1 / Real.pi * (1 - (K : ℝ))) =
        Real.pi * ((n : ℝ)) := by
      rw [hn]
    field_simp at h_step
    linarith
  have h1K_ne : (1 - (K : ℝ)) ≠ 0 := by
    intro habs
    apply hK_ne_one
    have hK_eq : (K : ℝ) = 1 := by linarith
    exact_mod_cast hK_eq
  have hnK_ne : ((n : ℝ) - K) ≠ 0 := by
    intro habs
    rw [habs, mul_zero] at h_mul
    exact h1K_ne h_mul.symm
  -- So π = (1 − K)/(n − K), a rational.
  have h_pi_eq : Real.pi = ((1 - (K : ℝ))) / ((n : ℝ) - K) := by
    rw [eq_div_iff hnK_ne]; linarith
  have h_pi_rat : Real.pi = ((((1 - K : ℤ) : ℚ) / ((n - K : ℤ) : ℚ) : ℚ) : ℝ) := by
    rw [h_pi_eq]
    push_cast
    ring
  exact Irrational.ne_rat irrational_pi _ h_pi_rat

/-- **H closes at intermediate `s` when the winding integer is `K = 1`.**
Given a continuous log lift `L : ℝ → ℂ` with `L 6 − L 0 = 2πi`
(i.e., the winding integer of the image curve is `K = 1`), the
explicit log-space homotopy
`H s t = w + exp((1 − s) · L t + s · t · π/3 · i)` from
`image_curve_lambda_F_Y_homotopic_to_circle` is closed at every
intermediate `s`:
`∀ s ∈ [0, 1], H s 0 = H s 6`.

Direct algebra: at `t = 0`, the exponent is `(1 − s) · L 0`; at `t = 6`,
the exponent is `(1 − s) · L 6 + s · 2πi = (1 − s) · L 0 + 2πi` (using
`L 6 = L 0 + 2πi`). Since `exp(z + 2πi) = exp z`, the values agree. -/
theorem H_explicit_closed_of_K_eq_one
    (w : ℂ) (L : ℝ → ℂ)
    (hL_eq : L 6 - L 0 = (2 * Real.pi * Complex.I : ℂ)) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      w + Complex.exp ((1 - (s : ℂ)) * L 0 + (s : ℂ) *
        (((0 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
      w + Complex.exp ((1 - (s : ℂ)) * L 6 + (s : ℂ) *
        (((6 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
  intro s _
  congr 1
  -- L 6 = L 0 + 2πi.
  have hL6 : L 6 = L 0 + (2 * Real.pi * Complex.I : ℂ) := by linear_combination hL_eq
  -- Normalize the real coercions.
  have h0 : ((0 * Real.pi / 3 : ℝ) : ℂ) = 0 := by push_cast; ring
  have h6 : ((6 * Real.pi / 3 : ℝ) : ℂ) = 2 * Real.pi := by push_cast; ring
  rw [h0, h6, hL6]
  -- LHS exponent: A := (1 - s) * L 0 + s * (0 * I).
  -- RHS exponent: (1 - s) * (L 0 + 2πi) + s * (2π * I) = A + 2πi.
  -- exp(A + 2πi) = exp(A) by periodicity.
  rw [show (1 - (s : ℂ)) * (L 0 + (2 * Real.pi * Complex.I : ℂ)) +
       (s : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
       ((1 - (s : ℂ)) * L 0 + (s : ℂ) * (0 * Complex.I)) +
         (2 * Real.pi * Complex.I : ℂ) from by ring]
  exact (Complex.exp_periodic _).symm

end NoWanderingDomains
