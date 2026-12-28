/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.GroundStateSampling
public import LeanPool.SchrodingerPoissonConvergence.StandingSpatialCertificate

/-! # C19 Taylor estimates with a different local derivative cap at each site -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction Set
noncomputable section

/-- Sum of the absolute continuum coordinates used in the spatial weights. -/
def macroTaxicab (x : MacroPoint) : ℝ := ∑ j, |x j|

/-- Trace of the continuum Hessian at one comparison point. -/
def continuumLap (f : MacroPoint → ℝ) (x : MacroPoint) : ℝ :=
  C19Core.CoarseGraining.trace (macroHessian f x)

/-- Complex-valued embedding of a real continuum profile sampled at each site. -/
def realSample (mesh : ℝ) (f : MacroPoint → ℝ) : Profile CubicSite :=
  fun i => (f (samplePoint mesh i) : ℂ)

theorem samplePoint_neighbor (mesh : ℝ) (i : CubicSite) (n : C19Neighbor) :
    samplePoint mesh (infiniteC19.neighbor i n) =
      samplePoint mesh i + mesh • (fun j => (c19Coord j n : ℝ)) := by
  funext j
  change mesh * ((i j + c19Coord j n : ℤ) : ℝ) = mesh * (i j : ℝ) + mesh * (c19Coord j n : ℝ)
  push_cast
  ring

private theorem sample_line_endpoints (mesh : ℝ) (f : MacroPoint → ℝ) (i : CubicSite) (n :
  C19Neighbor) :
    spatialLine f (samplePoint mesh i) n mesh = f (samplePoint mesh (infiniteC19.neighbor i n)) ∧
    spatialLine f (samplePoint mesh i) n (-mesh) =
      f (samplePoint mesh (infiniteC19.neighbor i (c19Reverse n))) := by
  constructor
  · rw [spatialLine, samplePoint_neighbor]
  · rw [spatialLine, samplePoint_neighbor]
    congr 1
    ext j
    simp [c19_reverse_coord]

/-- A first derivative bound only along the sampled bond controls its
    exact difference. The other sites and the time dynamics are irrelevant. -/
theorem sample_bond_of_local_derivative (mesh M : ℝ) (hm : 0 ≤ mesh) (f : MacroPoint → ℝ)
    (i : CubicSite) (n : C19Neighbor) (hf : ContDiff ℝ 1 f)
    (hd : ∀ s ∈ Icc 0 mesh, |deriv (spatialLine f (samplePoint mesh i) n) s| ≤ M) :
    ‖edgeDifference infiniteC19 (realSample mesh f) i n‖ ≤ M * mesh := by
  let l := spatialLine f (samplePoint mesh i) n
  have hline : ContDiff ℝ 1 l := by
    unfold l spatialLine
    exact hf.comp (by fun_prop)
  have hdiff := hline.differentiable one_ne_zero
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 mesh) => (hdiff s).hasDerivAt.hasDerivWithinAt)
    (fun s hs => by simpa only [Real.norm_eq_abs] using hd s (Ico_subset_Icc_self hs))
    mesh (right_mem_Icc.mpr hm)
  have h₀ : l 0 = f (samplePoint mesh i) := by simp [l, spatialLine]
  have h₁ := (sample_line_endpoints mesh f i n).1
  rw [show l mesh = f (samplePoint mesh (infiniteC19.neighbor i n)) from h₁, h₀, sub_zero] at hb
  simpa only [edgeDifference, realSample, ← Complex.ofReal_sub, Complex.norm_real] using hb

/-- First derivatives with inverse-square decay control the native bond
    norm, including the bond differences of a Coulomb tail. -/
theorem sample_bond_third_radial (t K : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (hK : 0 ≤ K)
    (f : MacroPoint → ℝ) (hf : ContDiff ℝ 1 f)
    (hd : ∀ i n s, s ∈ Icc 0 (t ^ 2) →
      |deriv (spatialLine f (samplePoint (t ^ 2) i) n) s| ≤
        K / (1 + t ^ 2 * latticeTaxicab i) ^ 2) :
    BondBound 3 (realSample (t ^ 2) f) (24 * K) := by
  intro n
  have hb := spatial_bound_of_radial_sample t (K * t ^ 2) ht ht₁ (by positivity)
    3 2 2 (by decide) (by decide) (by decide)
    (fun i => edgeDifference infiniteC19 (realSample (t ^ 2) f) i n) (fun i => by
      refine (sample_bond_of_local_derivative (t ^ 2) _ (sq_nonneg t) f i n hf (hd i n)).trans_eq ?_
      ring)
  convert hb using 1
  field_simp [ht.ne']

-- The global C19 Taylor lemma uses the same polynomial. Here the location
-- of the Lagrange point matters, so the cap is restricted to the segment.
private theorem local_third_taylor (f : ℝ → ℝ) (s M : ℝ) (hs : s ≠ 0)
    (hf : ContDiff ℝ 4 f) (hM : ∀ y ∈ uIcc 0 s, |iteratedDeriv 4 f y| ≤ M) :
    |f s - (f 0 + s * iteratedDeriv 1 f 0 + s ^ 2 / 2 * iteratedDeriv 2 f 0 + s ^ 3 / 6 *
      iteratedDeriv 3 f 0)| ≤ M * s ^ 4 / 24 := by
  have hu : UniqueDiffOn ℝ (uIcc 0 s) := uniqueDiffOn_uIcc hs.symm
  have hder (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k f (uIcc 0 s) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hk))
      left_mem_uIcc
  have ht : taylorWithinEval f 3 (uIcc 0 s) 0 s =
      f 0 + s * iteratedDeriv 1 f 0 + s ^ 2 / 2 * iteratedDeriv 2 f 0 + s ^ 3 / 6 * iteratedDeriv
        3 f 0 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hder 0 (by decide), hder 1 (by decide), hder 2 (by decide),
      hder 3 (by decide),
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  obtain ⟨y, hy, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hs.symm
    hf.contDiffOn
  rw [ht] at hrem
  norm_num at hrem
  have heq : f s - (f 0 + s * iteratedDeriv 1 f 0 + s ^ 2 / 2 * iteratedDeriv 2 f 0 + s ^ 3 / 6 *
    iteratedDeriv 3 f 0) =
      iteratedDeriv 4 f y * s ^ 4 / 24 := by
    simp only [iteratedDeriv_one]
    exact hrem
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM y (uIoo_subset_uIcc_self hy))
    (by positivity)) (by norm_num)

private theorem local_centered_error (f : ℝ → ℝ) (s M : ℝ) (hs : 0 < s)
    (hf : ContDiff ℝ 4 f) (hM : ∀ y ∈ Icc (-s) s, |iteratedDeriv 4 f y| ≤ M) :
    |f s + f (-s) - 2 * f 0 - s ^ 2 * iteratedDeriv 2 f 0| ≤ M * s ^ 4 / 12 := by
  let R (x : ℝ) := f x - (f 0 + x * iteratedDeriv 1 f 0 + x ^ 2 / 2 * iteratedDeriv 2 f 0 + x ^ 3
    / 6 * iteratedDeriv 3 f 0)
  have hP : |R s| ≤ M * s ^ 4 / 24 := local_third_taylor f s M hs.ne' hf (fun y hy => hM y (by
    rw [uIcc_of_le hs.le] at hy
    exact ⟨(by linarith only [hs] : -s ≤ 0).trans hy.1, hy.2⟩))
  have hN : |R (-s)| ≤ M * (-s) ^ 4 / 24 := local_third_taylor f (-s) M (neg_ne_zero.mpr hs.ne') hf
    (fun y hy => hM y (by
      rw [uIcc_of_ge (neg_nonpos.mpr hs.le)] at hy
      exact ⟨hy.1, hy.2.trans hs.le⟩))
  rw [show f s + f (-s) - 2 * f 0 - s ^ 2 * iteratedDeriv 2 f 0 = R s + R (-s) by dsimp [R]; ring]
  calc
    _ ≤ |R s| + |R (-s)| := abs_add_le _ _
    _ ≤ M * s ^ 4 / 24 + M * (-s) ^ 4 / 24 := add_le_add hP hN
    _ = _ := by ring

private theorem spring_consistency_at_site (mesh M : ℝ) (p : CubicSite → ℝ) (i : CubicSite) (H :
  Hessian)
    (h : ∀ n, |symmetricDifference infiniteC19 p i n - mesh ^ 2 * directionalCurvature H n| ≤ M *
      mesh ^ 4 / 12) :
    |spring infiniteC19 p i - 12 * mesh ^ 2 * C19Core.CoarseGraining.trace H| ≤ 2 * M * mesh ^ 4
      := by
  rw [spring_eq_symmetric, show 12 * mesh ^ 2 * C19Core.CoarseGraining.trace H =
    ∑ n, c19Weight n * (mesh ^ 2 * directionalCurvature H n) by
      simp_rw [mul_left_comm (c19Weight _) (mesh ^ 2), ← mul_sum]
      rw [curvature_sum]
      ring]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ n, |c19Weight n * (symmetricDifference infiniteC19 p i n - mesh ^ 2 *
      directionalCurvature H n)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : C19Neighbor, c19Weight n * (M * mesh ^ 4 / 12) := by
      apply sum_le_sum
      intro n _
      rw [abs_mul, abs_of_pos (c19_weight_positive n)]
      exact mul_le_mul_of_nonneg_left (h n) (c19_weight_positive n).le
    _ = _ := by rw [← sum_mul, weights_sum]; ring

/-- Weighted consistency follows from the fourth derivative bound on
    each local C19 segment. In particular the cap may decay at infinity. -/
theorem sample_scaled_stencil_of_local_fourth (mesh M : ℝ) (hm : 0 < mesh) (f : MacroPoint → ℝ)
    (hf : ContDiff ℝ 4 f) (i : CubicSite)
    (hd : ∀ n s, s ∈ Icc (-mesh) mesh → |iteratedDeriv 4 (spatialLine f (samplePoint mesh i) n) s|
      ≤ M) :
    ‖scaledStencil infiniteC19 (mesh ^ 2) (realSample mesh f) i - 12 * (continuumLap f
      (samplePoint mesh i) : ℂ)‖ ≤
      2 * M * mesh ^ 2 := by
  let p := fun j => f (samplePoint mesh j)
  let H := macroHessian f (samplePoint mesh i)
  have hline (n : C19Neighbor) : ContDiff ℝ 4 (spatialLine f (samplePoint mesh i) n) := by
    unfold spatialLine
    exact hf.comp (by fun_prop)
  have h (n : C19Neighbor) :=
    local_centered_error (spatialLine f (samplePoint mesh i) n) mesh M hm (hline n) (hd n)
  have hs (n : C19Neighbor) : |symmetricDifference infiniteC19 p i n - mesh ^ 2 *
    directionalCurvature H n| ≤ M * mesh ^ 4 / 12 := by
    have ht := h n
    obtain ⟨hP, hN⟩ := sample_line_endpoints mesh f i n
    rw [hP, hN, show spatialLine f (samplePoint mesh i) n 0 = p i by simp [spatialLine, p],
      spatialLine_curvature f (samplePoint mesh i) n (hf.of_le (by norm_num))] at ht
    exact ht
  have ht := spring_consistency_at_site mesh M p i H hs
  have hreal : stencil infiniteC19 (realSample mesh f) i = (spring infiniteC19 p i : ℂ) := by
    apply Complex.ext
    · rw [stencil_re]
      simp only [realSample, p, ofReal_re]
    · rw [stencil_im]
      simp [realSample, spring]
  rw [scaledStencil, hreal, ← Complex.ofReal_div,
    show (12 : ℂ) * (continuumLap f (samplePoint mesh i) : ℂ) = ((12 *
      C19Core.CoarseGraining.trace H : ℝ) : ℂ) by
      simp [continuumLap, H], ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h₂ : 0 < mesh ^ 2 := sq_pos_of_pos hm
  rw [show spring infiniteC19 p i / mesh ^ 2 - 12 * C19Core.CoarseGraining.trace H =
      (spring infiniteC19 p i - 12 * mesh ^ 2 * C19Core.CoarseGraining.trace H) / mesh ^ 2 by
        field_simp,
    abs_div, abs_of_pos h₂, div_le_iff₀ h₂]
  convert ht using 1
  ring

/-- The Taylor estimate fits the precise spatial weight used by the
    stationary-reference defect certificate. -/
theorem sample_stencil_taylor_radial (mesh K : ℝ) (hm : 0 < mesh) (hm₁ : mesh ≤ 1)
    (hK : 0 ≤ K) (f : MacroPoint → ℝ) (hf : ContDiff ℝ 4 f) (i : CubicSite)
    (hd : ∀ n s, s ∈ Icc (-mesh) mesh →
      |iteratedDeriv 4 (spatialLine f (samplePoint mesh i) n) s| ≤
        K / (1 + mesh * latticeTaxicab i) ^ 3) :
    ‖scaledStencil infiniteC19 (mesh ^ 2) (realSample mesh f) i - 12 * (continuumLap f
      (samplePoint mesh i) : ℂ)‖ ≤
      16 * K * mesh ^ 2 * Real.sqrt (slowSquaredEnvelope mesh i) := by
  refine (sample_scaled_stencil_of_local_fourth mesh _ hm f hf i hd).trans ?_
  have hh := mul_le_mul_of_nonneg_left (radial_cube_le_slow_envelope mesh hm.le hm₁ i)
    (show 0 ≤ 2 * K * mesh ^ 2 by positivity)
  convert hh using 1 <;> ring

/-- The real Poisson equation is preserved by embedding the samples into complex fields. -/
theorem poisson_real_to_complex (L A : ℝ) (h : 12 * L - 19 * A ^ 2 = 0) :
    12 * (L : ℂ) - 19 * ((A ^ 2 : ℝ) : ℂ) = 0 := by exact_mod_cast h

/-- Turn real continuum equations and decaying derivative estimates into
    the stencil fields of the existing reference-defect certificate.
    The remaining inputs are the higher native force bounds on those
    very samples. -/
def standingSamplesOfContinuum (t K freq : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (hK : 0 ≤ K)
    (F V : MacroPoint → ℝ) (hF : ContDiff ℝ 4 F) (hV : ContDiff ℝ 4 V)
    (hSch : ∀ x, 12 * continuumLap F x - 38 * V x * F x + 38 * freq * F x = 0)
    (hPoi : ∀ x, 12 * continuumLap V x - 19 * (F x) ^ 2 = 0)
    (hdf : ∀ i n s, s ∈ Icc (-(t ^ 2)) (t ^ 2) →
      |iteratedDeriv 4 (spatialLine F (samplePoint (t ^ 2) i) n) s| ≤
        K / (1 + t ^ 2 * latticeTaxicab i) ^ 3)
    (hdv : ∀ i n s, s ∈ Icc (-(t ^ 2)) (t ^ 2) →
      |iteratedDeriv 4 (spatialLine V (samplePoint (t ^ 2) i) n) s| ≤
        K / (1 + t ^ 2 * latticeTaxicab i) ^ 3)
    (hP : ∀ i, ‖psiTail (t ^ 4) (V (samplePoint (t ^ 2) i)) (realSample (t ^ 2) F i)
        (scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) F) i)
        (scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) (fun x => V x * F x)) i)‖ ≤
      (16 * K) * Real.sqrt (slowSquaredEnvelope (t ^ 2) i))
    (hU : ∀ i, ‖chiTail (t ^ 4) (V (samplePoint (t ^ 2) i)) (realSample (t ^ 2) F i)
        (scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) F) i)
        (scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) (fun x => V x * F x)) i)‖ ≤
      (16 * K) * Real.sqrt (slowSquaredEnvelope (t ^ 2) i)) :
    StandingSpatialSamples t (16 * K) freq (realSample (t ^ 2) F) (fun i => V (samplePoint (t ^ 2)
      i)) := by
  have hmesh : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  have e : (t ^ 2) ^ 2 = t ^ 4 := by ring
  have cancelStencil (f : Profile CubicSite) (i : CubicSite) :
      stencil infiniteC19 f i = (t : ℂ) ^ 4 * scaledStencil infiniteC19 (t ^ 4) f i := by
    rw [scaledStencil, Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have ep : (fun j => (V (samplePoint (t ^ 2) j) : ℂ) * realSample (t ^ 2) F j) =
      realSample (t ^ 2) (fun x => V x * F x) := by
    funext j
    simp only [realSample, Complex.ofReal_mul]
  have hsC (x : MacroPoint) :
      12 * (continuumLap F x : ℂ) - 38 * (V x : ℂ) * (F x : ℂ) + 38 * (freq : ℂ) * (F x : ℂ) = 0
        := by
    exact_mod_cast hSch x
  have hpC (i : CubicSite) :
      12 * (continuumLap V (samplePoint (t ^ 2) i) : ℂ) -
        19 * (normSq (realSample (t ^ 2) F i) : ℂ) = 0 := by
    rw [realSample, Complex.normSq_ofReal, ← pow_two (F (samplePoint (t ^ 2) i))]
    exact poisson_real_to_complex _ _ (hPoi (samplePoint (t ^ 2) i))
  refine {
    scaledMatter := scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) F)
    scaledProduct := scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) (fun x => V x * F x))
    scaledRegulator := scaledStencil infiniteC19 (t ^ 4) (realSample (t ^ 2) V)
    continuumMatter := fun i => (continuumLap F (samplePoint (t ^ 2) i) : ℂ)
    continuumRegulator := fun i => (continuumLap V (samplePoint (t ^ 2) i) : ℂ)
    matterStencil := cancelStencil _
    productStencil := fun i => by rw [ep]; exact cancelStencil _ i
    regulatorStencil := cancelStencil _
    schrodinger := fun i => hsC (samplePoint (t ^ 2) i)
    poisson := hpC
    matterTaylor := fun i => by
      simpa only [e] using sample_stencil_taylor_radial (t ^ 2) K (sq_pos_of_pos ht)
        hmesh hK F hF i (hdf i)
    regulatorTaylor := fun i => by
      simpa only [e] using sample_stencil_taylor_radial (t ^ 2) K (sq_pos_of_pos ht)
        hmesh hK V hV i (hdv i)
    matterTail := hP
    regulatorTail := hU
  }

end
end C19SchrodingerPoisson
