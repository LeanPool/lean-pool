/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LeanPool.LiYau.Compact.Spectrum

/-!
# The first eigenvalue of the negative L² generator

Use the strong right derivative at zero to define the eigenvalue equation.
Differentiating conservation of mass and the sharp squared-norm inequality
excludes smaller positive eigenvalues, even without pointwise regularity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology BoundedContinuousFunction

namespace LiYau.GradientKernel


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [CompactSpace X] (G : GradientKernel X) [IsFiniteMeasure G.μ]

local notation "H" => Lp ℝ 2 G.μ

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma lp_int (f : H) : Integrable f G.μ := (Lp.memLp f).integrable (by norm_num)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
  [IsFiniteMeasure G.μ] in
lemma l2Sq_lp (f : H) : G.l2Sq f = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [l2Sq, sq]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
  [IsFiniteMeasure G.μ] in
lemma heat_congr (t : ℝ) {f g : X → ℝ} (h : f =ᵐ[G.μ] g) : G.heat t f = G.heat t g := by
  funext x
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- A positive-time heat image of an L² vector remains square integrable. -/
lemma smooth_mem (f : H) {t : ℝ} (ht : 0 < t) : MemLp (G.heat t f) 2 G.μ :=
  (memLp_two_iff_integrable_sq (G.heat_cont ht (G.lp_int f)).aestronglyMeasurable).mpr
    (G.heat_square G.compact_mass ht (G.lp_int f)).1

/-- The L² orbit, extended by its initial value for nonpositive times. -/
noncomputable def orbit (f : H) (t : ℝ) : H :=
  if ht : 0 < t then (G.smooth_mem f ht).toLp _ else f

@[simp] lemma orbit_zero (f : H) : G.orbit f 0 = f := by simp [orbit]

lemma orbit_ae (f : H) {t : ℝ} (ht : 0 < t) :
    (G.orbit f t : X → ℝ) =ᵐ[G.μ] G.heat t f := by
  rw [orbit, dite_eq_left ht]
  exact MemLp.coeFn_toLp _

lemma orbit_linear (t : ℝ) : IsLinearMap ℝ (fun f : H => G.orbit f t) := by
  by_cases ht : 0 < t
  · constructor
    · intro f g
      apply Lp.ext
      refine (G.orbit_ae _ ht).trans ?_
      rw [G.heat_congr t (Lp.coeFn_add f g)]
      filter_upwards [G.orbit_ae f ht, G.orbit_ae g ht,
        Lp.coeFn_add (G.orbit f t) (G.orbit g t)] with z hf hg hs
      simp only [hs, Pi.add_apply, hf, hg, heat, mul_add]
      exact integral_add (G.heat_row_integrable ht (G.lp_int f) z) (G.heat_row_integrable ht
        (G.lp_int g) z)
    · intro c f
      apply Lp.ext
      refine (G.orbit_ae _ ht).trans ?_
      rw [G.heat_congr t (Lp.coeFn_smul c f)]
      change G.heat t (fun z => c * f z) =ᵐ[G.μ] _
      rw [G.heat_mul]
      filter_upwards [G.orbit_ae f ht, Lp.coeFn_smul c (G.orbit f t)] with z hz hs
      simp only [hs, Pi.smul_apply, smul_eq_mul, hz]
  · constructor <;> intros <;> simp [orbit,ht]

lemma orbit_gap {lam : ℝ} (hg : G.SpectralGap lam) (f : H)
    (hz : ∫ z, f z ∂G.μ = 0) {t : ℝ} (ht : 0 < t) :
    ‖G.orbit f t‖^2 ≤ Real.exp (-(2*lam*t)) * ‖f‖^2 := by
  rw [← G.l2Sq_lp, ← G.l2Sq_lp f]
  have h := hg t ht f (Lp.stronglyMeasurable f).measurable (Lp.memLp f).integrable_sq hz
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [G.orbit_ae f ht] with z hz'
  exact congrArg (fun r : ℝ => r^2) hz'

/-- The positive point spectrum of `-L`, defined by the strong L² derivative. -/
def PositiveEigenvalues : Set ℝ :=
  {r | 0 < r ∧ ∃ f : H, f ≠ 0 ∧ HasDerivWithinAt (G.orbit f) ((-r) • f) (Ici 0) 0}

/-- The constant-one vector in the kernel’s L² space. -/
noncomputable def unitFn : H := (memLp_const (μ := G.μ) (p := 2) (1 : ℝ)).toLp _

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma unit_ae : (G.unitFn : X → ℝ) =ᵐ[G.μ] fun _ => 1 := MemLp.coeFn_toLp _

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma unit_inner (f : H) : inner ℝ G.unitFn f = ∫ x, f x ∂G.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [G.unit_ae] with x hx
  simp [hx, RCLike.inner_apply]

lemma orbit_integral (f : H) (t : ℝ) :
    inner ℝ G.unitFn (G.orbit f t) = inner ℝ G.unitFn f := by
  by_cases ht : 0 < t
  · rw [G.unit_inner, G.unit_inner, integral_congr_ae (G.orbit_ae f ht)]
    exact (G.heat_preserve G.compact_mass ht (G.lp_int f)).2
  simp [orbit,ht]

private lemma right_nonneg {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Ici 0) 0) (h0 : f 0 = 0) (hp : ∀ t > 0, 0 ≤ f t) : 0 ≤ a := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [show Ici (0:ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg (hp t ht) (le_of_lt ht)

lemma eigen_lower {lam : ℝ} (hg : G.SpectralGap lam) {r : ℝ} (hr : r ∈ G.PositiveEigenvalues) :
    lam ≤ r := by
  obtain ⟨hr,f,hf,hd⟩ := hr
  have hz : ∫ z, f z ∂G.μ = 0 := by
    have hc := (hasDerivWithinAt_const (0:ℝ) (Ici 0) G.unitFn).inner ℝ hd
    simp only [G.orbit_integral, inner_zero_left, add_zero, real_inner_smul_right] at hc
    have he := hc.derivWithin (uniqueDiffWithinAt_Ici _)
    rw [(hasDerivWithinAt_const (0:ℝ) (Ici 0) (inner ℝ G.unitFn f)).derivWithin
      (uniqueDiffWithinAt_Ici _)] at he
    rw [← G.unit_inner]
    exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hr.ne')
  have ha : HasDerivAt (fun t => Real.exp (-(2*lam*t)) * ‖f‖^2) (-(2*lam)*‖f‖^2) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*lam)).neg.exp.mul_const (‖f‖^2))
  have hb := hd.norm_sq
  rw [G.orbit_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at hb
  have hdif := ha.hasDerivWithinAt (s := Ici 0) |>.sub hb
  have hh := right_nonneg hdif (by simp) (fun t ht =>
    sub_nonneg.mpr (G.orbit_gap hg f hz ht))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hf))
  linarith

lemma lift_mode {u : X →ᵇ ℝ} {lam : ℝ} (hz : ∫ z, u z ∂G.μ = 0)
    (hp : 0 < G.l2Sq u) (he : G.HeatEigen lam u) :
    ∃ f : H, f ≠ 0 ∧ inner ℝ G.unitFn f = 0 ∧
      ∀ t ≥ 0, G.orbit f t = Real.exp (-(lam*t)) • f := by
  have hu : MemLp u 2 G.μ :=
    (memLp_two_iff_integrable_sq u.continuous.aestronglyMeasurable).mpr
      (show Integrable (fun z => u z ^ 2) G.μ from (u^2).integrable _)
  let f := hu.toLp _
  have hf : (f : X → ℝ) =ᵐ[G.μ] u := hu.coeFn_toLp
  refine ⟨f,?_,(G.unit_inner f).trans ((integral_congr_ae hf).trans hz),?_⟩
  · intro hn
    have hh : G.l2Sq u = G.l2Sq f := by
      apply integral_congr_ae
      filter_upwards [hf] with z h
      rw [h]
    rw [hh, G.l2Sq_lp, hn, norm_zero] at hp
    norm_num at hp
  · intro t ht
    rcases ht.eq_or_lt with h | h
    · subst t; simp
    apply Lp.ext
    refine (G.orbit_ae f h).trans ?_
    rw [G.heat_congr t hf, he t h]
    filter_upwards [hf,Lp.coeFn_smul (Real.exp (-(lam*t))) f] with z hz' hs
    simp [hs,hz']

/-- The gap attained by a heat eigenfunction is the first positive eigenvalue of `-L`. -/
theorem first_eigenvalue {u : X →ᵇ ℝ} {lam : ℝ} (hl : 0 < lam) (hg : G.SpectralGap lam)
    (hz : ∫ z, u z ∂G.μ = 0) (hp : 0 < G.l2Sq u) (he : G.HeatEigen lam u) :
    IsLeast G.PositiveEigenvalues lam := by
  obtain ⟨f,hf,_,hd⟩ := G.lift_mode hz hp he
  refine ⟨⟨hl,f,hf,?_⟩,fun _ hr => G.eigen_lower hg hr⟩
  have ha : HasDerivAt (fun t => Real.exp (-(lam*t))) (-lam) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul lam).neg.exp
  exact (ha.smul_const f).hasDerivWithinAt.congr hd (hd 0 le_rfl)

/-- Orthogonal projection onto the constants. -/
noncomputable def project : H →ₗ[ℝ] H where
  toFun f := (inner ℝ G.unitFn f / ‖G.unitFn‖^2) • G.unitFn
  map_add' f g := by rw [inner_add_right, add_div, add_smul]
  map_smul' c f := by
    simp only [real_inner_smul_right, RingHom.id_apply, mul_div_assoc, smul_smul]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma project_zero {f : H} (hz : inner ℝ G.unitFn f = 0) : G.project f = 0 := by
  simp [project,hz]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma center_orth (f : H) : inner ℝ G.unitFn (f - G.project f) = 0 := by
  by_cases h : G.unitFn = 0
  · simp [h]
  rw [inner_sub_right]
  change _ - inner ℝ G.unitFn ((inner ℝ G.unitFn f / ‖G.unitFn‖^2) • G.unitFn) = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)), sub_self]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma center_norm (f : H) : ‖f - G.project f‖ ≤ ‖f‖ := by
  have ho : inner ℝ (f - G.project f) (G.project f) = 0 := by
    rw [real_inner_comm]
    change inner ℝ ((inner ℝ G.unitFn f / ‖G.unitFn‖^2) • G.unitFn) _ = _
    rw [real_inner_smul_left, G.center_orth, mul_zero]
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
  have hs := norm_sub_sq_real f (G.project f)
  nlinarith [sq_nonneg ‖G.project f‖, norm_nonneg f]

lemma orbit_unit (t : ℝ) : G.orbit G.unitFn t = G.unitFn := by
  by_cases ht : 0 < t
  · apply Lp.ext
    refine (G.orbit_ae _ ht).trans ?_
    rw [G.heat_congr t G.unit_ae]
    refine EventuallyEq.trans ?_ G.unit_ae.symm
    exact Eventually.of_forall fun x => by simp [heat,G.compact_mass t ht x]
  simp [orbit,ht]

/-- Subtract the projection onto constants from the L² heat orbit. -/
noncomputable def centeredLinear (t : ℝ) : H →ₗ[ℝ] H where
  toFun f := G.orbit f t - G.project f
  map_add' f g := by
    rw [(G.orbit_linear t).map_add, map_add]; abel
  map_smul' c f := by
    rw [(G.orbit_linear t).map_smul, map_smul, RingHom.id_apply, smul_sub]

lemma centered_bound {lam : ℝ} (hg : G.SpectralGap lam) (t : ℝ) (ht : 0 ≤ t) (f : H) :
    ‖G.orbit f t - G.project f‖ ≤ Real.exp (-(lam*t)) * ‖f‖ := by
  rcases ht.eq_or_lt with h | h
  · subst t; simpa using G.center_norm f
  have hz := G.center_orth f
  rw [G.unit_inner] at hz
  have hh := G.orbit_gap hg _ hz h
  have hp : G.orbit (G.project f) t = G.project f := by
    change G.orbit ((inner ℝ G.unitFn f / ‖G.unitFn‖^2) • G.unitFn) t = _
    rw [(G.orbit_linear t).map_smul, G.orbit_unit]
    rfl
  have hs : G.orbit (f-G.project f) t = G.orbit f t - G.project f := by
    rw [sub_eq_add_neg, (G.orbit_linear t).map_add, (G.orbit_linear t).map_neg, hp, sub_eq_add_neg]
  rw [hs, show -(2*lam*t) = -(lam*t) + -(lam*t) by ring, Real.exp_add, ← sq, ← mul_pow] at hh
  exact (le_of_sq_le_sq hh (by positivity)).trans
    (mul_le_mul_of_nonneg_left (G.center_norm f) (Real.exp_pos _).le)

/-- `P_t - Π` on L², where Π is projection onto the constants. -/
noncomputable def centeredOp (t : ℝ) (ht : 0 ≤ t) : H →L[ℝ] H :=
  (G.centeredLinear t).mkContinuous _ (G.centered_bound G.exists_spectralGap.choose_spec.2 t ht)

/-- Equation `eq:spectral-gap`, including time zero. -/
theorem centeredOp_norm {u : X →ᵇ ℝ} {lam : ℝ} (hg : G.SpectralGap lam)
    (hz : ∫ z, u z ∂G.μ = 0) (hp : 0 < G.l2Sq u) (he : G.HeatEigen lam u)
    (t : ℝ) (ht : 0 ≤ t) : ‖G.centeredOp t ht‖ = Real.exp (-(lam*t)) := by
  refine le_antisymm ((G.centeredOp t ht).opNorm_le_bound (Real.exp_pos _).le
    (G.centered_bound hg t ht)) ?_
  obtain ⟨f,hf,hz',hd⟩ := G.lift_mode hz hp he
  have hh := (G.centeredOp t ht).le_opNorm f
  change ‖G.orbit f t - G.project f‖ ≤ _ at hh
  rw [G.project_zero hz', sub_zero, hd t ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hf)

end LiYau.GradientKernel
