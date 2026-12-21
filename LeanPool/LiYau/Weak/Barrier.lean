/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Growth
public import LeanPool.LiYau.PositiveTrace

/-!
# Comparison with truncated heat evolutions

On the ball of radius 4R, compare M ± u with the heat evolutions of
χ (M ± u₀), where χ vanishes beyond radius 2R. The first moment controls
the lateral boundary, and also gives convergence at the bottom face.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

open SolClass.WeakSolData


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : LinkKernel X)
  {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
lemma test_int {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : X) : Integrable (fun y => G.p t x y * f y) G.μ := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hf
  exact (G.integrable _ ht x).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hB)

omit [SecondCountableTopology X] [GeodesicSpace X] in
include hA hΛ hδ hLY in
lemma smoothing_upper {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z,
      (∫ y, G.p s z y * f y ∂G.μ) ≤ f z + ε := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hf
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
  let L := 2*|B|/d
  have hL : 0 ≤ L := by unfold L; positivity
  have hdiff (z y : X) : f y ≤ f z + ε/2 + L * dist z y := by
    by_cases h : dist z y < d
    · have h' := hu h
      rw [Real.dist_eq,abs_lt] at h'
      linarith [mul_nonneg hL (dist_nonneg (x := z) (y := y))]
    have h' := mul_le_mul_of_nonneg_left (le_of_not_gt h) hL
    rw [show L*d = 2*|B| by unfold L; field_simp] at h'
    have hz := hB z
    have hy := hB y
    rw [Real.norm_eq_abs,abs_le] at hz hy
    linarith [le_abs_self B]
  have hc : Continuous (fun s : ℝ => L*(Real.sqrt Λ*s + 2*Real.sqrt (A*s))) := by fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he' : ∀ᶠ s in 𝓝[>] (0:ℝ), L*(Real.sqrt Λ*s + 2*Real.sqrt (A*s)) < ε/2 :=
    ht.eventually (gt_mem_nhds (by
      simpa only [mul_zero, Real.sqrt_zero, add_zero] using (half_pos he)))
  filter_upwards [self_mem_nhdsWithin,he'] with s hs' hb
  intro z
  obtain ⟨hm,hi,hh⟩ := G.toGradientKernel.moment hA hΛ hδ hLY hs' z
  have h1 := (G.integrable s hs' z).const_mul (f z + ε/2)
  have h := integral_mono (G.test_int hf hs hs' z) (h1.add (hi.const_mul L)) (fun y => by
    dsimp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right (hdiff z y) (G.pos s hs' z y).le])
  rw [integral_add' h1 (hi.const_mul L), integral_const_mul, integral_const_mul, hm] at h
  linarith [mul_le_mul_of_nonneg_left hh hL]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
private lemma bottom {t R : ℝ} (ht : 0 < t) (o : X) {w : ℝ → X → ℝ}
    (hc : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Icc 0 t ×ˢ closedBall o R))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall o R,
      w 0 z ≤ w s z + ε := by
  have hK := (isCompact_Icc (a := (0:ℝ)) (b := t)).prod (isCompact_closedBall o R)
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) ε he
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds hd).filter_mono nhdsWithin_le_nhds] with s hs hst hsd
  intro z hz
  change 0 < s at hs
  have h := hu (x := (0,z)) ⟨⟨le_rfl,ht.le⟩,hz⟩ (y := (s,z)) ⟨⟨hs.le,hst.le⟩,hz⟩
    (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hs,hd] using hsd)
  rw [Real.dist_eq,abs_lt] at h
  dsimp only at h
  linarith

variable {W : SolClass.WeakSolData G.S} {u : ℝ → X → ℝ} {T r0 C : ℝ}

omit [GeodesicSpace X] in
include hA hΛ hδ hLY in
lemma barrier_of_approx (hu : SolClass.WeakSolData.Approx G.S T u) (hphi : G.S.PHI r0 C)
    (hr0 : 0 < r0)
    {t R M : ℝ} (ht : 0 < t) (htT : t < T) (o : X) (hR : 0 < R) (hM : 0 < M)
    (hbig : 2 * (Real.sqrt Λ * t + 2 * Real.sqrt (A * t)) ≤ R)
    (a : ℝ) (hw : ContinuousOn (fun q : ℝ × X => M+a*u q.1 q.2) (Icc 0 t ×ˢ univ))
    (hb : ∀ s ∈ Icc 0 t, ∀ z ∈ closedBall o (4*R), |a*u s z| ≤ M/2) :
    (∫ y, G.p t o y * (cutoff o R R y * (M+a*u 0 y)) ∂G.μ) ≤ M+a*u t o := by
  let f := fun y => cutoff o R R y * (M+a*u 0 y)
  have hc : Continuous f := (cutoff_continuous hR).mul
    (hw.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨le_rfl,ht.le⟩,mem_univ z⟩))
  have hs : HasCompactSupport f := (hasCompactSupport_cutoff hR hR).mul_right
  have h0 (y : X) (hy : y ∈ closedBall o (4*R)) : 0 ≤ f y ∧ f y ≤ M+a*u 0 y ∧ f y ≤ 2*M := by
    have h := abs_le.mp (hb 0 ⟨le_rfl,ht.le⟩ y hy)
    have hpos : 0 ≤ M+a*u 0 y := by linarith
    have hh := cutoff_mem (o := o) (r := R) hR y
    have hle : f y ≤ M+a*u 0 y := mul_le_of_le_one_left hpos hh.2
    exact ⟨mul_nonneg hh.1 hpos,hle,by linarith⟩
  have hzero (y : X) (hy : 2*R ≤ dist y o) : f y = 0 := by
    have h : cutoff o R R y = 0 := by
      by_contra hn
      have := mem_ball.mp (support_cutoff (o := o) hR hR (show y ∈ Function.support _ from hn))
      linarith
    simp [f,h]
  have hn (y : X) : 0 ≤ f y := by
    by_cases hy : 2*R ≤ dist y o
    · rw [hzero y hy]
    exact (h0 y (mem_closedBall.mpr (by linarith))).1
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have h2 := (hc.pow 2).integrable_of_hasCompactSupport (μ :=
    G.μ) (by simp only [pow_two]; exact hs.mul_right)
  obtain ⟨vt,hv⟩ := G.heat_sol f hc.measurable
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (f y))).mp h2.2)
    (Ioi 0 ×ˢ univ) (fun _ h => h.1)
  simp only [abs_of_nonneg (hn _)] at hv
  have h := minimum_of_approx hu hphi hr0 ht htT o (show 0 < 4*R by positivity)
    (G.S.sol_affine hv (-1) 0) a M
  simp only [neg_one_mul, add_zero] at h
  suffices hh : 0 ≤ a*u t o + M + -(∫ y, G.p t o y * f y ∂G.μ) by
    change (∫ y, G.p t o y * f y ∂G.μ) ≤ _
    linarith
  apply h
  · intro ε he
    have hh := bottom ht o (R := 4*R) (w := fun s z => M+a*u s z)
      (hw.mono (prod_mono Subset.rfl (subset_univ _))) (ε/2) (by positivity)
    filter_upwards [hh,G.smoothing_upper hA hΛ hδ hLY hc hs (ε/2) (by positivity)] with s h1 h2'
    intro z hz
    linarith [h1 z hz,h2' z,(h0 z hz).2.1]
  · intro s hs' z hz
    obtain ⟨_,hi,hd⟩ := G.toGradientKernel.moment hA hΛ hδ hLY hs'.1 z
    have hle (y : X) : f y ≤ (M/R)*dist z y := by
      by_cases hy : 2*R ≤ dist y o
      · rw [hzero y hy]; positivity
      have hd' : 2*R ≤ dist z y := by linarith [dist_triangle z y o]
      have h' := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ M/R)
      rw [show M/R*(2*R) = 2*M by field_simp] at h'
      exact (h0 y (mem_closedBall.mpr (by linarith))).2.2.trans h'
    have hh := integral_mono (G.test_int hc hs hs'.1 z) (hi.const_mul (M/R)) (fun y => by
      dsimp only
      linarith only [mul_le_mul_of_nonneg_right (hle y) (G.pos s hs'.1 z y).le])
    rw [integral_const_mul] at hh
    have hb' := abs_le.mp (hb s ⟨hs'.1.le,hs'.2⟩ z (mem_closedBall.mpr hz.le))
    have hm : Real.sqrt Λ*s + 2*Real.sqrt (A*s) ≤ Real.sqrt Λ * t + 2*Real.sqrt (A*t) := by
      have := hs'.2; gcongr
    have hh' := mul_le_mul_of_nonneg_left (hd.trans (hm.trans (show _ ≤ R/2 by linarith)))
      (by positivity : 0 ≤ M/R)
    rw [show M/R*(R/2) = M/2 by field_simp] at hh'
    linarith

omit [GeodesicSpace X] in
include hA hΛ hδ hLY in
lemma barrier (hu : W.LocalVersion T u) (hphi : G.S.PHI r0 C) (hr0 : 0 < r0)
    {t R M : ℝ} (ht : 0 < t) (htT : t < T) (o : X) (hR : 0 < R) (hM : 0 < M)
    (hbig : 2 * (Real.sqrt Λ * t + 2 * Real.sqrt (A * t)) ≤ R)
    (a : ℝ) (hw : ContinuousOn (fun q : ℝ × X => M+a*u q.1 q.2) (Icc 0 t ×ˢ univ))
    (hb : ∀ s ∈ Icc 0 t, ∀ z ∈ closedBall o (4*R), |a*u s z| ≤ M/2) :
    (∫ y, G.p t o y * (cutoff o R R y * (M+a*u 0 y)) ∂G.μ) ≤ M+a*u t o := by
  exact G.barrier_of_approx hA hΛ hδ hLY hu.approx hphi hr0 ht htT o hR hM hbig a hw hb

end LinkKernel

end LiYau
