/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.LocalTensor
public import LeanPool.LatticeDiracDerivation.Metric.Optical

/-! # A calibrated local optical metric and its vacuum limit -/

@[expose] public section
namespace LeanMetric.LocalTensor
open Filter Topology LeanMetric.Interval LeanDirac LeanGauge
noncomputable section

/-- Every strict outer bracket eventually contains an actual homogeneous
determinant zero under the joint scaling. A and B are the two loads. -/
def Resolved (r p l f : ℝ) : Prop :=
  ∀ (A B a b : ℝ) (T e : ℕ → ℝ),
    Tendsto T atTop (𝓝 0) → Tendsto e atTop (𝓝 0) →
    (∀ n, 0 < e n) → l < a → a < f → f < b →
    ∀ᶠ n in atTop, ∃ y : ℝ, a < y ^ 2 ∧ y ^ 2 < b ∧
      det (rotor (T n * e n) A) (rotor (T n * e n) B) r p ((T n) ^ 2) (T n * y) = 0

/-- Local result in a fixed coordinate frame. The radius clock and choice
of the outer characteristic for ranging are part of the calibration.
No particle trajectory or identification of a detector is assumed. -/
structure OpticalResult (r p x l f : ℝ) : Prop where
  bondLaw : ∀ (w u v : ℝ) (a b : ℂ), Complex.normSq a = 1 → Complex.normSq b = 1 →
    let s := pair (a * r) (b * p) (a * u) (b * v)
    substrateChiSpringBond s (edge w) + exteriorAreaBond 19 s (edge w) =
      w / 2 * (m11 p * u ^ 2 - 2 * mix r p * u * v + m22 r * v ^ 2)
  inertiaLaw : ∀ u v : ℝ,
    kinetic 1 (⟨fun _ : Unit => ![v, 0, 0], fun _ => ![u, 0, 0]⟩ : Velocity Unit)
      = (u ^ 2 + v ^ 2) / 2
  isotropy : ∀ (a : ℕ → ℝ), Tendsto a atTop (𝓝 0) → ∀ i j k : ℝ,
    Tendsto (fun n => zoom19 (a n) i j k) atTop (𝓝 (12 * (i ^ 2 + j ^ 2 + k ^ 2)))
  separated : 0 < l ∧ l < 1 ∧ 1 < f
  action : ∀ s, poly r p s = (s - l) * (s - f)
  modes : Resolved r p l f
  radar : ∀ d : ℝ, 0 < d → rangeRatio (Real.sqrt x * (2 * d / Real.sqrt f) / 2) d = l
  tensor : Fits x f (metric x f)
  determined : ∀ g : Tensor, Fits x f g → g = metric x f
  signs : metric x f 0 0 < 0 ∧ ∀ i, i ≠ 0 → 0 < metric x f i i
  inverse : metric x f * dual x f = 1 ∧ dual x f * metric x f = 1
  intervalLaw : ∀ v : Fin 4 → ℝ, dotProduct v ((metric x f).mulVec v) =
    -x * (v 0) ^ 2 + l * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
  otherBranch : ∀ g : Tensor, Fits x f g → ¬ Fits x l g

private theorem factor {r p : ℝ} (hp : p ≠ 0) (s : ℝ) :
    let x := r ^ 2 / 361
    let z := p ^ 2 / 361
    poly r p s = (s - spatial x z) * (s - fast x z) := by
  let x := r^2/361
  let z := p^2/361
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨hf,h⟩ := fast_law (x:=x) hz
  have pos : 0 < fast x z := by linarith
  change poly r p s = (s-spatial x z)*(s-fast x z)
  rw [← Regulation.fromAction]
  change Regulation.shell x z s = _
  unfold spatial Regulation.shell
  unfold Regulation.shell at h
  field_simp
  linear_combination s*h

/-- From the transverse polynomial and rotating determinant to a unique
symmetric local metric for the specified clock and isotropic outer cone. -/
theorem opticalMetric {r p : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) :
    OpticalResult r p (r ^ 2 / 361) (spatial (r ^ 2 / 361) (p ^ 2 / 361))
      (fast (r ^ 2 / 361) (p ^ 2 / 361)) := by
  let x := r^2/361
  let z := p^2/361
  have hx : 0 < x := by unfold x; positivity
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨hl,lt,_,_⟩ := local_metric hx hz
  have hf := (fast_law (x:=x) hz).1
  have pos : 0 < fast x z := by linarith
  have fit := existsFit hx pos
  obtain ⟨neg,space,inv⟩ := signature hx pos
  have fac : ∀ s, poly r p s = (s-spatial x z)*(s-fast x z) := factor hp
  refine ⟨?_,inertia,fun _ ha i j k => (spatial_refinement ha i j k).2,⟨hl,lt,hf⟩,fac,?_,
    fun _ hd => radar_metric hx hz hd,fit,fun _ => unique pos,
    ⟨neg,space⟩,inv,?_,?_⟩
  · intro w u v a b ha hb
    exact (LeanMetric.phased w r p u v a b ha hb).trans
      (congrArg (fun t => w/2*t) (matrix_form r p u v))
  · intro A B a b T e ht he posE la af fb
    exact Optical.outer_modes A B ht he posE fac la (hl.trans la) af fb
  · intro v
    exact (evaluation fit.symm v).trans (interval x (fast x z) _ _ _ _)
  · intro g h h'
    rw [unique pos h] at h'
    have e := (null_iff hx pos 1 (Real.sqrt (spatial x z)) 0 0).mp
      (h'.null _ _ _ _ (by simp [Real.sq_sqrt hl.le]; rfl))
    simp [Real.sq_sqrt hl.le] at e
    linarith

/-- The two roots coalesce at vacuum. This limit does not divide by
their separation or presume nonzero matter at the endpoint. -/
theorem vacuumLimit {x z : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 1))
    (hz : Tendsto z atTop (𝓝 0)) (v : Fin 4 → ℝ) :
    Tendsto (fun n => form (metric (x n) (fast (x n) (z n))) (v 0) (v 1) (v 2) (v 3))
      atTop (𝓝 (-(v 0) ^ 2 + ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2))) := by
  have h : Continuous (fun q : ℝ × ℝ => fast q.1 q.2) := by
    unfold fast disc
    fun_prop
  have f : Tendsto (fun n => fast (x n) (z n)) atTop (𝓝 1) := by
    have a := (h.tendsto (1,0)).comp (hx.prodMk_nhds hz)
    simpa [Function.comp_def,show fast 1 0 = 1 by norm_num [fast,disc]] using a
  simp only [interval]
  simpa using ((hx.neg.mul_const ((v 0)^2)).add
    ((hx.div f one_ne_zero).mul_const ((v 1)^2+(v 2)^2+(v 3)^2)))

end
end LeanMetric.LocalTensor
