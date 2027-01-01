/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.LiYau.HarnackIff

/-!
# The heat kernel and the kernel Li–Yau inequality

`HeatKernelSpace` adds to the energy interface a heat kernel `p` with the properties of
Assumption 1.1(c) of the paper (strictly positive, symmetric, continuous in `(x,y)` for each
`t > 0`, Chapman–Kolmogorov identity) and of Lemma `kernel-L2`(c) (joint continuity in
`(t,x,y)` and continuous time derivative; for `k = 0` the continuous version given there is `p`
itself, since both are continuous in `y`).

We define `LY A Λ δ` (paper, Definition `def:LY`) and prove Corollary `kernel-Harnack`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

/-- A heat kernel on top of the energy interface (paper, Assumption 1.1(c), Lemma `kernel-L2`). -/
structure HeatKernelSpace (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends EnergyStructure X where
  /-- The heat kernel `p t x y`. -/
  p : ℝ → X → X → ℝ
  /-- Its time derivative `∂ₜ p t x y`. -/
  p' : ℝ → X → X → ℝ
  /-- Assumption 1.1(c): strict positivity. -/
  pos : ∀ t > 0, ∀ x y, 0 < p t x y
  /-- Assumption 1.1(c): symmetry. -/
  symm : ∀ t x y, p t x y = p t y x
  /-- Lemma `kernel-L2`(c), `k = 0`: joint continuity in `(t,x,y)`. -/
  cont : ContinuousOn (fun q : ℝ × X × X => p q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  /-- Lemma `kernel-L2`(c), `k = 1`: the time derivative is jointly continuous. -/
  cont' : ContinuousOn (fun q : ℝ × X × X => p' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hasDerivAt : ∀ t > 0, ∀ x y, HasDerivAt (fun s => p s x y) (p' t x y) t
  integrable : ∀ t > 0, ∀ x, Integrable (p t x) μ
  /-- Assumption 1.1(c): the Chapman–Kolmogorov identity. -/
  semigroup : ∀ s > 0, ∀ t > 0, ∀ x y, p (s + t) x y = ∫ z, p s x z * p t z y ∂μ
  /-- `p_t(x,·) ∈ L²` (paper, Lemma `kernel-L2`). -/
  sq_integrable : ∀ t > 0, ∀ x, Integrable (fun y => p t x y ^ 2) μ
  /-- Balls have finite measure (`μ` is Radon and `(X,d)` is proper). -/
  measure_ball_lt_top : ∀ (x : X) (r : ℝ), μ (Metric.ball x r) < ⊤

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

namespace HeatKernelSpace

variable (H : HeatKernelSpace X)

/-- Symmetry of the time derivative of the heat kernel at positive times. -/
lemma p'_symm {t : ℝ} (ht : 0 < t) (x y : X) : H.p' t x y = H.p' t y x := by
  have h1 := H.hasDerivAt t ht x y
  have e : (fun s => H.p s x y) = fun s => H.p s y x := funext fun s => H.symm s x y
  rw [e] at h1
  exact h1.unique (H.hasDerivAt t ht y x)

/-- `log p_t(x, y)`. -/
noncomputable def logp (x : X) (t : ℝ) (y : X) : ℝ := Real.log (H.p t x y)

/-- `∂ₜ log p_t(x, y)`. -/
noncomputable def logp' (x : X) (t : ℝ) (y : X) : ℝ := H.p' t x y / H.p t x y

/-- Paper, Definition `def:LY`: the kernel Li–Yau inequality `LY(A, Λ, δ)`. -/
def LY (A Λ δ : ℝ) : Prop :=
  ∀ t > 0, ∀ x : X, H.Floc univ (H.logp x t) ∧
    ∀ᵐ y ∂H.μ, H.Γ (H.logp x t) y ≤ δ * H.logp' x t y + Λ + A / t

lemma logp_cont (x : X) {b : ℝ} :
    ContinuousOn (fun q : ℝ × X => H.logp x q.1 q.2) (Ioo 0 b ×ˢ univ) := by
  intro q hq
  have hq0 : 0 < q.1 := hq.1.1
  have hc : ContinuousAt (fun q : ℝ × X × X => H.p q.1 q.2.1 q.2.2) (q.1, x, q.2) :=
    H.cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq0, mem_univ _⟩)
  have hc2 : ContinuousAt (fun q : ℝ × X => H.p q.1 x q.2) q :=
    hc.comp (f := fun q : ℝ × X => (q.1, x, q.2)) (by fun_prop)
  exact (hc2.log (ne_of_gt (H.pos _ hq0 _ _))).continuousWithinAt

lemma logp'_cont (x : X) {b : ℝ} :
    ContinuousOn (fun q : ℝ × X => H.logp' x q.1 q.2) (Ioo 0 b ×ˢ univ) := by
  intro q hq
  have hq0 : 0 < q.1 := hq.1.1
  have hm : (q.1, x, q.2) ∈ Ioi (0:ℝ) ×ˢ (univ : Set (X × X)) := ⟨hq0, mem_univ _⟩
  have hc : ContinuousAt (fun q : ℝ × X × X => H.p q.1 q.2.1 q.2.2) (q.1, x, q.2) :=
    H.cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hm)
  have hc' : ContinuousAt (fun q : ℝ × X × X => H.p' q.1 q.2.1 q.2.2) (q.1, x, q.2) :=
    H.cont'.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hm)
  have e : ContinuousAt (fun q : ℝ × X => ((q.1, x, q.2) : ℝ × X × X)) q := by fun_prop
  have h1 := hc'.comp (f := fun q : ℝ × X => ((q.1, x, q.2) : ℝ × X × X)) e
  have h2 := hc.comp (f := fun q : ℝ × X => ((q.1, x, q.2) : ℝ × X × X)) e
  exact (h1.div h2 (ne_of_gt (H.pos _ hq0 _ _))).continuousWithinAt

lemma logp_hasDerivAt (x : X) {t : ℝ} (ht : 0 < t) (y : X) :
    HasDerivAt (fun s => H.logp x s y) (H.logp' x t y) t :=
  (H.hasDerivAt t ht x y).log (ne_of_gt (H.pos t ht x y))

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X]

/-- Paper, Corollary `kernel-Harnack` (logarithmic form, second variable). The kernel satisfies
`LY(A, Λ, δ)` iff for all `x, y, z` and `0 < s < t`,
`log p_s(z,x) ≤ log p_t(z,y) + (A/δ) log(t/s) + Λ(t-s)/δ + δ d(x,y)²/(4(t-s))`. -/
theorem LY_iff_kernel_harnack {A Λ δ : ℝ} (hδ : 0 < δ) :
    H.LY A Λ δ ↔ ∀ z x y : X, ∀ s t : ℝ, 0 < s → s < t →
      H.logp z s x ≤ H.logp z t y + harnackGap A Λ δ s t (dist x y) := by
  constructor
  · intro hLY z x y s t hs hst
    have h := (LY_iff_harnack H.toEnergyStructure (a := 0) (b := t + 1) hδ le_rfl
      (H.logp z) (H.logp' z) (H.logp_cont z) (H.logp'_cont z)
      (fun r hr y => H.logp_hasDerivAt z hr.1 y)).mp
      (fun r hr => hLY r hr.1 z)
    exact h s ⟨hs, by linarith⟩ t ⟨by linarith, by linarith⟩ hst x y
  · intro hH t ht z
    have h := (LY_iff_harnack H.toEnergyStructure (a := 0) (b := t + 1) hδ le_rfl
      (H.logp z) (H.logp' z) (H.logp_cont z) (H.logp'_cont z)
      (fun r hr y => H.logp_hasDerivAt z hr.1 y)).mpr
      (fun s hs r _ hsr x y => hH z x y s r hs.1 hsr)
    exact h t ⟨ht, by linarith⟩

/-- Paper, Corollary `kernel-Harnack`, multiplicative form with the first variable moving
(by symmetry of the kernel):
`p_s(x,z) ≤ p_t(y,z) (t/s)^{A/δ} exp(Λ(t-s)/δ + δ d(x,y)²/(4(t-s)))`. -/
theorem kernel_harnack_of_LY {A Λ δ : ℝ} (hδ : 0 < δ) (hLY : H.LY A Λ δ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y z : X) :
    H.p s x z ≤ H.p t y z * (t / s) ^ (A / δ) *
      Real.exp (Λ * (t - s) / δ + δ * dist x y ^ 2 / (4 * (t - s))) := by
  have ht : 0 < t := hs.trans hst
  have h := (H.LY_iff_kernel_harnack hδ).mp hLY z x y s t hs hst
  simp only [logp, harnackGap] at h
  rw [H.symm s x z, H.symm t y z]
  have hts : 0 < t / s := div_pos ht hs
  rw [Real.rpow_def_of_pos hts, mul_assoc, ← Real.exp_add]
  calc H.p s z x = Real.exp (Real.log (H.p s z x)) := (Real.exp_log (H.pos s hs z x)).symm
    _ ≤ Real.exp (Real.log (H.p t z y) + (A / δ * Real.log (t / s) + Λ * (t - s) / δ
          + δ * dist x y ^ 2 / (4 * (t - s)))) := Real.exp_le_exp.mpr h
    _ = H.p t z y * Real.exp (Real.log (t / s) * (A / δ) + (Λ * (t - s) / δ
          + δ * dist x y ^ 2 / (4 * (t - s)))) := by
        rw [Real.exp_add, Real.exp_log (H.pos t ht z y)]; ring_nf

end HeatKernelSpace

end LiYau
