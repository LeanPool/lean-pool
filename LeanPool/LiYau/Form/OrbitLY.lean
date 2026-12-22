/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.OrbitRegular
public import LeanPool.LiYau.Form.Strip

/-! # Li–Yau for finite-energy form solutions by heat-kernel pairings -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.HeatKernelSpace

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [GeodesicSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (H : HeatKernelSpace X) [SFinite H.μ] {D : FormData H.μ F}
  {h : D.IsDirichlet} (K : h.Kernel H.p)
  {T A Λ δ : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 H.μ}

private theorem strip_half (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < t ∧ t/2 ∈ Ioo 0 T :=
  ⟨ht.1,half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩

theorem orbit_harnack (hδ : 0 < δ) (hLY : H.LY A Λ δ) (hu : D.PositiveWeak T u)
    (hv : h.Orbit (Ioo 0 T) u v) {s t : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T)
    (hst : s < t) (x y : X) :
    Real.log (K.version v s x) ≤ Real.log (K.version v t y) +
      harnackGap A Λ δ s t (dist x y) := by
  let : H.μ.IsOpenPosMeasure := H.isOpenPosMeasure
  have pos {r : ℝ} (hr : r ∈ Ioo 0 T) := K.version_pos hv isOpen_Ioo strip_half hu.2 hr
  have h0 : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 T := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (hs.1.trans hs.2)).filter_mono nhdsWithin_le_nhds] with r hr h'
    exact ⟨hr,h'⟩
  obtain ⟨i,l⟩ := K.version_moments hv isOpen_Ioo h0 strip_half hs x
  obtain ⟨j,m⟩ := K.version_moments hv isOpen_Ioo h0 strip_half ht y
  let C := (t / s) ^ (A / δ)
  let B := Real.exp (Λ * (t - s) / δ + δ * dist x y ^ 2 / (4 * (t - s)))
  have a : K.version v s x ≤ K.version v t y * C * B := by
    apply le_of_tendsto_of_tendsto l ((m.mul_const C).mul_const B)
    filter_upwards [h0,i,j] with r hr hi hj
    unfold InitialTrace.test
    rw [← integral_mul_const, ← integral_mul_const]
    apply integral_mono hi ((hj.mul_const C).mul_const B)
    intro z
    have e := mul_le_mul_of_nonneg_right (H.kernel_harnack_of_LY hδ hLY hs.1 hst x y z)
      (pos hr z).le
    change H.p s x z * K.version v r z ≤ H.p t y z * K.version v r z * C * B
    exact e.trans_eq (by unfold C B; ring)
  have hts := div_pos ht.1 hs.1
  have hu1 := pos hs x
  have hu2 := pos ht y
  have hlog := Real.log_le_log hu1 a
  unfold C B at hlog
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hu2.ne' (by positivity),
    Real.log_rpow hts, Real.log_exp] at hlog
  unfold harnackGap
  linarith

theorem orbit_LY (hδ : 0 < δ) (hLY : H.LY A Λ δ) (hu : D.PositiveWeak T u)
    (hv : h.Orbit (Ioo 0 T) u v) :
    ∀ t ∈ Ioo 0 T, H.Floc univ (fun x => Real.log (K.version v t x)) ∧
      ∀ᵐ y ∂H.μ, H.Γ (fun x => Real.log (K.version v t x)) y ≤
        δ * (deriv (fun s => K.version v s y) t / K.version v t y) + Λ + A / t := by
  let : H.μ.IsOpenPosMeasure := H.isOpenPosMeasure
  have pos {r : ℝ} (hr : r ∈ Ioo 0 T) := K.version_pos hv isOpen_Ioo strip_half hu.2 hr
  have c := K.version_continuous hv isOpen_Ioo strip_half
  have d := K.version_joint hv isOpen_Ioo strip_half 1
  simp only [iteratedDeriv_one] at d
  apply (LY_iff_harnack H.toEnergyStructure (a := 0) (b := T) hδ le_rfl
    (fun t x => Real.log (K.version v t x))
    (fun t x => deriv (fun s => K.version v s x) t / K.version v t x)
    (c.log fun q hq => (pos hq.1 q.2).ne') (d.div c fun q hq => (pos hq.1 q.2).ne') ?_).mpr
  · exact fun _ hs _ ht hst => H.orbit_harnack K hδ hLY hu hv hs ht hst
  intro t ht x
  have e := K.version_deriv hv isOpen_Ioo strip_half 0 ht x
  simp only [iteratedDeriv_zero,Nat.zero_add,iteratedDeriv_one] at e
  exact e.log (pos ht x).ne'


/-- The version is fixed at all positive times before asserting the differential inequality. -/
def PositiveLYVersion (T A Λ δ : ℝ) (u w : ℝ → X → ℝ) : Prop :=
  (∀ᵐ t ∂volume, t ∈ Ioo 0 T → w t =ᵐ[H.μ] u t) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, 0 < w t x) ∧
  (∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun s => w s q.2) q.1)
    (Ioo 0 T ×ˢ univ)) ∧
  (∀ k : ℕ, ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (iteratedDeriv k (fun s => w s x))
    (iteratedDeriv (k+1) (fun s => w s x) t) t) ∧
  ∀ t ∈ Ioo 0 T, H.Floc univ (fun x => Real.log (w t x)) ∧
    ∀ᵐ y ∂H.μ, H.Γ (fun x => Real.log (w t x)) y ≤
      δ * (deriv (fun s => w s y) t / w t y) + Λ + A / t

include K in
theorem global_form_LY [LocallyCompactSpace X] (hδ : 0 < δ) (hLY : H.LY A Λ δ)
    (hu : D.PositiveWeak T u) (z : D.GlobalEnergy (Ioo 0 T) u) :
    ∃ w, H.PositiveLYVersion T A Λ δ u w := by
  let : H.μ.IsOpenPosMeasure := H.isOpenPosMeasure
  obtain ⟨v,hv⟩ := h.global_orbit isOpen_Ioo ordConnected_Ioo hu.1 z
  exact ⟨K.version v,K.version_agrees hv strip_half,
    fun _ ht => K.version_pos hv isOpen_Ioo strip_half hu.2 ht,
    K.version_joint hv isOpen_Ioo strip_half,
    fun k _ ht => K.version_deriv hv isOpen_Ioo strip_half k ht,
    H.orbit_LY K hδ hLY hu hv⟩

include K in
theorem compact_form_LY [CompactSpace X] (hδ : 0 < δ) (hLY : H.LY A Λ δ)
    (hu : D.PositiveWeak T u) : ∃ w, H.PositiveLYVersion T A Λ δ u w :=
  H.global_form_LY K hδ hLY hu hu.1.globalEnergy

end LiYau.HeatKernelSpace
