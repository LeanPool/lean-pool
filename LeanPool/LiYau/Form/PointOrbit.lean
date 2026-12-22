/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Global
public import LeanPool.LiYau.Form.KernelTime
public import LeanPool.LiYau.InitialTrace

/-! # Pointwise evolution of finite-energy weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}
namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

variable {I : Set ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
  (hv : h.Orbit I u v)

/-- A pointwise representative of a heat orbit computed by the half-time kernel pairing. -/
def version (v : ℝ → Lp ℝ 2 μ) (t : ℝ) (x : X) :=
  inner ℝ (v (t / 2)) (K.row (t / 2) x)

include hv in
theorem version_ae {t : ℝ} (ht : 0 < t) (htI : t ∈ I) (hm : t / 2 ∈ I) :
    ⇑(v t) =ᵐ[μ] K.version v t := by
  have a := hv.orbit _ hm _ htI (half_lt_self ht).le
  rw [show t-t / 2 = t / 2 by ring] at a
  rw [a]
  exact K.heat_version (half_pos ht) _

include hv in
theorem version_continuous (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I) :
    ContinuousOn (fun q : ℝ × X => K.version v q.1 q.2) (I ×ˢ univ) := by
  intro q hq
  obtain ⟨ht,hm⟩ := hp _ hq.1
  have a : ContinuousAt (fun z : ℝ × X => z.1/2) q := by fun_prop
  have b := (hv.cont.continuousAt (hi.mem_nhds hm)).comp (f := fun z : ℝ × X => z.1/2) a
  have c := K.rowD_joint 0 a continuousAt_snd (half_pos ht)
  simp only [rowD_zero] at c
  exact (b.inner c).continuousWithinAt

include hv in
theorem version_agrees (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I) :
    ∀ᵐ t ∂volume, t ∈ I → K.version v t =ᵐ[μ] u t := by
  filter_upwards [hv.agrees] with t he ht
  exact (K.version_ae hv (hp _ ht).1 ht (hp _ ht).2).symm.trans (he ht)

include hv in
theorem version_pair [μ.IsOpenPosMeasure] {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (ht0 : 0 < t) (hm : t / 2 ∈ I) (hst : s < t) (x : X) :
    K.version v t x = inner ℝ (v s) (K.row (t-s) x) := by
  have a := K.heat_version (sub_pos.mpr hst) (v s)
  rw [← hv.orbit _ hs _ ht hst.le] at a
  have e := (K.version_ae hv ht0 ht hm).symm.trans a
  have c : Continuous (K.version v t) :=
    continuous_const.inner (K.row_continuous (half_pos ht0))
  exact congrFun (Measure.eq_of_ae_eq e c
    (continuous_const.inner (K.row_continuous (sub_pos.mpr hst)))) x

theorem inner_test {t : ℝ} (ht : 0 < t) (x : X) (f : Lp ℝ 2 μ) {w : X → ℝ}
    (hw : ⇑f =ᵐ[μ] w) : Integrable (fun y => p t x y * w y) μ ∧
      inner ℝ f (K.row t x) = ∫ y, p t x y * w y ∂μ := by
  have a : (fun y => inner ℝ (f y) (K.row t x y)) =ᵐ[μ] fun y => p t x y * w y := by
    filter_upwards [K.row_ae ht x,hw] with y he hy
    rw [he,hy]
    simp [RCLike.inner_apply]
  exact ⟨(L2.integrable_inner f (K.row t x)).congr a,
    (L2.inner_def _ _).trans (integral_congr_ae a)⟩

variable [μ.IsOpenPosMeasure]
include hv

theorem version_evolves (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I)
    {s t : ℝ} (hs : s ∈ I) (ht : 0 < t) (hst : s + t ∈ I) (x : X) :
    Integrable (fun y => p t x y * K.version v s y) μ ∧
      K.version v (s + t) x = ∫ y, p t x y * K.version v s y ∂μ := by
  rw [K.version_pair hv hs hst (hp _ hst).1 (hp _ hst).2 (lt_add_of_pos_right _ ht),
    add_sub_cancel_left]
  exact K.inner_test ht x (v s) (K.version_ae hv (hp _ hs).1 hs (hp _ hs).2)

theorem version_moments (hi : IsOpen I) (hi0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I)
    (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I) {t : ℝ} (ht : t ∈ I) (x : X) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => p t x y * K.version v s y) μ) ∧
      Tendsto (InitialTrace.test μ (K.version v) (p t x)) (𝓝[>] 0) (𝓝 (K.version v t x)) := by
  have a : Tendsto (fun s => s + t) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have e : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using e.add_const t
  have b := hi0.and (a.eventually (hi.mem_nhds ht))
  refine ⟨b.mono fun s hs => (K.version_evolves hv hp hs.1 (hp t ht).1 hs.2 x).1,?_⟩
  have e := (K.version_continuous hv hi hp).continuousAt
    ((hi.prod isOpen_univ).mem_nhds (show (t,x) ∈ I ×ˢ univ from ⟨ht,mem_univ _⟩))
  apply (e.tendsto.comp (a.prodMk_nhds tendsto_const_nhds)).congr'
  exact b.mono fun s hs => (K.version_evolves hv hp hs.1 (hp t ht).1 hs.2 x).2


theorem version_pos [SFinite μ] (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I)
    (hu : Positive μ (I ×ˢ univ) u) {t : ℝ} (ht : t ∈ I) (x : X) :
    0 < K.version v t x := by
  obtain ⟨ht0,hm⟩ := hp _ ht
  obtain ⟨s,⟨hs,hst⟩,he,hpos⟩ :=
    (Measure.dense_of_ae (hv.agrees.and (Measure.ae_ae_of_ae_prod hu))).inter_open_nonempty
      (I ∩ Iio t) (hi.inter isOpen_Iio) ⟨t / 2,hm,half_lt_self ht0⟩
  have e : ∀ᵐ y ∂μ, 0 < p (t-s) x y * v s y := by
    filter_upwards [he hs,hpos] with y hy hy'
    rw [hy]
    exact mul_pos (K.pos _ (sub_pos.mpr hst) x y) (hy' ⟨hs,mem_univ _⟩)
  obtain ⟨i,k⟩ := K.inner_test (sub_pos.mpr hst) x (v s) EventuallyEq.rfl
  rw [K.version_pair hv hs ht ht0 hm hst x,k]
  have nn : 0 ≤ᵐ[μ] fun y => p (t-s) x y * v s y := e.mono fun _ hy => hy.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun z => ?_
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn i).mp z.symm
  obtain ⟨y,_,hy,hy'⟩ := (Measure.dense_of_ae (e.and eq)).inter_open_nonempty
    univ isOpen_univ ⟨x,mem_univ _⟩
  exact hy.ne' hy'

end Kernel
end
end LiYau.FormData.IsDirichlet
