/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.NominalFactorZero
public import LeanPool.Hilbert16.Proof.Analysis.BoundedArrivalFaceLimit

/-! # The nominal incoming face coordinate tends to zero
Source: manuscript §2.4, lines 265–274, regular transport into the saddle chart.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily Hilbert16Target

/-- A supplied nominal transition with bounded time to an interior face approaches
the boundary of that face as its section input tends to zero.
Source: §2.4, lines 265–274. Use the stable half-orbit already supplied by LocalData.
Its active source factor starts at zero and remains zero by the cofactor equation.
Every positive face point lies in the strict source domain, so it avoids that orbit.
The bounded-arrival compactness lemma now applies to arbitrary selected arrivals.
No matching of an independently constructed saddle chart or time factor sign is needed. -/
theorem nominalIncomingFaceLimit {s : ℕ} {d : Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (k : Edge s) (L v : ℝ) (hL : 0 < L)
    (face : ℝ → Plane) (hface : ContinuousOn face (Icc 0 v))
    (hinterior : ∀ y ∈ Ioc 0 v,
      (finTwoArrowEquiv ℝ) (face y) ∈ ChebyshevData.domain s)
    (path : ℝ → ℝ → Plane) (arrival coord : ℝ → ℝ)
    (hpath : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      arrival x ∈ Icc 0 L ∧ coord x ∈ Ioc 0 v ∧
      IsIntegralCurveOn (path x) (fun _ ↦ parameterField d T 0) (Icc 0 (arrival x)) ∧
      path x 0 = HostSectionGaps.centeredParametrization D 0 (previous k) x ∧
      path x (arrival x) = face (coord x)) :
    Tendsto coord (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  let e := previous k
  have hzero : (0 : Parameters s) ∈ D.parameters := (D.localData e).zero_mem
  obtain ⟨_, τ, γ, _, hγ, hγ0, _⟩ := (D.localData e).stable_hit 0 hzero
  rw [(D.localData e).stable_zero] at hγ0
  have hγL := hγ.mono (show Icc (0 : ℝ) L ⊆ Ici 0 from fun _ ht ↦ ht.1)
  have hf0 : ChebyshevGeometry.factor s (d.labeling.geometry.active e)
      ((finTwoArrowEquiv ℝ) (γ 0)) = 0 := by
    rw [hγ0, D.section_origin]
    exact d.labeling.geometry.edge_factor_zero e (D.sectionPosition e)
      ⟨(D.sectionPosition_mem e).1.le, (D.sectionPosition_mem e).2.le⟩
  have hf := nominalFactorZero d T (d.labeling.geometry.active e) hγL hf0
  have havoid (t : ℝ) (ht : t ∈ Icc 0 L) (y : ℝ) (hy : y ∈ Ioc 0 v) :
      γ t ≠ face y := by
    intro heq
    have hdom := hinterior y hy
    have hneg (i : Fin 3) :
        ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (face y)) < 0 := by
      fin_cases i
      · exact hdom.1
      · exact hdom.2.1
      · exact hdom.2.2
    have hz := hf t ht
    rw [heq] at hz
    exact (hneg (d.labeling.geometry.active e)).ne hz
  have hs : ContinuousAt (D.localData e).crossSection.parametrization 0 :=
    (D.localData e).crossSection.parametrization_smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos (D.localData e).crossSection.radius_pos,
        (D.localData e).crossSection.radius_pos⟩)
  have hcenter : HostSectionGaps.movingCenter D 0 e = 0 := (D.localData e).stable_zero
  have hinit : Tendsto (HostSectionGaps.centeredParametrization D 0 e)
      (𝓝[>] (0 : ℝ)) (𝓝 (γ 0)) := by
    change Tendsto (fun x ↦ (D.localData e).crossSection.parametrization
      (HostSectionGaps.movingCenter D 0 e + x)) _ _
    simpa only [hcenter, zero_add, hγ0] using
      (hs.tendsto.mono_left nhdsWithin_le_nhds : Tendsto
        (D.localData e).crossSection.parametrization (𝓝[>] (0 : ℝ)) _)
  have hX : ContDiff ℝ ∞ (parameterField d T 0) := by
    have hm : ContDiff ℝ ∞ (fun z : Plane ↦ ((0 : Parameters s), z)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def] using (parameterField_contDiff d T).comp
      (f := fun z : Plane ↦ ((0 : Parameters s), z)) hm
  exact boundedArrivalFaceLimit (E := Plane) (parameterField d T 0) hX
    L v hL γ face hγL hface havoid
    (HostSectionGaps.centeredParametrization D 0 e) hinit path arrival coord hpath

end Hilbert16.HostCyclicPassage
