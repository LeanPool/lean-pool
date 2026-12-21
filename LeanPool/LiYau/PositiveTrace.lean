/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.InitialTrace
public import LeanPool.LiYau.PositiveWeak
public import LeanPool.LiYau.TheoremC

/-!
# Representation by the initial trace, Proposition `positive`, Step 1

No total mass bound is required. Pairing slices near zero with each fixed
heat kernel suffices. The Li–Yau time comparison prevents loss at infinity.
-/

@[expose] public section

open MeasureTheory Filter Set Metric Topology
open scoped CompactlySupported

namespace LiYau.EntropyKernel

open InitialTrace


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : EntropyKernel X)

omit [SecondCountableTopology X] [GeodesicSpace X] in
lemma heat_test_support {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {t c : ℝ} (ht : 0 < t) (htc : t < c) (x : X)
    (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (fun z => max (G.p t x z - ε * G.p c x z) 0) := by
  let B := 5 * A / δ * (Real.log c - Real.log t) + Λ * (c-t) / δ
  let k := (1/t - 1/c) / (8*δ)
  have hk : 0 < k := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt ht htc)) (by positivity)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x (Real.sqrt ((B - Real.log ε) / k))) ?_
  intro z hz
  have hh : ε * G.p c x z < G.p t x z := by
    by_contra! h
    exact hz (max_eq_right (sub_nonpos.mpr h))
  have hg := G.time_gauss hA hΛ hδ hLY ht htc.le x z
  rw [show 5 * A / δ * (Real.log c - Real.log t) + Λ * (c-t) / δ -
      dist x z ^ 2 / (8*δ) * (1/t - 1/c) = B - dist x z ^ 2 * k by unfold B k; ring] at hg
  rw [mul_comm ε] at hh
  have hlog := (Real.log_lt_iff_lt_exp hε).mpr
    (lt_of_mul_lt_mul_left (hh.trans_le hg) (G.pos c (ht.trans htc) x z).le)
  rw [mem_closedBall,dist_comm]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hk).mpr (by linarith))

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- The same Radon measure works for all positive times and all points.
The hypotheses on the moments only concern slices arbitrarily close to zero. -/
theorem representation_of_moments [Nonempty X] {A Λ δ : ℝ} {I : Set ℝ}
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    (hT : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hI : ∀ t ∈ I, 0 < t ∧ ∃ c ∈ I, t < c)
    {u : ℝ → X → ℝ} (hp : ∀ t ∈ I, ∀ x, 0 < u t x)
    (hm : ∀ t ∈ I, Measurable (u t))
    (hmom : ∀ t ∈ I, ∀ x,
      (∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun z => G.p t x z * u s z) G.μ) ∧
      Tendsto (test G.μ u (G.p t x)) (𝓝[>] 0) (𝓝 (u t x))) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ I, ∀ x,
      Integrable (G.p t x) ν ∧ u t x = ∫ z, G.p t x z ∂ν := by
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hF : F.toFilter ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have hu : ∀ᶠ s in F.toFilter, Measurable (u s) ∧ ∀ z, 0 ≤ u s z := by
    apply Eventually.filter_mono hF
    exact hT.mono fun s hs => ⟨hm s hs,fun z => (hp s hs z).le⟩
  obtain ⟨a,haT⟩ := hT.exists
  have ha := (hI a haT).1
  let o := Classical.arbitrary X
  obtain ⟨hi,hl⟩ := hmom a haT o
  have hb := (hl.eventually (gt_mem_nhds (show u a o < u a o + 1 by linarith))).mono
    (fun _ h => le_of_lt h)
  obtain ⟨ν,hν,htr⟩ := extract F (G.p_cont ha o) (G.pos a ha o) hu
    (hi.filter_mono hF) (hb.filter_mono hF)
  have hr (t : ℝ) (ht : t ∈ I) (x : X) :
      Integrable (G.p t x) ν ∧ u t x = ∫ z, G.p t x z ∂ν := by
    obtain ⟨ht0,c,hcT,htc⟩ := hI t ht
    have hc := ht0.trans htc
    obtain ⟨hit,hlt⟩ := hmom t ht x
    obtain ⟨hic,hlc⟩ := hmom c hcT x
    have h := recover htr (hu.mono fun _ h => h.2) (G.p_cont ht0 x) (G.p_cont hc x)
      (fun z => (G.pos t ht0 x z).le) (fun z => (G.pos c hc x z).le)
      (G.heat_test_support hA hΛ hδ hLY ht0 htc x)
      (hit.filter_mono hF) (hic.filter_mono hF) (hlt.mono_left hF) (hlc.mono_left hF)
    exact ⟨h.1,h.2.symm⟩
  refine ⟨ν,hν,?_,hr⟩
  intro he
  have h := (hr a haT o).2
  rw [he,integral_zero_measure] at h
  exact (hp a haT o).ne' h

omit [BorelSpace X] [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
lemma moments_of_evolution {T : ℝ}
    {u : ℝ → X → ℝ} (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hev : ∀ s t : ℝ, 0 < s → 0 < t → s+t < T → ∀ x,
      u (s+t) x = ∫ z, G.p t x z * u s z ∂G.μ) :
    ∀ t ∈ Ioo 0 T, ∀ x,
      (∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun z => G.p t x z * u s z) G.μ) ∧
      Tendsto (test G.μ u (G.p t x)) (𝓝[>] 0) (𝓝 (u t x)) := by
  intro t ht x
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s+t < T := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds] with s h h'
    exact ⟨h,by linarith⟩
  constructor
  · filter_upwards [hs] with s h
    apply Integrable.of_integral_ne_zero
    rw [← hev s t h.1 ht.1 h.2 x]
    exact (hp _ ⟨add_pos h.1 ht.1,h.2⟩ x).ne'
  · have h := hc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioo 0 T ×ˢ univ from ⟨ht,mem_univ _⟩))
    have htend : Tendsto (fun s : ℝ => (s+t,x)) (𝓝[>] 0) (𝓝 (t,x)) := by
      have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_add] using (h0.add_const t).prodMk_nhds (tendsto_const_nhds (x := x))
    exact (h.tendsto.comp htend).congr' (hs.mono fun s h' => hev s t h'.1 ht.1 h'.2 x)

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- Positive-time evolution gives the initial measure even on an unbounded
space. No continuity at time zero is assumed. -/
theorem representation_of_evolution [Nonempty X] {A Λ δ T : ℝ}
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ) (hT : 0 < T)
    {u : ℝ → X → ℝ} (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hev : ∀ s t : ℝ, 0 < s → 0 < t → s+t < T → ∀ x,
      u (s+t) x = ∫ z, G.p t x z * u s z ∂G.μ) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioo 0 T, ∀ x,
      Integrable (G.p t x) ν ∧ u t x = ∫ z, G.p t x z ∂ν := by
  refine G.representation_of_moments hA hΛ hδ hLY
    (I := Ioo 0 T) ?_ ?_ hp (fun t ht => ?_) (G.moments_of_evolution hp hc hev)
  · filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
      with s hs hst using ⟨hs,hst⟩
  · intro t ht
    obtain ⟨c,hc,hc'⟩ := exists_between ht.2
    exact ⟨ht.1,c,⟨ht.1.trans hc,hc'⟩,hc⟩
  · have h : Continuous (u t) := hc.comp_continuous
      (continuous_const.prodMk continuous_id) (fun z => ⟨ht,mem_univ z⟩)
    exact h.measurable

end LiYau.EntropyKernel
