/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EntropyKernel
public import LeanPool.LiYau.PositiveTrace

/-! # Initial measures on complete spaces for solutions of finite global energy -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

namespace Kernel

variable [Nonempty X] {I : Set ℝ} {u : ℝ → X → ℝ} {A Λ δ T : ℝ}

/-- Representation of the heat solution by its nonzero regular initial measure. -/
def Represents (μ : Measure X) (p : ℝ → X → X → ℝ) (I : Set ℝ)
    (u : ℝ → X → ℝ) (ν : Measure X) : Prop :=
  ν.Regular ∧ ν ≠ 0 ∧
  (∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) ∧
  (∀ t ∈ I, ∀ x, Integrable (p t x) ν ∧ 0 < ∫ y, p t x y ∂ν) ∧
  (∀ t ∈ I, MemLp (fun x => ∫ y, p t x y ∂ν) 2 μ) ∧
  ContinuousOn (fun q : ℝ × X => ∫ y, p q.1 q.2 y ∂ν) (I ×ˢ univ)

include K m

theorem global_representation (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I)
    (hw : D.Weak I univ u) (hu : Positive μ (I ×ˢ univ) u) (z : D.GlobalEnergy I u) :
    ∃ ν : Measure X, Represents μ p I u ν := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.entropyOfLY h d m hδ L
  have l : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  have e (t : ℝ) (ht : t ∈ I) : G.p t = p t := K.intrinsicHeat_pos_eq h d m (hp t ht).1
  obtain ⟨v,hv⟩ := h.global_orbit hi hc hw z
  have a (t : ℝ) (ht : t ∈ I) (x : X) := K.version_pos hv hi hp hu ht x
  have b (t : ℝ) (ht : t ∈ I) : Measurable (K.version v t) := by
    have j : Continuous (K.version v t) :=
      continuous_const.inner (K.row_continuous (half_pos (hp t ht).1))
    exact j.measurable
  have j (t : ℝ) (ht : t ∈ I) : 0 < t ∧ ∃ c ∈ I, t < c := by
    have ev : ∀ᶠ c in 𝓝[>] t, c ∈ I := mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht)
    obtain ⟨c,i,k⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨(hp t ht).1,c,i,k⟩
  obtain ⟨ν,r,n,q⟩ := G.representation_of_moments hA hΛ hδ l h0 j a b (by
    intro t ht x
    rw [e t ht]
    exact K.version_moments hv hi h0 hp ht x)
  have f (t : ℝ) (ht : t ∈ I) (x : X) :
      Integrable (p t x) ν ∧ K.version v t x = ∫ y, p t x y ∂ν := by
    rw [← e t ht]
    exact q t ht x
  refine ⟨ν,r,n,?_,fun t ht x => ⟨(f t ht x).1,(a t ht x).trans_eq (f t ht x).2⟩,?_,?_⟩
  · filter_upwards [K.version_agrees hv hp] with t he ht
    exact (he ht).symm.trans (Eventually.of_forall fun x => (f t ht x).2)
  · intro t ht
    exact (Lp.memLp (v t)).ae_eq ((K.version_ae hv (hp _ ht).1 ht (hp _ ht).2).trans
      (Eventually.of_forall fun x => (f t ht x).2))
  exact (K.version_continuous hv hi hp).congr fun q hq => (f q.1 hq.1 q.2).2.symm

theorem global_positive_strip (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hT : 0 < T) (hu : D.PositiveWeak T u)
    (z : D.GlobalEnergy (Ioo 0 T) u) :
    ∃ ν : Measure X, Represents μ p (Ioo 0 T) u ν := by
  refine K.global_representation h d m hA hΛ hδ L isOpen_Ioo ordConnected_Ioo ?_
    (fun t ht => ⟨ht.1,half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩) hu.1 hu.2 z
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
    with s hs hst using ⟨hs,hst⟩

theorem global_positive_forever (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hw : D.Weak (Ioi 0) univ u)
    (hu : Positive μ (Ioi 0 ×ˢ univ) u) (z : D.GlobalEnergy (Ioi 0) u) :
    ∃ ν : Measure X, Represents μ p (Ioi 0) u ν :=
  K.global_representation h d m hA hΛ hδ L isOpen_Ioi ordConnected_Ioi
    self_mem_nhdsWithin (fun t ht => ⟨ht,half_pos (show 0 < t from ht)⟩) hw hu z

end Kernel
end
end LiYau.FormData.IsDirichlet
