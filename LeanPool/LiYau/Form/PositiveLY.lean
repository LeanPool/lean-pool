/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PotentialJet

/-! # The initial measure and the Li–Yau inequality for unrestricted positive weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
variable [Nonempty X] {I : Set ℝ} {T : ℝ}

include K m

theorem positive_strip (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hT : 0 < T) (hu : D.PositiveWeak T v) :
    ∃! ν : Measure X, PositiveTrace μ p (Ioo 0 T) v ν :=
  K.positive_trace h d m hA hΛ hδ L isOpen_Ioo ordConnected_Ioo
    (Ioo_mem_nhdsGT hT) (fun _ ht => ht.1) hu.1 hu.2

theorem positive_forever (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hw : D.Weak (Ioi 0) univ v)
    (hu : Positive μ (Ioi 0 ×ˢ univ) v) :
    ∃! ν : Measure X, PositiveTrace μ p (Ioi 0) v ν :=
  K.positive_trace h d m hA hΛ hδ L isOpen_Ioi ordConnected_Ioi
    self_mem_nhdsWithin (fun _ ht => ht) hw hu

omit [Nonempty X] in
theorem trace_LY (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X}
    (q : PositiveTrace μ p (Ioo 0 T) v ν) :
    h.SolutionLY d T A Λ δ v (fun t x => ∫ y, p t x y ∂ν) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  have i (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X) := (q.2.2.2.1 t ht x).1
  have E (k : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 T) (x : X) :=
    K.potential_derivatives h d m hA hΛ hδ L i k hu x
  have P (k : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 T) (x : X) :=
    K.potential_jet_regular h d m hA hΛ hδ L i k hu x
  refine ⟨q.2.2.1.mono fun _ he ht => (he ht).symm,fun t ht x => (q.2.2.2.1 t ht x).2,
    ?_,?_,?_⟩
  · intro k
    exact ContinuousOn.congr (f := fun q : ℝ × X => potentialJet p ν k q.1 q.2)
      (fun r hr => (P k hr.1 r.2).2.1.continuousWithinAt) (fun r hr => E k hr.1 r.2)
  · intro k t ht x
    rw [E (k+1) ht x]
    apply (P k ht x).2.2.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using E k hs x
  · intro t ht
    let G := K.entropyOfLY h d m hδ L
    have e (s : ℝ) (hs : s ∈ Ioo 0 T) : G.p s = p s := K.intrinsicHeat_pos_eq h d m hs.1
    have l : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
    obtain ⟨a,b,c⟩ := thetaA_spec hA
    have H := G.positive_LY_of_rep hA hΛ hδ a b c l ν q.2.1 (T := T)
      (fun s hs x => by rw [e s hs]; exact i s hs x) t ht
    rw [e t ht] at H
    refine ⟨H.1,?_⟩
    filter_upwards [H.2] with y hy
    have D₁ : deriv (fun s => ∫ z, p s y z ∂ν) t = potentialJet p ν 1 t y := by
      simpa only [iteratedDeriv_one] using E 1 ht y
    rw [D₁]
    exact hy

theorem positive_weak_LY (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hT : 0 < T) (hu : D.PositiveWeak T v) :
    ∃ w, h.SolutionLY d T A Λ δ v w := by
  obtain ⟨ν,q,_⟩ := K.positive_strip h d m hA hΛ hδ L hT hu
  exact ⟨_,K.trace_LY h d m hA hΛ hδ L q⟩
end Kernel
end
end LiYau.FormData.IsDirichlet
