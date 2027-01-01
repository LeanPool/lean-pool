/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PotentialEquation
public import LeanPool.LiYau.Form.PositiveLY

/-! # Characterization of arbitrary positive weak solutions by their initial measures -/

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

/-- Measurable heat potentials represented by a nonzero regular measure with finite kernel
integrals. -/
def FinitePotentials (μ : Measure X) (p : ℝ → X → X → ℝ) (I : Set ℝ)
    (v : ℝ → X → ℝ) : Prop :=
  Measurable ((I ×ˢ univ).indicator (fun q : ℝ × X => v q.1 q.2)) ∧
  ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧
    (∀ t ∈ I, ∀ x, Integrable (p t x) ν) ∧
    ∀ᵐ t ∂volume, t ∈ I → v t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν

theorem strip_window (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t)
    {J : Set ℝ} (hj : IsCompact J) (j : J ⊆ I) :
    ∃ T ∈ I, J ⊆ Ioo 0 T ∧ Ioo 0 T ⊆ I := by
  have E : ∃ T ∈ I, ∀ t ∈ J, t < T := by
    rcases J.eq_empty_or_nonempty with rfl|n
    · obtain ⟨T,k⟩ := h0.exists
      exact ⟨T,k,by simp⟩
    obtain ⟨t,a,b⟩ := hj.exists_isGreatest n
    have H : ∀ᶠ T in 𝓝[>] t, T ∈ I := mem_nhdsWithin_of_mem_nhds (hi.mem_nhds (j a))
    obtain ⟨T,hT,g⟩ := (H.and self_mem_nhdsWithin).exists
    exact ⟨T,hT,fun _ k => lt_of_le_of_lt (b k) g⟩
  obtain ⟨T,hT,b⟩ := E
  refine ⟨T,hT,fun _ k => ⟨hp _ (j k),b _ k⟩,?_⟩
  intro t ht
  obtain ⟨s,a,k⟩ := (h0.and (Ioo_mem_nhdsGT ht.1)).exists
  exact hc.out a hT ⟨k.2.le,ht.2.le⟩

include K m

theorem finite_potential_weak (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t)
    (q : FinitePotentials μ p I v) :
    D.Weak I univ v ∧ Positive μ (I ×ˢ univ) v := by
  let : ProperSpace X := h.intrinsic_proper d m
  obtain ⟨hm,ν,r,n,i,e⟩ := q
  refine ⟨⟨hm,?_⟩,?_⟩
  · intro J hj _ j U o k _
    obtain ⟨T,_,b,f⟩ := strip_window hi hc h0 hp hj j
    refine K.potential_patch h d m hA hΛ hδ L (ν := ν) (fun t ht => i t (f ht))
      (Classical.arbitrary X) 0 hj b o k ?_
    filter_upwards [e] with t he ht
    filter_upwards [he (f ht)] with x hx
    simpa [potentialJet] using hx
  let W := I ×ˢ (univ : Set X)
  let w := W.indicator (fun z => v z.1 z.2)
  have a : MeasurableSet {z | z ∈ W → 0 < w z} := by
    simp only [imp_iff_not_or]
    change MeasurableSet (Wᶜ ∪ {z | 0 < w z})
    exact (hi.measurableSet.prod MeasurableSet.univ).compl.union
      (measurableSet_lt measurable_const hm)
  have b : ∀ᵐ z ∂(volume : Measure ℝ).prod μ, z ∈ W → 0 < w z := by
    apply (Measure.ae_prod_iff_ae_ae a).mpr
    filter_upwards [e] with t he
    by_cases ht : t ∈ I
    · filter_upwards [he ht] with x hx j
      rw [show w (t,x) = v t x from indicator_of_mem j _,hx]
      have g : 0 ≤ᵐ[ν] p t x := Eventually.of_forall fun y => (K.pos _ (hp t ht) x y).le
      refine lt_of_le_of_ne (integral_nonneg_of_ae g) fun k => ?_
      let : (ae ν).NeBot := ae_neBot.mpr n
      obtain ⟨y,hy⟩ := ((integral_eq_zero_iff_of_nonneg_ae g (i t ht x)).mp k.symm).exists
      exact (K.pos _ (hp t ht) x y).ne' hy
    exact Eventually.of_forall fun _ j => False.elim (ht j.1)
  filter_upwards [b] with z hz j
  exact (hz j).trans_eq (indicator_of_mem j _)


theorem positive_iff (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t) :
    D.Weak I univ v ∧ Positive μ (I ×ˢ univ) v ↔ FinitePotentials μ p I v := by
  refine ⟨?_,K.finite_potential_weak h d m hA hΛ hδ L hi hc h0 hp⟩
  rintro ⟨w,z⟩
  obtain ⟨ν,⟨r,n,e,i,_⟩,_⟩ := K.positive_trace h d m hA hΛ hδ L hi hc h0 hp w z
  exact ⟨w.1,ν,r,n,fun t ht x => (i t ht x).1,e⟩

theorem positive_strip_iff (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hT : 0 < T) :
    D.PositiveWeak T v ↔ FinitePotentials μ p (Ioo 0 T) v :=
  K.positive_iff h d m hA hΛ hδ L isOpen_Ioo ordConnected_Ioo
    (Ioo_mem_nhdsGT hT) (fun _ ht => ht.1)

theorem positive_forever_iff (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) :
    D.Weak (Ioi 0) univ v ∧ Positive μ (Ioi 0 ×ˢ univ) v ↔
      FinitePotentials μ p (Ioi 0) v :=
  K.positive_iff h d m hA hΛ hδ L isOpen_Ioi ordConnected_Ioi
    self_mem_nhdsWithin (fun _ ht => ht)
end Kernel
end
end LiYau.FormData.IsDirichlet
