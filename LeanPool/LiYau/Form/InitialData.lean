/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Initial

/-! # The initial-value criterion in terms of essential bounds on the given solution -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {I : Set ℝ} {u : ℝ → X → ℝ}
  {v : ℝ → Lp ℝ 2 μ} {a : Lp ℝ 2 μ} {s t : ℝ}

/-- No representative is fixed for the exceptional times. -/
def InitiallyBounded (μ : Measure X) (u : ℝ → X → ℝ) : Prop :=
  ∃ M δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂volume, t ∈ Ioo 0 δ →
    ∃ b : Lp ℝ 2 μ, ⇑b =ᵐ[μ] u t ∧ ‖b‖ ≤ M

/-- The heat orbit of the given L² datum agrees with the solution for almost every time. -/
def InitialData (h : D.IsDirichlet) (I : Set ℝ) (u : ℝ → X → ℝ) (a : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ t ∂volume, t ∈ I → ⇑(h.heat t a) =ᵐ[μ] u t

theorem InitialData.orbit (i : h.InitialData I u a) (hp : ∀ t ∈ I, 0 < t) :
    h.Orbit I u (fun t => h.heat t a) := by
  refine ⟨(h.heat_continuous a).continuousOn,i,?_⟩
  intro s hs t ht j
  rw [← h.heat_add (sub_nonneg.mpr j) (hp s hs).le,sub_add_cancel]

theorem InitialData.limit (i : h.InitialData I u a) (hv : h.Orbit I u v)
    (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t) (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) :
    Tendsto v (𝓝[>] 0) (𝓝 a) := by
  have t := (h.heat_continuous a).tendsto 0
  rw [h.heat_zero] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h0] with s hs
  exact (i.orbit hp).eq hv hi hi ⟨hs,hs⟩

theorem InitialData.bounded (i : h.InitialData I u a) (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) :
    InitiallyBounded μ u := by
  obtain ⟨δ,p,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h0
  refine ⟨‖a‖,δ,p,?_⟩
  filter_upwards [i] with t he ht
  exact ⟨_,he (j ht),h.heat_contract t a⟩

theorem Orbit.initial_iff (p : h.Orbit I u v) (hi : IsOpen I)
    (hp : ∀ t ∈ I, 0 < t) (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) :
    (∃! a, h.InitialData I u a) ↔ InitiallyBounded μ u := by
  constructor
  · rintro ⟨a,i,_⟩
    exact i.bounded h0
  rintro ⟨M,δ,hd,k⟩
  obtain ⟨c,hc,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h0
  have m : BddAbove ((fun t => ‖v t‖^2) '' I) := by
    refine ⟨M^2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨s,i,l,e⟩ := (Measure.dense_of_ae (k.and p.agrees)).inter_open_nonempty
      (Ioo 0 (min c (min δ t))) isOpen_Ioo (nonempty_Ioo.mpr (lt_min hc (lt_min hd (hp t ht))))
    obtain ⟨sc,sd,st⟩ := (show s < c ∧ s < δ ∧ s < t by simpa [lt_min_iff] using i.2)
    obtain ⟨b,w,d⟩ := l ⟨i.1,sd⟩
    have hs := j ⟨i.1,sc⟩
    have q : v s = b := Lp.ext ((e hs).trans w.symm)
    apply (p.antitone hs ht st.le).trans
    simp only [q]
    exact pow_le_pow_left₀ (norm_nonneg _) d 2
  obtain ⟨a,r⟩ := p.bounded_limit hp h0 m
  refine ⟨a,?_,fun b hb => tendsto_nhds_unique (hb.limit p hi hp h0) r⟩
  filter_upwards [p.agrees] with t he ht
  rw [← p.from_initial hi h0 r ht (hp t ht).le]
  exact he ht

theorem global_initial_iff [LocallyCompactSpace X] (h : D.IsDirichlet) (hi : IsOpen I)
    (hc : OrdConnected I) (hp : ∀ t ∈ I, 0 < t) (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I)
    (hw : D.Weak I univ u) (z : D.GlobalEnergy I u) :
    (∃! a, h.InitialData I u a) ↔ InitiallyBounded μ u := by
  obtain ⟨v,p⟩ := h.global_orbit hi hc hw z
  exact p.initial_iff hi hp h0

end
end LiYau.FormData.IsDirichlet
