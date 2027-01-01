/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Order.Lattice

/-! # Stability of active indices in a compact maximum -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.Envelope
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K : Set Y} {U : Set X} {φ : X → Y → ℝ} {a : X → Y} {x : X}

theorem compact_eventually (k : IsCompact K) {P : X → Y → Prop}
    (j : ∀ y ∈ K, ∀ᶠ p : X × Y in 𝓝 (x, y), P p.1 p.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, P z y := by
  obtain ⟨V,W,o,_,m,s,t⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) k
    (isOpen_interior (s:={p : X × Y | P p.1 p.2})) (by
      rintro ⟨z,y⟩ ⟨(rfl : z = x),hy⟩
      exact mem_interior_iff_mem_nhds.mpr (j y hy))
  filter_upwards [o.mem_nhds (m (mem_singleton x))] with z hz y hy
  exact interior_subset (t (show (z,y) ∈ V ×ˢ W from ⟨hz,s hy⟩))

theorem active (k : IsCompact K) (c : Continuous (Function.uncurry φ))
    (m : ∀ z, a z ∈ K) (r : ∀ z, IsMaxOn (φ z) K (a z))
    {P : X → Y → Prop}
    (j : ∀ y ∈ K, φ x (a x) = φ x y → ∀ᶠ p : X × Y in 𝓝 (x, y), P p.1 p.2) :
    ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ w ∈ V, P z (a w) := by
  have b : ∀ᶠ z : X × X in 𝓝 (x,x), ∀ y ∈ K,
      φ z.2 (a x) ≤ φ z.2 y → P z.1 y := by
    apply compact_eventually k
    intro y hy
    rcases (show φ x y ≤ φ x (a x) from r x hy).eq_or_lt with e|e
    · have h : Continuous (fun p : (X × X) × Y => (p.1.1,p.2)) := by fun_prop
      exact ((h.tendsto ((x,x),y)).eventually (j y hy e.symm)).mono fun _ hz _ => hz
    · have u : Continuous (fun p : (X × X) × Y => φ p.1.2 p.2) :=
        c.comp (continuous_fst.snd.prodMk continuous_snd)
      have v : Continuous (fun p : (X × X) × Y => φ p.1.2 (a x)) :=
        c.comp (continuous_fst.snd.prodMk continuous_const)
      filter_upwards [(u.tendsto ((x,x),y)).eventually_lt (v.tendsto _) e] with p hp h
      exact (hp.not_ge h).elim
  rw [nhds_prod_eq] at b
  obtain ⟨A,u,B,v,h⟩ := mem_prod_iff.mp b
  refine ⟨A ∩ B,inter_mem u v,fun z hz w hw => ?_⟩
  exact h (show (z,w) ∈ A ×ˢ B from ⟨hz.1,hw.2⟩) _ (m w) (r w (m x))

theorem continuous_max (k : IsCompact K) (c : Continuous (Function.uncurry φ))
    (m : ∀ z, a z ∈ K) (r : ∀ z, IsMaxOn (φ z) K (a z)) :
    Continuous (fun z => φ z (a z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have u : Continuous (fun w => φ w (a z)) := c.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(u.tendsto z).eventually (lt_mem_nhds hb)] with w hw
    exact lt_of_lt_of_le hw (r w (m z))
  intro b hb
  have h : ∀ᶠ w in 𝓝 z, ∀ y ∈ K, φ w y < b :=
    compact_eventually k fun y hy => (c.tendsto (z,y)).eventually
      (gt_mem_nhds (lt_of_le_of_lt (r z hy) hb))
  exact h.mono fun w hw => hw _ (m w)

end
end LiYau.Envelope
