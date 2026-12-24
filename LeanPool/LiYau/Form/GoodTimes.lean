/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchEvolution

/-! # A single full-measure set of evolving time slices on the entire strip -/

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


variable {I : Set ℝ}

/-- A set of times on which the specified solution versions and kernel bounds hold. -/
structure GoodTimes (μ : Measure X) (p : ℝ → X → X → ℝ)
    (I : Set ℝ) (v : ℝ → X → ℝ) (S : Set ℝ) : Prop where
  sub : S ⊆ I
  full : ∀ᵐ t ∂volume, t ∈ I → t ∈ S
  slice : ∀ a ∈ S, Measurable (v a) ∧ ∀ᵐ x ∂μ, 0 < v a x
  evolve : ∀ a ∈ S, ∀ b ∈ S, a < b →
    propagate μ p (b-a) (fun y => ENNReal.ofReal (v a y)) =ᵐ[μ]
      fun y => ENNReal.ofReal (v b y)
  moment : ∀ a ∈ S, ∀ t ∈ I, a < t → ∀ x, Integrable (fun y => p (t-a) x y * v a y) μ

include K m in
theorem good_times (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (hi : IsOpen I) (hc : OrdConnected I)
    (w : D.Weak I univ v) (p₀ : Positive μ (I ×ˢ univ) v) :
    ∃ S, GoodTimes μ p I v S := by
  let : ProperSpace X := h.intrinsic_proper d m
  let W := {u : ℚ × ℚ // (u.1:ℝ) ∈ I ∧ (u.2:ℝ) ∈ I}
  let l := fun i : W => (i.val.1:ℝ)
  let r := fun i : W => (i.val.2:ℝ)
  have cover (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
      ∃ i : W, l i < a ∧ b < r i := by
    obtain ⟨x,y,h,j,u⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds ha)
    obtain ⟨s,t,k,m,v⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds hb)
    rw [← mem_interior_iff_mem_nhds,interior_Icc] at j m
    obtain ⟨c,i,f⟩ := exists_rat_btwn j.1
    obtain ⟨d,g,e⟩ := exists_rat_btwn m.2
    exact ⟨⟨(c,d),u ⟨i.le,f.le.trans h.2⟩,v ⟨k.1.trans g.le,e.le⟩⟩,f,g⟩
  choose V sub full q using fun i : W =>
    w.patch_window p₀ (hc.out i.property.1 i.property.2) z
  let S := {t | t ∈ I ∧ ∀ i, t ∈ Ioo (l i) (r i) → t ∈ V i}
  refine ⟨S,fun _ e => e.1,?_,?_,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr full] with t ht ht' using ⟨ht',ht⟩
  · intro a ha
    obtain ⟨i,u,v⟩ := cover a a ha.1 ha.1
    exact (q i).1 a (ha.2 i ⟨u,v⟩)
  · intro a ha b hb ab
    obtain ⟨i,u,v⟩ := cover a b ha.1 hb.1
    exact K.patch_evolution h d m hA hΛ hδ L z (q i) (full i)
      (ha.2 i ⟨u,ab.trans v⟩) (hb.2 i ⟨u.trans ab,v⟩) u ab v
  · intro a ha t ht at' x
    obtain ⟨i,u,v⟩ := cover a t ha.1 ht
    obtain ⟨c,j,k⟩ := (Measure.dense_of_ae (full i)).inter_open_nonempty (Ioo t (r i))
      isOpen_Ioo (nonempty_Ioo.mpr v)
    exact (K.slice_moment h d m hA hΛ hδ L (q i) (ha.2 i ⟨u,at'.trans v⟩)
      (k ⟨(u.trans at').trans j.1,j.2⟩) at' j.1 x).1
end Kernel
end
end LiYau.FormData.IsDirichlet
