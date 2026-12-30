/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Infima of increasing lower semicontinuous functions on a compact set

On a nonempty compact set `K`, if the `EReal`-valued functions `f j` are lower semicontinuous on
`K` and increase pointwise on `K` to `v`, then `⨅ y: K, f j y` tends to `⨅ y: K, v y`
`PLaplace.tendsto_iInf_of_monotone_on_compact`.

The infima `a_j` increase to `a = ⨆ j, a_j ≤ ⨅ y: K, v y`. For the reverse inequality, the sets
`{y ∈ K | f j y ≤ a}` are relatively closed in `K` and decreasing in `j`, and each contains a
minimiser of `f j` on `K`; by compactness their intersection meets `K` in some `y`, and then
`v y ≤ a`. The finite-intersection step is `PLaplace.WU1_inter_iInter_nonempty`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section WU1Helpers

/-- If the functions `f j` are lower semicontinuous on a compact `K`, increase in `j` on `K`, and
each `f j` has a point of `K` where it is at most `a`, then some `y ∈ K` has `f j y ≤ a` for
every `j`. -/
theorem WU1_inter_iInter_nonempty {Y : Type*} [TopologicalSpace Y] (K : Set Y)
    (hK : IsCompact K) (f : ℕ → Y → EReal) (a : EReal)
    (hlsc : ∀ j, LowerSemicontinuousOn (f j) K) (hm : ∀ y ∈ K, Monotone (fun j => f j y))
    (hex : ∀ j, ∃ x ∈ K, f j x ≤ a) :
    ∃ y ∈ K, ∀ j, f j y ≤ a := by
  choose t htc ht using fun j => lowerSemicontinuousOn_iff_preimage_Iic.1 (hlsc j) a
  have hmem : ∀ j, ∀ y ∈ K, f j y ≤ a → y ∈ t j := by
    intro j y hy hfy
    have : y ∈ K ∩ f j ⁻¹' Set.Iic a := ⟨hy, hfy⟩
    rw [ht j] at this
    exact this.2
  have hle : ∀ j, ∀ y ∈ K, y ∈ t j → f j y ≤ a := by
    intro j y hy hyt
    have : y ∈ K ∩ t j := ⟨hy, hyt⟩
    rw [← ht j] at this
    exact this.2
  obtain ⟨y, hyK, hyt⟩ := hK.inter_iInter_nonempty t htc fun u => by
    obtain ⟨x, hxK, hx⟩ := hex (u.sup id)
    refine ⟨x, hxK, Set.mem_iInter₂.2 fun i hi => hmem i x hxK ?_⟩
    exact (hm x hxK (Finset.le_sup (f := id) hi)).trans hx
  exact ⟨y, hyK, fun j => hle j y hyK (Set.mem_iInter.1 hyt j)⟩

end WU1Helpers

/-- On a nonempty compact `K`, if `EReal`-valued `f j` are lower semicontinuous on `K` and increase
pointwise on `K` to `v`, then their infima over `K` tend to the infimum of `v` over `K`. -/
theorem tendsto_iInf_of_monotone_on_compact {Y : Type*} [TopologicalSpace Y] (K : Set Y)
    (hK : IsCompact K) (hne : K.Nonempty) (f : ℕ → Y → EReal) (v : Y → EReal)
    (hlsc : ∀ j, LowerSemicontinuousOn (f j) K) (hm : ∀ y ∈ K, Monotone (fun j => f j y))
    (hv : ∀ y ∈ K, Tendsto (fun j => f j y) atTop (𝓝 (v y))) :
    Tendsto (fun j => ⨅ y : K, f j y) atTop (𝓝 (⨅ y : K, v y)) := by
  have hmono : Monotone (fun j => ⨅ y : K, f j y) := fun i j hij =>
    iInf_mono fun y => hm y y.property hij
  set a := ⨆ j, ⨅ y : K, f j y with ha
  suffices h : a = ⨅ y : K, v y by
    rw [← h]
    exact tendsto_atTop_iSup hmono
  refine le_antisymm (iSup_le fun j => le_iInf fun y => ?_) ?_
  · exact (iInf_le _ y).trans ((hm y y.property).ge_of_tendsto (hv y y.property) j)
  · have hex : ∀ j, ∃ x ∈ K, f j x ≤ a := by
      intro j
      obtain ⟨x, hxK, hx⟩ := (hlsc j).exists_isMinOn hne hK
      refine ⟨x, hxK, le_trans ?_ (le_iSup (fun j => ⨅ y : K, f j y) j)⟩
      exact le_iInf fun y => hx y.property
    obtain ⟨y, hyK, hy⟩ := WU1_inter_iInter_nonempty K hK f a hlsc hm hex
    exact (iInf_le (fun y : K => v y) ⟨y, hyK⟩).trans
      (le_of_tendsto' (hv y hyK) hy)

end PLaplace

end
