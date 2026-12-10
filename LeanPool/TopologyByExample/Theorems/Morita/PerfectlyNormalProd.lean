/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Separation.PerfectlyNormal
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# The product of a perfectly normal space and a metrizable space is perfectly normal

We prove Morita's classical theorem that the product `X × M` of a perfectly normal space `X` and
a metrizable space `M` is perfectly normal. The argument is written up here from our own
reconstruction of the standard proof; nothing in it is claimed to be new.

By the characterisation of perfect normality through zero sets, it suffices to show that every
closed set `F ⊆ X × M` is the zero set of a continuous function. Fix a metric on `M`. For each
`n`, paracompactness of `M` gives a locally finite open refinement `(B n c)` of the cover by balls
of radius `1 / (n + 1)`; together these families form a base of `M`. For each `B = B n c`, the set
`O` of points of `X` having an open neighbourhood `U` with `U ×ˢ B` disjoint from `F` is open, so
perfect normality of `X` and of `M` gives nonnegative continuous functions `φ` on `X` and `ψ` on `M`
positive exactly on `O` and on `B` respectively. For fixed `n`, the sum over `c` of
`φ x * ψ m` is locally finite, hence continuous, and positive exactly on the union of the boxes
`O ×ˢ B`. A weighted series over `n` of these sums (each capped at `1`) is then a continuous
function vanishing exactly on `F`, because a point outside `F` has a box neighbourhood `U ×ˢ B`
missing `F`, with `B` from the base.

As a consequence, every perfectly normal space `Y` has normal product with every metrizable
space, so the hypothesis of Morita's conjecture M(b) (catalogue problem TBE-OP-0042) applied to a
perfectly normal `T₁` space `Y` yields normality of `X × Y`. This file is used in the proof of
that conjecture in `TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

## Main results

* `TopologyByExample.Morita.perfectlyNormalSpace_prod_of_metrizable`
* `TopologyByExample.Morita.normalSpace_prod_of_perfectlyNormal_of_metrizable`
* `TopologyByExample.Morita.normalSpace_prod_perfectlyNormal_of_moritaB_hyp`

## References

The theorem is classically attributed to K. Morita (1963–64). No source was consulted for this
file: the proof is our own reconstruction of the standard argument.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.Morita

open Set Function Topology TopologicalSpace Metric

/-- A countable family of nonnegative continuous functions has a common zero set: there is a
continuous `Φ` with values in `[0, 1]` vanishing exactly where every member vanishes. -/
theorem exists_continuous_zero_iff_forall {Y : Type*} [TopologicalSpace Y] (f : ℕ → C(Y, ℝ))
    (hf : ∀ n y, 0 ≤ f n y) :
    ∃ Φ : C(Y, ℝ), (∀ y, Φ y ∈ Icc (0 : ℝ) 1) ∧ ∀ y, Φ y = 0 ↔ ∀ n, f n y = 0 := by
  have hsb (y : Y) (n : ℕ) : ‖min 1 (f n y) * (1 / 2 / 2 ^ n)‖ ≤ 1 / 2 / 2 ^ n := by
    have h0 : 0 ≤ min 1 (f n y) := le_min zero_le_one (hf n y)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have hsx (y : Y) : Summable fun n => min 1 (f n y) * (1 / 2 / 2 ^ n) :=
    (summable_geometric_two' 1).of_norm_bounded fun n => hsb y n
  have hnn (y : Y) (n : ℕ) : 0 ≤ min 1 (f n y) * (1 / 2 / 2 ^ n) :=
    mul_nonneg (le_min zero_le_one (hf n y)) (by positivity)
  let Φ : C(Y, ℝ) :=
    { toFun y := ∑' n, min 1 (f n y) * (1 / 2 / 2 ^ n)
      continuous_toFun :=
        continuous_tsum (fun n => by fun_prop) (summable_geometric_two' 1) fun n y => hsb y n }
  refine ⟨Φ, fun y => ⟨tsum_nonneg (hnn y), ?_⟩, fun y => ⟨fun h n => ?_, fun h => ?_⟩⟩
  · calc
      _ = ∑' n, min 1 (f n y) * (1 / 2 / 2 ^ n) := rfl
      _ ≤ ∑' n, (1 / 2 / 2 ^ n : ℝ) :=
        (hsx y).tsum_le_tsum (fun n => mul_le_of_le_one_left (by positivity) (min_le_left _ _))
          (summable_geometric_two' 1)
      _ = _ := tsum_geometric_two' 1
  · by_contra hne
    have hpos : 0 < min 1 (f n y) * (1 / 2 / 2 ^ n) :=
      mul_pos (lt_min one_pos ((hf n y).lt_of_ne' hne)) (by positivity)
    have : min 1 (f n y) * (1 / 2 / 2 ^ n) ≤ Φ y := (hsx y).le_tsum n fun j _ => hnn y j
    linarith
  · change ∑' n, min 1 (f n y) * (1 / 2 / 2 ^ n) = 0
    simp [h]

/-- **Morita's theorem.** The product of a perfectly normal space and a metrizable space is
perfectly normal. -/
theorem perfectlyNormalSpace_prod_of_metrizable (X M : Type*) [TopologicalSpace X]
    [TopologicalSpace M] [PerfectlyNormalSpace X] [MetrizableSpace M] :
    PerfectlyNormalSpace (X × M) := by
  let := metrizableSpaceMetric M
  rw [perfectlyNormalSpace_iff_forall_isClosed_preimage_zero]
  intro F hF
  -- locally finite open refinements of the covers by balls of radius `1 / (n + 1)`
  have hB : ∀ n : ℕ, ∃ v : M → Set M, (∀ a, IsOpen (v a)) ∧ ⋃ i, v i = univ ∧
      LocallyFinite v ∧ ∀ a, v a ⊆ ball a (1 / (n + 1)) := fun n =>
    precise_refinement _ (fun _ => isOpen_ball)
      (iUnion_eq_univ_iff.2 fun m => ⟨m, mem_ball_self (by positivity)⟩)
  choose B hBo hBc hBl hBs using hB
  -- `O n c`: the points with an open neighbourhood `U` such that `U ×ˢ B n c` misses `F`
  let O : ℕ → M → Set X := fun n c => {x | ∃ U, IsOpen U ∧ x ∈ U ∧ U ×ˢ B n c ⊆ Fᶜ}
  have hOo (n : ℕ) (c : M) : IsOpen (O n c) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, hU, hxU, hUF⟩
    exact ⟨U, fun y hy => ⟨U, hU, hy, hUF⟩, hU, hxU⟩
  -- `p ∉ F` iff `p` lies in some box `O n c ×ˢ B n c`
  have hkey (p : X × M) : p ∉ F ↔ ∃ n c, p.1 ∈ O n c ∧ p.2 ∈ B n c := by
    constructor
    · intro hp
      obtain ⟨U, V, hU, hV, hxU, hmV, hUV⟩ := isOpen_prod_iff.1 hF.isOpen_compl p.1 p.2 hp
      obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV p.2 hmV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨c, hc⟩ := mem_iUnion.1 ((hBc n).symm ▸ mem_univ p.2 : p.2 ∈ ⋃ c, B n c)
      refine ⟨n, c, ⟨U, hU, hxU, fun q hq => hUV ⟨hq.1, hεV ?_⟩⟩, hc⟩
      have h1 : dist q.2 c < 1 / (n + 1) := hBs n c hq.2
      have h2 : dist p.2 c < 1 / (n + 1) := hBs n c hc
      rw [mem_ball]
      calc dist q.2 p.2 ≤ dist q.2 c + dist p.2 c := dist_triangle_right _ _ _
        _ < ε := by linarith
    · rintro ⟨n, c, ⟨U, -, hxU, hUF⟩, hm⟩
      exact hUF ⟨hxU, hm⟩
  have hX := (perfectlyNormalSpace_iff_forall_isClosed_preimage_zero (X := X)).1 inferInstance
  have hM := (perfectlyNormalSpace_iff_forall_isClosed_preimage_zero (X := M)).1 inferInstance
  choose φ hφ0 hφr using fun n c => hX _ (hOo n c).isClosed_compl
  choose ψ hψ0 hψr using fun n c => hM _ (hBo n c).isClosed_compl
  have hφpos (n : ℕ) (c : M) (x : X) : 0 < φ n c x ↔ x ∈ O n c := by
    have h : x ∉ O n c ↔ φ n c x = 0 := by
      rw [← mem_compl_iff, hφ0 n c]; rfl
    rw [(hφr n c x).1.lt_iff_ne', ne_eq, ← h, not_not]
  have hψpos (n : ℕ) (c : M) (m : M) : 0 < ψ n c m ↔ m ∈ B n c := by
    have h : m ∉ B n c ↔ ψ n c m = 0 := by
      rw [← mem_compl_iff, hψ0 n c]; rfl
    rw [(hψr n c m).1.lt_iff_ne', ne_eq, ← h, not_not]
  -- the terms `t n c (x, m) = φ n c x * ψ n c m`
  let t : ℕ → M → X × M → ℝ := fun n c p => φ n c p.1 * ψ n c p.2
  have ht0 (n : ℕ) (c : M) (p : X × M) : 0 ≤ t n c p :=
    mul_nonneg (hφr n c p.1).1 (hψr n c p.2).1
  have htpos (n : ℕ) (c : M) (p : X × M) : 0 < t n c p ↔ p.1 ∈ O n c ∧ p.2 ∈ B n c := by
    rw [← hφpos, ← hψpos]
    refine ⟨fun h => ?_, fun h => mul_pos h.1 h.2⟩
    have h1 := (hφr n c p.1).1
    have h2 := (hψr n c p.2).1
    exact ⟨lt_of_le_of_ne h1 fun e => by simp [t, ← e] at h,
      lt_of_le_of_ne h2 fun e => by simp [t, ← e] at h⟩
  have htlf (n : ℕ) : LocallyFinite fun c => support (t n c) := by
    refine ((hBl n).preimage_continuous continuous_snd).subset fun c p hp => ?_
    by_contra hm
    exact hp (by simp only [t]; rw [((hψ0 n c).subset hm : ψ n c p.2 = 0), mul_zero])
  let g : ℕ → C(X × M, ℝ) := fun n =>
    { toFun p := ∑ᶠ c, t n c p
      continuous_toFun := continuous_finsum (fun c => by fun_prop) (htlf n) }
  have hg0 (n : ℕ) (p : X × M) : 0 ≤ g n p := finsum_nonneg fun c => ht0 n c p
  obtain ⟨Φ, hΦr, hΦ0⟩ := exists_continuous_zero_iff_forall g hg0
  refine ⟨Φ, ?_, hΦr⟩
  ext p
  rw [mem_preimage, mem_singleton_iff, hΦ0, ← not_iff_not, hkey]
  constructor
  · rintro ⟨n, c, hc⟩ h
    have hfin : (support fun c => t n c p).Finite := (htlf n).point_finite p
    have : t n c p ≤ g n p := single_le_finsum c hfin fun j => ht0 n j p
    linarith [h n, (htpos n c p).2 hc]
  · intro h
    by_contra hne
    apply h
    intro n
    change ∑ᶠ c, t n c p = 0
    have : ∀ c, t n c p = 0 := fun c =>
      le_antisymm (not_lt.1 fun hlt => hne ⟨n, c, (htpos n c p).1 hlt⟩) (ht0 n c p)
    simp [this]

/-- Every perfectly normal space is a test space for Morita's conjecture M(b): its product with
every metrizable space is normal. -/
theorem normalSpace_prod_of_perfectlyNormal_of_metrizable (Y M : Type*) [TopologicalSpace Y]
    [TopologicalSpace M] [PerfectlyNormalSpace Y] [MetrizableSpace M] : NormalSpace (Y × M) :=
  (perfectlyNormalSpace_prod_of_metrizable Y M).toNormalSpace

/-- The hypothesis of Morita's conjecture M(b) gives normality of `X × Y` for every perfectly
normal `T₁` space `Y`. -/
theorem normalSpace_prod_perfectlyNormal_of_moritaB_hyp {X : Type} [TopologicalSpace X]
    (hX : ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
      NormalSpace (X × Y))
    (Y : Type) [TopologicalSpace Y] [PerfectlyNormalSpace Y] [T1Space Y] :
    NormalSpace (X × Y) :=
  hX Y inferInstance inferInstance fun M _ _ =>
    normalSpace_prod_of_perfectlyNormal_of_metrizable Y M

end TopologyByExample.Morita
