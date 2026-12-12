/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.MillerBiconnectedSet
public import LeanPool.TopologyByExample.Theorems.UniformConeTransfers
public import LeanPool.TopologyByExample.Theorems.BiconnectedStrong
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.SeparationVariants
public import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD

/-!
# Strong biconnectedness of Miller's set and the Miller cone blow-up functor

This file proves that under the continuum hypothesis, any two nondegenerate preconnected subsets
of `MillerBiconnectedSet` have infinite intersection, and uses this to construct a general functor
`MillerConeBlowUp hCH D` for any nonempty separable topological space `D`.

Given a fixed point `p ∈ MillerBiconnectedSet` and a countable dense sequence `q : ℕ → D`, we
define a continuous oscillating curve `oscCurve q : ℝ → UniformCone D` on `(0, ∞)` that travels
up and down the single cone ray over `q (visitIdx k)` on each interval `(1 / (k + 2), 1 / (k + 1)]`,
visiting every `q m` at height `1` infinitely often near `0`. Setting
`graphMap x = oscCurve q (dist x p)` on `M \ {p}`, the space `MillerConeBlowUp hCH D` is the
subspace of `MillerBiconnectedSet × UniformCone D` consisting of the graph of `graphMap` together
with `{p} × UniformCone.base '' univ`.

## Main results

* `TopologyByExample.MillerBiconnectedSet.infinite_inter_of_isPreconnected`:
  under CH, any two nondegenerate preconnected subsets of `MillerBiconnectedSet` have infinite
  intersection.
* `TopologyByExample.MillerConeBlowUp.isClosedEmbedding_fibre`:
  `D` embeds as a closed subspace of `MillerConeBlowUp hCH D`.
* `TopologyByExample.MillerConeBlowUp.isOpenEmbedding_graph`:
  `{x : MillerBiconnectedSet // x ≠ basePt hCH}` embeds as a dense open subspace.
* `TopologyByExample.MillerConeBlowUp.biconnectedSpace`,
  `TopologyByExample.MillerConeBlowUp.not_hasDispersionPoint`,
  `TopologyByExample.MillerConeBlowUp.not_stronglyConnectedSpace`:
  whenever `D` is nonempty, separable, and totally disconnected, `MillerConeBlowUp hCH D` is
  connected, biconnected, dispersion-free, and not strongly connected.
* Preservation of `T0Space`, `T1Space`, `T2Space`, `T25Space`, `FunctionallyHausdorffSpace`,
  `RegularSpace`, `CompletelyRegularSpace`, `NormalSpace`, and `CompletelyNormalSpace` from `D`.
* Reflection of closed-hereditary and hereditary failures from `D`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample

/-! ### Strong biconnectedness of `MillerBiconnectedSet` -/

namespace MillerBiconnectedSet

/-- Removing a single point from a nontrivial `T₁` widely connected space leaves a widely
connected space. -/
theorem widelyConnectedSpace_compl_singleton {X : Type*} [TopologicalSpace X] [T1Space X]
    [WidelyConnectedSpace X] (p : X) : WidelyConnectedSpace ({p}ᶜ : Set X) where
  isPreconnected_univ :=
    (isPreconnected_iff_preconnectedSpace.mp
      (WidelyConnectedSpace.isPreconnected_puncture p)).isPreconnected_univ
  dense_of_preconnected S hS hSn := by
    apply IsInducing.subtypeVal.dense_iff.mpr
    have hnon : ¬(Subtype.val '' S : Set X).Subsingleton := by
      intro hsub
      apply hSn
      intro x hx y hy
      exact Subtype.ext (hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
    have hd := WidelyConnectedSpace.dense_of_preconnected (Subtype.val '' S)
      (hS.image Subtype.val continuous_subtype_val.continuousOn) hnon
    intro x
    exact hd x.val

/-- No singleton in `MillerPlane.carrier` is open. -/
private theorem not_isOpen_singleton_carrier (p : MillerPlane.carrier) :
    ¬IsOpen ({p} : Set MillerPlane.carrier) := by
  intro ho
  have hclop : IsClopen ({p} : Set MillerPlane.carrier) := ⟨isClosed_singleton, ho⟩
  have huniv : ({p} : Set MillerPlane.carrier) = Set.univ := hclop.eq_univ (singleton_nonempty p)
  let a : MillerPlane.carrier := MillerPlane.verticalPoint ⟨0, zero_mem_cantorSet⟩ ⟨-1, by norm_num⟩
  let b : MillerPlane.carrier := MillerPlane.verticalPoint ⟨0, zero_mem_cantorSet⟩ ⟨1, by norm_num⟩
  have ha : a = p := mem_singleton_iff.mp (huniv.symm ▸ mem_univ a)
  have hb : b = p := mem_singleton_iff.mp (huniv.symm ▸ mem_univ b)
  have h2 : a.val.2 = b.val.2 := congrArg (fun q : MillerPlane.carrier ↦ q.val.2) (ha.trans hb.symm)
  change (-1 : ℝ) = 1 at h2
  norm_num at h2

/-- Deleting a finite set from a locally dense trace subset in a strip preserves local density. -/
private theorem isLocallyDenseInStrip_sdiff_finite {δ F : Set MillerPlane.carrier}
    (hδ : MillerCH.IsLocallyDenseInStrip δ) (hF : F.Finite) :
    MillerCH.IsLocallyDenseInStrip (δ \ F) := by
  obtain ⟨x, l, r, c, d, hl, hr, hc, hcd, hd, hdense⟩ := hδ
  refine ⟨x, l, r, c, d, hl, hr, hc, hcd, hd, fun p hp ↦ ?_⟩
  let W : Set MillerPlane.carrier :=
    (Subtype.val : MillerPlane.carrier → ℝ × ℝ) ⁻¹' (Ioo l r ×ˢ Ioo c d)
  have hWo : IsOpen W := (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_subtype_val
  rw [mem_closure_iff]
  intro U hUo hpU
  have hUW : IsOpen (U ∩ W) := hUo.inter hWo
  have hpUW : p ∈ U ∩ W := ⟨hpU, hp⟩
  have hdiff_ne : ((U ∩ W) \ F).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsubF : U ∩ W ⊆ F := sdiff_eq_empty.mp hempty
    have hfin : ((U ∩ W) \ {p}).Finite := (hF.subset hsubF).subset sdiff_subset
    have hopen_sing : IsOpen ({p} : Set MillerPlane.carrier) := by
      have heq : ({p} : Set MillerPlane.carrier) = (U ∩ W) \ ((U ∩ W) \ {p}) := by
        ext q
        simp only [mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
        constructor
        · rintro rfl; exact ⟨hpUW, fun _ ↦ rfl⟩
        · rintro ⟨hq, hqp⟩; exact hqp hq
      rw [heq]
      exact hUW.sdiff hfin.isClosed
    exact not_isOpen_singleton_carrier p hopen_sing
  obtain ⟨q, hqUW, hqF⟩ := hdiff_ne
  have hopen_avoid : IsOpen ((U ∩ W) \ F) := hUW.sdiff hF.isClosed
  have hqcl : q ∈ closure δ := hdense q hqUW.2
  obtain ⟨z, ⟨⟨hzU, _⟩, hzF⟩, hzδ⟩ := mem_closure_iff.mp hqcl ((U ∩ W) \ F) hopen_avoid ⟨hqUW, hqF⟩
  exact ⟨z, hzU, hzδ, hzF⟩

/-- Under CH, any two nondegenerate preconnected subsets of `MillerBiconnectedSet` have infinite
intersection. -/
theorem infinite_inter_of_isPreconnected (hCH : continuum.{0} = aleph 1)
    {S T : Set MillerBiconnectedSet}
    (hS : IsPreconnected S) (hSn : ¬S.Subsingleton)
    (hT : IsPreconnected T) (hTn : ¬T.Subsingleton) :
    (S ∩ T).Infinite := by
  intro hfin
  set enumSep := (MillerCH.exists_separator_enumeration hCH).choose
  have hSep : Function.Surjective enumSep :=
    (MillerCH.exists_separator_enumeration hCH).choose_spec
  set enumTrace := (MillerCH.exists_trace_enumeration hCH).choose
  have hTrace : Function.Surjective enumTrace :=
    (MillerCH.exists_trace_enumeration hCH).choose_spec
  have hEq : millerBiconnectedSet = MillerCH.millerSetOf enumSep enumTrace :=
    millerBiconnectedSet_eq hCH
  let e : MillerBiconnectedSet ≃ₜ MillerCH.millerSetOf enumSep enumTrace :=
    Homeomorph.setCongr hEq
  let S' : Set (MillerCH.millerSetOf enumSep enumTrace) := e '' S
  let T' : Set (MillerCH.millerSetOf enumSep enumTrace) := e '' T
  have hS' : IsPreconnected S' := hS.image e e.continuous.continuousOn
  have hT' : IsPreconnected T' := hT.image e e.continuous.continuousOn
  have hS'n : ¬S'.Subsingleton := fun hsub ↦ hSn fun x hx y hy ↦
    e.injective (hsub (mem_image_of_mem e hx) (mem_image_of_mem e hy))
  have hT'n : ¬T'.Subsingleton := fun hsub ↦ hTn fun x hx y hy ↦
    e.injective (hsub (mem_image_of_mem e hx) (mem_image_of_mem e hy))
  have hfin' : (S' ∩ T').Finite := by
    have : S' ∩ T' = e '' (S ∩ T) := (image_inter e.injective).symm
    rw [this]
    exact hfin.image e
  have hMd : Dense (MillerCH.millerSetOf enumSep enumTrace) :=
    MillerCH.dense_millerSetOf enumSep enumTrace
  have hMc : IsPreconnected (MillerCH.millerSetOf enumSep enumTrace) :=
    MillerCH.isPreconnected_millerSetOf enumSep enumTrace hSep
  have hMcomp : ∀ q : MillerPlane.carrier,
      (MillerCH.millerSetOf enumSep enumTrace ∩ composant q).Countable :=
    MillerCH.countable_composant_inter_millerSetOf enumSep enumTrace
  let _ : WidelyConnectedSpace (MillerCH.millerSetOf enumSep enumTrace) :=
    widelyConnectedSpace_of_countable_composant_intersections hMc hMcomp
  have hS'd : Dense S' := WidelyConnectedSpace.dense_of_preconnected S' hS' hS'n
  have hT'd : Dense T' := WidelyConnectedSpace.dense_of_preconnected T' hT' hT'n
  let F : Set MillerPlane.carrier := Subtype.val '' (S' ∩ T')
  have hFfin : F.Finite := hfin'.image Subtype.val
  let D₁ : Set MillerPlane.carrier :=
    {p : MillerPlane.carrier | ∃ hp : p ∈ MillerCH.seed,
      (⟨p, Or.inl hp⟩ : MillerCH.millerSetOf enumSep enumTrace) ∈ S' \ T'}
  have hD₁ : D₁ ⊆ MillerCH.seed := fun _ ⟨hp, _⟩ ↦ hp
  rcases MillerCH.exists_locallyDense_of_seed_partition D₁ hD₁ with hloc₁ | hloc₂
  · obtain ⟨a, ha⟩ := hTrace ⟨D₁, hD₁, hloc₁⟩
    let B : Set (MillerCH.millerSetOf enumSep enumTrace) :=
      (Subtype.val : MillerCH.millerSetOf enumSep enumTrace → MillerPlane.carrier) ⁻¹'
        ((Subtype.val : MillerPlane.carrier → ℝ × ℝ) ⁻¹'
          (MillerCH.stages enumSep enumTrace a).curve.curve)
    have hBsep : MillerTheory.SeparatingSet B :=
      (MillerCH.stages enumSep enumTrace a).curve.separating_carrier.preimage_subtype hMd
    obtain ⟨z, hzB, hzT'⟩ := hBsep.inter_nonempty hT' hT'd
    have hzD₁ : z.val ∈ D₁ := by
      have h := MillerCH.mem_trace_of_mem_curve enumSep enumTrace a z.property hzB
      rwa [ha] at h
    obtain ⟨hpS, hpST⟩ := hzD₁
    have heq : (⟨z.val, Or.inl hpS⟩ : MillerCH.millerSetOf enumSep enumTrace) = z := Subtype.ext rfl
    rw [heq] at hpST
    exact hpST.2 hzT'
  · have hloc₂' : MillerCH.IsLocallyDenseInStrip ((MillerCH.seed \ D₁) \ F) :=
      isLocallyDenseInStrip_sdiff_finite hloc₂ hFfin
    obtain ⟨a, ha⟩ := hTrace ⟨(MillerCH.seed \ D₁) \ F, sdiff_subset.trans sdiff_subset, hloc₂'⟩
    let B : Set (MillerCH.millerSetOf enumSep enumTrace) :=
      (Subtype.val : MillerCH.millerSetOf enumSep enumTrace → MillerPlane.carrier) ⁻¹'
        ((Subtype.val : MillerPlane.carrier → ℝ × ℝ) ⁻¹'
          (MillerCH.stages enumSep enumTrace a).curve.curve)
    have hBsep : MillerTheory.SeparatingSet B :=
      (MillerCH.stages enumSep enumTrace a).curve.separating_carrier.preimage_subtype hMd
    obtain ⟨z, hzB, hzS'⟩ := hBsep.inter_nonempty hS' hS'd
    have hzD₂ : z.val ∈ (MillerCH.seed \ D₁) \ F := by
      have h := MillerCH.mem_trace_of_mem_curve enumSep enumTrace a z.property hzB
      rwa [ha] at h
    by_cases hzT' : z ∈ T'
    · exact hzD₂.2 ⟨z, ⟨hzS', hzT'⟩, rfl⟩
    · refine hzD₂.1.2 ⟨hzD₂.1.1, ?_⟩
      have heq : (⟨z.val, Or.inl hzD₂.1.1⟩ : MillerCH.millerSetOf enumSep enumTrace) = z :=
        Subtype.ext rfl
      rw [heq]
      exact ⟨hzS', hzT'⟩

/-- Under CH, `MillerBiconnectedSet` is infinite. -/
theorem infinite (hCH : continuum.{0} = aleph 1) : Infinite MillerBiconnectedSet := by
  let _ : Nontrivial MillerBiconnectedSet := nontrivial hCH
  let _ : PreconnectedSpace MillerBiconnectedSet :=
    (connectedSpace hCH).toPreconnectedSpace
  have h := infinite_inter_of_isPreconnected hCH isPreconnected_univ
    (fun hsub ↦ not_subsingleton MillerBiconnectedSet
      ⟨fun x y ↦ hsub (mem_univ x) (mem_univ y)⟩)
    isPreconnected_univ
    (fun hsub ↦ not_subsingleton MillerBiconnectedSet
      ⟨fun x y ↦ hsub (mem_univ x) (mem_univ y)⟩)
  rw [inter_self] at h
  exact Set.infinite_univ_iff.mp h

/-- Under CH, removing two points from `MillerBiconnectedSet` leaves a preconnected subset. -/
theorem isPreconnected_compl_pair (hCH : continuum.{0} = aleph 1)
    (p q : MillerBiconnectedSet) :
    IsPreconnected ({p, q}ᶜ : Set MillerBiconnectedSet) := by
  let _ : WidelyConnectedSpace MillerBiconnectedSet := widelyConnectedSpace hCH
  by_cases hpq : q = p
  · subst hpq
    simpa only [pair_eq_singleton] using WidelyConnectedSpace.isPreconnected_puncture q
  · let _ : WidelyConnectedSpace ({p}ᶜ : Set MillerBiconnectedSet) :=
      widelyConnectedSpace_compl_singleton p
    let q' : ({p}ᶜ : Set MillerBiconnectedSet) := ⟨q, hpq⟩
    have hpc : IsPreconnected ({q'}ᶜ : Set ({p}ᶜ : Set MillerBiconnectedSet)) :=
      WidelyConnectedSpace.isPreconnected_puncture q'
    have himg : Subtype.val '' ({q'}ᶜ : Set ({p}ᶜ : Set MillerBiconnectedSet)) =
        ({p, q}ᶜ : Set MillerBiconnectedSet) := by
      ext x
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff, not_or]
      constructor
      · rintro ⟨⟨y, hyp⟩, hyq, rfl⟩
        exact ⟨hyp, fun h ↦ hyq (Subtype.ext h)⟩
      · rintro ⟨hxp, hxq⟩
        exact ⟨⟨x, hxp⟩, fun h ↦ hxq (congrArg Subtype.val h), rfl⟩
    rw [← himg]
    exact hpc.image Subtype.val continuous_subtype_val.continuousOn

end MillerBiconnectedSet

/-! ### Oscillating curve into `UniformCone D` -/

namespace MillerConeBlowUp

/-- A fixed enumeration of `ℕ` hitting every natural number infinitely often. -/
def visitIdx (k : ℕ) : ℕ := (Nat.unpair k).1

/-- Every natural number appears in `visitIdx` at arbitrarily large indices. -/
theorem exists_visitIdx_ge (m N : ℕ) : ∃ k ≥ N, visitIdx k = m :=
  ⟨Nat.pair m N, Nat.right_le_pair m N, by simp [visitIdx, Nat.unpair_pair]⟩

/-- Left endpoint `1 / (k + 2)` of the `k`-th oscillation interval. -/
def leftEnd (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

/-- Right endpoint `1 / (k + 1)` of the `k`-th oscillation interval. -/
def rightEnd (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem leftEnd_pos (k : ℕ) : 0 < leftEnd k := by unfold leftEnd; positivity
theorem rightEnd_pos (k : ℕ) : 0 < rightEnd k := by unfold rightEnd; positivity

theorem leftEnd_lt_rightEnd (k : ℕ) : leftEnd k < rightEnd k := by
  unfold leftEnd rightEnd
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem leftEnd_eq_rightEnd_succ (k : ℕ) : leftEnd k = rightEnd (k + 1) := by
  unfold leftEnd rightEnd; push_cast; ring

theorem rightEnd_zero : rightEnd 0 = 1 := by unfold rightEnd; norm_num

/-- Midpoint of the `k`-th oscillation interval. -/
def midPt (k : ℕ) : ℝ := (leftEnd k + rightEnd k) / 2

theorem leftEnd_lt_midPt (k : ℕ) : leftEnd k < midPt k := by
  unfold midPt; linarith [leftEnd_lt_rightEnd k]

theorem midPt_lt_rightEnd (k : ℕ) : midPt k < rightEnd k := by
  unfold midPt; linarith [leftEnd_lt_rightEnd k]

theorem midPt_pos (k : ℕ) : 0 < midPt k := (leftEnd_pos k).trans (leftEnd_lt_midPt k)

theorem midPt_lt_one (k : ℕ) : midPt k < 1 := by
  have h1 : rightEnd k ≤ 1 := by
    unfold rightEnd
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  linarith [midPt_lt_rightEnd k]

/-- The index `k : ℕ` such that `leftEnd k < t ≤ rightEnd k` for `t ∈ (0, 1]`. -/
def slotOf (t : ℝ) : ℕ := Nat.floor (1 / t) - 1

theorem mem_Ioc_of_slotOf {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    leftEnd (slotOf t) < t ∧ t ≤ rightEnd (slotOf t) := by
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hfl_ge : 1 ≤ Nat.floor (1 / t) := Nat.le_floor (by simpa using h1t)
  have hcast : ((slotOf t : ℕ) : ℝ) + 1 = (Nat.floor (1 / t) : ℝ) := by
    unfold slotOf
    rw [Nat.cast_sub hfl_ge]
    push_cast
    ring
  have hcast2 : ((slotOf t : ℕ) : ℝ) + 2 = (Nat.floor (1 / t) : ℝ) + 1 := by linarith
  have hle : (Nat.floor (1 / t) : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hlt : 1 / t < (Nat.floor (1 / t) : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
  constructor
  · unfold leftEnd
    rw [hcast2, div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ ht0).mp hlt
    linarith
  · unfold rightEnd
    rw [hcast, le_div_iff₀ (by positivity)]
    have hmul := (le_div_iff₀ ht0).mp hle
    linarith

theorem slotOf_eq_of_mem_Ioc {k : ℕ} {t : ℝ} (hlo : leftEnd k < t) (hhi : t ≤ rightEnd k) :
    slotOf t = k := by
  have ht0 : 0 < t := (leftEnd_pos k).trans hlo
  have hge : ((k : ℝ) + 1) ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    unfold rightEnd at hhi
    have := (le_div_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mp hhi
    linarith
  have hlt : 1 / t < ((k : ℝ) + 1) + 1 := by
    rw [div_lt_iff₀ ht0]
    unfold leftEnd at hlo
    have := (div_lt_iff₀ (show (0 : ℝ) < (k : ℝ) + 2 by positivity)).mp hlo
    linarith
  have hfl : Nat.floor (1 / t) = k + 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    exact ⟨hge, hlt⟩
  unfold slotOf
  omega

/-- Piecewise linear tent height on `[leftEnd k, rightEnd k]`, peaking at `1` at `midPt k` and
vanishing at both endpoints. -/
def tent (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |2 * ((t - leftEnd k) / (rightEnd k - leftEnd k)) - 1|)

theorem continuous_tent (k : ℕ) : Continuous (tent k) := by
  unfold tent
  fun_prop

theorem tent_nonneg (k : ℕ) (t : ℝ) : 0 ≤ tent k t := le_max_left _ _

theorem tent_le_one (k : ℕ) (t : ℝ) : tent k t ≤ 1 := by
  unfold tent
  exact max_le zero_le_one
    (by linarith [abs_nonneg (2 * ((t - leftEnd k) / (rightEnd k - leftEnd k)) - 1)])

theorem tent_leftEnd (k : ℕ) : tent k (leftEnd k) = 0 := by
  unfold tent
  simp

theorem tent_rightEnd (k : ℕ) : tent k (rightEnd k) = 0 := by
  unfold tent
  have hne : rightEnd k - leftEnd k ≠ 0 := sub_ne_zero.mpr (leftEnd_lt_rightEnd k).ne'
  rw [div_self hne]
  norm_num

theorem tent_midPt (k : ℕ) : tent k (midPt k) = 1 := by
  unfold tent midPt
  have hpos : 0 < rightEnd k - leftEnd k := sub_pos.mpr (leftEnd_lt_rightEnd k)
  have hratio : ((leftEnd k + rightEnd k) / 2 - leftEnd k) / (rightEnd k - leftEnd k) = 1 / 2 := by
    field_simp [hpos.ne']
    ring
  rw [hratio]
  norm_num

/-- Embedding a single ray `{d} × [0, 1]` continuously into `UniformCone D`. -/
def rayMap {D : Type*} (d : D) (r : ℝ) : UniformCone D :=
  if hr : 0 < r then
    UniformCone.of (d, ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _⟩)
  else UniformCone.apex

theorem height_rayMap {D : Type*} (d : D) (r : ℝ) :
    UniformCone.height (rayMap d r) = if 0 < r then min r 1 else 0 := by
  unfold rayMap
  split_ifs <;> rfl

theorem height_rayMap_le {D : Type*} (d : D) {r : ℝ} (hr : 0 ≤ r) :
    UniformCone.height (rayMap d r) ≤ r := by
  rw [height_rayMap]
  split_ifs
  · exact min_le_left _ _
  · exact hr

theorem rayMap_one {D : Type*} (d : D) : rayMap d 1 = UniformCone.base d := by
  unfold rayMap UniformCone.base
  simp

theorem rayMap_zero {D : Type*} (d : D) : rayMap d 0 = UniformCone.apex := by
  unfold rayMap
  simp

theorem continuous_rayMap {D : Type*} [TopologicalSpace D] (d : D) :
    Continuous (rayMap d) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : 0 < r
  · let f : Ioi (0 : ℝ) → UniformCone D := fun s ↦
      UniformCone.of (d, ⟨min s.val 1, lt_min s.property zero_lt_one, min_le_right _ _⟩)
    have hf : Continuous f :=
      UniformCone.continuous_of.comp
        (continuous_const.prodMk
          ((continuous_subtype_val.min continuous_const).subtype_mk _))
    have hcontOn : ContinuousOn (rayMap d) (Ioi 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Ioi (0 : ℝ)).domRestrict (rayMap d) = f := by
        funext s
        change rayMap d s.val = f s
        have hs0 : 0 < s.val := s.property
        unfold rayMap f
        rw [dite_eq_left hs0]
      rw [heq]
      exact hf
    exact hcontOn.continuousAt (isOpen_Ioi.mem_nhds hr)
  · rw [ContinuousAt, rayMap, dite_eq_right hr, tendsto_nhds]
    intro U hUo haU
    obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
    have hlt : r < ε := lt_of_le_of_lt (le_of_not_gt hr) hε
    refine Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦ hstrip ?_
    change UniformCone.height (rayMap d s) < ε
    rw [height_rayMap]
    split_ifs with hs0
    · exact lt_of_le_of_lt (min_le_left _ _) hs
    · exact hε

/-- The oscillating curve `ℝ → UniformCone D` visiting every point of `q` at height `1`
infinitely often near `0`. -/
def oscCurve {D : Type*} (q : ℕ → D) (t : ℝ) : UniformCone D :=
  if 0 < t ∧ t < 1 then
    rayMap (q (visitIdx (slotOf t))) (tent (slotOf t) t)
  else UniformCone.apex

theorem oscCurve_midPt {D : Type*} (q : ℕ → D) (k : ℕ) :
    oscCurve q (midPt k) = UniformCone.base (q (visitIdx k)) := by
  have hpos : 0 < midPt k := midPt_pos k
  have hlt1 : midPt k < 1 := midPt_lt_one k
  have hslot : slotOf (midPt k) = k :=
    slotOf_eq_of_mem_Ioc (leftEnd_lt_midPt k) (midPt_lt_rightEnd k).le
  simp [oscCurve, hpos, hlt1, hslot, tent_midPt, rayMap_one]

theorem oscCurve_eq_rayMap_of_mem_Ioo {D : Type*} (q : ℕ → D) {k : ℕ} {t : ℝ}
    (hlo : leftEnd k < t) (hhi : t < rightEnd k) :
    oscCurve q t = rayMap (q (visitIdx k)) (tent k t) := by
  have hpos : 0 < t := (leftEnd_pos k).trans hlo
  have hlt1 : t < 1 := by
    have h1 : rightEnd k ≤ 1 := by
      unfold rightEnd
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hslot : slotOf t = k := slotOf_eq_of_mem_Ioc hlo hhi.le
  simp [oscCurve, hpos, hlt1, hslot]

theorem oscCurve_eq_apex_of_rightEnd {D : Type*} (q : ℕ → D) (k : ℕ) :
    oscCurve q (rightEnd k) = UniformCone.apex := by
  by_cases hk : k = 0
  · subst hk
    simp [oscCurve, rightEnd_zero]
  · have hpos : 0 < rightEnd k := rightEnd_pos k
    have hlt1 : rightEnd k < 1 := by
      unfold rightEnd
      have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by
        have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast Nat.lt_succ_of_le this
      exact (div_lt_one (by positivity)).mpr hk1
    have hslot : slotOf (rightEnd k) = k :=
      slotOf_eq_of_mem_Ioc (leftEnd_lt_rightEnd k) le_rfl
    simp [oscCurve, hpos, hlt1, hslot, tent_rightEnd, rayMap_zero]

theorem height_oscCurve_eq_zero_of_ge_one {D : Type*} (q : ℕ → D) {t : ℝ} (ht : 1 ≤ t) :
    UniformCone.height (oscCurve q t) = 0 := by
  have hnot : ¬(0 < t ∧ t < 1) := fun h ↦ not_lt.mpr ht h.2
  simp [oscCurve, hnot]

/-- `oscCurve q` is continuous at every strictly positive real number. -/
theorem continuousAt_oscCurve {D : Type*} [TopologicalSpace D] (q : ℕ → D)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (oscCurve q) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · set k := slotOf t
    have hIoc := mem_Ioc_of_slotOf ht ht1.le
    rcases lt_or_eq_of_le hIoc.2 with hlt | heq
    · have hev : oscCurve q =ᶠ[𝓝 t] fun s ↦ rayMap (q (visitIdx k)) (tent k s) := by
        refine Filter.mem_of_superset (Ioo_mem_nhds hIoc.1 hlt) fun s hs ↦ ?_
        exact oscCurve_eq_rayMap_of_mem_Ioo q hs.1 hs.2
      exact (((continuous_rayMap (q (visitIdx k))).comp (continuous_tent k)).continuousAt).congr
        hev.symm
    · have heq' : t = rightEnd k := heq
      have hk_ne : k ≠ 0 := by
        intro hk0
        have : t = 1 := by simpa [hk0, rightEnd_zero] using heq'
        linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have ht_eq : t = rightEnd (m + 1) := by simpa [hm] using heq'
      rw [ContinuousAt, ht_eq, oscCurve_eq_apex_of_rightEnd, tendsto_nhds]
      intro U hUo haU
      obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
      have h1 : {s : ℝ | tent (m + 1) s < ε} ∈ 𝓝 (rightEnd (m + 1)) :=
        (isOpen_lt (continuous_tent (m + 1)) continuous_const).mem_nhds
          (by simp [tent_rightEnd, hε])
      have h2 : {s : ℝ | tent m s < ε} ∈ 𝓝 (rightEnd (m + 1)) :=
        (isOpen_lt (continuous_tent m) continuous_const).mem_nhds
          (by change tent m (rightEnd (m + 1)) < ε
              rw [← leftEnd_eq_rightEnd_succ, tent_leftEnd]
              exact hε)
      have h3 : Ioo (leftEnd (m + 1)) (rightEnd m) ∈ 𝓝 (rightEnd (m + 1)) :=
        Ioo_mem_nhds (leftEnd_lt_rightEnd (m + 1))
          (by rw [← leftEnd_eq_rightEnd_succ]; exact leftEnd_lt_rightEnd m)
      refine Filter.mem_of_superset (inter_mem (inter_mem h1 h2) h3) fun s ⟨⟨hs1, hs2⟩, hs3⟩ ↦
        hstrip ?_
      change UniformCone.height (oscCurve q s) < ε
      by_cases hs_mid : s ≤ rightEnd (m + 1)
      · have hslot : slotOf s = m + 1 := slotOf_eq_of_mem_Ioc hs3.1 hs_mid
        have hs0 : 0 < s := (leftEnd_pos (m + 1)).trans hs3.1
        have hs_lt1 : s < 1 := by
          have : rightEnd m ≤ 1 := by
            unfold rightEnd; exact div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [hs3.2]
        rw [oscCurve, ite_eq_left ⟨hs0, hs_lt1⟩, hslot]
        exact (height_rayMap_le _ (tent_nonneg (m + 1) s)).trans_lt hs1
      · push Not at hs_mid
        have hlo : leftEnd m < s := by rwa [leftEnd_eq_rightEnd_succ]
        have hslot : slotOf s = m := slotOf_eq_of_mem_Ioc hlo hs3.2.le
        have hs0 : 0 < s := (leftEnd_pos m).trans hlo
        have hs_lt1 : s < 1 := by
          have : rightEnd m ≤ 1 := by
            unfold rightEnd; exact div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [hs3.2]
        rw [oscCurve, ite_eq_left ⟨hs0, hs_lt1⟩, hslot]
        exact (height_rayMap_le _ (tent_nonneg m s)).trans_lt hs2
  · rw [ContinuousAt, ← rightEnd_zero, oscCurve_eq_apex_of_rightEnd, tendsto_nhds]
    intro U hUo haU
    obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds haU)
    have h1 : {s : ℝ | tent 0 s < ε} ∈ 𝓝 (rightEnd 0) :=
      (isOpen_lt (continuous_tent 0) continuous_const).mem_nhds (by simp [tent_rightEnd, hε])
    have h2 : Ioi (leftEnd 0) ∈ 𝓝 (rightEnd 0) := Ioi_mem_nhds (leftEnd_lt_rightEnd 0)
    refine Filter.mem_of_superset (inter_mem h1 h2) fun s ⟨hs1, hs2⟩ ↦ hstrip ?_
    change UniformCone.height (oscCurve q s) < ε
    by_cases hs_lt1 : s < 1
    · have hs0 : 0 < s := (leftEnd_pos 0).trans hs2
      have hslot : slotOf s = 0 :=
        slotOf_eq_of_mem_Ioc hs2 (by rw [rightEnd_zero]; exact hs_lt1.le)
      rw [oscCurve, ite_eq_left ⟨hs0, hs_lt1⟩, hslot]
      exact (height_rayMap_le _ (tent_nonneg 0 s)).trans_lt hs1
    · rw [height_oscCurve_eq_zero_of_ge_one q (le_of_not_gt hs_lt1)]
      exact hε
  · have hev : oscCurve q =ᶠ[𝓝 t] fun _ ↦ UniformCone.apex := by
      refine Filter.mem_of_superset (Ioi_mem_nhds ht1) fun s hs ↦ ?_
      have hnot : ¬(0 < s ∧ s < 1) := fun h ↦ not_lt.mpr (le_of_lt hs) h.2
      change oscCurve q s = UniformCone.apex
      unfold oscCurve
      rw [ite_eq_right hnot]
    exact continuousAt_const.congr hev.symm

/-! ### The `MillerConeBlowUp` space -/

/-- A fixed basepoint of `MillerBiconnectedSet` under CH. -/
def basePt (hCH : continuum.{0} = aleph 1) : MillerBiconnectedSet :=
  (MillerBiconnectedSet.nonempty hCH).some

/-- The graph map `MillerBiconnectedSet → UniformCone D` driven by `dist · (basePt hCH)`. -/
def graphMap (hCH : continuum.{0} = aleph 1) (D : Type*) [TopologicalSpace D]
    [Nonempty D] [SeparableSpace D] (x : MillerBiconnectedSet) : UniformCone D :=
  oscCurve (TopologicalSpace.denseSeq D) (dist x (basePt hCH))

/-- The underlying subset of `MillerBiconnectedSet × UniformCone D`. -/
def carrier (hCH : continuum.{0} = aleph 1) (D : Type*) [TopologicalSpace D]
    [Nonempty D] [SeparableSpace D] : Set (MillerBiconnectedSet × UniformCone D) :=
  { z | (z.1 ≠ basePt hCH ∧ z.2 = graphMap hCH D z.1) ∨
        (z.1 = basePt hCH ∧ ∃ d : D, z.2 = UniformCone.base d) }

end MillerConeBlowUp

/-- The Miller cone blow-up of a nonempty separable space `D` under CH. -/
abbrev MillerConeBlowUp (hCH : continuum.{0} = aleph 1) (D : Type*) [TopologicalSpace D]
    [Nonempty D] [SeparableSpace D] : Type _ :=
  ↥(MillerConeBlowUp.carrier hCH D)

namespace MillerConeBlowUp

variable {hCH : continuum.{0} = aleph 1} {D : Type*} [TopologicalSpace D]
  [Nonempty D] [SeparableSpace D]

/-- Inclusion of the fibre `D` over `basePt hCH`. -/
def fibre (d : D) : MillerConeBlowUp hCH D :=
  ⟨(basePt hCH, UniformCone.base d), Or.inr ⟨rfl, d, rfl⟩⟩

/-- Inclusion of the punctured Miller set `{x // x ≠ basePt hCH}` onto the graph part. -/
def graph (x : ({basePt hCH}ᶜ : Set MillerBiconnectedSet)) : MillerConeBlowUp hCH D :=
  ⟨(x.val, graphMap hCH D x.val), Or.inl ⟨x.property, rfl⟩⟩

/-- Continuous projection onto `MillerBiconnectedSet`. -/
def proj (z : MillerConeBlowUp hCH D) : MillerBiconnectedSet := z.val.1

theorem continuous_proj : Continuous (proj (hCH := hCH) (D := D)) :=
  continuous_fst.comp continuous_subtype_val

theorem fibre_injective : Function.Injective (fibre (hCH := hCH) (D := D)) := by
  intro d₁ d₂ h
  have h2 : UniformCone.base d₁ = UniformCone.base d₂ := congrArg (fun z ↦ z.val.2) h
  exact UniformCone.isEmbedding_base.injective h2

theorem graph_injective : Function.Injective (graph (hCH := hCH) (D := D)) := by
  intro x₁ x₂ h
  exact Subtype.ext (congrArg (fun z ↦ z.val.1) h)

theorem fibre_ne_graph (d : D) (x : ({basePt hCH}ᶜ : Set MillerBiconnectedSet)) :
    fibre (hCH := hCH) d ≠ graph (hCH := hCH) x := by
  intro h
  have h1 : basePt hCH = x.val := congrArg (fun z ↦ z.val.1) h
  exact x.property h1.symm

theorem mem_range_fibre_iff (z : MillerConeBlowUp hCH D) :
    z ∈ range (fibre (hCH := hCH) (D := D)) ↔ z.val.1 = basePt hCH := by
  constructor
  · rintro ⟨d, rfl⟩; rfl
  · intro h1
    rcases z.property with ⟨hne, _⟩ | ⟨_, d, hd⟩
    · exact (hne h1).elim
    · exact ⟨d, Subtype.ext (Prod.ext h1.symm hd.symm)⟩

theorem mem_range_graph_iff (z : MillerConeBlowUp hCH D) :
    z ∈ range (graph (hCH := hCH) (D := D)) ↔ z.val.1 ≠ basePt hCH := by
  constructor
  · rintro ⟨x, rfl⟩; exact x.property
  · intro hne
    rcases z.property with ⟨_, h2⟩ | ⟨heq, _⟩
    · exact ⟨⟨z.val.1, hne⟩, Subtype.ext (Prod.ext rfl h2.symm)⟩
    · exact (hne heq).elim

instance instNonempty : Nonempty (MillerConeBlowUp hCH D) :=
  ⟨fibre (Classical.arbitrary D)⟩

instance instNontrivial : Nontrivial (MillerConeBlowUp hCH D) := by
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  obtain ⟨x, hx⟩ := exists_ne (basePt hCH)
  exact ⟨⟨fibre (Classical.arbitrary D), graph ⟨x, hx⟩, fibre_ne_graph _ _⟩⟩

theorem not_subsingleton : ¬Subsingleton (MillerConeBlowUp hCH D) :=
  not_subsingleton_iff_nontrivial.2 inferInstance

/-- The fibre map `D → MillerConeBlowUp hCH D` is a closed embedding. -/
theorem isClosedEmbedding_fibre : IsClosedEmbedding (fibre (hCH := hCH) (D := D)) := by
  have hcomp : ((↑) : MillerConeBlowUp hCH D → MillerBiconnectedSet × UniformCone D) ∘ fibre =
      fun d ↦ (basePt hCH, UniformCone.base d) := rfl
  have hemb_amb : IsEmbedding (fun d : D ↦ (basePt hCH, UniformCone.base d)) :=
    (isEmbedding_prodMkRight (basePt hCH)).comp UniformCone.isEmbedding_base
  have hemb : IsEmbedding (fibre (hCH := hCH) (D := D)) :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp (hcomp ▸ hemb_amb)
  refine ⟨hemb, ?_⟩
  have hrange : range (fibre (hCH := hCH) (D := D)) = proj ⁻¹' {basePt hCH} := by
    ext z
    exact mem_range_fibre_iff z
  rw [hrange]
  exact isClosed_singleton.preimage continuous_proj

/-- `graphMap` is continuous on `{basePt hCH}ᶜ`. -/
theorem continuous_graphMap_restrict :
    Continuous (fun x : ({basePt hCH}ᶜ : Set MillerBiconnectedSet) ↦ graphMap hCH D x.val) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd_pos : 0 < dist x.val (basePt hCH) := dist_pos.mpr x.property
  have hdist : ContinuousAt (fun y : ({basePt hCH}ᶜ : Set MillerBiconnectedSet) ↦
      dist y.val (basePt hCH)) x :=
    (continuous_subtype_val.dist continuous_const).continuousAt
  exact ContinuousAt.comp (g := oscCurve (TopologicalSpace.denseSeq D))
    (f := fun y : ({basePt hCH}ᶜ : Set MillerBiconnectedSet) ↦ dist y.val (basePt hCH))
    (continuousAt_oscCurve (TopologicalSpace.denseSeq D) hd_pos) hdist

/-- The graph map `{basePt hCH}ᶜ → MillerConeBlowUp hCH D` is an open embedding. -/
theorem isOpenEmbedding_graph : IsOpenEmbedding (graph (hCH := hCH) (D := D)) := by
  have hcont : Continuous (graph (hCH := hCH) (D := D)) :=
    (continuous_subtype_val.prodMk continuous_graphMap_restrict).subtype_mk _
  have hemb : IsEmbedding (graph (hCH := hCH) (D := D)) :=
    IsEmbedding.of_comp hcont continuous_proj IsEmbedding.subtypeVal
  refine ⟨hemb, ?_⟩
  have hrange : range (graph (hCH := hCH) (D := D)) = proj ⁻¹' {basePt hCH}ᶜ := by
    ext z
    exact mem_range_graph_iff z
  rw [hrange]
  exact isClosed_singleton.isOpen_compl.preimage continuous_proj

/-- The distance function `dist · (basePt hCH)` on `MillerBiconnectedSet` hits an entire interval
`(0, δ)`. -/
private theorem exists_dist_eq_of_lt (hCH : continuum.{0} = aleph 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ,
      ∃ x : MillerBiconnectedSet, x ≠ basePt hCH ∧ dist x (basePt hCH) = t := by
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  let _ : PreconnectedSpace MillerBiconnectedSet :=
    (MillerBiconnectedSet.connectedSpace hCH).toPreconnectedSpace
  obtain ⟨q, hqp⟩ := exists_ne (basePt hCH)
  let δ := dist q (basePt hCH)
  have hδ : 0 < δ := dist_pos.mpr hqp
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  let f : MillerBiconnectedSet → ℝ := fun x ↦ dist x (basePt hCH)
  have hf : Continuous f := continuous_id.dist continuous_const
  have h0 : (0 : ℝ) ∈ range f := ⟨basePt hCH, dist_self _⟩
  have hq : δ ∈ range f := ⟨q, rfl⟩
  have hIcc : Icc 0 δ ⊆ range f := (isPreconnected_range hf).Icc_subset h0 hq
  obtain ⟨x, hx⟩ := hIcc ⟨ht.1.le, ht.2.le⟩
  refine ⟨x, fun hxe ↦ ?_, hx⟩
  rw [hxe] at hx
  simp only [f, dist_self] at hx
  linarith [ht.1]

/-- The open graph part is dense in `MillerConeBlowUp hCH D`. -/
theorem denseRange_graph : DenseRange (graph (hCH := hCH) (D := D)) := by
  intro z
  rcases eq_or_ne z.val.1 (basePt hCH) with h1 | hne
  · obtain ⟨d, hd⟩ := (mem_range_fibre_iff z).mpr h1
    rw [← hd, mem_closure_iff]
    intro U hUo hfd
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hpU₁, hbU₂, hprod⟩ := isOpen_prod_iff.mp hWo _ _ hfd
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₁o (basePt hCH) hpU₁
    have hpre_open : IsOpen (UniformCone.base ⁻¹' U₂) :=
      hU₂o.preimage UniformCone.continuous_base
    have hd_mem : d ∈ UniformCone.base ⁻¹' U₂ := hbU₂
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq D).exists_mem_open hpre_open ⟨d, hd_mem⟩
    obtain ⟨δ, hδ, hdist⟩ := exists_dist_eq_of_lt hCH
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hr hδ)
    obtain ⟨k, hkN, hvisit⟩ := exists_visitIdx_ge m N
    have hmid_lt : midPt k < min r δ := by
      have hle : rightEnd k ≤ 1 / ((N : ℝ) + 1) := by
        unfold rightEnd
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hkN 1)
      exact (midPt_lt_rightEnd k).trans_le (hle.trans hN.le)
    obtain ⟨x, hxp, hxdist⟩ :=
      hdist (midPt k) ⟨midPt_pos k, lt_of_lt_of_le hmid_lt (min_le_right _ _)⟩
    refine ⟨graph ⟨x, hxp⟩, ?_, mem_range_self _⟩
    apply hprod
    refine ⟨hball ?_, ?_⟩
    · change dist x (basePt hCH) < r
      rw [hxdist]
      exact lt_of_lt_of_le hmid_lt (min_le_left _ _)
    · change graphMap hCH D x ∈ U₂
      rw [graphMap, hxdist, oscCurve_midPt, hvisit]
      exact hm
  · exact subset_closure ((mem_range_graph_iff z).mpr hne)

/-! ### Connectedness, biconnectedness, and dispersion-freeness -/

/-- `MillerConeBlowUp hCH D` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace (MillerConeBlowUp hCH D) := by
  let _ : WidelyConnectedSpace MillerBiconnectedSet :=
    MillerBiconnectedSet.widelyConnectedSpace hCH
  have hpc_punc : IsPreconnected ({basePt hCH}ᶜ : Set MillerBiconnectedSet) :=
    WidelyConnectedSpace.isPreconnected_puncture (basePt hCH)
  let _ : PreconnectedSpace ({basePt hCH}ᶜ : Set MillerBiconnectedSet) :=
    isPreconnected_iff_preconnectedSpace.mp hpc_punc
  have hpc_range : IsPreconnected (range (graph (hCH := hCH) (D := D))) :=
    isPreconnected_range isOpenEmbedding_graph.continuous
  refine ⟨?_⟩
  rw [← denseRange_graph.closure_eq]
  exact hpc_range.closure

/-- `MillerConeBlowUp hCH D` is connected. -/
theorem connectedSpace : ConnectedSpace (MillerConeBlowUp hCH D) := by
  let _ : PreconnectedSpace (MillerConeBlowUp hCH D) := preconnectedSpace
  exact ⟨inferInstance⟩

/-- `MillerConeBlowUp hCH D` is biconnected whenever `D` is totally disconnected. -/
theorem biconnectedSpace [TotallyDisconnectedSpace D] :
    BiconnectedSpace (MillerConeBlowUp hCH D) where
  isPreconnected_univ := (preconnectedSpace (hCH := hCH) (D := D)).isPreconnected_univ
  partition_subsingleton A B hA hB hdisj _ := by
    by_cases hAs : A.Subsingleton
    · exact Or.inl hAs
    by_cases hBs : B.Subsingleton
    · exact Or.inr hBs
    exfalso
    have hproj_nontriv : ∀ S : Set (MillerConeBlowUp hCH D),
        IsPreconnected S → ¬S.Subsingleton → ¬(proj '' S).Subsingleton := by
      intro S hSc hSn hsub
      obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Set.not_subsingleton_iff.mp hSn
      have hproj_eq : proj z₁ = proj z₂ :=
        hsub (mem_image_of_mem proj hz₁) (mem_image_of_mem proj hz₂)
      by_cases hp : proj z₁ = basePt hCH
      · have hS_sub : S ⊆ range (fibre (hCH := hCH) (D := D)) := by
          intro w hw
          rw [mem_range_fibre_iff]
          exact (hsub (mem_image_of_mem proj hw) (mem_image_of_mem proj hz₁)).trans hp
        let S₀ : Set D := fibre ⁻¹' S
        have hS₀_img : fibre '' S₀ = S := by
          ext w
          constructor
          · rintro ⟨d, hd, rfl⟩; exact hd
          · intro hw
            obtain ⟨d, rfl⟩ := hS_sub hw
            exact ⟨d, hw, rfl⟩
        have hS₀_pc : IsPreconnected S₀ :=
          isClosedEmbedding_fibre.isInducing.isPreconnected_image.mp (hS₀_img.symm ▸ hSc)
        obtain ⟨d₁, rfl⟩ := hS_sub hz₁
        obtain ⟨d₂, rfl⟩ := hS_sub hz₂
        have hd_eq : d₁ = d₂ :=
          (isTotallyDisconnected_of_totallyDisconnectedSpace (univ : Set D))
            S₀ (subset_univ _) hS₀_pc hz₁ hz₂
        exact hne (congrArg fibre hd_eq)
      · have hz₁g := (mem_range_graph_iff z₁).mpr hp
        have hp₂ : z₂.val.1 ≠ basePt hCH := by
          change proj z₂ ≠ basePt hCH
          rw [← hproj_eq]
          exact hp
        have hz₂g := (mem_range_graph_iff z₂).mpr hp₂
        obtain ⟨x₁, rfl⟩ := hz₁g
        obtain ⟨x₂, rfl⟩ := hz₂g
        exact hne (congrArg graph (Subtype.ext hproj_eq))
    have hA' : IsPreconnected (proj '' A) := hA.image proj continuous_proj.continuousOn
    have hB' : IsPreconnected (proj '' B) := hB.image proj continuous_proj.continuousOn
    have hinf := MillerBiconnectedSet.infinite_inter_of_isPreconnected hCH
      hA' (hproj_nontriv A hA hAs) hB' (hproj_nontriv B hB hBs)
    have hsub_sing : (proj '' A) ∩ (proj '' B) ⊆ {basePt hCH} := by
      rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      rw [mem_singleton_iff]
      by_contra hne
      obtain ⟨xa, rfl⟩ := (mem_range_graph_iff a).mpr hne
      have hnb : b.val.1 ≠ basePt hCH := by
        change proj b ≠ basePt hCH
        rw [hba]
        exact hne
      obtain ⟨xb, rfl⟩ := (mem_range_graph_iff b).mpr hnb
      have heq : xa = xb := Subtype.ext hba.symm
      subst heq
      exact disjoint_left.mp hdisj ha hb
    exact hinf ((finite_singleton (basePt hCH)).subset hsub_sing)

/-- `MillerConeBlowUp hCH D` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (MillerConeBlowUp hCH D) := by
  intro hdisp
  obtain ⟨z, hz⟩ := hdisp.exists_point
  let _ : Infinite MillerBiconnectedSet := MillerBiconnectedSet.infinite hCH
  let E : Set MillerBiconnectedSet := {basePt hCH, proj z}ᶜ
  have hE_pc : IsPreconnected E :=
    MillerBiconnectedSet.isPreconnected_compl_pair hCH (basePt hCH) (proj z)
  have hE_inf : E.Infinite :=
    (Set.toFinite ({basePt hCH, proj z} : Set MillerBiconnectedSet)).infinite_compl
  obtain ⟨x₁, hx₁E, x₂, hx₂E, hxne⟩ := hE_inf.nontrivial
  let E' : Set ({basePt hCH}ᶜ : Set MillerBiconnectedSet) := Subtype.val ⁻¹' E
  have hE'_img : Subtype.val '' E' = E := by
    ext x
    simp only [E', mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ hx (Or.inl h), hx⟩⟩
  have hE'_pc : IsPreconnected E' :=
    IsInducing.subtypeVal.isPreconnected_image.mp (hE'_img.symm ▸ hE_pc)
  let C : Set (MillerConeBlowUp hCH D) := graph '' E'
  have hC_pc : IsPreconnected C := hE'_pc.image graph isOpenEmbedding_graph.continuous.continuousOn
  have hC_sub : C ⊆ {z}ᶜ := by
    rintro _ ⟨x, hxE, rfl⟩ hzeq
    have hpx : x.val = proj z := congrArg proj hzeq
    exact hxE (Or.inr hpx)
  have hsub := hz C hC_sub hC_pc
  have hx₁_mem : graph (hCH := hCH) (D := D) ⟨x₁, fun h ↦ hx₁E (Or.inl h)⟩ ∈ C :=
    ⟨⟨x₁, fun h ↦ hx₁E (Or.inl h)⟩, hx₁E, rfl⟩
  have hx₂_mem : graph (hCH := hCH) (D := D) ⟨x₂, fun h ↦ hx₂E (Or.inl h)⟩ ∈ C :=
    ⟨⟨x₂, fun h ↦ hx₂E (Or.inl h)⟩, hx₂E, rfl⟩
  exact hxne (congrArg proj (hsub hx₁_mem hx₂_mem))

/-- `MillerConeBlowUp hCH D` is not strongly connected, since `dist (proj ·) (basePt hCH)` is a
nonconstant continuous real-valued function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (MillerConeBlowUp hCH D) := by
  intro hsc
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  obtain ⟨x, hxp⟩ := exists_ne (basePt hCH)
  let f : C(MillerConeBlowUp hCH D, ℝ) :=
    ⟨fun z ↦ dist (proj z) (basePt hCH), continuous_proj.dist continuous_const⟩
  have heq : f (fibre (Classical.arbitrary D)) = f (graph ⟨x, hxp⟩) :=
    hsc.apply_eq_apply f _ _
  change dist (basePt hCH) (basePt hCH) = dist x (basePt hCH) at heq
  rw [dist_self] at heq
  exact (dist_pos.mpr hxp).ne heq

/-! ### Preservation of separation properties `T₀` through `CompletelyRegular` -/

instance t0Space [T0Space D] : T0Space (MillerConeBlowUp hCH D) := by
  let _ : T0Space (UniformCone D) := UniformCone.t0Space
  infer_instance

instance t1Space [T1Space D] : T1Space (MillerConeBlowUp hCH D) := by
  let _ : T1Space (UniformCone D) := UniformCone.t1Space
  infer_instance

instance t2Space [T2Space D] : T2Space (MillerConeBlowUp hCH D) := inferInstance

instance t25Space [T25Space D] : T25Space (MillerConeBlowUp hCH D) := by
  let _ : T25Space (UniformCone D) := UniformCone.t25Space
  exact IsEmbedding.subtypeVal.t25Space

instance functionallyHausdorffSpace [FunctionallyHausdorffSpace D] :
    FunctionallyHausdorffSpace (MillerConeBlowUp hCH D) := by
  let _ : FunctionallyHausdorffSpace (UniformCone D) := UniformCone.functionallyHausdorffSpace
  exact FunctionallyHausdorffSpace.of_injective_continuous Subtype.val_injective
    continuous_subtype_val

instance regularSpace [RegularSpace D] : RegularSpace (MillerConeBlowUp hCH D) := inferInstance

instance completelyRegularSpace [CompletelyRegularSpace D] :
    CompletelyRegularSpace (MillerConeBlowUp hCH D) := by
  let _ : CompletelyRegularSpace (UniformCone D) := UniformCone.completelyRegularSpace
  exact IsInducing.subtypeVal.completelyRegularSpace

/-! ### Preservation of `NormalSpace` and `CompletelyNormalSpace` -/

/-- A basic collar around `(basePt hCH, base '' V)` of radius `ε` in `MillerConeBlowUp hCH D`. -/
private def collar (V : Set D) (ε : ℝ) : Set (MillerConeBlowUp hCH D) :=
  { z | dist z.val.1 (basePt hCH) < ε ∧
        ∃ (d : D) (t : ConeHeight), z.val.2 = UniformCone.of (d, t) ∧ d ∈ V ∧ 1 - ε < t.val }

private theorem isOpen_collar {V : Set D} (hV : IsOpen V) (ε : ℝ) :
    IsOpen (collar (hCH := hCH) V ε) := by
  let W₁ : Set (MillerBiconnectedSet × UniformCone D) :=
    { w | dist w.1 (basePt hCH) < ε }
  let S : Set (D × ConeHeight) := V ×ˢ { t : ConeHeight | 1 - ε < t.val }
  let W₂ : Set (MillerBiconnectedSet × UniformCone D) :=
    Prod.snd ⁻¹' (UniformCone.of '' S)
  have hW₁ : IsOpen W₁ := isOpen_lt (continuous_fst.dist continuous_const) continuous_const
  have hS : IsOpen S := hV.prod (isOpen_lt continuous_const continuous_subtype_val)
  have hW₂ : IsOpen W₂ := (UniformCone.isOpen_image_of hS).preimage continuous_snd
  have heq : collar (hCH := hCH) V ε = Subtype.val ⁻¹' (W₁ ∩ W₂) := by
    ext z
    simp only [collar, mem_preimage, mem_inter_iff, W₁, W₂, S, mem_image, mem_prod, mem_ofPred_eq]
    constructor
    · rintro ⟨hd, d, t, h2, hdV, ht⟩
      exact ⟨hd, (d, t), ⟨hdV, ht⟩, h2.symm⟩
    · rintro ⟨hd, ⟨d, t⟩, ⟨hdV, ht⟩, h2⟩
      exact ⟨hd, d, t, h2.symm, hdV, ht⟩
  rw [heq]
  exact (hW₁.inter hW₂).preimage continuous_subtype_val

private theorem fibre_mem_collar {V : Set D} {d : D} {ε : ℝ} (hd : d ∈ V) (hε : 0 < ε) :
    fibre (hCH := hCH) d ∈ collar (hCH := hCH) V ε := by
  refine ⟨by simpa [fibre, dist_self] using hε, d, ⟨1, by norm_num, le_rfl⟩, rfl, hd, by linarith⟩

/-- Every open neighbourhood of `fibre d` contains `collar V ε` for some open `V ∋ d` and
`0 < ε < 1 / 2`. -/
private theorem exists_collar_subset_of_isOpen {W : Set (MillerConeBlowUp hCH D)}
    (hWo : IsOpen W) {d : D} (hdW : fibre (hCH := hCH) d ∈ W) :
    ∃ (V : Set D) (ε : ℝ), IsOpen V ∧ d ∈ V ∧ 0 < ε ∧ ε < 1 / 2 ∧
      collar (hCH := hCH) V ε ⊆ W := by
  obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.mp hWo
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hpU₁, hbU₂, hprod⟩ := isOpen_prod_iff.mp hOo _ _ hdW
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hU₁o (basePt hCH) hpU₁
  have hU₂pre : IsOpen (UniformCone.of ⁻¹' U₂) := hU₂o.preimage UniformCone.continuous_of
  obtain ⟨V, T, hVo, hTo, hdV, h1T, hVT⟩ :=
    isOpen_prod_iff.mp hU₂pre d ⟨1, by norm_num, le_rfl⟩ hbU₂
  obtain ⟨T₀, hT₀o, hT₀eq⟩ := isOpen_induced_iff.mp hTo
  have h1T₀ : (1 : ℝ) ∈ T₀ := by
    have : (⟨1, by norm_num, le_rfl⟩ : ConeHeight) ∈ Subtype.val ⁻¹' T₀ := by
      rwa [hT₀eq]
    exact this
  obtain ⟨r₂, hr₂, hball2⟩ := Metric.isOpen_iff.mp hT₀o 1 h1T₀
  let ε := min (min r₁ r₂) (1 / 4)
  have hε_pos : 0 < ε := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hε_lt : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨V, ε, hVo, hdV, hε_pos, hε_lt, ?_⟩
  rintro z ⟨hdist, d', t', hz2, hd'V, ht'⟩
  apply hprod
  refine ⟨hball ?_, ?_⟩
  · rw [Metric.mem_ball]
    exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · rw [hz2]
    apply hVT
    refine ⟨hd'V, ?_⟩
    rw [← hT₀eq]
    apply hball2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hεr₂ : ε ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    constructor <;> linarith [t'.property.2]

/-- One-sided half-collar construction: given `A` disjoint from `closure B` and an open `U₀ ⊆ D`
containing `fibre ⁻¹' A`, there is an open set `G₀` containing `A ∩ range fibre`, contained in
`collar U₀ (1 / 4)`, and whose closure is disjoint from `B ∩ range graph`. -/
private theorem exists_halfCollar {A B : Set (MillerConeBlowUp hCH D)}
    (hAB : Disjoint A (closure B)) {U₀ : Set D} (hU₀o : IsOpen U₀)
    (hAU₀ : fibre (hCH := hCH) ⁻¹' A ⊆ U₀) :
    ∃ G₀ : Set (MillerConeBlowUp hCH D),
      IsOpen G₀ ∧
      A ∩ range (fibre (hCH := hCH) (D := D)) ⊆ G₀ ∧
      G₀ ⊆ collar (hCH := hCH) U₀ (1 / 4) ∧
      Disjoint (closure G₀) (B ∩ range (graph (hCH := hCH) (D := D))) := by
  classical
  have hex : ∀ d ∈ fibre (hCH := hCH) ⁻¹' A,
      ∃ (V : Set D) (ε : ℝ), IsOpen V ∧ d ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧ ε < 1 / 2 ∧
        Disjoint (collar (hCH := hCH) V ε) B := by
    intro d hdA
    have hnot : fibre (hCH := hCH) d ∈ (closure B)ᶜ := disjoint_left.mp hAB hdA
    obtain ⟨V, ε, hVo, hdV, hε0, hεhalf, hsub⟩ :=
      exists_collar_subset_of_isOpen isClosed_closure.isOpen_compl hnot
    refine ⟨V ∩ U₀, ε, hVo.inter hU₀o, ⟨hdV, hAU₀ hdA⟩, inter_subset_right, hε0, hεhalf, ?_⟩
    rw [disjoint_left]
    intro z hz hzB
    have hzV : z ∈ collar (hCH := hCH) V ε := by
      rcases hz with ⟨hd1, d', t', h2, hd'VU, ht'⟩
      exact ⟨hd1, d', t', h2, hd'VU.1, ht'⟩
    exact hsub hzV (subset_closure hzB)
  choose V ε hVo hdV hVU₀ hε0 hεhalf hdisj using hex
  let G₀ : Set (MillerConeBlowUp hCH D) :=
    ⋃ (d : D) (hd : d ∈ fibre (hCH := hCH) ⁻¹' A), collar (hCH := hCH) (V d hd) (ε d hd / 2)
  refine ⟨G₀, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun d ↦ isOpen_iUnion fun hd ↦ isOpen_collar (hVo d hd) (ε d hd / 2)
  · rintro z ⟨hzA, d, rfl⟩
    exact mem_iUnion.mpr
      ⟨d, mem_iUnion.mpr ⟨hzA, fibre_mem_collar (hdV d hzA) (half_pos (hε0 d hzA))⟩⟩
  · intro z hz
    obtain ⟨d, hd, hdist, d', t', h2, hd'V, ht'⟩ := by
      simpa only [G₀, mem_iUnion, collar, mem_ofPred_eq] using hz
    have hlt : ε d hd / 2 < 1 / 4 := by linarith [hεhalf d hd]
    exact ⟨hdist.trans hlt, d', t', h2, hVU₀ d hd hd'V, by linarith⟩
  · rw [disjoint_left]
    rintro z hzcl ⟨hzB, x, rfl⟩
    have hG₀_dist : G₀ ⊆ { w : MillerConeBlowUp hCH D | dist w.val.1 (basePt hCH) ≤ 1 / 4 } := by
      intro w hw
      obtain ⟨d, hd, hdist, _⟩ := by
        simpa only [G₀, mem_iUnion, collar, mem_ofPred_eq] using hw
      change dist w.val.1 (basePt hCH) ≤ 1 / 4
      linarith [hεhalf d hd]
    have hG₀_height : G₀ ⊆ { w : MillerConeBlowUp hCH D | 3 / 4 ≤ UniformCone.height w.val.2 } := by
      intro w hw
      obtain ⟨d, hd, _, d', t', h2, _, ht'⟩ := by
        simpa only [G₀, mem_iUnion, collar, mem_ofPred_eq] using hw
      change 3 / 4 ≤ UniformCone.height w.val.2
      rw [h2, UniformCone.height_of]
      linarith [hεhalf d hd]
    have hx_dist_le : dist x.val (basePt hCH) ≤ 1 / 4 :=
      closure_minimal hG₀_dist
        (isClosed_le (continuous_proj.dist continuous_const) continuous_const) hzcl
    have hx_height_ge : 3 / 4 ≤ UniformCone.height (graphMap hCH D x.val) :=
      closure_minimal hG₀_height
        (isClosed_le continuous_const
          (UniformCone.continuous_height.comp (continuous_snd.comp continuous_subtype_val))) hzcl
    set t := dist x.val (basePt hCH)
    have ht_pos : 0 < t := dist_pos.mpr x.property
    have ht_lt1 : t < 1 := by linarith
    set k := slotOf t
    have hIoc := mem_Ioc_of_slotOf ht_pos ht_lt1.le
    have ht_lt_right : t < rightEnd k := by
      rcases lt_or_eq_of_le hIoc.2 with hlt | heq
      · exact hlt
      · exfalso
        have hg : graphMap hCH D x.val = UniformCone.apex := by
          change oscCurve (TopologicalSpace.denseSeq D) t = UniformCone.apex
          rw [heq]
          exact oscCurve_eq_apex_of_rightEnd _ k
        rw [hg, UniformCone.height_apex] at hx_height_ge
        linarith
    set h := UniformCone.height (graphMap hCH D x.val)
    have hh_pos : 0 < h := by linarith
    have hh_le1 : h ≤ 1 := by
      have hosc : graphMap hCH D x.val =
          rayMap (TopologicalSpace.denseSeq D (visitIdx k)) (tent k t) :=
        oscCurve_eq_rayMap_of_mem_Ioo _ hIoc.1 ht_lt_right
      change UniformCone.height (graphMap hCH D x.val) ≤ 1
      rw [hosc, height_rayMap]
      split_ifs
      · exact min_le_right _ _
      · norm_num
    let N : Set (MillerConeBlowUp hCH D) :=
      { w | leftEnd k < dist w.val.1 (basePt hCH) } ∩
      { w | dist w.val.1 (basePt hCH) < rightEnd k } ∩
      { w | t / 2 < dist w.val.1 (basePt hCH) } ∩
      { w | 0 < UniformCone.height w.val.2 } ∩
      { w | h < 1 → UniformCone.height w.val.2 < 1 - (1 - h) / 2 }
    have hNo : IsOpen N := by
      have hdist_cont : Continuous (fun w : MillerConeBlowUp hCH D ↦ dist w.val.1 (basePt hCH)) :=
        continuous_proj.dist continuous_const
      have hht_cont : Continuous (fun w : MillerConeBlowUp hCH D ↦ UniformCone.height w.val.2) :=
        UniformCone.continuous_height.comp (continuous_snd.comp continuous_subtype_val)
      refine ((((isOpen_lt continuous_const hdist_cont).inter
        (isOpen_lt hdist_cont continuous_const)).inter
        (isOpen_lt continuous_const hdist_cont)).inter
        (isOpen_lt continuous_const hht_cont)).inter ?_
      by_cases hh1 : h < 1
      · simpa only [hh1, true_implies] using isOpen_lt hht_cont continuous_const
      · simp only [hh1, false_implies]
        exact isOpen_univ
    have hgx_N : graph (hCH := hCH) (D := D) x ∈ N := by
      refine ⟨⟨⟨⟨hIoc.1, ht_lt_right⟩, ?_⟩, hh_pos⟩, fun hh1 ↦ ?_⟩
      · change t / 2 < t; linarith
      · change h < 1 - (1 - h) / 2; linarith
    obtain ⟨w, hwN, hwG₀⟩ := mem_closure_iff.mp hzcl N hNo hgx_N
    have hw_ne : w.val.1 ≠ basePt hCH := by
      intro heq
      have h0 : dist w.val.1 (basePt hCH) = 0 := by rw [heq, dist_self]
      have hlo : leftEnd k < dist w.val.1 (basePt hCH) := hwN.1.1.1.1
      linarith [leftEnd_pos k]
    obtain ⟨x', rfl⟩ := (mem_range_graph_iff w).mpr hw_ne
    obtain ⟨d, hd, hdist', d', t', h2', hd'V, ht'⟩ := by
      simpa only [G₀, mem_iUnion, collar, mem_ofPred_eq] using hwG₀
    have hx'_lo : leftEnd k < dist x'.val (basePt hCH) := hwN.1.1.1.1
    have hx'_hi : dist x'.val (basePt hCH) < rightEnd k := hwN.1.1.1.2
    have hx'_half : t / 2 < dist x'.val (basePt hCH) := hwN.1.1.2
    have hx'_htpos : 0 < UniformCone.height (graphMap hCH D x'.val) := hwN.1.2
    have hx'_htlt : h < 1 → UniformCone.height (graphMap hCH D x'.val) < 1 - (1 - h) / 2 := hwN.2
    have hosc_x : graphMap hCH D x.val =
        rayMap (TopologicalSpace.denseSeq D (visitIdx k)) (tent k t) :=
      oscCurve_eq_rayMap_of_mem_Ioo _ hIoc.1 ht_lt_right
    have hosc_x' : graphMap hCH D x'.val =
        rayMap (TopologicalSpace.denseSeq D (visitIdx k)) (tent k (dist x'.val (basePt hCH))) :=
      oscCurve_eq_rayMap_of_mem_Ioo _ hx'_lo hx'_hi
    have htent_x'_pos : 0 < tent k (dist x'.val (basePt hCH)) := by
      by_contra hle
      have hht0 : UniformCone.height (graphMap hCH D x'.val) = 0 := by
        rw [hosc_x', height_rayMap, ite_eq_right hle]
      linarith
    have htent_x_pos : 0 < tent k t := by
      by_contra hle
      have hht0 : UniformCone.height (graphMap hCH D x.val) = 0 := by
        rw [hosc_x, height_rayMap, ite_eq_right hle]
      linarith
    have hd'_eq : d' = TopologicalSpace.denseSeq D (visitIdx k) := by
      have hof : UniformCone.of (d', t') =
          UniformCone.of (TopologicalSpace.denseSeq D (visitIdx k),
            ⟨min (tent k (dist x'.val (basePt hCH))) 1,
              lt_min htent_x'_pos zero_lt_one, min_le_right _ _⟩) := by
        rw [← h2']
        change graphMap hCH D x'.val = _
        rw [hosc_x', rayMap, dite_eq_left htent_x'_pos]
      exact (Prod.mk.inj (UniformCone.of_injective hof)).1
    have ht'_val : t'.val = UniformCone.height (graphMap hCH D x'.val) := by
      change t'.val = UniformCone.height (graph (hCH := hCH) (D := D) x').val.2
      rw [h2', UniformCone.height_of]
    have hdist'_val : dist x'.val (basePt hCH) < ε d hd / 2 := hdist'
    have hgx_collar : graph (hCH := hCH) (D := D) x ∈ collar (hCH := hCH) (V d hd) (ε d hd) := by
      refine ⟨by change t < ε d hd; linarith,
        TopologicalSpace.denseSeq D (visitIdx k),
        ⟨min (tent k t) 1, lt_min htent_x_pos zero_lt_one, min_le_right _ _⟩,
        ?_, hd'_eq ▸ hd'V, ?_⟩
      · change graphMap hCH D x.val = _
        rw [hosc_x, rayMap, dite_eq_left htent_x_pos]
      · have hmin_eq : min (tent k t) 1 = h := by
          change min (tent k t) 1 = UniformCone.height (graphMap hCH D x.val)
          rw [hosc_x, height_rayMap, ite_eq_left htent_x_pos]
        change 1 - ε d hd < min (tent k t) 1
        rw [hmin_eq]
        rcases lt_or_eq_of_le hh_le1 with hh1 | hh1
        · have hlt' := hx'_htlt hh1
          linarith
        · rw [hh1]
          linarith [hε0 d hd]
    exact disjoint_left.mp (hdisj d hd) hgx_collar hzB

/-- Core separation lemma: separated subsets of `MillerConeBlowUp hCH D` whose fibre traces admit
disjoint open neighbourhoods in `D` admit disjoint open neighbourhoods in
`MillerConeBlowUp hCH D`. -/
private theorem exists_disjoint_open_of_separated_and_fibre_sep
    {A B : Set (MillerConeBlowUp hCH D)}
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B))
    {U₀ V₀ : Set D} (hU₀o : IsOpen U₀) (hV₀o : IsOpen V₀) (hUV₀ : Disjoint U₀ V₀)
    (hAU₀ : fibre (hCH := hCH) ⁻¹' A ⊆ U₀) (hBV₀ : fibre (hCH := hCH) ⁻¹' B ⊆ V₀) :
    ∃ G_A G_B : Set (MillerConeBlowUp hCH D), IsOpen G_A ∧ IsOpen G_B ∧
      A ⊆ G_A ∧ B ⊆ G_B ∧ Disjoint G_A G_B := by
  obtain ⟨G_A0, hGA0o, hA_GA0, hGA0_sub, hGA0_cl⟩ :=
    exists_halfCollar hBA hU₀o hAU₀
  obtain ⟨G_B0, hGB0o, hB_GB0, hGB0_sub, hGB0_cl⟩ :=
    exists_halfCollar hAB.symm hV₀o hBV₀
  have hG0_disj : Disjoint G_A0 G_B0 := by
    rw [disjoint_left]
    intro z hzA hzB
    obtain ⟨_, d₁, t₁, h2₁, hd₁, _⟩ := hGA0_sub hzA
    obtain ⟨_, d₂, t₂, h2₂, hd₂, _⟩ := hGB0_sub hzB
    have hdeq : d₁ = d₂ := (Prod.mk.inj (UniformCone.of_injective (h2₁.symm.trans h2₂))).1
    exact disjoint_left.mp hUV₀ hd₁ (hdeq ▸ hd₂)
  have h1 : Disjoint (closure (graph (hCH := hCH) (D := D) ⁻¹' A)) (graph ⁻¹' B) :=
    (hAB.preimage graph).mono_left (isOpenEmbedding_graph.continuous.closure_preimage_subset A)
  have h2 : Disjoint (graph (hCH := hCH) (D := D) ⁻¹' A) (closure (graph ⁻¹' B)) :=
    (hBA.preimage graph).mono_right (isOpenEmbedding_graph.continuous.closure_preimage_subset B)
  obtain ⟨P, Q, hPo, hQo, hAP, hBQ, hPQ⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  let H_A : Set (MillerConeBlowUp hCH D) := (graph '' P) \ closure G_B0
  let H_B : Set (MillerConeBlowUp hCH D) := (graph '' Q) \ closure G_A0
  have hHAo : IsOpen H_A := (isOpenEmbedding_graph.isOpenMap P hPo).sdiff isClosed_closure
  have hHBo : IsOpen H_B := (isOpenEmbedding_graph.isOpenMap Q hQo).sdiff isClosed_closure
  refine ⟨G_A0 ∪ H_A, G_B0 ∪ H_B, hGA0o.union hHAo, hGB0o.union hHBo, ?_, ?_, ?_⟩
  · intro z hzA
    by_cases h1' : z.val.1 = basePt hCH
    · exact Or.inl (hA_GA0 ⟨hzA, (mem_range_fibre_iff z).mpr h1'⟩)
    · obtain ⟨x, rfl⟩ := (mem_range_graph_iff z).mpr h1'
      refine Or.inr ⟨⟨x, hAP hzA, rfl⟩, ?_⟩
      exact disjoint_right.mp hGB0_cl ⟨hzA, mem_range_self x⟩
  · intro z hzB
    by_cases h1' : z.val.1 = basePt hCH
    · exact Or.inl (hB_GB0 ⟨hzB, (mem_range_fibre_iff z).mpr h1'⟩)
    · obtain ⟨x, rfl⟩ := (mem_range_graph_iff z).mpr h1'
      refine Or.inr ⟨⟨x, hBQ hzB, rfl⟩, ?_⟩
      exact disjoint_right.mp hGA0_cl ⟨hzB, mem_range_self x⟩
  · rw [disjoint_left]
    intro z hzA hzB
    rcases hzA with hzA0 | ⟨⟨x₁, hx₁P, rfl⟩, hznotB⟩
    · rcases hzB with hzB0 | ⟨_, hznotA⟩
      · exact disjoint_left.mp hG0_disj hzA0 hzB0
      · exact hznotA (subset_closure hzA0)
    · rcases hzB with hzB0 | ⟨⟨x₂, hx₂Q, hxeq⟩, _⟩
      · exact hznotB (subset_closure hzB0)
      · exact disjoint_left.mp hPQ hx₁P (graph_injective hxeq.symm ▸ hx₂Q)

/-- `MillerConeBlowUp hCH D` is normal whenever `D` is normal. -/
instance normalSpace [NormalSpace D] : NormalSpace (MillerConeBlowUp hCH D) where
  normal A B hA hB hAB := by
    have hA' : IsClosed (fibre (hCH := hCH) (D := D) ⁻¹' A) :=
      hA.preimage isClosedEmbedding_fibre.continuous
    have hB' : IsClosed (fibre (hCH := hCH) (D := D) ⁻¹' B) :=
      hB.preimage isClosedEmbedding_fibre.continuous
    obtain ⟨U₀, V₀, hU₀o, hV₀o, hAU₀, hBV₀, hUV₀⟩ :=
      normal_separation hA' hB' (hAB.preimage fibre)
    exact exists_disjoint_open_of_separated_and_fibre_sep
      (by rwa [hA.closure_eq]) (by rwa [hB.closure_eq]) hU₀o hV₀o hUV₀ hAU₀ hBV₀

/-- `MillerConeBlowUp hCH D` is completely normal whenever `D` is completely normal. -/
instance completelyNormalSpace [CompletelyNormalSpace D] :
    CompletelyNormalSpace (MillerConeBlowUp hCH D) where
  completely_normal A B hAB hBA := by
    have h1 : Disjoint (closure (fibre (hCH := hCH) (D := D) ⁻¹' A)) (fibre ⁻¹' B) :=
      (hAB.preimage fibre).mono_left (isClosedEmbedding_fibre.continuous.closure_preimage_subset A)
    have h2 : Disjoint (fibre (hCH := hCH) (D := D) ⁻¹' A) (closure (fibre ⁻¹' B)) :=
      (hBA.preimage fibre).mono_right (isClosedEmbedding_fibre.continuous.closure_preimage_subset B)
    obtain ⟨U₀, V₀, hU₀o, hV₀o, hAU₀, hBV₀, hUV₀⟩ :=
      separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
    exact separatedNhds_iff_disjoint.1
      (exists_disjoint_open_of_separated_and_fibre_sep hAB hBA hU₀o hV₀o hUV₀ hAU₀ hBV₀)

/-! ### Reflection of closed-hereditary and hereditary failures from `D` -/

theorem not_t25Space_of_not (h : ¬T25Space D) : ¬T25Space (MillerConeBlowUp hCH D) := fun _ ↦
  h isClosedEmbedding_fibre.isEmbedding.t25Space

theorem not_functionallyHausdorffSpace_of_not (h : ¬FunctionallyHausdorffSpace D) :
    ¬FunctionallyHausdorffSpace (MillerConeBlowUp hCH D) := fun _ ↦
  h (FunctionallyHausdorffSpace.of_injective_continuous
    isClosedEmbedding_fibre.injective isClosedEmbedding_fibre.continuous)

theorem not_regularSpace_of_not (h : ¬RegularSpace D) :
    ¬RegularSpace (MillerConeBlowUp hCH D) := fun _ ↦
  h isClosedEmbedding_fibre.isInducing.regularSpace

theorem not_completelyRegularSpace_of_not (h : ¬CompletelyRegularSpace D) :
    ¬CompletelyRegularSpace (MillerConeBlowUp hCH D) := fun _ ↦
  h isClosedEmbedding_fibre.isInducing.completelyRegularSpace

theorem not_normalSpace_of_not (h : ¬NormalSpace D) :
    ¬NormalSpace (MillerConeBlowUp hCH D) := fun _ ↦
  h isClosedEmbedding_fibre.normalSpace

theorem not_completelyNormalSpace_of_not (h : ¬CompletelyNormalSpace D) :
    ¬CompletelyNormalSpace (MillerConeBlowUp hCH D) := fun _ ↦
  h isClosedEmbedding_fibre.isInducing.completelyNormalSpace

theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace D) :
    ¬CountablyMetacompactSpace (MillerConeBlowUp hCH D) := fun _ ↦
  h isClosedEmbedding_fibre.countablyMetacompactSpace

end MillerConeBlowUp
end TopologyByExample
