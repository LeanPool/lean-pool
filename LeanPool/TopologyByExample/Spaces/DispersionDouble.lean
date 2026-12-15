/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Piecewise

/-!
# A two-point double of the complete Erdős dispersion space

Two closed copies of the complete Erdős dispersion space are identified at
infinity and at the image of the zero vector. The resulting space is Polish
and has a dispersion point, but admits a continuous map to the additive circle
with no continuous real lift.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DispersionDouble

/-- The complete Erdős dispersion space used for each copy. -/
abbrev Seed := CompleteErdosInfinity

/-- The common dispersion point of the two copies. -/
abbrev apex : Seed := CompleteErdosInfinity.point

/-- The second point at which the two copies are identified. -/
def join : Seed := CompleteErdosInfinity.ofErdos 0

/-- The two identified points of the seed are distinct. -/
theorem join_ne_apex : join ≠ apex := CompleteErdosInfinity.ofErdos_ne_point 0

/-- The vertical displacement distinguishing the two copies. -/
def displacement (x : Seed) : ℝ := dist x apex * dist x join

/-- The displacement is continuous. -/
theorem continuous_displacement : Continuous displacement :=
  (continuous_id.dist continuous_const).mul (continuous_id.dist continuous_const)

/-- The displacement is nonnegative. -/
theorem displacement_nonneg (x : Seed) : 0 ≤ displacement x :=
  mul_nonneg dist_nonneg dist_nonneg

/-- The two graphs meet exactly at the two identified points. -/
theorem displacement_eq_zero_iff (x : Seed) :
    displacement x = 0 ↔ x = apex ∨ x = join := by
  simp [displacement, mul_eq_zero]

/-- The union of the two displaced graphs. -/
def carrier : Set (Seed × ℝ) := {z | z.2 = displacement z.1 ∨ z.2 = -displacement z.1}

/-- The carrier is closed in the product of complete metric spaces. -/
theorem isClosed_carrier : IsClosed carrier :=
  (isClosed_eq continuous_snd (continuous_displacement.comp continuous_fst)).union
    (isClosed_eq continuous_snd (continuous_displacement.comp continuous_fst).neg)

/-- The two-point double, with the metric inherited from the product. -/
def Space := carrier

instance : MetricSpace Space := inferInstanceAs (MetricSpace (Subtype _))

instance : CompleteSpace Space := isClosed_carrier.isComplete.completeSpace_coe

instance : SecondCountableTopology Space :=
  inferInstanceAs (SecondCountableTopology (Subtype _))

instance : PolishSpace Space := inferInstance

/-- The upper closed copy of the seed. -/
def upper (x : Seed) : Space := ⟨(x, displacement x), Or.inl rfl⟩

/-- The lower closed copy of the seed. -/
def lower (x : Seed) : Space := ⟨(x, -displacement x), Or.inr rfl⟩

/-- The projection onto the seed, which restricts to the identity on each copy. -/
def projection (z : Space) : Seed := z.val.1

/-- The upper inclusion is continuous. -/
theorem continuous_upper : Continuous upper :=
  (continuous_id.prodMk continuous_displacement).subtype_mk _

/-- The lower inclusion is continuous. -/
theorem continuous_lower : Continuous lower :=
  (continuous_id.prodMk continuous_displacement.neg).subtype_mk _

/-- The projection is continuous. -/
theorem continuous_projection : Continuous projection := continuous_fst.comp continuous_subtype_val

/-- Projection inverts the upper inclusion. -/
@[simp] theorem projection_upper (x : Seed) : projection (upper x) = x := rfl

/-- Projection inverts the lower inclusion. -/
@[simp] theorem projection_lower (x : Seed) : projection (lower x) = x := rfl

/-- The upper inclusion is injective. -/
theorem upper_injective : Function.Injective upper :=
  Function.LeftInverse.injective projection_upper

/-- The lower inclusion is injective. -/
theorem lower_injective : Function.Injective lower :=
  Function.LeftInverse.injective projection_lower

/-- The upper inclusion is a closed embedding. -/
theorem isClosedEmbedding_upper : IsClosedEmbedding upper := by
  refine ⟨Function.LeftInverse.isEmbedding projection_upper
    continuous_projection continuous_upper, ?_⟩
  have hr : range upper = {z | upper (projection z) = z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro h
      exact ⟨projection z, h⟩
  rw [hr]
  exact isClosed_eq (continuous_upper.comp continuous_projection) continuous_id

/-- The lower inclusion is a closed embedding. -/
theorem isClosedEmbedding_lower : IsClosedEmbedding lower := by
  refine ⟨Function.LeftInverse.isEmbedding projection_lower
    continuous_projection continuous_lower, ?_⟩
  have hr : range lower = {z | lower (projection z) = z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro h
      exact ⟨projection z, h⟩
  rw [hr]
  exact isClosed_eq (continuous_lower.comp continuous_projection) continuous_id

/-- The common apex of the double. -/
def point : Space := upper apex

/-- The lower copy has the same apex. -/
@[simp] theorem lower_apex : lower apex = point := by
  apply Subtype.ext
  simp [lower, point, upper, displacement]

/-- The two copies also agree at their other identified point. -/
theorem lower_join : lower join = upper join := by
  apply Subtype.ext
  simp [lower, upper, displacement]

/-- The closed copies intersect exactly at the two specified points. -/
theorem upper_eq_lower_iff (x y : Seed) :
    upper x = lower y ↔ x = y ∧ (x = apex ∨ x = join) := by
  constructor
  · intro h
    have hxy : x = y := congrArg projection h
    subst y
    refine ⟨rfl, (displacement_eq_zero_iff x).mp ?_⟩
    have hd : displacement x = -displacement x := congrArg (fun z : Space ↦ z.val.2) h
    linarith
  · rintro ⟨rfl, rfl | rfl⟩
    · exact lower_apex.symm
    · exact lower_join.symm

instance : Nonempty Space := ⟨point⟩

instance : Nontrivial Space := ⟨⟨upper join, point, fun h ↦
  join_ne_apex (upper_injective h)⟩⟩

/-- Every point belongs to one of the two copies. -/
theorem eq_upper_or_lower (z : Space) :
    z = upper (projection z) ∨ z = lower (projection z) := by
  rcases z.property with h | h
  · exact Or.inl (Subtype.ext (Prod.ext rfl h))
  · exact Or.inr (Subtype.ext (Prod.ext rfl h))

/-- The two copies cover the double. -/
theorem range_upper_union_range_lower : range upper ∪ range lower = univ := by
  apply eq_univ_of_forall
  intro z
  rcases eq_upper_or_lower z with h | h
  · exact Or.inl ⟨projection z, h.symm⟩
  · exact Or.inr ⟨projection z, h.symm⟩

/-- The double consists of two closed copies of the seed meeting at exactly two points. -/
theorem closed_copy_description : IsClosedEmbedding upper ∧ IsClosedEmbedding lower ∧
    range upper ∪ range lower = univ ∧
    ∀ x y, upper x = lower y ↔ x = y ∧ (x = apex ∨ x = join) :=
  ⟨isClosedEmbedding_upper, isClosedEmbedding_lower, range_upper_union_range_lower,
    upper_eq_lower_iff⟩

instance : PreconnectedSpace Space := by
  constructor
  rw [← range_upper_union_range_lower]
  exact (isPreconnected_range continuous_upper).union point
    (mem_range_self apex) ⟨apex, lower_apex⟩ (isPreconnected_range continuous_lower)

/-- Only the apex of the double projects onto the apex of the seed. -/
theorem projection_eq_apex_iff (z : Space) : projection z = apex ↔ z = point := by
  constructor
  · intro h
    rcases eq_upper_or_lower z with hz | hz
    · simpa [h, point] using hz
    · simpa [h] using hz
  · rintro rfl
    rfl

/-- Each fiber of projection contains at most two points. -/
theorem finite_fiber (x : Seed) : (projection ⁻¹' {x}).Finite := by
  apply ((finite_singleton (lower x)).insert (upper x)).subset
  intro z hz
  have hx : projection z = x := hz
  rcases eq_upper_or_lower z with h | h
  · exact Or.inl (by simpa [hx] using h)
  · exact Or.inr (by simpa [hx] using h)

/-- Removing the common apex leaves a totally disconnected space. -/
theorem isTotallyDisconnected_compl_point : IsTotallyDisconnected ({point}ᶜ : Set Space) := by
  intro A hA hAc x hx y hy
  have himage : projection '' A ⊆ ({apex}ᶜ : Set Seed) := by
    rintro _ ⟨z, hz, rfl⟩ he
    exact hA hz ((projection_eq_apex_iff z).mp he)
  have hsame := CompleteErdosInfinity.isTotallyDisconnected_compl_point
    (projection '' A) himage (hAc.image projection continuous_projection.continuousOn)
  have hfiber : A ⊆ projection ⁻¹' {projection x} := by
    intro z hz
    exact hsame ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩
  exact hAc.constant_of_mapsTo (finite_fiber (projection x)).isDiscrete
    continuous_id.continuousOn hfiber hx hy

instance : HasDispersionPoint Space where
  exists_point := ⟨point, isTotallyDisconnected_compl_point⟩

/-- The double is not sigma-compact, since it maps onto its seed. -/
theorem not_sigmaCompactSpace : ¬ SigmaCompactSpace Space := by
  intro h
  let := h
  exact CompleteErdosInfinity.not_sigmaCompactSpace
    (sigmaCompactSpace_of_surjective continuous_projection fun x ↦ ⟨upper x, rfl⟩)

/-- The original height coordinate of the normalized Erdős extension. -/
def height (x : Seed) : ℝ := x.val.2

/-- Height is continuous on the seed. -/
theorem continuous_height : Continuous height := continuous_snd.comp continuous_subtype_val

/-- The apex has height zero. -/
@[simp] theorem height_apex : height apex = 0 := rfl

/-- The second common point has height one. -/
@[simp] theorem height_join : height join = 1 := by
  change (1 + ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖)⁻¹ = 1
  simp

/-- The additive circle of circumference one. -/
abbrev Circle := AddCircle (1 : ℝ)

/-- The upper half of the circle-valued function. -/
def upperCircle (x : Seed) : Circle := (height x / 2 : ℝ)

/-- The lower half of the circle-valued function. -/
def lowerCircle (x : Seed) : Circle := (-height x / 2 : ℝ)

/-- The two circle formulas agree wherever the graphs intersect. -/
theorem upperCircle_eq_lowerCircle_of_displacement_eq_zero {x : Seed}
    (hx : displacement x = 0) : upperCircle x = lowerCircle x := by
  rcases (displacement_eq_zero_iff x).mp hx with rfl | rfl
  · simp [upperCircle, lowerCircle]
  · change ((height join / 2 : ℝ) : Circle) = ((-height join / 2 : ℝ) : Circle)
    rw [height_join]
    have h := AddCircle.coe_add_period (1 : ℝ) (-1 / 2)
    norm_num at h ⊢
    exact h

/-- A circle-valued function making opposite half-turns along the two copies. -/
def circleMap (z : Space) : Circle :=
  if 0 ≤ z.val.2 then upperCircle (projection z) else lowerCircle (projection z)

/-- The circle map agrees with its upper formula on the upper copy. -/
@[simp] theorem circleMap_upper (x : Seed) : circleMap (upper x) = upperCircle x := by
  simp [circleMap, upper, displacement_nonneg, projection]

/-- The circle map agrees with its lower formula on the lower copy. -/
@[simp] theorem circleMap_lower (x : Seed) : circleMap (lower x) = lowerCircle x := by
  by_cases h : 0 ≤ -displacement x
  · have hz : displacement x = 0 := le_antisymm (by linarith) (displacement_nonneg x)
    simp only [circleMap, lower, h, ↓reduceIte]
    exact upperCircle_eq_lowerCircle_of_displacement_eq_zero hz
  · simp [circleMap, lower, h, projection]

/-- The circle map is continuous, including at both identified points. -/
theorem continuous_circleMap : Continuous circleMap := by
  have hs : Continuous (fun z : Space ↦ z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hu : Continuous upperCircle :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_height.div_const 2)
  have hl : Continuous lowerCircle :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_height.neg.div_const 2)
  apply Continuous.if ?_ (hu.comp continuous_projection) (hl.comp continuous_projection)
  intro z hz
  have hz0 : z.val.2 = 0 := (frontier_le_subset_eq continuous_const hs hz).symm
  apply upperCircle_eq_lowerCircle_of_displacement_eq_zero
  change displacement z.val.1 = 0
  rcases z.property with h | h
  · exact h.symm.trans hz0
  · linarith

/-- The circle map has no continuous real lift through `ℝ → ℝ / ℤ`. -/
theorem not_exists_continuous_lift :
    ¬ ∃ f : Space → ℝ, Continuous f ∧ ∀ z, (f z : Circle) = circleMap z := by
  rintro ⟨f, hf, hlift⟩
  let u : Seed → ℝ := fun x ↦ f (upper x) - height x / 2
  let v : Seed → ℝ := fun x ↦ f (lower x) - (-height x / 2)
  have hu : Continuous u := (hf.comp continuous_upper).sub (continuous_height.div_const 2)
  have hv : Continuous v := (hf.comp continuous_lower).sub (continuous_height.neg.div_const 2)
  have huz (x : Seed) : (u x : Circle) = 0 := by
    dsimp [u]
    rw [hlift, circleMap_upper]
    exact sub_self _
  have hvz (x : Seed) : (v x : Circle) = 0 := by
    dsimp [v]
    rw [hlift, circleMap_lower]
    exact sub_self _
  have hueq := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hu
    (fun x y ↦ (huz x).trans (huz y).symm) join apex
  have hveq := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hv
    (fun x y ↦ (hvz x).trans (hvz y).symm) join apex
  simp only [u, v, height_join, height_apex, zero_div, neg_zero,
    sub_zero, lower_join, lower_apex] at hueq hveq
  change f (upper join) - 1 / 2 = f point at hueq
  linarith

/-- The explicit circle map is continuous and has no continuous real lift. -/
theorem circleMap_continuous_no_lift : Continuous circleMap ∧
    ¬ ∃ f : Space → ℝ, Continuous f ∧ ∀ z, (f z : Circle) = circleMap z :=
  ⟨continuous_circleMap, not_exists_continuous_lift⟩

end TopologyByExample.DispersionDouble
