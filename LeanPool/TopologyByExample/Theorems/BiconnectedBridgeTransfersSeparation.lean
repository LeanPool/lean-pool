/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTransfers

/-!
# Separation properties of the ultrafilter bridge tree

An interpolating function on the seed determines a separator on the whole tree.
Hereditary normality follows by the same interpolation on each open subspace.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology unitInterval
open TopologyByExample.BiconnectedBridge

namespace TopologyByExample.BiconnectedBridgeTree

variable {B : Type} [TopologicalSpace B]
private abbrev Tree (B : Type) := BiconnectedBridgeTree B

private theorem treeContinuousOn {D : Set (Tree B)} (hD : IsOpen D) {f : Tree B → ℝ}
    (hs : ContinuousOn (f ∘ base) (base ⁻¹' D))
    (hc : ∀ w, ContinuousOn (f ∘ copy w) (copy w ⁻¹' D)) : ContinuousOn f D := by
  refine (continuousOn_open_iff hD).mpr fun U hU ↦ isOpen_iff.mpr ⟨?_, ?_⟩
  · exact hs.isOpen_inter_preimage (hD.preimage continuous_base) hU
  · exact fun w ↦ (hc w).isOpen_inter_preimage (hD.preimage (continuous_copy w)) hU

private theorem continuousInterpolate (K L : Set (Tree B)) (hK : IsClosed K) (hL : IsClosed L)
    (hd : Disjoint K L) (seed : C(B, ℝ)) (hz : EqOn seed 0 (base ⁻¹' K))
    (ho : EqOn seed 1 (base ⁻¹' L)) :
    ∃ f : C(Tree B, ℝ), EqOn f 0 K ∧ EqOn f 1 L := by
  obtain ⟨f, hbase, hcopy, hf₀, hf₁⟩ := interpolate K L hK hL hd seed hz ho
  have hcont : Continuous f := continuous_def.mpr fun U hU ↦ isOpen_iff.mpr
    ⟨(show Continuous (f ∘ base) from hbase ▸ seed.continuous).isOpen_preimage _ hU,
      fun w ↦ (hcopy w).isOpen_preimage _ hU⟩
  exact ⟨⟨f, hcont⟩, hf₀, hf₁⟩

private theorem separatedByReal {X : Type*} [TopologicalSpace X] {K L : Set X}
    (f : C(X, ℝ)) (hf₀ : EqOn f 0 K) (hf₁ : EqOn f 1 L) : SeparatedNhds K L := by
  refine ⟨f ⁻¹' Iio (1/2), f ⁻¹' Ioi (1/2), isOpen_Iio.preimage f.continuous,
    isOpen_Ioi.preimage f.continuous, ?_, ?_, ?_⟩
  · intro x hx
    change f x < 1/2
    rw [hf₀ hx]
    norm_num
  · intro x hx
    change 1/2 < f x
    rw [hf₁ hx]
    norm_num
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁ h₂

/-- Normality of the seed gives normality of the tree. -/
theorem normalSpace [NormalSpace B] : NormalSpace (BiconnectedBridgeTree B) := by
  refine ⟨fun K L hK hL hd ↦ ?_⟩
  obtain ⟨s, hs₀, hs₁, _⟩ := exists_continuous_zero_one_of_isClosed
    (hK.preimage continuous_base) (hL.preimage continuous_base) (hd.preimage base)
  obtain ⟨f, hf₀, hf₁⟩ := continuousInterpolate K L hK hL hd s hs₀ hs₁
  exact separatedByReal f hf₀ hf₁

private theorem seedSingletons [FunctionallyHausdorffSpace B] (x y : Tree B) (hxy : x ≠ y) :
    ∃ seed : C(B, ℝ), EqOn seed 0 (base ⁻¹' {x}) ∧ EqOn seed 1 (base ⁻¹' {y}) := by
  by_cases hx : x ∈ range (base (B := B))
  · obtain ⟨b, rfl⟩ := hx
    by_cases hy : y ∈ range (base (B := B))
    · obtain ⟨c, rfl⟩ := hy
      obtain ⟨s, hs₀, hs₁⟩ :=
        FunctionallyHausdorffSpace.exists_continuousMap b c (fun h ↦ hxy (congrArg base h))
      refine ⟨⟨fun t ↦ (s t : ℝ), continuous_subtype_val.comp s.continuous⟩, ?_, ?_⟩
      · intro z hz
        rw [show z = b from base_injective hz]
        exact congrArg Subtype.val hs₀
      · intro z hz
        rw [show z = c from base_injective hz]
        exact congrArg Subtype.val hs₁
    · exact ⟨0, fun _ _ ↦ rfl, fun z hz ↦ (hy ⟨z, hz⟩).elim⟩
  · exact ⟨1, fun z hz ↦ (hx ⟨z, hz⟩).elim, fun _ _ ↦ rfl⟩

/-- Real functions on the tree separate points whenever they do on the seed. -/
theorem functionallyHausdorffSpace [FunctionallyHausdorffSpace B] :
    FunctionallyHausdorffSpace (BiconnectedBridgeTree B) := by
  have : T1Space (Tree B) := t1Space
  refine functionallyHausdorffSpace_iff_real.mpr fun x y hxy ↦ ?_
  obtain ⟨s, hz, ho⟩ := seedSingletons x y hxy
  obtain ⟨f, hf₀, hf₁⟩ := continuousInterpolate {x} {y} isClosed_singleton isClosed_singleton
    (by simpa using hxy) s hz ho
  exact ⟨f, (hf₀ (mem_singleton x)).trans_ne (zero_ne_one.trans_eq (hf₁ (mem_singleton y)).symm)⟩

/-- Complete regularity passes from a T₁ seed to its tree. -/
theorem completelyRegularSpace [T1Space B] [CompletelyRegularSpace B] :
    CompletelyRegularSpace (BiconnectedBridgeTree B) := by
  have : T1Space (Tree B) := t1Space
  refine ⟨fun x K hK hx ↦ ?_⟩
  obtain ⟨s, hz, ho⟩ : ∃ s : C(B, ℝ), EqOn s 0 (base ⁻¹' {x}) ∧ EqOn s 1 (base ⁻¹' K) := by
    by_cases hb : x ∈ range (base (B := B))
    · obtain ⟨b, rfl⟩ := hb
      obtain ⟨u, hu, hub, huK⟩ := CompletelyRegularSpace.completely_regular b _
        (hK.preimage continuous_base) hx
      refine ⟨⟨fun z ↦ (u z : ℝ), continuous_subtype_val.comp hu⟩, ?_, ?_⟩
      · intro z hz
        rw [show z = b from base_injective hz]
        exact congrArg Subtype.val hub
      · exact fun _ hz ↦ congrArg Subtype.val (huK hz)
    · exact ⟨1, fun z hz ↦ (hb ⟨z, hz⟩).elim, fun _ _ ↦ rfl⟩
  obtain ⟨f, hf₀, hf₁⟩ := continuousInterpolate {x} K isClosed_singleton hK
    (disjoint_singleton_left.mpr hx) s hz ho
  refine ⟨fun z ↦ projIcc 0 1 zero_le_one (f z), continuous_projIcc.comp f.continuous, ?_, ?_⟩
  · simp [hf₀ (mem_singleton x)]
  · intro z hz
    simp [hf₁ hz]

/-- Hereditary normality of the seed gives hereditary normality of the tree. -/
theorem completelyNormalSpace [CompletelyNormalSpace B] :
    CompletelyNormalSpace (BiconnectedBridgeTree B) := by
  classical
  refine completelyNormalSpace_iff_forall_isOpen_normalSpace.mpr fun D hD ↦
    ⟨fun K L hK hL hd ↦ ?_⟩
  obtain ⟨K', hK', rfl⟩ := isClosed_induced_iff.mp hK
  obtain ⟨L', hL', rfl⟩ := isClosed_induced_iff.mp hL
  let V := base ⁻¹' D
  let j : V → Tree B := base ∘ Subtype.val
  have hj : Continuous j := continuous_base.comp continuous_subtype_val
  have hdisj (x) (hx : x ∈ D) : x ∈ K' → x ∉ L' :=
    fun h₁ h₂ ↦ Set.disjoint_left.mp hd (show (⟨x, hx⟩ : D) ∈ Subtype.val ⁻¹' K' from h₁) h₂
  obtain ⟨v, hv₀, hv₁, _⟩ := exists_continuous_zero_one_of_isClosed (hK'.preimage hj)
    (hL'.preimage hj) (Set.disjoint_left.mpr fun x ↦ hdisj _ x.property)
  let seed : B → ℝ := fun b ↦ if hb : b ∈ V then v ⟨b, hb⟩ else 0
  have hsv (b : V) : seed b = v b := dite_eq_left b.property
  obtain ⟨f, hfb, hfc, hf₀, hf₁⟩ := interpolateOn D K' L' hK' hL' hdisj seed
    (fun b hb ↦ (hsv ⟨b, hb.1⟩).trans (hv₀ hb.2))
    (fun b hb ↦ (hsv ⟨b, hb.1⟩).trans (hv₁ hb.2))
  have hseed : ContinuousOn seed V := continuousOn_iff_continuous_domRestrict.mpr
    (v.continuous.congr fun b ↦ (hsv b).symm)
  have hcf := treeContinuousOn hD (f := f) (hfb ▸ hseed) hfc
  refine separatedByReal ⟨_, continuousOn_iff_continuous_domRestrict.mp hcf⟩
    (fun b hb ↦ hf₀ ⟨b.property, hb⟩) (fun b hb ↦ hf₁ ⟨b.property, hb⟩)

end TopologyByExample.BiconnectedBridgeTree
