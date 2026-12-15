/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerLocalCurves
public import LeanPool.TopologyByExample.Theorems.BernsteinMeagreReservoir
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Actual Cantor windows for local Miller curves

Every open Cantor window has continuum many coordinates. Interval windows
with endpoints outside the Cantor set are compact and zero-dimensional.
The dense trace obstruction on one such window gives a nowhere-dense
projection in the whole Cantor set, as required for countable stage histories.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Topology Cardinal

namespace TopologyByExample.MillerPlane

/-- Every nonempty open set of binary sequences contains a binary-sequence copy. -/
theorem exists_binary_injection_open {U : Set (ℕ → Bool)} (hU : IsOpen U)
    (hUne : U.Nonempty) : ∃ f : (ℕ → Bool) → U, Function.Injective f := by
  classical
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  let N := I.sup id + 1
  let f (z : ℕ → Bool) (n : ℕ) := if n < N then x n else z (n - N)
  have hf : ∀ z, f z ∈ U := by
    intro z
    apply hsub
    intro n hn
    have hnN : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    simpa [f, hnN] using (hu n hn).2
  refine ⟨fun z ↦ ⟨f z, hf z⟩, ?_⟩
  intro z w h
  funext n
  have he := congrFun (congrArg Subtype.val h) (N + n)
  simpa [f] using he

/-- Every nonempty open Cantor window has continuum many coordinates. -/
theorem cardinal_open_cantor {U : Set cantorSet} (hU : IsOpen U) (hUne : U.Nonempty) :
    #U = 𝔠 := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  let e := cantorSetHomeomorphNatToBool
  obtain ⟨f, hf⟩ := exists_binary_injection_open (e.isOpenMap U hU) (hUne.image e)
  let g : (e '' U) → U := fun z ↦ ⟨e.symm z, by
    obtain ⟨x, hx, he⟩ := z.property
    simpa [← he] using hx⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val h)
  have h := Cardinal.mk_le_of_injective (hg.comp hf)
  simpa using h

/-- A literal interval window in the Cantor set. -/
def cantorWindow (a b : ℝ) : Set ℝ := cantorSet ∩ Icc a b

/-- These windows are compact. -/
theorem isCompact_cantorWindow (a b : ℝ) : IsCompact (cantorWindow a b) :=
  isCompact_cantorSet.inter_right isClosed_Icc

/-- These windows are zero-dimensional with their literal induced topology. -/
theorem zeroDimensionalSpace_cantorWindow (a b : ℝ) :
    ZeroDimensionalSpace (cantorWindow a b) := by
  let : CompactSpace (cantorWindow a b) :=
    isCompact_iff_compactSpace.mp (isCompact_cantorWindow a b)
  let : TotallyDisconnectedSpace (cantorWindow a b) :=
    totallyDisconnectedSpace_subtype_iff.mpr
      (fun t ht hc ↦ BernsteinMeagreReservoir.totallyDisconnected_cantorSet t
        (fun x hx ↦ (ht hx).1) hc)
  infer_instance

/-- Endpoints outside Cantor space turn the closed window into its open interval trace. -/
theorem cantorWindow_subset_Ioo {a b : ℝ} (ha : a ∉ cantorSet) (hb : b ∉ cantorSet) :
    cantorWindow a b ⊆ Ioo a b := by
  rintro x ⟨hx, hax, hxb⟩
  exact ⟨hax.lt_of_ne (fun he ↦ ha (he ▸ hx)),
    hxb.lt_of_ne (fun he ↦ hb (he ▸ hx))⟩

/-- A nonempty interval window with exterior endpoints has continuum many coordinates. -/
theorem cardinal_cantorWindow {a b : ℝ} (ha : a ∉ cantorSet) (hb : b ∉ cantorSet)
    (hC : (cantorWindow a b).Nonempty) : #(cantorWindow a b) = 𝔠 := by
  let U : Set cantorSet := Subtype.val ⁻¹' Ioo a b
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := hC
    exact ⟨⟨x, hx.1⟩, cantorWindow_subset_Ioo ha hb hx⟩
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  rw [← cardinal_open_cantor hU hUne]
  apply Cardinal.mk_le_of_injective (f := fun x : U ↦
    (⟨(x.val : ℝ), x.val.property, x.property.1.le, x.property.2.le⟩ : cantorWindow a b))
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : cantorWindow a b ↦ (z : ℝ)) h

/-- A countable forbidden set permits exterior interval endpoints around any Cantor point. -/
theorem exists_cantorWindow {x l r : ℝ} (hx : x ∈ cantorSet) (hxl : l < x) (hxr : x < r)
    {H : Set ℝ} (hH : H.Countable) :
    ∃ a b : ℝ, l < a ∧ a < x ∧ x < b ∧ b < r ∧ a ∉ cantorSet ∧ b ∉ cantorSet ∧
      a ∉ H ∧ b ∉ H ∧ x ∈ cantorWindow a b := by
  have hd : Dense cantorSetᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_cantorSet,
      BernsteinMeagreReservoir.nowhereDense_of_closed_totallyDisconnected
        isClosed_cantorSet BernsteinMeagreReservoir.totallyDisconnected_cantorSet⟩).2
  obtain ⟨p, hp, hpl, hpx⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hxl)
  obtain ⟨a, haH, haC, hal, hax⟩ := (hH.dense_compl (𝕜 := ℝ)).exists_mem_open
    (isClosed_cantorSet.isOpen_compl.inter isOpen_Ioo) ⟨p, hp, hpl, hpx⟩
  obtain ⟨q, hq, hqx, hqr⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hxr)
  obtain ⟨b, hbH, hbC, hbx, hbr⟩ := (hH.dense_compl (𝕜 := ℝ)).exists_mem_open
    (isClosed_cantorSet.isOpen_compl.inter isOpen_Ioo) ⟨q, hq, hqx, hqr⟩
  exact ⟨a, b, hal, hax, hbx, hbr, haC, hbC, haH, hbH, hx, hax.le, hbx.le⟩

open MillerGraphs in
/-- Dense trace over the whole window gives globally nowhere-dense bad projection. -/
theorem isNowhereDense_global_curve_projection {a b : ℝ}
    (ha : a ∉ cantorSet) (hb : b ∉ cantorSet)
    (T : Set (cantorWindow a b × ℝ)) (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    (hf : Dense {x : cantorWindow a b | (x, f x) ∈ T})
    (hg : Dense {x : cantorWindow a b | (x, g x) ∈ T})
    {B : Set (ℝ × ℝ)} (hB : IsClosed B)
    (hBT : ∀ p ∈ T, ((p.1 : ℝ), p.2) ∉ B) :
    IsNowhereDense {x : cantorSet | ∃ y : ℝ,
      ((x : ℝ), y) ∈ graphCurve f g hfg a b ∩ B} := by
  let j : cantorWindow a b → cantorSet := fun x ↦ ⟨x, x.property.1⟩
  have hj : Topology.IsInducing j := Topology.IsInducing.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsInducing.subtypeVal
  have hn := hj.isNowhereDense_image
    (isNowhereDense_curve_projection T f g hfg (cantorWindow_subset_Ioo ha hb) hf hg hB hBT)
  apply hn.mono
  rintro x ⟨y, hyJ, hyB⟩
  have hbounds := (graphCurve_bounds f g hfg hyJ).1
  exact ⟨⟨x, x.property, hbounds⟩, ⟨y, hyJ, hyB⟩, rfl⟩

end TopologyByExample.MillerPlane
