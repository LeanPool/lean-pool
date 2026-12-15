/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Prescribing a countable dense set on an arc

An order isomorphism between dense subsets of the unit interval extends by
lower cuts to an order isomorphism of the whole interval. Cantor's countable
dense-order theorem then supplies endpoint-preserving homeomorphisms mapping
any prescribed countable dense interior set onto another.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

/-- Extend an order isomorphism of dense interval subsets using lower cuts. -/
def denseOrderExtension {D E : Set I} (e : D ≃o E) (x : I) : I :=
  sSup {y | ∃ d : D, d.val ≤ x ∧ (e d).val = y}

/-- The lower-cut extension is monotone. -/
theorem monotone_denseOrderExtension {D E : Set I} (e : D ≃o E) :
    Monotone (denseOrderExtension e) := by
  intro x y hxy
  apply sSup_le_sSup
  rintro z ⟨d, hd, rfl⟩
  exact ⟨d, hd.trans hxy, rfl⟩

/-- The lower-cut extension agrees with the original order isomorphism. -/
theorem denseOrderExtension_apply {D E : Set I} (e : D ≃o E) (d : D) :
    denseOrderExtension e d.val = (e d).val := by
  apply le_antisymm
  · apply sSup_le
    rintro y ⟨b, hb, rfl⟩
    exact e.monotone hb
  · exact le_sSup ⟨d, le_rfl, rfl⟩

/-- Density of the original domain makes the lower-cut extension strictly increasing. -/
theorem strictMono_denseOrderExtension {D E : Set I} (e : D ≃o E) (hD : Dense D) :
    StrictMono (denseOrderExtension e) := by
  intro x y hxy
  obtain ⟨d, hd, hxd, hdy⟩ := hD.exists_between hxy
  obtain ⟨b, hb, hdb, hby⟩ := hD.exists_between hdy
  calc
    denseOrderExtension e x ≤ denseOrderExtension e d :=
      monotone_denseOrderExtension e hxd.le
    _ = (e ⟨d, hd⟩).val := denseOrderExtension_apply e ⟨d, hd⟩
    _ < (e ⟨b, hb⟩).val := e.strictMono hdb
    _ = denseOrderExtension e b := (denseOrderExtension_apply e ⟨b, hb⟩).symm
    _ ≤ denseOrderExtension e y := monotone_denseOrderExtension e hby.le

/-- The range of the extension contains the prescribed dense target set. -/
theorem denseRange_denseOrderExtension {D E : Set I} (e : D ≃o E) (hE : Dense E) :
    DenseRange (denseOrderExtension e) := by
  apply hE.mono
  intro y hy
  refine ⟨(e.symm ⟨y, hy⟩).val, ?_⟩
  rw [denseOrderExtension_apply]
  simp

/-- A monotone lower-cut extension with dense target is continuous. -/
theorem continuous_denseOrderExtension {D E : Set I} (e : D ≃o E) (hE : Dense E) :
    Continuous (denseOrderExtension e) :=
  (monotone_denseOrderExtension e).continuous_of_denseRange
    (denseRange_denseOrderExtension e hE)

/-- Compactness and density make the lower-cut extension onto the whole interval. -/
theorem surjective_denseOrderExtension {D E : Set I} (e : D ≃o E) (hE : Dense E) :
    Function.Surjective (denseOrderExtension e) := by
  apply range_eq_univ.mp
  rw [← (isCompact_range (continuous_denseOrderExtension e hE)).isClosed.closure_eq]
  exact (denseRange_denseOrderExtension e hE).closure_eq

/-- The actual order isomorphism extending an isomorphism of dense interval subsets. -/
def intervalOrderIso {D E : Set I} (e : D ≃o E) (hD : Dense D) (hE : Dense E) : I ≃o I :=
  StrictMono.orderIsoOfSurjective (denseOrderExtension e)
    (strictMono_denseOrderExtension e hD) (surjective_denseOrderExtension e hE)

/-- The extended interval isomorphism carries the specified set exactly onto its target. -/
theorem intervalOrderIso_image {D E : Set I} (e : D ≃o E) (hD : Dense D) (hE : Dense E) :
    intervalOrderIso e hD hE '' D = E := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change denseOrderExtension e x ∈ E
    rw [denseOrderExtension_apply e ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro hy
    refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
    change denseOrderExtension e _ = y
    rw [denseOrderExtension_apply]
    simp

/-- A dense subset of the interval inherits a dense linear order. -/
theorem denselyOrdered_dense_subset {D : Set I} (hD : Dense D) : DenselyOrdered D := by
  constructor
  intro x y hxy
  obtain ⟨z, hz, hxz, hzy⟩ := hD.exists_between hxy
  exact ⟨⟨z, hz⟩, hxz, hzy⟩

/-- A dense interval subset omitting the left endpoint has no least element. -/
theorem noMinOrder_dense_subset {D : Set I} (hD : Dense D)
    (hzero : ∀ x ∈ D, 0 < x) : NoMinOrder D := by
  constructor
  intro x
  obtain ⟨y, hy, _, hyx⟩ := hD.exists_between (hzero x.val x.property)
  exact ⟨⟨y, hy⟩, hyx⟩

/-- A dense interval subset omitting the right endpoint has no greatest element. -/
theorem noMaxOrder_dense_subset {D : Set I} (hD : Dense D)
    (hone : ∀ x ∈ D, x < 1) : NoMaxOrder D := by
  constructor
  intro x
  obtain ⟨y, hy, hxy, _⟩ := hD.exists_between (hone x.val x.property)
  exact ⟨⟨y, hy⟩, hxy⟩

/-- Two countable dense interior sets can be matched by an increasing interval homeomorphism. -/
theorem exists_interval_homeomorph_countable_dense {D E : Set I}
    (hDc : D.Countable) (hEc : E.Countable) (hD : Dense D) (hE : Dense E)
    (hDint : ∀ x ∈ D, 0 < x ∧ x < 1) (hEint : ∀ x ∈ E, 0 < x ∧ x < 1) :
    ∃ e : I ≃ₜ I, e 0 = 0 ∧ e 1 = 1 ∧ e '' D = E := by
  let : Countable D := hDc.to_subtype
  let : Countable E := hEc.to_subtype
  let : Nonempty D := hD.nonempty.to_subtype
  let : Nonempty E := hE.nonempty.to_subtype
  let : DenselyOrdered D := denselyOrdered_dense_subset hD
  let : DenselyOrdered E := denselyOrdered_dense_subset hE
  let : NoMinOrder D := noMinOrder_dense_subset hD (fun x hx ↦ (hDint x hx).1)
  let : NoMinOrder E := noMinOrder_dense_subset hE (fun x hx ↦ (hEint x hx).1)
  let : NoMaxOrder D := noMaxOrder_dense_subset hD (fun x hx ↦ (hDint x hx).2)
  let : NoMaxOrder E := noMaxOrder_dense_subset hE (fun x hx ↦ (hEint x hx).2)
  obtain ⟨e⟩ := Order.iso_of_countable_dense D E
  refine ⟨(intervalOrderIso e hD hE).toHomeomorph, ?_, ?_, intervalOrderIso_image e hD hE⟩
  · exact (intervalOrderIso e hD hE).map_bot
  · exact (intervalOrderIso e hD hE).map_top

end TopologyByExample.DendriteTheory
