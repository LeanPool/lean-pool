/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UltrafilterAttachmentTransfers
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Theorems.NaturalsPowerMetacompact
public import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Attaching the legs of the punctured Knaster–Kuratowski fan

Every clopen subset of the parameter space contains entire legs. Attaching the
upper portion of each leg connects the cap, while a truncated height function
still varies on its lower portion.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology

namespace TopologyByExample.UltrafilterCap

variable {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R]

/-- Attach along the marked subset of the first summand and the entire second summand. -/
def marks (H : Set Y) (R : Type*) : Set (Y ⊕ R) := {x | Sum.elim (· ∈ H) (fun _ ↦ True) x}

/-- Each nonempty clopen subset meets the extended attachment set. -/
theorem sumHits {H : Set Y} (hits : ∀ s : Set Y, IsClopen s → s.Nonempty → (s ∩ H).Nonempty)
    (s : Set (Y ⊕ R)) (hs : IsClopen s) (hne : s.Nonempty) : (s ∩ marks H R).Nonempty := by
  obtain ⟨x|x,hx⟩ := hne
  · obtain ⟨a,ha,ha'⟩ := hits _ (hs.preimage continuous_inl) ⟨x,hx⟩
    exact ⟨Sum.inl a,ha,ha'⟩
  · exact ⟨Sum.inr x,hx,trivial⟩

/-- An attached closed summand transfers failure of countable metacompactness. -/
theorem not_countablyMetacompact_sum (H : Set Y) (hR : ¬ CountablyMetacompactSpace R) :
    ¬ CountablyMetacompactSpace (UltrafilterCap (marks H R)) := by
  intro h
  exact hR (((isClosedEmbedding_basePt (K := marks H R)).comp
    (IsClosedEmbedding.inr (X := Y) (Y := R))).countablyMetacompactSpace)

/-- Upper portion of the punctured fan in leg coordinates. -/
def fanMarks : Set KnasterKuratowski.params := {q | (1:ℝ)/4 ≤ q.val.2}

private theorem fanHits (s : Set KnasterKuratowski.params) (hs : IsClopen s)
    (hne : s.Nonempty) : (s ∩ fanMarks).Nonempty := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨y,hy,hy₁,hy₂,_⟩ := KnasterKuratowski.exists_height_gt
    (q.val.1 ∈ KnasterKuratowski.endpoints) (y := (1:ℝ)/4) (by norm_num) one_pos
  let r : KnasterKuratowski.params := ⟨(q.val.1,y),q.property.1,⟨by linarith,hy₂⟩,hy.symm⟩
  exact ⟨r,KnasterKuratowski.mem_of_isClopen hs (a := q) rfl hq,hy₁.le⟩

/-- The fan attachment optionally contains another entire closed summand. -/
abbrev FanCap (R : Type*) := UltrafilterCap (marks fanMarks R)

instance : PreconnectedSpace (FanCap R) := preconnected_of_hits (sumHits fanHits)

instance [TotallyDisconnectedSpace R] : BiconnectedSpace (FanCap R) :=
  biconnectedSpace inferInstance

/-- Truncated height separates the natural-number trace from a foot of the fan. -/
theorem not_stronglyConnected_fan : ¬ StronglyConnectedSpace (FanCap R) := by
  let h : KnasterKuratowski.params → ℝ := fun q ↦ max 0 (1/4 - q.val.2)
  have hh : Continuous h := continuous_const.max (continuous_const.sub
    (continuous_snd.comp continuous_subtype_val))
  let g : KnasterKuratowski.params ⊕ R → ℝ := Sum.elim h (fun _ ↦ 0)
  have hg : Continuous g := continuous_sum_dom.mpr ⟨hh,continuous_const⟩
  let f : C(FanCap R, ℝ) := ⟨extendZero g, continuous_zeroExtension hg (by
    rintro (q|r) hq
    · exact max_eq_left (sub_nonpos.mpr hq)
    · rfl)⟩
  intro hs
  have he := hs.apply_eq_apply f (natPt 0) (basePt (Sum.inl KnasterKuratowski.baseParam))
  change (0 : ℝ) = max 0 (1/4 - 0) at he
  norm_num at he

/-- The small fan cap is countably metacompact. -/
theorem countablyMetacompact_fan : CountablyMetacompactSpace (FanCap PUnit) := by
  let : CountablyMetacompactSpace (KnasterKuratowski.params ⊕ PUnit) :=
    countablyMetacompactSpace_sum_iff.mpr ⟨inferInstance,inferInstance⟩
  exact countablyMetacompact

/-- The fan attachment with an extra marked point. -/
abbrev fanPoint := FanCap PUnit.{1}

/-- The fan attachment with the continuum power of the naturals attached. -/
abbrev fanPower := FanCap NaturalsContinuumPower

/-- A closed continuum power of the naturals precludes countable metacompactness. -/
theorem not_countablyMetacompact_power_summand {Y : Type*} [TopologicalSpace Y] {H : Set Y} :
    ¬ CountablyMetacompactSpace (UltrafilterCap (marks H NaturalsContinuumPower)) :=
  not_countablyMetacompact_sum _ NaturalsPowerMetacompact.not_countablyMetacompactContinuum

end TopologyByExample.UltrafilterCap
