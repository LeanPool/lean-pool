/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonMaximality
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactDecreasing
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Normality and countable metacompactness fail for Solomon's space

Full fibres over dense sets of levels force dense ordinary interiors in the
isolated traces. Disjoint rational and irrational fibres obstruct normality;
decreasing rational tails and the Baire theorem obstruct countable metacompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace
open TopologyByExample.SolomonSystem.Space

namespace TopologyByExample

namespace Solomon

/-- A fixed ordinary interval of levels bounded away from the apex. -/
noncomputable abbrev Window := Ioo (1 / 4 : ℝ) (1 / 2)

/-- The window contains its midpoint. -/
instance : Nonempty Window := ⟨⟨3 / 8, by norm_num⟩⟩

/-- The window as a subset of the isolated interval. -/
def windowPoint (x : Window) : SolomonInterval :=
  ⟨x, lt_trans (by norm_num) x.property.1, lt_trans x.property.2 (by norm_num)⟩

/-- Its set-theoretic inclusion in the isolated stratum. -/
def windowIsolated (x : Window) : SolomonScattered := isolated (windowPoint x)

/-- All middle fibres with levels in a prescribed subset of the window. -/
def fibres (B : Set ℝ) : Set SolomonScattered :=
  middle '' {a : Middle | (a.1 : ℝ) ∈ Window ∧ (a.1 : ℝ) ∈ B}

/-- Every such collection of fibres is closed, independently of the level set. -/
theorem isClosed_fibres (B : Set ℝ) : IsClosed (fibres B) :=
  isClosed_middle_image ⟨1 / 2, by norm_num, fun _ ha ↦ ha.1.2.le⟩

/-- Dense levels of full fibres force dense ordinary interiors of their isolated trace. -/
theorem dense_window_trace_interior {B : Set ℝ} (hB : Dense B)
    {U : Set SolomonScattered} (hU : IsOpen U) (hBU : fibres B ⊆ U) :
    Dense ((fun x : Window ↦ (x : ℝ)) ⁻¹' interior (trace U)) := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  have hVo : IsOpen ((fun x : Window ↦ (x : ℝ)) '' V) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _ hV
  obtain ⟨r, hrV, hrB⟩ := dense_iff_inter_open.mp hB _ hVo (hVne.image _)
  obtain ⟨v, hv, rfl⟩ := hrV
  have hcl : (v : ℝ) ∈ closure (interior (trace U)) := by
    apply mem_closure_interior_trace hU (windowPoint v)
    intro s
    exact hBU ⟨⟨windowPoint v, s⟩, ⟨v.property, hrB⟩, rfl⟩
  obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := mem_closure_iff.mp hcl _ hVo ⟨v, hv, rfl⟩
  exact ⟨w, hw, hx⟩

/-- The ordinary interior of each relevant preimage is dense; no continuity of
`windowIsolated` is used. -/
theorem dense_window_preimage_interior {B : Set ℝ} (hB : Dense B)
    {U : Set SolomonScattered} (hU : IsOpen U) (hBU : fibres B ⊆ U) :
    Dense (interior (windowIsolated ⁻¹' U)) := by
  apply (dense_window_trace_interior hB hU hBU).mono
  apply interior_maximal _ (isOpen_interior.preimage continuous_subtype_val)
  intro x hx
  exact mem_trace.mp (interior_subset hx)

/-- Rational and irrational level fibres cannot have disjoint open neighbourhoods. -/
theorem not_normalSpace : ¬ NormalSpace SolomonScattered := by
  intro h
  let := h
  have hdis : Disjoint (fibres (range ((↑) : ℚ → ℝ))) (fibres {x | Irrational x}) := by
    apply disjoint_left.mpr
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hba' : b = a := middle.inj hba
    subst b
    exact hb.2 ha.2
  obtain ⟨U, V, hU, hV, hRU, hIV, hUV⟩ :=
    normal_separation (isClosed_fibres _) (isClosed_fibres _) hdis
  have hUd := dense_window_preimage_interior Rat.denseRange_cast hU hRU
  have hVd := dense_window_preimage_interior dense_irrational hV hIV
  obtain ⟨x, hxU, hxV⟩ := (hUd.inter_of_isOpen_left hVd isOpen_interior).nonempty
  exact hUV.le_bot ⟨show x ∈ windowIsolated ⁻¹' U from interior_subset hxU,
    show x ∈ windowIsolated ⁻¹' V from interior_subset hxV⟩

/-- Rational levels remaining after finitely many encoded rationals are removed. -/
def rationalLevels (n : ℕ) : Set ℝ :=
  ((↑) : ℚ → ℝ) '' {q | n ≤ Encodable.encode q}

/-- Every rational tail remains dense in the usual real line. -/
theorem dense_rationalLevels (n : ℕ) : Dense (rationalLevels n) := by
  have hfinite : ({q : ℚ | Encodable.encode q < n} : Set ℚ).Finite :=
    (finite_Iio n).preimage Encodable.encode_injective.injOn
  apply (Rat.denseRange_cast.sdiff_finite (hfinite.image ((↑) : ℚ → ℝ))).mono
  rintro y ⟨⟨q, rfl⟩, hq⟩
  refine ⟨q, ?_, rfl⟩
  change n ≤ Encodable.encode q
  by_contra hn
  exact hq ⟨q, lt_of_not_ge hn, rfl⟩

/-- The corresponding closed fibre sets decrease. -/
theorem antitone_rationalFibres : Antitone (fun n ↦ fibres (rationalLevels n)) := by
  intro m n hmn
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨q, hq, hqa⟩ := ha.2
  exact ⟨a, ⟨ha.1, q, hmn.trans hq, hqa⟩, rfl⟩

/-- No middle point remains in every rational fibre tail. -/
theorem iInter_rationalFibres : ⋂ n, fibres (rationalLevels n) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_iInter.mp hx 0
  obtain ⟨q, _, hqa⟩ := ha.2
  obtain ⟨b, hb, hba⟩ := mem_iInter.mp hx (Encodable.encode q + 1)
  have hba' : b = a := middle.inj hba
  subst b
  obtain ⟨p, hp, hpa⟩ := hb.2
  have hpq : p = q := Rat.cast_injective (hpa.trans hqa.symm)
  subst p
  change Encodable.encode q + 1 ≤ Encodable.encode q at hp
  omega

/-- Solomon's scattered space is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace SolomonScattered := by
  let : BaireSpace Window := isOpen_Ioo.baireSpace
  apply not_countablyMetacompactSpace_of_dense_interiors windowIsolated
    (fun n ↦ fibres (rationalLevels n)) (fun _ ↦ isClosed_fibres _)
    antitone_rationalFibres iInter_rationalFibres
  intro n U hU hFU
  exact dense_window_preimage_interior (dense_rationalLevels n) hU hFU

end Solomon
end TopologyByExample
