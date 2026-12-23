/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.Capacity
public import LeanPool.SolaUnique.Paper.Prelim.Capacity.Relative
public import LeanPool.SolaUnique.Paper.Prelim.Charts

import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
import LeanPool.SolaUnique.Paper.Appendix.Extension

/-! # Cap Equiv: Relative Bound -/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace PLaplace.Paper.lem_cap_equiv

private theorem relative_le_whole {n : ℕ} (Ω : Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    {E : Set (Fin n → ℝ)} (hE : E ⊆ closure (Ω : Set (Fin n → ℝ))) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    relativeCapacity Ω hb hc hL p hp hpn E hE ≤ capacity p E := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨G, hGo, hEG, hwG⟩ := hw
  obtain ⟨v, hval, hnorm⟩ := DT1_restrict (V := Ω) (by simp) w
  let O : Set (closure (Ω : Set (Fin n → ℝ))) := Subtype.val ⁻¹' G
  have hO : IsOpen O := hGo.preimage continuous_subtype_val
  have himage : Subtype.val '' O = G ∩ closure (Ω : Set (Fin n → ℝ)) := by
    exact image_preimage_eq_inter_range.trans (congrArg (G ∩ ·) Subtype.range_coe)
  have hOΩ : Subtype.val '' O ∩ (Ω : Set (Fin n → ℝ)) ⊆ Ω := inter_subset_right
  have hOG : Subtype.val '' O ∩ (Ω : Set (Fin n → ℝ)) ⊆ G := by
    rw [himage]
    exact inter_subset_left.trans inter_subset_left
  have hv : ∀ᵐ x ∂volume.restrict (Subtype.val '' O ∩ (Ω : Set (Fin n → ℝ))),
      1 ≤ v.value x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hOΩ hval,
      ae_restrict_of_ae_restrict_of_subset hOG hwG] with x hx hwx
    exact hx ▸ hwx
  have hEO : E ⊆ Subtype.val '' O := by
    rw [himage]
    exact subset_inter hEG hE
  calc
    relativeCapacity Ω hb hc hL p hp hpn E hE ≤ ENNReal.ofReal (‖v‖ ^ p) :=
      iInf₂_le v ⟨O, hO, hEO, hv⟩
    _ ≤ ENNReal.ofReal (‖w‖ ^ p) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith))

private theorem lipPair_max {n : ℕ}
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) : LipPair Ψ (max L₁ L₂) (max L₁ L₂) := by
  constructor
  · intro x hx y hy
    exact (h.1 x hx y hy).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_left L₁ L₂)) (len_nonneg _))
  · intro x hx y hy
    exact (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_right L₁ L₂)) (len_nonneg _))

/-- `lem:cap-equiv#relative-bound`.
Restriction gives the comparison with coefficient one. Extension by reflection in the fixed
boundary charts gives the reverse comparison with one constant for every subset of the closure. -/
theorem relative_bound {k : ℕ} {p : ℝ} (Ω : Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ)) {m : ℕ}
    (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (hcov : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target)
    (hchart : ∀ j,
      let Q : Set (Fin (k + 1) → ℝ) := openBox (n := k + 1) (fun _ => -1) (fun _ => 1)
      (Ψ j).source = Q ∧ (∃ L₁ L₂ : ℝ≥0, LipPair (Ψ j) L₁ L₂) ∧
        ⇑(Ψ j) '' (Q ∩ {y | 0 < y (Fin.last k)}) = (Ψ j).target ∩ Ω ∧
        ⇑(Ψ j) '' (Q ∩ {y | y (Fin.last k) = 0}) =
          (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
        ⇑(Ψ j) '' (Q ∩ {y | y (Fin.last k) < 0}) =
          (Ψ j).target \ closure (Ω : Set (Fin (k + 1) → ℝ))) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    ∃ c : ℝ, 0 < c ∧
      ∀ (E : Set (Fin (k + 1) → ℝ)) (hE : E ⊆ closure (Ω : Set (Fin (k + 1) → ℝ))),
        relativeCapacity Ω hb hc hL p hp hpn E hE ≤ capacity p E ∧
          capacity p E ≤ ENNReal.ofReal c * relativeCapacity Ω hb hc hL p hp hpn E hE := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  obtain ⟨U₀, hU₀, _, _, ζ, N, ext, hζ, _, hclN, hsum, hExt⟩ :=
    eq_extension Ω hb hc hL hp hpn Ψ hcov hchart
  let U : Option (Fin m) → Opens (Fin (k + 1) → ℝ) :=
    fun i => i.elim U₀ (fun j => ⟨(Ψ j).target, (Ψ j).open_target⟩)
  let fold : Option (Fin m) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun i => i.elim id (fun j x => Ψ j (X8_absLast ((Ψ j).symm x)))
  have habs (j : Fin m) (y : Fin (k + 1) → ℝ) (hy : y ∈ (Ψ j).source) :
      X8_absLast y ∈ (Ψ j).source := by
    rw [(hchart j).1] at hy ⊢
    exact X8_absLast_box hy
  have hplus (j : Fin m) :
      ⇑(Ψ j) '' ((Ψ j).source ∩ {y | 0 < y (Fin.last k)}) = (Ψ j).target ∩ Ω := by
    rw [(hchart j).1]
    exact (hchart j).2.2.1
  have hface (j : Fin m) :
      ⇑(Ψ j) '' ((Ψ j).source ∩ {y | y (Fin.last k) = 0}) =
        (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [(hchart j).1]
    exact (hchart j).2.2.2.1
  have hlip (j : Fin m) : ∃ A : ℝ≥0, LipPair (Ψ j) A A := by
    obtain ⟨L₁, L₂, h⟩ := (hchart j).2.1
    exact ⟨max L₁ L₂, lipPair_max h⟩
  have hfr : volume (frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
    have hnull (j : Fin m) :
        volume ((Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
      obtain ⟨_, hj⟩ := hlip j
      exact X8_geom_frontier hj (hface j)
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hnull)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨j, hj, hx⟩
  have hmaps : ∀ i, ∀ x ∈ (U i : Set (Fin (k + 1) → ℝ)),
      fold i x ∈ closure (Ω : Set (Fin (k + 1) → ℝ))
    | none => fun x hx => by
      change x ∈ closure (Ω : Set (Fin (k + 1) → ℝ))
      exact subset_closure (hU₀ (subset_closure hx))
    | some j => X8_geom_maps (habs j) (hplus j) (hface j)
  have hfix : ∀ i, ∀ x ∈ (U i : Set (Fin (k + 1) → ℝ)),
      x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)) → fold i x = x
    | none => fun _ _ _ => rfl
    | some j => X8_geom_fix (hplus j) (hface j)
  have hcont : ∀ i, ContinuousOn (fold i) (U i)
    | none => continuous_id.continuousOn
    | some j => X8_geom_cont (habs j)
  have hnull : ∀ i S, volume S = 0 → volume ((U i : Set (Fin (k + 1) → ℝ)) ∩ fold i ⁻¹' S) = 0
    | none => fun _ hS => measure_mono_null inter_subset_right hS
    | some j => by
      obtain ⟨_, hj⟩ := hlip j
      exact X8_geom_null hj (habs j)
  have hcompact : IsCompact (closure (Ω : Set (Fin (k + 1) → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨δ, hδ, hδN⟩ := hcompact.exists_thickening_subset_open N.isOpen hclN
  let c : ℝ := (‖ext‖ + 1) ^ p
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcoef₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hcpos).ne'
  have hcoef_top : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨c, hcpos, fun E hE => ⟨relative_le_whole Ω hb hc hL hp hpn hE, ?_⟩⟩
  unfold relativeCapacity
  simp only [ENNReal.mul_iInf_of_ne hcoef₀ hcoef_top]
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨O, hO, hEO, hwO⟩ := hw
  obtain ⟨G, hGo, rfl⟩ := isOpen_induced_iff.mp hO
  rw [image_preimage_eq_inter_range, Subtype.range_coe] at hEO hwO
  have hGΩ : (G ∩ closure (Ω : Set (Fin (k + 1) → ℝ))) ∩ (Ω : Set (Fin (k + 1) → ℝ)) =
      G ∩ (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [inter_assoc, inter_eq_right.mpr subset_closure]
  rw [hGΩ, ← Measure.restrict_restrict hGo.measurableSet,
    ae_restrict_iff' hGo.measurableSet] at hwO
  obtain ⟨W, hGW, hwW⟩ := X8_clause_G (T := U) (ψ := fold) hmaps hfix hcont hnull hfr
    (fun i => (hζ i).2.2.1) (fun i => (hζ i).2.2.2) hδ
    (fun x hx => hsum x (hδN hx)) ((hExt w).1 _ (Filter.EventuallyEq.rfl)) ⟨G, hGo⟩ hwO
  have hnorm : ‖ext w‖ ≤ (‖ext‖ + 1) * ‖w‖ :=
    (ext.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc
    capacity p E ≤ ENNReal.ofReal (‖ext w‖ ^ p) :=
      iInf₂_le (ext w) ⟨W, W.isOpen, hEO.trans hGW, hwW⟩
    _ ≤ ENNReal.ofReal (((‖ext‖ + 1) * ‖w‖) ^ p) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith))
    _ = ENNReal.ofReal c * ENNReal.ofReal (‖w‖ ^ p) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), ENNReal.ofReal_mul hcpos.le]

end PLaplace.Paper.lem_cap_equiv

end
