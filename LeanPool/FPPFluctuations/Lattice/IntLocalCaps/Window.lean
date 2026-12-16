/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Geometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.IntCells.Localization
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import Mathlib.Tactic.Linarith

/-! Strip comparison and confinement of low-cost cap walks. The deficit
estimate is applied to the finitely many unit cells meeting each face,
with excursion measured relative to the real window center. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal BigOperators

theorem intCaps_card_floor_interval (l u : ℝ) (B : ℕ) (hlu : l ≤ u)
    (hB : u - l + 2 ≤ B) :
    (Finset.Icc ⌊l⌋ ⌊u⌋).card ≤ B := by
  have hc := Int.card_Icc_of_le ⌊l⌋ ⌊u⌋ (by have h := Int.floor_mono hlu; omega)
  have hc' : (((Finset.Icc ⌊l⌋ ⌊u⌋).card : ℤ) : ℝ) =
      (⌊u⌋ : ℝ) + 1 - (⌊l⌋ : ℝ) := by exact_mod_cast hc
  have h : ((Finset.Icc ⌊l⌋ ⌊u⌋).card : ℝ) ≤ B := by
    push_cast at hc'
    linarith only [hc', hB, Int.floor_le u, Int.lt_floor_add_one l]
  exact_mod_cast h

theorem intCaps_measure_biUnion_le {ι : Type*} (P : Measure (Config 1))
    (I : Finset ι) (G : ι → Set (Config 1)) (δ : ℝ≥0∞)
    (hG : ∀ i ∈ I, P (G i) ≤ δ) :
    P (⋃ i ∈ I, G i) ≤ (I.card : ℝ≥0∞) * δ := by
  calc
    _ ≤ ∑ i ∈ I, P (G i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I, δ := Finset.sum_le_sum hG
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem intCaps_measure_strip_bad_le (P : Measure (Config 1)) (a c : ℤ) (L : ℝ)
    (U V : Finset ℤ) (δ : ℝ≥0∞)
    (h : ∀ i ∈ U, ∀ j ∈ V,
      P {ω | (passageTime ω (vtx a i) (vtx c j) : ℝ≥0∞) + ENNReal.ofReal L <
        stripTime a c ω (vtx a i) (vtx c j)} ≤ δ) :
    P {ω | ∃ i ∈ U, ∃ j ∈ V,
      (passageTime ω (vtx a i) (vtx c j) : ℝ≥0∞) + ENNReal.ofReal L <
        stripTime a c ω (vtx a i) (vtx c j)} ≤ (U.card : ℝ≥0∞) * V.card * δ := by
  let G (ij : ℤ × ℤ) : Set (Config 1) :=
    {ω | (passageTime ω (vtx a ij.1) (vtx c ij.2) : ℝ≥0∞) + ENNReal.ofReal L <
      stripTime a c ω (vtx a ij.1) (vtx c ij.2)}
  have hb := intCaps_measure_biUnion_le P (U ×ˢ V) G δ fun ij hij =>
    h ij.1 (Finset.mem_product.mp hij).1 ij.2 (Finset.mem_product.mp hij).2
  rw [Finset.card_product, Nat.cast_mul] at hb
  refine (measure_mono (t := ⋃ ij ∈ U ×ˢ V, G ij) ?_).trans hb
  rintro ω ⟨i, hi, j, hj, hbad⟩
  exact mem_iUnion.mpr ⟨(i, j), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hbad⟩⟩

private theorem intCaps_exists_strip_walk {ω : Config 1} {x y : Vertex 1} {a c : ℤ} {L T : ℝ}
    (hL : 0 ≤ L)
    (hstrip : stripTime a c ω x y ≤ (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal L)
    (hcost : (passageTime ω x y : ℝ) + L < T) :
    ∃ γ : (latticeGraph 1).Walk x y, IsStripWalk a c γ ∧ (walkCost ω γ : ℝ) < T := by
  have ht : 0 < T := (add_nonneg (NNReal.coe_nonneg _) hL).trans_lt hcost
  have h : stripTime a c ω x y < ENNReal.ofReal T := by
    refine hstrip.trans_lt ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _) hL]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hcost, ht⟩
  simp only [stripTime, iInf_lt_iff] at h
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨p, hp, (ENNReal.ofReal_lt_ofReal_iff'.mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hc)).1⟩

private theorem intCaps_excursion {μ : PtNorm 1} {t b q w c H V s B : ℝ} (hq : 0 < q)
    (hc : 0 < c) (ω : Config 1) {x z y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (hz : z ∈ γ.support)
    (hx : c * |scCoordY t w z - scCoordY t w x| - V ≤ intFreeCost μ t b q hq ω x z)
    (hy : c * |scCoordY t w y - scCoordY t w z| - V ≤ intFreeCost μ t b q hq ω z y)
    (hxB : |scCoordY t w x - s| ≤ B) (hyB : |scCoordY t w y - s| ≤ B)
    (hcost : ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q ≤ H) :
    |scCoordY t w z - s| ≤ (H + 2 * V) / (2 * c) + B := by
  have hcut := (intCell_freeCost_le_at_walk_cut μ t b q hq ω γ hz).trans hcost
  have h₁ := abs_add_le (scCoordY t w z - scCoordY t w x) (scCoordY t w x - s)
  have h₂ := abs_add_le (scCoordY t w z - scCoordY t w y) (scCoordY t w y - s)
  rw [sub_add_sub_cancel] at h₁ h₂
  rw [abs_sub_comm (scCoordY t w z) (scCoordY t w y)] at h₂
  have h₁' := mul_le_mul_of_nonneg_left h₁ hc.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ hc.le
  have hx' := mul_le_mul_of_nonneg_left hxB hc.le
  have hy' := mul_le_mul_of_nonneg_left hyB hc.le
  have hden : 0 < 2 * c := by positivity
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ hden).mpr
  rw [sub_mul]
  linarith only [hcut, hx, hy, hx', hy', h₁', h₂']

/-- Convert a simultaneous free-cost event on two faces to one decreasing
window event. Only the free-cost event and the strip errors depend on the
particular endpoints. -/
theorem intCaps_measure_window (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {t b q w c M V : ℝ} (hq : 0 < q) (hw : 0 < w) (hc : 0 < c)
    (δ : ℝ≥0∞)
    (hforward : ∀ a i : ℤ,
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ M ∧
        scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - V} ≤ δ)
    {a d : ℤ} (had : a ≤ d) (hdM : (d : ℝ) - a ≤ M)
    {s B L H R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hLq : L ≤ q)
    (hR : (H + 2 * V) / (2 * c) + B ≤ R)
    (U W : Finset ℤ)
    (hU : ∀ u ∈ U, |intSpace t w hw a u - s| ≤ B)
    (hW : ∀ v ∈ W, |intSpace t w hw d v - s| ≤ B)
    (N : ℕ) (hN : 2 * B + 2 ≤ N)
    (hδ : (N : ℝ≥0∞) * δ ≤ ENNReal.ofReal (1 / 8))
    (hstrip : P {ω | ∃ u ∈ U, ∃ v ∈ W,
      (passageTime ω (vtx a u) (vtx d v) : ℝ≥0∞) + ENNReal.ofReal L <
        stripTime a d ω (vtx a u) (vtx d v)} ≤ ENNReal.ofReal (1 / 8))
    (hfree : P {ω | ∃ u ∈ U, ∃ v ∈ W,
      H - 2 < intFreeCost μ t b q hq ω (vtx a u) (vtx d v)} ≤ ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a d s R (H * q) U W) := by
  let I := Finset.Icc ⌊s - B⌋ ⌊s + B⌋
  let A (i : ℤ) : Set (Config 1) := {ω | ∃ x y : Vertex 1, x.1 = a ∧
    0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ M ∧ scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
    intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - V}
  let Z (i : ℤ) : Set (Config 1) := {ω | ∃ x y : Vertex 1, y.1 = d ∧
    0 ≤ (d - x.1 : ℤ) ∧ (d - x.1 : ℝ) ≤ M ∧ scCoordY t w y ∈ Icc (i : ℝ) (i + 1) ∧
    intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - V}
  have hcard : I.card ≤ N := intCaps_card_floor_interval _ _ N (by linarith only [hB])
    (by linarith only [hN])
  have hcard' : (I.card : ℝ≥0∞) ≤ N := by exact_mod_cast hcard
  have hmass := (mul_le_mul' hcard' (le_refl δ)).trans hδ
  have hA := (intCaps_measure_biUnion_le P I A δ (fun i _ => hforward a i)).trans hmass
  have hZ := (intCaps_measure_biUnion_le P I Z δ (fun i _ =>
    intCell_measure_reverse_le F P hP μ t b q w c M V hq δ hforward d i)).trans hmass
  let E := intWindowLinks μ t b w hw a d s R (H * q) U W
  let G₁ := {ω | ∃ u ∈ U, ∃ v ∈ W,
    (passageTime ω (vtx a u) (vtx d v) : ℝ≥0∞) + ENNReal.ofReal L <
      stripTime a d ω (vtx a u) (vtx d v)}
  let G₂ := {ω | ∃ u ∈ U, ∃ v ∈ W,
    H - 2 < intFreeCost μ t b q hq ω (vtx a u) (vtx d v)}
  let G := G₁ ∪ (G₂ ∪ ((⋃ i ∈ I, A i) ∪ (⋃ i ∈ I, Z i)))
  have hb : P G ≤ ENNReal.ofReal (1 / 2) := by
    calc
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add hstrip
        ((measure_union_le _ _).trans (add_le_add hfree ((measure_union_le _ _).trans (add_le_add hA
        hZ)))))
      _ = _ := by
        repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hsub : univ ⊆ E ∪ G := by
    intro ω _
    by_cases hbad : ω ∈ G
    · exact Or.inr hbad
    left
    intro u hu v hv
    let x := vtx a u
    let y := vtx d v
    have huB : |scCoordY t w x - s| ≤ B := by
      simpa only [x, ← intCaps_coord t w hw, vtx] using hU u hu
    have hvB : |scCoordY t w y - s| ≤ B := by
      simpa only [y, ← intCaps_coord t w hw, vtx] using hW v hv
    have hI {z : ℝ} (hz : |z - s| ≤ B) : ⌊z⌋ ∈ I := by
      refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · linarith only [(abs_le.mp hz).1]
      · linarith only [(abs_le.mp hz).2]
    have hC (z : ℝ) : z ∈ Icc (⌊z⌋ : ℝ) ((⌊z⌋ : ℝ) + 1) :=
      ⟨Int.floor_le z, (Int.lt_floor_add_one z).le⟩
    have hs : stripTime a d ω x y ≤ (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal L :=
      le_of_not_gt (fun h => hbad (Or.inl ⟨u, hu, v, hv, h⟩))
    have hf : intFreeCost μ t b q hq ω x y ≤ H - 2 :=
      le_of_not_gt (fun h => hbad (Or.inr (Or.inl ⟨u, hu, v, hv, h⟩)))
    have hh := (div_le_iff₀ hq).mp hf
    obtain ⟨γ, hg, hcost⟩ :=
      intCaps_exists_strip_walk hL hs (T := scLinear μ t b (y - x) + H * q)
        (by linarith only [hh, hLq, hq])
    have hred : ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q ≤ H := by
      apply (div_le_iff₀ hq).mpr
      linarith only [hcost]
    classical
    refine ⟨γ.bypass, γ.bypass_isPath, ⟨hg.bypass, ?_⟩, ?_⟩
    · intro z hz
      have hz' := γ.support_bypass_subset_support hz
      have hspan := intCaps_strip_support hg (show InStrip a d x from ⟨le_rfl, had⟩) hz'
      have hl : c * |scCoordY t w z - scCoordY t w x| - V ≤ intFreeCost μ t b q hq ω x z := by
        apply le_of_not_gt
        intro h
        apply hbad
        refine Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hI huB, ?_⟩⟩)))
        exact ⟨x, z, rfl, sub_nonneg.mpr hspan.1,
          (sub_le_sub_right (by exact_mod_cast hspan.2) _).trans hdM, hC _, h⟩
      have hr : c * |scCoordY t w y - scCoordY t w z| - V ≤ intFreeCost μ t b q hq ω z y := by
        apply le_of_not_gt
        intro h
        apply hbad
        refine Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hI hvB, ?_⟩⟩)))
        exact ⟨z, y, rfl, sub_nonneg.mpr hspan.2,
          (sub_le_sub_left (by exact_mod_cast hspan.1) _).trans hdM, hC _, h⟩
      rw [intCaps_coord]
      exact (intCaps_excursion hq hc ω γ hz' hl hr huB hvB hred).trans hR
    · exact (NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)).trans hcost.le
  have h := (measure_mono hsub).trans ((measure_union_le E G).trans (add_le_add le_rfl hb))
  rw [measure_univ] at h
  change ENNReal.ofReal (1 / 2) ≤ P E
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves, ENNReal.ofReal_one]
  exact h

end FPPLattice

end
