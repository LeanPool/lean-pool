/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Cell
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Heights
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Product
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The disjoint occurrence and Markov estimate for a fixed array of height cells. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- Admissible walks for one test. Only the starting height is confined to a cell. -/
def crowdStartCell (t base w : ℝ) (a b : ℤ) (i : ℤ) : Set VariationWalk :=
  {p | p.1.1 = a ∧ base + i * w ≤ lineOffset t 0 p.1 ∧
    lineOffset t 0 p.1 ≤ base + i * w + w ∧ p.2.1.1 = b}

/-- Integer transverse cell containing a lattice vertex relative to the reference line. -/
noncomputable def crowdHeight (t base w : ℝ) (x : Vertex 1) : ℤ :=
  ⌊lineOffset t base x / w⌋

/-- Sum of absolute changes between successive column heights of the array. -/
noncomputable def crowdVariation {k m : ℕ} (H : Fin k → Fin (m + 1) → ℤ) : ℝ :=
  ∑ v : Fin k × Fin m, |((H v.1 v.2.succ - H v.1 v.2.castSucc : ℤ) : ℝ)|

/-- The witness event for a fixed array includes the terminal cell of each piece. -/
def crowdArrayEvent (μ : PtNorm 1) (t base w budget : ℝ) {k m : ℕ}
    (cut : ℕ → ℤ) (H : Fin k → Fin (m + 1) → ℤ) : Set (Config 1) :=
  {ω | ∃ p : Fin k × Fin m → VariationWalk,
    (∀ v, (p v).1.1 = cut v.2 ∧ (p v).2.1.1 = cut (v.2 + 1 : ℕ) ∧
      crowdHeight t base w (p v).1 = H v.1 v.2.castSucc ∧
      crowdHeight t base w (p v).2.1 = H v.1 v.2.succ) ∧
    Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges) ∧
    ∑ i, reducedCost μ t (deriv (slopeCost μ) t) ω (p i).2.2 ≤ budget}

theorem crowd_mem_startCell_of_height {t base w : ℝ} (hw : 0 < w) {a b d : ℤ}
    (p : VariationWalk) (ha : p.1.1 = a) (hb : p.2.1.1 = b)
    (hd : crowdHeight t base w p.1 = d) : p ∈ crowdStartCell t base w a b d := by
  have hc := variation_height_mem_cell hw (lineOffset t base p.1)
  have he : lineOffset t 0 p.1 = base + lineOffset t base p.1 := by unfold lineOffset; ring
  change ⌊lineOffset t base p.1 / w⌋ = d at hd
  rw [hd] at hc
  exact ⟨ha, by linarith only [he, hc.1], by linarith only [he, hc.2], hb⟩

private noncomputable def crowdWeight
    (μ : PtNorm 1) (t l η lam : ℝ) (p : VariationWalk) (T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(lam * ((T - tangentLine μ t (deriv (slopeCost μ) t)
    (p.2.1 - p.1)) / scaleR μ l t - η * |lineOffset t 0 (p.2.1 - p.1)| / scaleW μ l t))))

private theorem crowd_lintegral_product_le {I : Type} [Fintype I]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (A : I → Set VariationWalk) (φ : VariationWalk → ℝ → ℝ≥0∞)
    (hφ : ∀ p, Antitone (φ p)) :
    Measurable (fun ω => ⨆ (p : I → VariationWalk)
        (_ : (∀ i, p i ∈ A i) ∧ Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p
          j).2.2.edges)),
        ∏ i, φ (p i) (walkCost ω (p i).2.2 : ℝ)) ∧
    (∫⁻ ω, ⨆ (p : I → VariationWalk)
        (_ : (∀ i, p i ∈ A i) ∧ Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p
          j).2.2.edges)),
        ∏ i, φ (p i) (walkCost ω (p i).2.2 : ℝ) ∂P) ≤
      ∏ i, ∫⁻ ω, ⨆ (p : VariationWalk) (_ : p ∈ A i), φ p (walkCost ω p.2.2 : ℝ) ∂P := by
  classical
  let e := (Fintype.equivFin I).symm
  have h := lintegral_iSup_disjoint_prod_le F hU P hP μ hμ _ (A ∘ e)
    (fun _ => φ) (fun _ => hφ)
  let E : (Fin (Fintype.card I) → VariationWalk) ≃ (I → VariationWalk) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE (p) (i) : E p i = p (e.symm i) := rfl
  have he (ω : Config 1) :
      (⨆ (p : Fin (Fintype.card I) → VariationWalk)
        (_ : (∀ i, p i ∈ (A ∘ e) i) ∧ Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p
          j).2.2.edges)),
        ∏ i, φ (p i) (walkCost ω (p i).2.2 : ℝ)) =
      (⨆ (p : I → VariationWalk)
        (_ : (∀ i, p i ∈ A i) ∧ Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p
          j).2.2.edges)),
        ∏ i, φ (p i) (walkCost ω (p i).2.2 : ℝ)) := by
    rw [← E.iSup_comp]
    apply iSup_congr
    intro p
    have hh : ((∀ i, p i ∈ (A ∘ e) i) ∧ Pairwise
        (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges)) ↔
        ((∀ i, E p i ∈ A i) ∧ Pairwise
        (fun i j => List.Disjoint (E p i).2.2.edges (E p j).2.2.edges)) := by
      constructor
      · intro hp
        exact ⟨fun i => by simpa only [hE, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
          Function.comp_apply] using hp.1 (e.symm i),
          fun i j hij => hp.2 (fun h => hij (e.symm.injective h))⟩
      · intro hp
        exact ⟨fun i => by
          simpa only [hE, Equiv.symm_apply_apply, Function.comp_apply] using hp.1 (e i),
          fun i j hij => by
            have hd : List.Disjoint (E p (e i)).2.2.edges (E p (e j)).2.2.edges :=
              hp.2 (fun h => hij (e.injective h))
            have hEi : E p (e i) = p i := (hE p (e i)).trans (congrArg p (e.symm_apply_apply i))
            have hEj : E p (e j) = p j := (hE p (e j)).trans (congrArg p (e.symm_apply_apply j))
            rwa [hEi, hEj] at hd⟩
    rw [iSup_congr_Prop hh]
    intro _
    simp only [hE]
    exact (Equiv.prod_comp e.symm (fun i => φ (p i) (walkCost ω (p i).2.2 : ℝ))).symm
  simp_rw [he] at h
  rw [show (∏ i : Fin (Fintype.card I), ∫⁻ ω, ⨆ p, ⨆ (_ : p ∈ (A ∘ e) i),
      φ p (walkCost ω p.2.2 : ℝ) ∂P) =
      ∏ i : I, ∫⁻ ω, ⨆ p, ⨆ (_ : p ∈ A i), φ p (walkCost ω p.2.2 : ℝ) ∂P from
        Equiv.prod_comp e (fun i => ∫⁻ ω, ⨆ p, ⨆ (_ : p ∈ A i),
          φ p (walkCost ω p.2.2 : ℝ) ∂P)] at h
  exact h

private theorem crowd_offset_lower {t base w : ℝ} (hw : 0 < w) (x y : Vertex 1) :
    w * (|((crowdHeight t base w y - crowdHeight t base w x : ℤ) : ℝ)| - 1) ≤
      |lineOffset t 0 (y - x)| := by
  have h := variation_floor_abs_sub_le (lineOffset t base y / w) (lineOffset t base x / w)
  rw [← sub_div, lineOffset_sub, abs_div, abs_of_pos hw] at h
  have h' := (le_div_iff₀ hw).1 (show
    |((crowdHeight t base w y - crowdHeight t base w x : ℤ) : ℝ)| - 1 ≤
      |lineOffset t 0 (y - x)| / w by unfold crowdHeight; linarith only [h])
  rwa [mul_comm] at h'

/-- The fixed-array bound, before the final choice of the cost threshold. -/
theorem crowd_array_measure_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t l η lam b δ base budget : ℝ)
    (hq : 0 < scaleR μ l t) (hw : 0 < scaleW μ l t)
    (hη : 0 < η) (hlam : 0 < lam) (hδ : 0 < δ)
    {k m : ℕ} (cut : ℕ → ℤ) (H : Fin k → Fin (m + 1) → ℤ)
    (hcell : ∀ v : Fin k × Fin m,
      (∫⁻ ω, ⨆ p : VariationWalk, ⨆ (_ : p ∈ crowdStartCell t base (δ * scaleW μ l t)
          (cut v.2) (cut (v.2 + 1 : ℕ)) (H v.1 v.2.castSucc)),
        ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω p.2.2 /
          scaleR μ l t - η * |lineOffset t 0 (p.2.1 - p.1)| / scaleW μ l t)))) ∂P)
        ≤ ENNReal.ofReal (Real.exp (-b))) :
    P (crowdArrayEvent μ t base (δ * scaleW μ l t) budget cut H) ≤
      ENNReal.ofReal (Real.exp (-b * (k * m) + lam * (budget / scaleR μ l t) -
        lam * η * δ * (crowdVariation H - (k * m)))) := by
  classical
  let I := Fin k × Fin m
  let w := δ * scaleW μ l t
  let A (v : I) := crowdStartCell t base w (cut v.2) (cut (v.2 + 1 : ℕ)) (H v.1 v.2.castSucc)
  let φ := crowdWeight μ t l η lam
  let Z (ω : Config 1) := ⨆ (p : I → VariationWalk)
    (_ : (∀ i, p i ∈ A i) ∧ Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges)),
    ∏ i, φ (p i) (walkCost ω (p i).2.2 : ℝ)
  let d := -(lam * (budget / scaleR μ l t)) + lam * η * δ * (crowdVariation H - (k * m))
  have hφ (p : VariationWalk) : Antitone (φ p) := by
    intro u v huv
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    gcongr
  obtain ⟨hZ, hprod⟩ := crowd_lintegral_product_le F hU P hP μ hμ A φ hφ
  have hmoment : (∫⁻ ω, Z ω ∂P) ≤ ENNReal.ofReal (Real.exp (-b * (k * m))) := by
    refine hprod.trans ((Finset.prod_le_prod fun i _ => hcell i).trans_eq ?_)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    simp [I, mul_comm]
  have hsub : crowdArrayEvent μ t base w budget cut H ⊆ {ω | ENNReal.ofReal (Real.exp d) ≤ Z ω} :=
    by
    rintro ω ⟨p, hp, hd, hc⟩
    have hA (v : I) : p v ∈ A v :=
      crowd_mem_startCell_of_height (mul_pos hδ hw) (p v) (hp v).1 (hp v).2.1 (hp v).2.2.1
    refine (show ENNReal.ofReal (Real.exp d) ≤ ∏ i, φ (p i) (walkCost ω (p i).2.2 : ℝ) from
      ?_).trans
      (le_iSup_of_le p (le_iSup_of_le ⟨hA, hd⟩ le_rfl))
    dsimp only [φ, crowdWeight]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hv (v : I) : δ * (|((H v.1 v.2.succ - H v.1 v.2.castSucc : ℤ) : ℝ)| - 1) ≤
        |lineOffset t 0 ((p v).2.1 - (p v).1)| / scaleW μ l t := by
      apply (le_div_iff₀ hw).2
      have hh := crowd_offset_lower (mul_pos hδ hw) (p v).1 (p v).2.1 (t := t) (base := base)
      rw [(hp v).2.2.1, (hp v).2.2.2] at hh
      simpa only [w, mul_assoc, mul_comm, mul_left_comm] using hh
    have hvsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hv v)
    have hvsum' : δ * (crowdVariation H - (k * m)) ≤
        ∑ v : I, |lineOffset t 0 ((p v).2.1 - (p v).1)| / scaleW μ l t := by
      rw [crowdVariation, ← show (∑ _ : I, (1 : ℝ)) = k * m by simp [I],
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact hvsum
    have hc' := div_le_div_of_nonneg_right hc hq.le
    change d ≤ ∑ v : I, -(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω (p v).2.2 /
      scaleR μ l t - η * |lineOffset t 0 ((p v).2.1 - (p v).1)| / scaleW μ l t))
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    have hv' := mul_le_mul_of_nonneg_left hvsum' hη.le
    rw [← Finset.sum_div] at hv'
    calc
      d = -(lam * (budget / scaleR μ l t - η * (δ * (crowdVariation H - (k * m))))) := by
        dsimp only [d]
        ring
      _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub hc' hv') hlam.le)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hZ.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) (by simp)).trans ?_)
  refine (ENNReal.div_le_div_right hmoment _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos d), ← Real.exp_sub]
  congr 2
  dsimp only [d]
  ring

end FPPCurvature
