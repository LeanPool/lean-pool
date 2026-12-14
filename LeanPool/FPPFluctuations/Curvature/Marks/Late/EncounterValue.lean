/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Marks.Late.Combined
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable

/-! Finiteness of the two priced problems used in the encounter estimate (pl:4039–4043). -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem late_class_cost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Fin 2) (ω : Config 1) (W : FullWalk L pr.m) :
    pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω W.walk =
      fullValue μ t L pr (problemCls J) ω W + (lateTiltConstant μ t t L pr.m : EReal) := by
  classical
  by_cases h : W.y₀ ∈ pr.grp (problemCls J)
  · rw [pricedCost, problemInitPrice, problemFinalPrice, late_fullValue_eq, ite_eq_left h,
      ite_eq_left h]
    simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, lateTiltConstant]
    ring
  · simp only [pricedCost, problemInitPrice, problemFinalPrice, late_fullValue_eq, ite_eq_right h,
      EReal.top_add_coe]

theorem late_classValue_eq_at_lex (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Fin 2) (ω : RSample) (W : FullWalk L pr.m)
    (hW : IsLexOptimal μ t L pr (problemCls J) ω W) :
    layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
      (primaryField ω) = levelMin μ t L pr (problemCls J) (primaryField ω) +
        (lateTiltConstant μ t t L pr.m : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le_of_le W.y₀ (iInf_le_of_le W.y₁
      (iInf₂_le_of_le W.walk W.layered ?_)))
    rw [late_class_cost μ t L pr J (primaryField ω) W, hW.1]
  · refine le_iInf fun a => le_iInf fun b => le_iInf₂ fun p hp => ?_
    let V : FullWalk L pr.m := ⟨a, b, p, hp⟩
    change _ ≤ pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J)
      (problemFinalPrice μ t pr J) (primaryField ω) V.walk
    rw [late_class_cost]
    exact add_le_add_left (late_levelMin_le_fullValue μ t pr (problemCls J) (primaryField ω) V) _

theorem late_ae_classValue_finite (F : Measure ℝ≥0)
    (P : Measure (Config 1)) (hP : MeasurePreserving primaryField (sampleLaw F) P)
    (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (h : ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
      (∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W) ∧
        levelMin μ t L pr J (primaryField ω) ≠ ⊥ ∧ levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (J : Fin 2) :
    ∀ᵐ ω ∂P, layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
      ω ≠ ⊤ ∧ layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
      ω ≠ ⊥ := by
  let val := layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
  change ∀ᵐ ω ∂P, val ω ≠ ⊤ ∧ val ω ≠ ⊥
  have hm := measurable_layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ
    t pr J)
  have hm' : MeasurableSet {ω | val ω ≠ ⊤ ∧ val ω ≠ ⊥} :=
    (measurableSet_eq_fun hm (measurable_const (a := (⊤ : EReal)))).compl.inter
      (measurableSet_eq_fun hm (measurable_const (a := (⊥ : EReal)))).compl
  rw [← hP.map_eq]
  apply (ae_map_iff hP.measurable.aemeasurable hm').mpr
  filter_upwards [h] with ω hω
  obtain ⟨⟨W, hW, _⟩, hbot, htop⟩ := hω (problemCls J)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, levelMin μ t L pr (problemCls J) (primaryField ω) = (a : EReal) :=
    ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  dsimp only [val]
  rw [late_classValue_eq_at_lex μ t L pr J ω W hW, ha, ← EReal.coe_add]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

theorem late_measurable_encounterSet_card (μ : PtNorm 1) (t : ℝ) (n L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) :
    Measurable fun ω => ((encounterSet μ t n L i₀ i₁ f g Pstar Rstar ω).card : ℝ≥0∞) := by
  classical
  unfold encounterSet
  simp only [Finset.card_filter, Nat.cast_sum]
  refine Finset.measurable_sum _ fun z _ => ?_
  have h := measurableSet_isEncounter μ t L i₀ i₁ f g Pstar Rstar z.1
    (z.2 * (⌊scaleW μ L t⌋₊ : ℤ))
  push_cast
  exact Measurable.ite ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter h))) measurable_const measurable_const

end FPPCurvature
