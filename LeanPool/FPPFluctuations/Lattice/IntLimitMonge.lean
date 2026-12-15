/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntLaws
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The planar strip inequality passes to weak limits of the natural-scale epigraph laws.
The argument uses finite crossed levels and the lower bound on each compact endpoint
window (intrinsic.tex, lines 395 and 514–519).
-/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private theorem int_grid_epi_upward (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ) (ω : Config 1)
    {x y z z' : ℝ} (hz : intEpiReach (intGridEpi μ t b q w hq hw a c ω) x y z)
    (hzz' : z ≤ z') : intEpiReach (intGridEpi μ t b q w hq hw a c ω) x y z' := by
  obtain ⟨i, j, hi, hj, hnonneg, hcost⟩ := (int_gridEpi_reach_iff ..).mp hz
  have hle (l : ℝ) : q * z + l ≤ q * z' + l :=
    add_le_add_left (mul_le_mul_of_nonneg_left hzz' hq.le) l
  exact (int_gridEpi_reach_iff ..).mpr
    ⟨i, j, hi, hj, hnonneg.trans (hle _), hcost.trans (ENNReal.ofReal_le_ofReal (hle _))⟩

private theorem int_space_strictMono (t w : ℝ) (hw : 0 < w) (a : ℤ) :
    StrictMono (intSpace t w hw a) := by
  intro i j hij
  change ((i : ℝ) - t * a) / w < ((j : ℝ) - t * a) / w
  exact div_lt_div_of_pos_right (sub_lt_sub_right (Int.cast_lt.mpr hij) _) hw

private theorem int_grid_center_add_eq (μ : PtNorm 1) (t b : ℝ)
    (a c i i' j j' : ℤ) :
    scLinear μ t b (vtx c j - vtx a i) + scLinear μ t b (vtx c j' - vtx a i') =
      scLinear μ t b (vtx c j' - vtx a i) + scLinear μ t b (vtx c j - vtx a i') := by
  simp only [scLinear, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem int_grid_epi_monge (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ) (ω : Config 1) :
    intEpiMonge (intGridEpi μ t b q w hq hw a c ω) := by
  intro x x' y y' z z' hx hy hz hz'
  obtain ⟨i, j', rfl, rfl, hnonneg, hcross⟩ := (int_gridEpi_reach_iff ..).mp hz
  obtain ⟨i', j, rfl, rfl, hnonneg', hcross'⟩ := (int_gridEpi_reach_iff ..).mp hz'
  let d (u v : ℤ) := stripTime a c ω (vtx a u) (vtx c v)
  let l (u v : ℤ) := scLinear μ t b (vtx c v - vtx a u)
  change 0 ≤ q * z + l i j' at hnonneg
  change 0 ≤ q * z' + l i' j at hnonneg'
  change d i j' ≤ ENNReal.ofReal (q * z + l i j') at hcross
  change d i' j ≤ ENNReal.ofReal (q * z' + l i' j) at hcross'
  have horder := stripTime_add_stripTime_le_of_lt a c ω
    ((int_space_strictMono t w hw a).lt_iff_lt.mp hx)
    ((int_space_strictMono t w hw c).lt_iff_lt.mp hy)
  change d i j + d i' j' ≤ d i j' + d i' j at horder
  have hfin₁ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcross
  have hfin₂ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcross'
  have hrhs := ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩
  have hlhs := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hrhs horder)
  have hreal := ENNReal.toReal_mono hrhs horder
  rw [ENNReal.toReal_add hlhs.1 hlhs.2, ENNReal.toReal_add hfin₁ hfin₂] at hreal
  let level (u v : ℤ) := ((d u v).toReal - l u v) / q
  have hlevel (u v : ℤ) : q * level u v + l u v = (d u v).toReal := by
    dsimp only [level]
    rw [mul_div_cancel₀ _ hq.ne', sub_add_cancel]
  have hreach (u v : ℤ) (hfin : d u v ≠ ⊤) :
      intEpiReach (intGridEpi μ t b q w hq hw a c ω)
        (intSpace t w hw a u) (intSpace t w hw c v) (level u v) := by
    apply (int_gridEpi_reach_iff ..).mpr
    refine ⟨u, v, rfl, rfl, ?_⟩
    change 0 ≤ q * level u v + l u v ∧ d u v ≤ ENNReal.ofReal (q * level u v + l u v)
    rw [hlevel, ENNReal.ofReal_toReal hfin]
    exact ⟨ENNReal.toReal_nonneg, le_rfl⟩
  refine ⟨level i j, level i' j', hreach i j hlhs.1, hreach i' j' hlhs.2, ?_⟩
  apply le_of_mul_le_mul_left _ hq
  rw [mul_add, mul_add]
  have hcross_real := ENNReal.toReal_le_of_le_ofReal hnonneg hcross
  have hcross'_real := ENNReal.toReal_le_of_le_ofReal hnonneg' hcross'
  have hcenter : l i j + l i' j' = l i j' + l i' j := int_grid_center_add_eq μ t b a c i i' j j'
  linarith only [hreal, hlevel i j, hlevel i' j', hcross_real, hcross'_real, hcenter]

private theorem int_epi_window_lower {E : intEpiSpace} {γ : ℝ}
    (hs : ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (b : ℝ) :
    ∃ A : ℝ, ∀ u v z : ℝ, |u| ≤ b → |v| ≤ b → intEpiReach E u v z → A ≤ z := by
  refine ⟨-(|γ| * (b + b)), ?_⟩
  intro u v z hu hv hz
  have hdist : |v - u| ≤ b + b := (abs_sub _ _).trans (add_le_add hv hu)
  calc
    -(|γ| * (b + b)) ≤ -(|γ| * |v - u|) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hdist (abs_nonneg γ))
    _ ≤ γ * (v - u) := by rw [← abs_mul]; exact neg_abs_le _
    _ ≤ z := hs u v z hz

/-- Weak limits of natural-scale strip epigraph laws satisfy the planar inequality almost surely. -/
theorem int_limit_epiMonge
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (γ : ℝ)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∀ᵐ E ∂(L : Measure intEpiSpace), intEpiMonge E := by
  let epi j := intNaturalEpi μ (n j) (t j) (hq j) (n j)
  let S : Set intEpiSpace := ⋃ j, range (epi j)
  have hmem (j : ℕ) (ω : Config 1) : epi j ω ∈ S :=
    mem_iUnion.mpr ⟨j, mem_range_self ω⟩
  have hfull (j : ℕ) : (Ldisc j : Measure intEpiSpace) (closure S) = 1 := by
    have hm : Measurable (epi j) :=
      int_measurable_gridEpi μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 _
    have hpre : epi j ⁻¹' closure S = univ :=
      eq_univ_of_forall fun ω => subset_closure (hmem j ω)
    rw [hmap j, Measure.map_apply hm isClosed_closure.measurableSet, hpre, measure_univ]
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
    (F := closure S) isClosed_closure
  simp only [hfull, limsup_const] at hle
  have hae : ∀ᵐ E ∂(L : Measure intEpiSpace), E ∈ closure S :=
    (mem_ae_iff_prob_eq_one isClosed_closure.measurableSet).mpr (prob_le_one.antisymm hle)
  filter_upwards [hae, hsupport] with E hE hs
  obtain ⟨K, hKS, hK⟩ := mem_closure_iff_seq_limit.mp hE
  have hgrid (k : ℕ) : ∃ j ω, K k = epi j ω := by
    obtain ⟨j, ω, heq⟩ := mem_iUnion.mp (hKS k)
    exact ⟨j, ω, heq.symm⟩
  refine int_epigraph_monge_of_grid_limit hK ?_ (fun b _ => int_epi_window_lower hs b) ?_
  · intro k
    obtain ⟨j, ω, heq⟩ := hgrid k
    rw [heq]
    exact int_grid_epi_monge μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 (n j) ω
  · intro k u v z z' hr hzz'
    obtain ⟨j, ω, heq⟩ := hgrid k
    rw [heq] at hr ⊢
    exact int_grid_epi_upward μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 (n j) ω hr hzz'

end FPPLattice
