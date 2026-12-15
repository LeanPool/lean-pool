/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
public import LeanPool.FPPFluctuations.Lattice.IntSparseCount
public import LeanPool.FPPFluctuations.Lattice.IntCells.Strip
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-! Signed grid costs, their epigraph slices, and the variation bound from sparse deficits. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- All scaled coordinates lie in their assigned closed unit cells. -/
@[expose] def intEpiChainInCells {k : ℕ} (a : Fin (k + 1) → ℤ)
    (x : Fin (k + 1) → ℝ) : Prop :=
  ∀ i, x i ∈ Icc (a i : ℝ) (a i + 1 : ℝ)

/-- The signed strip cost at two specified lattice endpoints. -/
@[expose] noncomputable def intChainStripCost (μ : PtNorm 1) (t b q : ℝ)
    (a e u v : ℤ) (ω : Config 1) : ℝ :=
  ((stripTime a e ω (vtx a u) (vtx e v)).toReal - scLinear μ t b (vtx e v - vtx a u)) / q

theorem int_chain_measurable_stripCost (μ : PtNorm 1) (t b q : ℝ) (a e u v : ℤ) :
    Measurable (intChainStripCost μ t b q a e u v) :=
  ((measurable_stripTime a e (vtx a u) (vtx e v)).ennreal_toReal.sub measurable_const).div_const _

private theorem int_chain_stripTime_ne_top {a e : ℤ} (he : a + 2 ≤ e) (u v : ℤ) (ω : Config 1) :
    stripTime a e ω (vtx a u) (vtx e v) ≠ ⊤ := by
  have hae : a ≤ e := by omega
  exact (stripTime_lt_top he ω (show InStrip a e (vtx a u) from ⟨le_rfl, hae⟩)
    (show InStrip a e (vtx e v) from ⟨hae, le_rfl⟩)).ne

private theorem int_chain_space_injective (t w : ℝ) (hw : 0 < w) (a : ℤ) :
    Function.Injective (intSpace t w hw a) := by
  intro u v huv
  change ((u : ℝ) - t * a) / w = ((v : ℝ) - t * a) / w at huv
  have he := (div_left_inj₀ hw.ne').mp huv
  have h : (u : ℝ) = v := by linarith only [he]
  exact_mod_cast h

theorem int_chain_gridEpi_reach_iff (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
    {a e : ℤ} (he : a + 2 ≤ e) (u v : ℤ) (ω : Config 1) (r : ℝ) :
    intEpiReach (intGridEpi μ t b q w hq hw a e ω)
      (intSpace t w hw a u) (intSpace t w hw e v) r ↔
      intChainStripCost μ t b q a e u v ω ≤ r := by
  rw [int_gridEpi_reach_iff]
  let T := stripTime a e ω (vtx a u) (vtx e v)
  let L := scLinear μ t b (vtx e v - vtx a u)
  have hT : T ≠ ⊤ := int_chain_stripTime_ne_top he u v ω
  constructor
  · rintro ⟨u', v', hu, hv, hpos, hle⟩
    change intSpace t w hw a u = intSpace t w hw a u' at hu
    change intSpace t w hw e v = intSpace t w hw e v' at hv
    obtain rfl := int_chain_space_injective t w hw a hu
    obtain rfl := int_chain_space_injective t w hw e hv
    change 0 ≤ q * r + L at hpos
    change T ≤ ENNReal.ofReal (q * r + L) at hle
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hpos] at hh
    change (T.toReal - L) / q ≤ r
    rw [div_le_iff₀ hq]
    linarith only [hh]
  · intro h
    change (T.toReal - L) / q ≤ r at h
    have hle : T.toReal ≤ q * r + L := by linarith only [(div_le_iff₀ hq).mp h]
    refine ⟨u, v, rfl, rfl, ENNReal.toReal_nonneg.trans hle, ?_⟩
    change T ≤ ENNReal.ofReal (q * r + L)
    exact (ENNReal.ofReal_toReal hT).symm.le.trans (ENNReal.ofReal_le_ofReal hle)

theorem int_chain_stripCost_le_walkCost (μ : PtNorm 1) (t b q ε : ℝ) (hq : 0 < q)
    (hε : 0 ≤ ε) (a e u v : ℤ) (ω : Config 1)
    (p : (latticeGraph 1).Walk (vtx a u) (vtx e v))
    (h : stripTime a e ω (vtx a u) (vtx e v) ≤
      (passageTime ω (vtx a u) (vtx e v) : ℝ≥0∞) + ENNReal.ofReal (ε * q)) :
    intChainStripCost μ t b q a e u v ω ≤
      ((walkCost ω p : ℝ) - scLinear μ t b (vtx e v - vtx a u)) / q + ε := by
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
    ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (mul_nonneg hε hq.le)] at ht
  have hp : (passageTime ω (vtx a u) (vtx e v) : ℝ) ≤ walkCost ω p := by
    exact_mod_cast passageTime_le_walkCost ω p
  unfold intChainStripCost
  rw [← mul_div_cancel_right₀ ε hq.ne', ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [ht, hp]) hq.le

theorem int_chain_stripCost_lower (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q) (hw : 0 < w)
    (a e u v i : ℤ) (he : a + 2 ≤ e) (ω : Config 1)
    (hi : intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1))
    (hf : intStripDeficit μ t b q w c hq hw a e i he ω < ⊤) :
    c * |intSpace t w hw e v - intSpace t w hw a u| -
        (intStripDeficit μ t b q w c hq hw a e i he ω).toReal ≤
      intChainStripCost μ t b q a e u v ω := by
  let r := c * |intSpace t w hw e v - intSpace t w hw a u| -
    intChainStripCost μ t b q a e u v ω
  have hr : ENNReal.ofReal r ≤ intStripDeficit μ t b q w c hq hw a e i he ω := by
    unfold intStripDeficit
    apply le_trans _ (le_max_right _ _)
    apply le_iSup_of_le u
    apply le_iSup_of_le hi
    apply le_iSup_of_le v
    exact le_rfl
  have hh := ENNReal.toReal_mono hf.ne hr
  rw [ENNReal.toReal_ofReal', max_comm] at hh
  have hr' := (le_max_right 0 r).trans hh
  dsimp only [r] at hr'
  linarith only [hr']

private theorem int_chain_floor_dist_le (x y : ℝ) :
    ((⌊y⌋ - ⌊x⌋ : ℤ).natAbs : ℝ) ≤ |y - x| + 1 := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
  exact abs_le.mpr ⟨by linarith only [Int.floor_le x, Int.lt_floor_add_one y, neg_le_abs (y - x)],
    by linarith only [Int.lt_floor_add_one x, Int.floor_le y, le_abs_self (y - x)]⟩

theorem int_chain_variation_le {k : ℕ} (x : Fin (k + 1) → ℝ) (r d : Fin k → ℝ)
    {c C U : ℝ} (hc : 0 < c)
    (hs : ∑ j, r j ≤ U * k)
    (hd : ∑ j, d j ≤ C * k + (c / 2) * intVariation (fun i => ⌊x i⌋))
    (hl : ∀ j, c * |x j.succ - x j.castSucc| - d j ≤ r j) :
    (intVariation (fun i => ⌊x i⌋) : ℝ) ≤ ((U + C + c) / (c / 2)) * k := by
  have hv : (intVariation (fun i => ⌊x i⌋) : ℝ) ≤ (∑ j : Fin k, |x j.succ - x j.castSucc|) + k := by
    unfold intVariation
    push_cast
    calc
      _ ≤ ∑ j : Fin k, (|x j.succ - x j.castSucc| + 1) :=
        Finset.sum_le_sum fun j _ => int_chain_floor_dist_le _ _
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have hsum : c * (∑ j : Fin k, |x j.succ - x j.castSucc|) - ∑ j, d j ≤ ∑ j, r j := by
    simpa only [Finset.sum_sub_distrib, Finset.mul_sum] using Finset.sum_le_sum (fun j _ => hl j)
  have hcv := mul_le_mul_of_nonneg_left hv hc.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c / 2)]
  linarith only [hcv, hsum, hd, hs]

theorem int_chain_sum_diff {k : ℕ} (x : Fin (k + 1) → ℝ) :
    (∑ i : Fin k, (x i.succ - x i.castSucc)) = x (Fin.last k) - x 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [(Fin.sum_univ_succ x).symm.trans (Fin.sum_univ_castSucc x)]

theorem int_chain_abs_le_of_sum {k : ℕ} (z : Fin k → ℝ) (M S : ℝ) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hl : ∀ i, -M ≤ z i) (hs : ∑ i, z i ≤ S) (i : Fin k) :
    |z i| ≤ S + M * k + M := by
  classical
  have hsum : z i + M ≤ ∑ j : Fin k, (z j + M) :=
    Finset.single_le_sum (f := fun j => z j + M) (fun j _ => by linarith only [hl j])
      (Finset.mem_univ i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at hsum
  rw [mul_comm (k : ℝ)] at hsum
  have hMk : 0 ≤ M * k := by positivity
  exact abs_le.mpr ⟨by linarith only [hl i, hS, hMk], by linarith only [hs, hsum, hM]⟩

end FPPLattice
