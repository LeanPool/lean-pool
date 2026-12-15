/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Finw08
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Invariance
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.SuccessMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.IntervalMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Transport
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Exchange.Vector.Matched
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing

/-! Invariance of the decision event and interchange of the two site vectors. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem vector_radius_bounds {h₀ : ℝ} {k r : ℕ} (hr : r ∈ markRadii h₀ k) :
    k ^ 19 ≤ r ∧ ((k : ℝ) ^ 20) ^ (1 - h₀ / 4) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ ((k : ℝ) ^ 20) ^ (1 - h₀ / 8) := by
  classical
  obtain ⟨hm, hlo, hhi⟩ := Finset.mem_filter.mp (by simpa only [markRadii] using hr)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
  have hL : k ^ 19 ≤ 2 ^ j * k ^ 19 := by
    simpa only [one_mul] using Nat.mul_le_mul_right (k ^ 19) (Nat.one_le_pow j 2 (by decide))
  exact ⟨hL, hlo, hhi⟩

private theorem vector_measurableSet_innerTest (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D h : ℝ) (o ō : Site) (r : ℕ) :
    MeasurableSet (innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r) := by
  refine measurableSet_setOfPred.mpr (Measurable.forall fun I => measurable_const.imp
    (measurable_const.imp (measurableSet_setOfPred.mp ?_)))
  exact xDefs_measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r

private theorem vector_decision_invariance (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z D h b : ℝ) (o ō : Site) (r : ℕ)
    (hr : r ∈ markRadii h₀ k) (hh : h ≤ 1) (hD : 0 ≤ D) (hk : 1 ≤ k) :
    let G := exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō r
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    (∀ᵐ z ∂pairLaw F, regionSwap (swapRegion μ t k D o r) a z ∈ G ↔ z ∈ G) ∧
      ∀ l ∈ markRadii h₀ k, (l : ℝ) ≤ h * r →
        ∀ᵐ z ∂pairLaw F, regionSwap (swapRegion μ t k D o l) a z ∈ G ↔ z ∈ G := by
  dsimp only
  let a := siteShift (k ^ 19) (respShift μ k t) o ō
  let H := scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o)
  let A := innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r
  let J := successTest μ t k h₀ B₀ pr D h b o ō r
  have hA := vector_measurableSet_innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r
  have hJ : MeasurableSet J := measurableSet_successTest μ t k h₀ B₀ pr D h b o ō r
  have hInner {l : ℕ} (hl : l ∈ markRadii h₀ k) (hlr : l ≤ r) (z : PairSample) :
      regionSwap (swapRegion μ t k D o l) a z ∈ A ↔ z ∈ A :=
    regionSwap_mem_innerTest_iff μ t k h₀ c₁ uStar ε Cε lam Z D h o ō hl hlr z
  have hHS : H ⊆ swapRegion μ t k D o r :=
    scaledBox_subset_scaledBox (mul_le_mul_of_nonneg_right hh (by positivity)) le_rfl
  have hInv : regionSwap (swapRegion μ t k D o r) a ⁻¹' (A ∩ Jᶜ) = A ∩ Jᶜ := by
    ext z
    exact (hInner hr le_rfl z).and
      (regionSwap_mem_successTest_iff μ t k h₀ B₀ pr D h b o ō r z).not
  have hExt := ae_regionSwap_mem_decisionExterior_iff F hHS a hA hJ
    (by rw [hInv, symmDiff_self]; exact measure_empty)
  constructor
  · filter_upwards [hExt] with z hz
    exact (hInner hr le_rfl z).and hz
  · intro l hl hlh
    have hhr : h * (r : ℝ) ≤ r := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (show 0 ≤ (r : ℝ) by positivity)
    have hlr : (l : ℝ) ≤ r := hlh.trans hhr
    have hlpos : (0 : ℝ) < l := by
      exact_mod_cast (show 0 < l from (pow_pos (by omega : 0 < k) _).trans_le
        (vector_radius_bounds hl).1)
    have hW : scaleW μ l t ≤ scaleW μ r t :=
      pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hlpos t).1.le
        (scaleR_mono μ hlpos hlr t) 2
    have hlH : swapRegion μ t k D o l ⊆ H :=
      scaledBox_subset_scaledBox (by simpa only [one_mul] using hlh) (mul_le_mul_of_nonneg_left hW
        hD)
    exact Eventually.of_forall fun z => (hInner hl (by exact_mod_cast hlr) z).and
      (regionSwap_mem_decisionExterior_iff_of_subset F hlH a A J z)

private theorem vector_width_le_linear (μ : PtNorm 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ L : ℝ, 1 ≤ L → scaleW μ L t ≤ B * L := by
  obtain ⟨_, C, _, hC, hrough⟩ := scaleRA_rough μ
  refine ⟨(2 * C) ^ 2, by positivity, fun t ht L hL => ?_⟩
  have h₁ := (hrough t (ht.trans (by norm_num)) 1 1 le_rfl one_pos).2
  rw [scaleRA_one, Real.sqrt_one, one_pow, one_mul] at h₁
  have hs := scaleR_le_sqrt_mul μ one_pos hL t
  rw [div_one] at hs
  have hsN := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hL) t).1.le
  have hu : scaleR μ L t ≤ Real.sqrt L * (2 * C) :=
    hs.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁]) (Real.sqrt_nonneg _))
  simpa only [scaleW, mul_pow, Real.sq_sqrt (zero_le_one.trans hL), mul_comm] using
    pow_le_pow_left₀ hsN hu 2

private theorem vector_site_bounds {h₀ : ℝ} (hh₀ : 0 < h₀) {n L d m r q : ℕ} {o : Site}
    (ho : o ∈ siteSet h₀ n L d m) (hn : 1 ≤ (n : ℝ)) (hL : (0 : ℝ) < L)
    (hr : (r : ℝ) ≤ (n : ℝ) ^ (1 - h₀ / 8)) (hq : (q : ℝ) * L ≤ r)
    (hd : (d : ℝ) ≤ (n : ℝ) ^ 3 / 2) :
    q ≤ o.1 ∧ o.1 + q ≤ m ∧ ∀ y ∈ siteCell d o.2, |(y : ℝ)| ≤ (n : ℝ) ^ 3 := by
  classical
  obtain ⟨_, hlo, hhi, hy⟩ := Finset.mem_filter.mp (by simpa only [siteSet] using ho)
  have hro : (r : ℝ) ≤ (o.1 : ℝ) * L :=
    hr.trans ((Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh₀])).trans hlo)
  refine ⟨by exact_mod_cast le_of_mul_le_mul_right (hq.trans hro) hL, ?_, ?_⟩
  · have hsum : ((o.1 : ℝ) + q) * L ≤ (m : ℝ) * L := by
      rw [add_mul]
      linarith only [hq, hro, hhi]
    have := le_of_mul_le_mul_right hsum hL
    exact_mod_cast this
  · intro y hmem
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hmem
    have hl' : (o.2 : ℝ) * d ≤ y := by exact_mod_cast hl
    have hu' : (y : ℝ) < ((o.2 : ℝ) + 1) * d := by exact_mod_cast hu
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hy₁, hl', show 0 ≤ (n : ℝ) ^ 3 by positivity]
    · linarith only [hy₂, hu', hd, add_mul (o.2 : ℝ) 1 d, one_mul (d : ℝ)]

private theorem vector_radius_ratio {h₀ : ℝ} (hh₀' : h₀ < 1 / 10000) {k r : ℕ}
    (hk : 1 ≤ (k : ℝ)) (hr : ((k : ℝ) ^ 20) ^ (1 - h₀ / 4) ≤ r) :
    (k : ℝ) ^ (1 / 2 : ℝ) ≤ (r : ℝ) / (k : ℝ) ^ 19 := by
  have hk₀ := zero_lt_one.trans_le hk
  apply (le_div_iff₀ (pow_pos hk₀ _)).mpr
  rw [← Real.rpow_natCast (k : ℝ) 19, ← Real.rpow_add hk₀]
  rw [← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hk₀.le] at hr
  exact (Real.rpow_le_rpow_of_exponent_le hk (by norm_num; linarith only [hh₀'])).trans hr

/-- **Lemma x:decision** (pl:4990–4997) with y:vector (pl:4646–4652). Up to null sets `G_r` is
invariant under `σ_r` and under `σ_l`, `l ∈ 𝒟`, `l ≤ h r`; on `G_r` the swap `σ_r` interchanges the
two vectors (y:vector), so it reverses the sign of `Z_{o,ō}` and preserves the product weight, and
it changes `Δ` of the first sample by at most `4 Q_r`. -/
theorem exchangeDecision_swap_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀) :
    ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
    |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ r ∈ markRadii h₀ k,
      (∀ᵐ z ∂pairLaw F, regionSwap (swapRegion μ t k D o r) (siteShift (k ^ 19) (respShift μ k t) o
      ō) z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) ↔
        z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r)) ∧
      (∀ l ∈ markRadii h₀ k, (l : ℝ) ≤ h * r → ∀ᵐ z ∂pairLaw F,
        regionSwap (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō) z ∈
            exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) ↔
          z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r)) ∧
      ∀ᵐ z ∂pairLaw F, z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (r) →
        pairVector μ t k h₀ B₀ pr o ō false (sampleOf false (regionSwap (swapRegion μ t k D o r)
        (siteShift (k ^ 19) (respShift μ k t) o ō) z)) =
            pairVector μ t k h₀ B₀ pr o ō true (sampleOf true z) ∧
        pairVector μ t k h₀ B₀ pr o ō true (sampleOf true (regionSwap (swapRegion μ t k D o r)
        (siteShift (k ^ 19) (respShift μ k t) o ō) z)) =
            pairVector μ t k h₀ B₀ pr o ō false (sampleOf false z) ∧
        |levelGap μ t (k ^ 19) pr (primaryField (sampleOf false (regionSwap (swapRegion μ t k D o r)
        (siteShift (k ^ 19) (respShift μ k t) o ō) z))) -
            levelGap μ t (k ^ 19) pr (primaryField (sampleOf false z))| ≤ 4 * scaleR μ r t := by
  intro c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h _ _ _ _ _ _ _ _ hD₁ hD₀ hD _ _ _ _ hh hh'
  obtain ⟨kd, getD⟩ := one_le_respShift_of_useful F hU P hP μ hμ
  obtain ⟨ka, getA⟩ := ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨c, hc, growth⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨B, _, width⟩ := vector_width_le_linear μ
  obtain ⟨kb, getB⟩ := tendsto_atTop_atTop.mp
    (tendsto_natCast_atTop_atTop (R := ℝ)) (2 * B)
  obtain ⟨ks, getS⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop) (2 / h)
  obtain ⟨kw, getW⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop) (2 / c)
  refine ⟨max 2 (max kd (max ka (max kb (max ks kw)))), ?_⟩
  intro k hk t ht x hx pr hpr _ _ hgrp _ hspacing _ _ o ho ō hō r hr
  simp only [max_le_iff] at hk
  obtain ⟨hk₂, hkd, hka, hkb, hks, hkw⟩ := hk
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let d := respShift μ k t
  let q : ℕ := ⌊h * r / (L : ℕ)⌋₊
  let pr' := refProblem μ t (h₀ / 100) k
  let S := swapRegion μ t k D o r
  let a := siteShift L d o ō
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := zero_lt_one.trans_le hLR
  have hn : (1 : ℝ) < n := by
    simpa only [n, Nat.cast_pow] using (one_lt_pow₀ hkR (by decide : 20 ≠ 0))
  have hd : 1 ≤ d := getD k hkd t ht
  have hDpos : 1 ≤ D := by linarith only [hD₁, hD₀, hD]
  have hh₁ : h ≤ 1 := by linarith only [hh']
  obtain ⟨hLr, hrlo, hrhi⟩ := vector_radius_bounds hr
  have hLr' : (L : ℝ) ≤ r := by exact_mod_cast hLr
  have hrpos : (0 : ℝ) < r := hLpos.trans_le hLr'
  have hratio : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (r : ℝ) / L := by
    simpa only [L, Nat.cast_pow] using vector_radius_ratio hh₀' hkR.le hrlo
  have hq₂ : 2 ≤ q := by
    apply (Nat.le_floor_iff' (by decide)).mpr
    rw [Nat.cast_ofNat, mul_div_assoc]
    rw [mul_comm, ← div_le_iff₀ hh]
    exact (getS k hks).trans hratio
  have hqL : (q : ℝ) * L ≤ r := calc
    _ ≤ h * r := (le_div_iff₀ hLpos).mp (Nat.floor_le (by positivity))
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hh₁ hrpos.le
    _ = r := one_mul _
  have hfloor : (d : ℝ) ≤ scaleW μ L t := by
    unfold d respShift
    simpa only [L, Nat.cast_pow] using
      (Nat.floor_le (show 0 ≤ scaleW μ ((k : ℝ) ^ 19) t from sq_nonneg _))
  have hshift : (d : ℝ) ≤ scaleW μ r t / 2 := by
    have hpow := Real.rpow_le_rpow (by positivity) hratio (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 10) = 1 / 20 by norm_num] at hpow
    have hc₂ : 2 ≤ c * ((r : ℝ) / L) ^ (1 / 10 : ℝ) := by
      rw [mul_comm, ← div_le_iff₀ hc]
      exact (getW k hkw).trans hpow
    have hRL := (FPPLattice.Provider.scaleR_spec μ hLpos t).1.le
    have hcomp := (mul_le_mul_of_nonneg_right hc₂ hRL).trans (growth t ht L r hLR hLr').1
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hRL) hcomp 2
    exact hfloor.trans (by unfold scaleW; nlinarith only [hsq, sq_nonneg (scaleR μ L t)])
  have hcellBound : (d : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
    calc
      _ ≤ B * L := hfloor.trans (width t ht L hLR)
      _ ≤ ((k : ℝ) / 2) * L := mul_le_mul_of_nonneg_right (by linarith only [getB k hkb]) hLpos.le
      _ = (n : ℝ) / 2 := by simp only [L, n, Nat.cast_pow]; ring
      _ ≤ (n : ℝ) ^ 3 / 2 := by
        have h := pow_le_pow_right₀ hn.le (show 1 ≤ (3 : ℕ) by decide)
        rw [pow_one] at h
        linarith only [h]
  have hrn : (r : ℝ) ≤ (n : ℝ) ^ (1 - h₀ / 8) := by
    simpa only [n, Nat.cast_pow] using hrhi
  obtain ⟨hqo, hqm, hcell⟩ := vector_site_bounds hh₀ ho hn.le hLpos hrn hqL hcellBound
  obtain ⟨hqo', hqm', hcell'⟩ := vector_site_bounds hh₀ hō hn.le hLpos hrn hqL hcellBound
  have hbL : 0 < lagWindow μ t B₀ n L :=
    mul_pos (Real.rpow_pos_of_pos (Real.log_pos hn) _) (FPPLattice.Provider.scaleR_spec μ hLpos t).1
  have hnW : 1 ≤ scaleW μ ((k : ℝ) ^ 20) t := by
    have hLn : (L : ℝ) ≤ (k : ℝ) ^ 20 := by
      simpa only [L, Nat.cast_pow] using pow_le_pow_right₀ hkR.le (by decide : 19 ≤ (20 : ℕ))
    have hw := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hLpos t).1.le
      (scaleR_mono μ hLpos hLn t) 2
    exact (show (1 : ℝ) ≤ d by exact_mod_cast hd).trans (hfloor.trans hw)
  have hgrp' (J : Cls) : (pr'.grp J).Nonempty := by
    cases J <;> exact Finset.singleton_nonempty _
  have hspread : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y' := by
    intro y hy y' hy'
    have hpos : 0 < ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t :=
      mul_pos (Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans hkR) _) _) (by linarith only [hnW])
    have := hpos.trans_le (hspacing y hy y' hy')
    exact_mod_cast (sub_pos.mp this)
  have hspread' : ∀ y ∈ pr'.grp .A, ∀ y' ∈ pr'.grp .B, y < y' := by
    intro y hy y' hy'
    change y ∈ ({0} : Finset ℤ) at hy
    change y' ∈ ({⌊scaleW μ ((k : ℝ) ^ 20) t⌋} : Finset ℤ) at hy'
    rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hy']
    exact zero_lt_one.trans_le (Int.le_floor.mpr (by simpa only [Int.cast_one] using hnW))
  have hm : 1 ≤ pr.m := by omega
  have hm' : 1 ≤ pr'.m := by change 1 ≤ respLayers (h₀ / 100) k; omega
  have hpr' : pr'.q = respTilt μ k t 0 := by simp only [pr', refProblem, respTilt, zero_div,
  add_zero]
  have heA := ae_assignment_of_ae F (Q := fun e ω =>
    ∀ J : Cls, ∃! W : FullWalk L (pairProblem pr pr' e).m,
      IsLexOptimal μ t L (pairProblem pr pr' e) J ω W) (fun e => by
        cases e
        · exact (getA k hka t ht x hx pr hpr hm hgrp).mono fun _ hz J => (hz J).1
        · exact (getA k hka t ht 0 (by norm_num) pr' hpr' hm' hgrp').mono fun _ hz J => (hz J).1)
    S a
  have heSec := ae_assignment_of_ae F (fun _ : Bool => ae_one_le_secondaryField F) S a
  obtain ⟨hInv, hInvSmall⟩ := vector_decision_invariance F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b
    o ō r hr hh₁ (by linarith only [hDpos]) (by omega)
  refine ⟨hInv, hInvSmall, ?_⟩
  have hA := vector_measurableSet_innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r
  have hJ := ae_mem_of_mem_decisionSet F (holeRegion μ t k D h o ō r) hA
    (measurableSet_successTest μ t k h₀ B₀ pr D h b o ō r)
  filter_upwards [hJ, heA, heSec] with z hzJ hzA hzSec hz
  have hj := hzJ hz
  have hv (f : Bool) :=
    pairVector_eq_of_matched_assignments μ t k h₀ B₀ pr D h b o ō r hL hd hDpos hbL hgrp hgrp'
    hspread hspread'
      hcell hcell' hq₂ hqo hqo' hqm hqm' hqL hshift z hj f (fun e => hzA e f) (fun e => hzSec e f)
  have hfalse : assignment S a false true z = sampleOf false (regionSwap S a z) := by
    rw [← Bool.not_false, ← assignment_regionSwap, assignment_self]
  have htrue : assignment S a true false z = sampleOf true (regionSwap S a z) := by
    rw [← Bool.not_true, ← assignment_regionSwap, assignment_self]
  refine ⟨?_, ?_, ?_⟩
  · have heq := hv true
    change pairVector μ t k h₀ B₀ pr o ō false (assignment S a false true z) =
      pairVector μ t k h₀ B₀ pr o ō true (assignment S a true true z) at heq
    simpa only [hfalse, assignment_self] using! heq
  · have heq := (hv false).symm
    change pairVector μ t k h₀ B₀ pr o ō true (assignment S a true false z) =
      pairVector μ t k h₀ B₀ pr o ō false (assignment S a false false z) at heq
    simpa only [htrue, assignment_self] using! heq
  have hGap := hj.2.2.2 false
  change |levelGap μ t L pr (primaryField (assignment S a false false z)) -
    levelGap μ t L pr (primaryField (assignment S a false true z))| ≤ 4 * scaleR μ r t at hGap
  simpa only [assignment_self, hfalse, abs_sub_comm] using hGap

end FPPCurvature
