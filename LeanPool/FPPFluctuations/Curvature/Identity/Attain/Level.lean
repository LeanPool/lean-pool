/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Attainment
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Ties
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Set.Finite.Lemmas

/-! Finiteness and the cut identity (pl:3347–3362), and lexicographic attainment and
uniqueness (pl:3462–3464). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem attain_iInf_add_coe {ι : Type*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i) + (a : EReal) = ⨅ i, f i + (a : EReal) := by
  apply le_antisymm (le_iInf fun i => add_le_add_left (iInf_le f i) _) _
  apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).mp
  apply le_iInf
  intro i
  exact EReal.sub_le_of_le_add (iInf_le (fun j => f j + (a : EReal)) i)

private theorem attain_iInf_add {ι : Type*} [Nonempty ι] (f : ι → EReal) (a : EReal)
    (h : a = ⊤ → (⨅ i, f i) ≠ ⊥) :
    (⨅ i, f i) + a = ⨅ i, f i + a := by
  cases a with
  | bot =>
    simp only [EReal.add_bot, iInf_const]
  | coe r => exact attain_iInf_add_coe f r
  | top =>
    rw [EReal.add_top_of_ne_bot (h rfl)]
    symm
    apply top_unique
    exact le_iInf fun i =>
      (EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (h rfl) (iInf_le f i))).ge

private theorem attain_coe_ennreal_iInf {ι : Type*} (f : ι → ℝ≥0∞) :
    ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f i)
  · have h : (0 : EReal) ≤ ⨅ i, (f i : EReal) :=
      le_iInf fun i => EReal.coe_ennreal_nonneg _
    rw [← EReal.coe_toENNReal h]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iInf fun i => (EReal.toENNReal_coe (x := f i)) ▸
        EReal.toENNReal_le_toENNReal (iInf_le (fun j => (f j : EReal)) i))

private theorem attain_layeredTime_succ_ne_top {L : ℕ} (hL : 2 ≤ L) (i : ℤ)
    (ω : Config 1) (y w : ℤ) : layeredTime L i (i + 1) ω y w ≠ ⊤ := by
  rw [layeredTime_succ (by omega)]
  have he : (i + 1) * (L : ℤ) = i * L + L := by rw [add_mul, one_mul]
  have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
  apply (stripTime_lt_top hw ω ?_ ?_).ne
  · change i * (L : ℤ) ≤ i * L ∧ i * (L : ℤ) ≤ (i + 1) * L
    exact ⟨le_rfl, by omega⟩
  · change i * (L : ℤ) ≤ (i + 1) * L ∧ (i + 1) * (L : ℤ) ≤ (i + 1) * L
    exact ⟨by omega, le_rfl⟩

private theorem attain_kernel_eq (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i : ℤ)
    (ω : Config 1) (y w : ℤ) :
    layerKernel μ t L i ω y w = (layeredTime L i (i + 1) ω y w : EReal) +
      ((-(L * dualSlopeCost μ (deriv (slopeCost μ) t) +
        deriv (slopeCost μ) t * ((w : ℝ) - y)) : ℝ) : EReal) := by
  rw [layerKernel, sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  simp only [kernelPrice, vtx, Int.cast_natCast, Int.cast_sub, mul_comm (dualSlopeCost μ _)]

private theorem attain_kernel_real {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (i : ℤ) (ω : Config 1) (y w : ℤ) :
    ∃ r : ℝ, layerKernel μ t L i ω y w = (r : EReal) := by
  rw [attain_kernel_eq, ← EReal.coe_ennreal_toReal (attain_layeredTime_succ_ne_top hL i ω y w),
    ← EReal.coe_add]
  exact ⟨_, rfl⟩

private theorem attain_continuation_terminal (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (ω : Config 1) (y : ℤ) :
    continuation μ t L pr ω pr.m y = ((-((pr.q - deriv (slopeCost μ) t) * y) : ℝ) : EReal) := by
  simp only [continuation, Nat.sub_self, contFromEnd]

private theorem attain_continuation_step (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (ω : Config 1) {i : ℕ} (hi : i < pr.m) (y : ℤ) :
    continuation μ t L pr ω i y =
      ⨅ w : ℤ, layerKernel μ t L i ω y w + continuation μ t L pr ω (i + 1) w := by
  have hn : pr.m - i = (pr.m - (i + 1)) + 1 := by omega
  have hz : (pr.m : ℤ) - ((↑(pr.m - (i + 1)) : ℤ) + 1) = i := by omega
  unfold continuation
  conv_lhs => rw [hn, contFromEnd, hz]

private theorem attain_continuation_eq {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) {i : ℕ} (hi : i < pr.m) (y : ℤ) :
    continuation μ t L pr ω i y =
      (⨅ w : ℤ, (layeredTime L i pr.m ω y w : EReal) +
        ((-(pr.q * ((w : ℝ) - y)) : ℝ) : EReal)) +
      ((-((pr.q - deriv (slopeCost μ) t) * y) -
        (pr.m - i : ℕ) * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal) := by
  rw [attain_iInf_add_coe]
  have ha (j : ℕ) (z w : ℤ) :
      -(pr.q * ((w : ℝ) - z)) + (-((pr.q - deriv (slopeCost μ) t) * z) -
        (pr.m - j : ℕ) * L * dualSlopeCost μ (deriv (slopeCost μ) t)) =
      -(deriv (slopeCost μ) t * ((w : ℝ) - z)) -
        (pr.m - j : ℕ) * L * dualSlopeCost μ (deriv (slopeCost μ) t) -
        (pr.q - deriv (slopeCost μ) t) * w := by ring
  simp_rw [add_assoc, ← EReal.coe_add, ha]
  clear ha
  have hb : i ≤ pr.m - 1 := by omega
  revert hi y
  induction hb using Nat.decreasingInduction with
  | self =>
    intro hi y
    let i := pr.m - 1
    change i < pr.m at hi
    have he : i + 1 = pr.m := by omega
    rw [attain_continuation_step μ t L pr ω hi y]
    have he' : (i : ℤ) + 1 = pr.m := by omega
    simp only [attain_kernel_eq, he, he',
      attain_continuation_terminal, add_assoc, ← EReal.coe_add]
    have hn : pr.m - (pr.m - 1) = 1 := by omega
    simp only [hn, Nat.cast_one, one_mul]
    congr 1
    funext w
    congr 2
    ring
  | of_succ i him ih =>
    intro hi y
    have hi' : i + 1 < pr.m := by omega
    have hij : (i : ℤ) < (↑(i + 1) : ℤ) := by omega
    have hjm : (↑(i + 1) : ℤ) < (pr.m : ℤ) := by omega
    rw [attain_continuation_step μ t L pr ω hi y]
    simp_rw [ih hi', layeredTime_eq_iInf_add (by omega : 1 ≤ L) hij hjm ω y,
      attain_coe_ennreal_iInf, attain_iInf_add_coe]
    rw [iInf_comm]
    congr 1
    funext z
    obtain ⟨r, hr⟩ := attain_kernel_real hL μ t i ω y z
    rw [hr, add_comm (r : EReal), attain_iInf_add_coe]
    congr 1
    funext w
    rw [add_comm _ (r : EReal), ← hr, attain_kernel_eq, EReal.coe_ennreal_add]
    have hcast : ((pr.m - i : ℕ) : ℝ) = ((pr.m - (i + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show pr.m - i = (pr.m - (i + 1)) + 1 by omega)
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
    rw [add_right_comm _ _ (layeredTime L (↑i + 1) pr.m ω z w : EReal),
      add_assoc, ← EReal.coe_add, hcast]
    congr 2
    ring

private theorem attain_continuation_of_profiles {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1)
    (hprof : ∀ i : ℕ, i < pr.m → ∀ y : ℤ, ∃ r : ℝ,
      layeredProfile L (pr.m - i) pr.q
        (CurvatureVariance.Infra.FPP.translate (vtx ((i : ℤ) * L) 0) ω) y = (r : EReal))
    (i : ℕ) (hi : i ≤ pr.m) (y : ℤ) :
    ∃ r : ℝ, continuation μ t L pr ω i y = (r : EReal) := by
  rcases hi.eq_or_lt with rfl | hi
  · exact ⟨_, attain_continuation_terminal μ t L pr ω y⟩
  have he (w : ℤ) : layeredTime L i pr.m ω y w =
      layeredTime L 0 (pr.m - i : ℕ)
        (CurvatureVariance.Infra.FPP.translate (vtx ((i : ℤ) * L) 0) ω) y w := by
    have hh := layeredTime_translate (L := L) (by omega) 0 (pr.m - i : ℕ) i 0 y w ω
    have hc : ((pr.m - i : ℕ) : ℤ) + i = pr.m := by omega
    simpa only [zero_add, add_zero, hc] using hh
  obtain ⟨r, hr⟩ := hprof i hi y
  rw [attain_continuation_eq hL μ t pr ω hi y]
  simp_rw [he]
  rw [← layeredProfile, hr, ← EReal.coe_add]
  exact ⟨_, rfl⟩

private theorem attain_levelMin_groupValue {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) (hm : 1 ≤ pr.m)
    (hprof : ∀ y : ℤ, ∃ r : ℝ, layeredProfile L pr.m pr.q ω y = (r : EReal))
    (J : Cls) (hJ : (pr.grp J).Nonempty) :
    levelMin μ t L pr J ω =
      ((groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
        pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal) := by
  classical
  let G := fun y => (layeredProfile L pr.m pr.q ω y).toReal
  let c : ℝ := pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t)
  have he (y : ℤ) (hy : y ∈ pr.grp J) :
      arrival μ t L pr J ω 0 y + continuation μ t L pr ω 0 y =
        ((pr.price J y + G y - c : ℝ) : EReal) := by
    obtain ⟨r, hr⟩ := hprof y
    have hG : G y = r := by simp only [G, hr, EReal.toReal_coe]
    rw [attain_continuation_eq hL μ t pr ω (show 0 < pr.m by omega) y]
    simp only [arrival, ite_eq_left hy, Nat.cast_zero, Nat.sub_zero, hG]
    rw [← layeredProfile, hr, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    dsimp only [c]
    ring
  have htop (y : ℤ) (hy : y ∉ pr.grp J) :
      arrival μ t L pr J ω 0 y + continuation μ t L pr ω 0 y = ⊤ := by
    obtain ⟨r, hr⟩ := hprof y
    rw [attain_continuation_eq hL μ t pr ω (show 0 < pr.m by omega) y]
    simp only [arrival, ite_eq_right hy, Nat.cast_zero]
    rw [← layeredProfile, hr, ← EReal.coe_add, EReal.top_add_coe]
  obtain ⟨y, hy, hmin⟩ := exists_eq_groupMin hJ (pr.price J) G
  simp only [groupValue, sub_zero]
  unfold levelMin
  refine le_antisymm ?_ (le_iInf fun z => ?_)
  · rw [hmin, ← he y hy]
    exact iInf_le _ y
  · by_cases hz : z ∈ pr.grp J
    · rw [he z hz, EReal.coe_le_coe_iff]
      exact sub_le_sub_right (groupMin_le (pr.price J) G hz) c
    · rw [htop z hz]
      exact le_top

private theorem attain_levelMin_eq_cut {L : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1)
    (hcont : ∀ i ≤ pr.m, ∀ y : ℤ, ∃ r : ℝ, continuation μ t L pr ω i y = (r : EReal))
    (i : ℕ) (hi : i ≤ pr.m) :
    levelMin μ t L pr J ω =
      ⨅ y : ℤ, arrival μ t L pr J ω i y + continuation μ t L pr ω i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hcolumn (z : ℤ) :
        arrival μ t L pr J ω (i + 1) z + continuation μ t L pr ω (i + 1) z =
          ⨅ y : ℤ, (arrival μ t L pr J ω i y + layerKernel μ t L i ω y z) +
            continuation μ t L pr ω (i + 1) z := by
      obtain ⟨r, hr⟩ := hcont (i + 1) hi z
      rw [hr, arrival, attain_iInf_add_coe]
    rw [ih (by omega)]
    simp_rw [hcolumn]
    rw [iInf_comm]
    congr 1
    funext y
    rw [attain_continuation_step μ t L pr ω (by omega) y]
    obtain ⟨a, ha⟩ := hcont i (by omega) y
    have hnb : (⨅ z : ℤ, layerKernel μ t L i ω y z +
      continuation μ t L pr ω (i + 1) z) ≠ ⊥ := by
      rw [← attain_continuation_step μ t L pr ω (by omega) y, ha]
      exact EReal.coe_ne_bot _
    rw [add_comm (arrival μ t L pr J ω i y), attain_iInf_add _ _ (fun _ => hnb)]
    congr 1
    funext z
    rw [add_comm _ (arrival μ t L pr J ω i y), add_assoc]

private theorem attain_arrival_ne_top {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (hJ : (pr.grp J).Nonempty)
    {i : ℕ} (hi : 1 ≤ i) (y : ℤ) : arrival μ t L pr J ω i y ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hJ
  cases i with
  | zero => omega
  | succ i =>
    induction i generalizing y with
    | zero =>
      classical
      obtain ⟨r, hr⟩ := attain_kernel_real hL μ t 0 ω z y
      apply ne_top_of_le_ne_top (EReal.coe_ne_top (pr.price J z +
        (pr.q - deriv (slopeCost μ) t) * z + r))
      simpa only [arrival, Nat.cast_zero, ite_eq_left hz, hr, ← EReal.coe_add] using
        (iInf_le (fun w : ℤ => arrival μ t L pr J ω 0 w + layerKernel μ t L 0 ω w y) z)
    | succ i ih =>
      obtain ⟨r, hr⟩ := attain_kernel_real hL μ t (i + 1 : ℕ) ω 0 y
      rw [arrival]
      refine ne_top_of_le_ne_top ?_ (iInf_le _ 0)
      rw [hr]
      exact (EReal.add_lt_top (ih 0 (by omega)) (EReal.coe_ne_top r)).ne

/-- Finite arrivals and continuations, and the cut identity, given h:layer. -/
theorem ae_levelMin_eq_of_inputs
    (h_layeredProfile_attain_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)) := by
  obtain ⟨k₀, h⟩ := h_layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  refine ⟨max 2 k₀, fun k hk t ht x hx pr hq hm hgrp => ?_⟩
  have hk₂ : 2 ≤ k := (le_max_left 2 k₀).trans hk
  have hL : 2 ≤ k ^ 19 := hk₂.trans (Nat.le_self_pow (by decide) _)
  have hbase (m : ℕ) (hm : 1 ≤ m) (y : ℤ) :
      ∀ᵐ ω ∂P, ∃ r : ℝ, layeredProfile (k ^ 19) m pr.q ω y = (r : EReal) := by
    rw [hq]
    filter_upwards [(h k ((le_max_right 2 k₀).trans hk) t ht x hx m hm).1 y] with ω hω
    obtain ⟨w, hw, hfin⟩ := hω
    rw [hw, ← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add]
    exact ⟨_, rfl⟩
  have hall (i : ℕ) :
      ∀ᵐ ω ∂P, i < pr.m → ∀ y : ℤ, ∃ r : ℝ,
        layeredProfile (k ^ 19) (pr.m - i) pr.q
          (CurvatureVariance.Infra.FPP.translate (vtx ((i : ℤ) * (k ^ 19 : ℕ)) 0) ω) y =
          (r : EReal) := by
    by_cases hi : i < pr.m
    · have hT := CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP
          (vtx ((i : ℤ) * (k ^ 19 : ℕ)) 0)
      filter_upwards [hT.quasiMeasurePreserving.ae (ae_all_iff.mpr (hbase (pr.m - i) (by omega)))]
        with ω hω
      exact fun _ => hω
    · exact ae_of_all _ fun _ hi' => (hi hi').elim
  filter_upwards [ae_all_iff.mpr hall, ae_all_iff.mpr (hbase pr.m hm)] with ω hω hfull
  have hc := attain_continuation_of_profiles hL μ t pr ω hω
  have hcut (J : Cls) := attain_levelMin_eq_cut μ t pr J ω hc
  have hgroup (J : Cls) := attain_levelMin_groupValue hL μ t pr ω hm hfull J (hgrp J)
  refine ⟨fun J i hi him y => ⟨?_, attain_arrival_ne_top hL μ t pr J ω (hgrp J) hi y⟩,
    fun i hi y => ?_, hcut, hgroup⟩
  · intro hb
    have hle := (hcut J i him).trans_le (iInf_le _ y)
    rw [hb, EReal.bot_add, hgroup J] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  · obtain ⟨r, hr⟩ := hc i hi y
    rw [hr]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

private theorem attain_layered_bypass {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) :
    IsLayeredWalk L i j p.bypass :=
  ⟨fun d hd => hp.1 d (p.darts_bypass_subset_darts hd),
    hp.2.sublist (p.darts_bypass_sublist_darts.map _)⟩

private theorem attain_layeredTime_exists_path {L m : ℕ} {y w : ℤ} (ω : RSample)
    (hfin : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v |
        q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite)
    (htop : layeredTime L 0 m (primaryField ω) y w ≠ ⊤) :
    ∃ p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w),
      IsLayeredWalk L 0 m p ∧ p.IsPath ∧
        layeredTime L 0 m (primaryField ω) y w = (walkCost (primaryField ω) p : ℝ≥0∞) := by
  classical
  let T := layeredTime L 0 m (primaryField ω) y w
  let M := T.toNNReal + 1
  let S := {p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w) |
    IsLayeredWalk L 0 m p ∧ p.IsPath ∧ walkCost (primaryField ω) p ≤ M}
  have hs : S.Finite := by
    refine ((hfin (cutSite L 0 y) M).preimage
      (f := fun p => ⟨cutSite L m w, p⟩) ?_).subset ?_
    · intro p _ q _ h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · exact fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hM : T < (M : ℝ≥0∞) := by
    change T < ((T.toNNReal + 1 : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal htop]
    exact ENNReal.lt_add_right htop (by simp)
  have hnonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp hM
    obtain ⟨hp, hc⟩ := iInf_lt_iff.mp hp
    exact ⟨p.bypass, attain_layered_bypass hp, p.bypass_isPath,
      (walkCost_bypass_le _ _).trans (ENNReal.coe_le_coe.mp hc.le)⟩
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image S (walkCost (primaryField ω)) hs hnonempty
  refine ⟨p, hp.1, hp.2.1, (layeredTime_le_walkCost _ hp.1).antisymm ?_⟩
  refine le_iInf₂ fun q hq => ENNReal.coe_le_coe.mpr ?_
  by_cases hb : walkCost (primaryField ω) q ≤ M
  · exact (hmin _ ⟨attain_layered_bypass hq, q.bypass_isPath,
      (walkCost_bypass_le _ _).trans hb⟩).trans (walkCost_bypass_le _ _)
  · exact hp.2.2.trans (le_of_not_ge hb)

private theorem attain_fullValue_eq {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) :
    fullValue μ t L pr J ω W =
      if W.y₀ ∈ pr.grp J then
        (((walkCost ω W.walk : ℝ) - pr.q * ((W.y₁ : ℝ) - W.y₀) +
          pr.price J W.y₀ - pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)
      else ⊤ := by
  classical
  have he : kernelPrice μ t (cutSite L pr.m W.y₁ - cutSite L 0 W.y₀) =
      (pr.m : ℝ) * L * dualSlopeCost μ (deriv (slopeCost μ) t) +
        deriv (slopeCost μ) t * ((W.y₁ : ℝ) - W.y₀) := by
    simp only [kernelPrice, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    ring
  by_cases h : W.y₀ ∈ pr.grp J
  · simp only [fullValue, arrival, kernelCost, ite_eq_left h, he, ← EReal.coe_add]
    congr 1
    ring
  · simp only [fullValue, arrival, ite_eq_right h, EReal.top_add_coe]

private theorem attain_levelMin_le_fullValue {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (hm : 1 ≤ pr.m) (W : FullWalk L pr.m) :
    levelMin μ t L pr J ω ≤ fullValue μ t L pr J ω W := by
  classical
  rw [attain_fullValue_eq]
  by_cases h : W.y₀ ∈ pr.grp J
  · rw [ite_eq_left h]
    refine (iInf_le _ W.y₀).trans ?_
    rw [attain_continuation_eq hL μ t pr ω (show 0 < pr.m by omega) W.y₀]
    simp only [arrival, ite_eq_left h, Nat.cast_zero, Nat.sub_zero]
    have htime := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (layeredTime_le_walkCost ω W.layered)
    have hle := (iInf_le (fun w : ℤ => (layeredTime L 0 pr.m ω W.y₀ w : EReal) +
        ((-(pr.q * ((w : ℝ) - W.y₀)) : ℝ) : EReal)) W.y₁).trans
      (add_le_add_left htime _)
    have hbound := add_le_add_right (add_le_add_left hle
      ((-((pr.q - deriv (slopeCost μ) t) * W.y₀) -
        pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))
      ((pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ : ℝ) : EReal)
    refine hbound.trans_eq ?_
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  · rw [ite_eq_right h]
    exact le_top

private theorem attain_fullValue_exists_path {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (hm : 1 ≤ pr.m) (hJ : (pr.grp J).Nonempty)
    (hprof : ∀ y : ℤ, ∃ w : ℤ,
      layeredProfile L pr.m pr.q (primaryField ω) y =
        (layeredTime L 0 pr.m (primaryField ω) y w : EReal) +
          ((-(pr.q * ((w : ℝ) - y)) : ℝ) : EReal) ∧
      layeredTime L 0 pr.m (primaryField ω) y w ≠ ⊤)
    (hfin : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v |
        q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite) :
    ∃ W : FullWalk L pr.m, W.walk.IsPath ∧
      fullValue μ t L pr J (primaryField ω) W = levelMin μ t L pr J (primaryField ω) := by
  classical
  let G := fun y => (layeredProfile L pr.m pr.q (primaryField ω) y).toReal
  have hreal (z : ℤ) : ∃ r : ℝ, layeredProfile L pr.m pr.q (primaryField ω) z = (r : EReal) := by
    obtain ⟨w, hw, htop⟩ := hprof z
    rw [hw, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_add]
    exact ⟨_, rfl⟩
  obtain ⟨y, hy, hmin⟩ := exists_eq_groupMin hJ (pr.price J) G
  obtain ⟨w, hw, htop⟩ := hprof y
  obtain ⟨p, hp, hpath, hcost⟩ := attain_layeredTime_exists_path ω hfin htop
  let W : FullWalk L pr.m := ⟨y, w, p, hp⟩
  refine ⟨W, hpath, ?_⟩
  have hG : G y = (walkCost (primaryField ω) p : ℝ) - pr.q * ((w : ℝ) - y) := by
    simp only [G, hw, hcost, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add,
      EReal.toReal_coe, sub_eq_add_neg]
  rw [attain_levelMin_groupValue hL μ t pr (primaryField ω) hm hreal J hJ, attain_fullValue_eq]
  simp only [W, ite_eq_left hy, groupValue, sub_zero]
  change _ = ((groupMin (pr.grp J) (pr.price J) G -
    pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)
  rw [hmin, hG]
  congr 1
  ring

-- Induction on the length bound as in Found/Sample/Attainment.
private theorem attain_finite_walk_length_le (n : ℕ) (u : Vertex 1) :
    {q : Σ v, (latticeGraph 1).Walk u v | q.2.length ≤ n}.Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton (⟨u, Walk.nil⟩ :
      Σ v, (latticeGraph 1).Walk u v)).subset
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Set.mem_singleton _
    | cons h q => exact (Nat.not_succ_le_zero _ hp).elim
  | succ n ih =>
    let prepend (a : (latticeGraph 1).neighborSet u)
        (q : Σ v, (latticeGraph 1).Walk a.val v) : Σ v, (latticeGraph 1).Walk u v :=
      ⟨q.1, q.2.cons a.property⟩
    have hfinite : (⋃ a : (latticeGraph 1).neighborSet u,
        prepend a '' {q : Σ v, (latticeGraph 1).Walk a.val v | q.2.length ≤ n}).Finite :=
      Set.finite_iUnion (fun a => (ih a.val).image (prepend a))
    refine ((Set.finite_singleton ⟨u, Walk.nil⟩).union hfinite).subset ?_
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ x _ h q =>
      exact Or.inr (mem_iUnion.mpr ⟨⟨x, h⟩, ⟨⟨_, q⟩, Nat.le_of_succ_le_succ hp, rfl⟩⟩)

private theorem attain_length_le_walkCost (σ : Config 1) (hσ : ∀ e, 1 ≤ σ e)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : (p.length : ℝ≥0) ≤ walkCost σ p := by
  induction p with
  | nil => simp only [Walk.length_nil, Nat.cast_zero, walkCost, Walk.darts_nil,
      List.map_nil, List.sum_nil, le_refl]
  | cons h p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, walkCost_cons, add_comm]
    exact add_le_add (hσ ⟨_, h⟩) ih

private theorem attain_sum_lt_of_sublist_of_length_lt {a b : List ℝ≥0}
    (hs : a.Sublist b) (hpos : ∀ x ∈ b, 0 < x) (hlen : a.length < b.length) :
    a.sum < b.sum := by
  induction hs with
  | slnil => exact (Nat.lt_irrefl _ hlen).elim
  | cons x hs _ =>
    rw [List.sum_cons]
    exact (hs.sum_le_sum fun _ _ => zero_le).trans_lt
      (lt_add_of_pos_left _ (hpos _ List.mem_cons_self))
  | cons_cons x hs ih =>
    rw [List.sum_cons, List.sum_cons]
    exact add_lt_add_right (ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      (Nat.lt_of_succ_lt_succ hlen)) _

private theorem attain_walkCost_bypass_lt (σ : Config 1) (hσ : ∀ e, 1 ≤ σ e)
    {u v : Vertex 1} {p : (latticeGraph 1).Walk u v} (hp : ¬ p.IsPath) :
    walkCost σ p.bypass < walkCost σ p := by
  have hlen : p.bypass.length < p.length :=
    lt_of_not_ge (fun h => hp (Walk.bypass_eq_self_iff_isPath.mp
      ((Walk.length_le_bypass_length_iff p).mp h)))
  unfold walkCost
  refine attain_sum_lt_of_sublist_of_length_lt (p.darts_bypass_sublist_darts.map _) ?_ ?_
  · intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    exact zero_lt_one.trans_le (hσ ⟨d.edge, d.edge_mem⟩)
  · simpa only [List.length_map, Walk.length_darts] using hlen

private theorem attain_ae_secondary_ge_one (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ∀ᵐ ω ∂sampleLaw F, ∀ e, 1 ≤ secondaryField ω e := by
  refine (measurePreserving_secondaryField F).quasiMeasurePreserving.ae
    (p := fun σ => ∀ e, (1 : ℝ≥0) ≤ σ e) ?_
  rw [ae_all_iff]
  intro e
  have he : MeasurePreserving (fun σ : Config 1 => σ e) secondaryFieldLaw secondaryLaw :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  exact he.quasiMeasurePreserving.ae (ae_secondaryLaw_mem_Icc.mono fun _ h => h.1)

private theorem attain_exists_isLexOptimal {L : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample)
    (hlevel : levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (hσ : ∀ e, 1 ≤ secondaryField ω e) (W₀ : FullWalk L pr.m)
    (hW₀ : fullValue μ t L pr J (primaryField ω) W₀ = levelMin μ t L pr J (primaryField ω)) :
    ∃ W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W := by
  classical
  let M := walkCost (secondaryField ω) W₀.walk
  let S := {W : FullWalk L pr.m |
    fullValue μ t L pr J (primaryField ω) W = levelMin μ t L pr J (primaryField ω) ∧
      walkCost (secondaryField ω) W.walk ≤ M}
  obtain ⟨n, hn⟩ := exists_nat_gt (M : ℝ)
  -- Index by the start height, since the type of the encoded walk depends on that height.
  let encode (W : FullWalk L pr.m) :
      Σ y : ℤ, Σ v, (latticeGraph 1).Walk (cutSite L 0 y) v :=
    ⟨W.y₀, ⟨cutSite L pr.m W.y₁, W.walk⟩⟩
  have hinj : Function.Injective encode := by
    rintro ⟨y, w, p, hp⟩ ⟨y', w', p', hp'⟩ h
    have hy : y = y' := congrArg Sigma.fst h
    subst y'
    have h' := (Sigma.mk.inj_iff.mp h).2
    have he := (Sigma.mk.inj_iff.mp (eq_of_heq h')).1
    have hw : w = w' := congrArg (fun v : Vertex 1 => v.2 0) he
    subst w'
    have hpq := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h')).2
    cases (show p = p' from hpq)
    rfl
  let embed (y : ℤ) (q : Σ v, (latticeGraph 1).Walk (cutSite L 0 y) v) :
      Σ y : ℤ, Σ v, (latticeGraph 1).Walk (cutSite L 0 y) v := ⟨y, q⟩
  have hfinite : (⋃ y : pr.grp J, embed y.val ''
      {q : Σ v, (latticeGraph 1).Walk (cutSite L 0 y.val) v | q.2.length ≤ n}).Finite :=
    Set.finite_iUnion fun y => (attain_finite_walk_length_le n _).image (embed y.val)
  have hs : S.Finite := by
    refine (hfinite.preimage hinj.injOn).subset ?_
    intro W hW
    have hmem : W.y₀ ∈ pr.grp J := by
      by_contra hn
      have hh := hW.1
      rw [attain_fullValue_eq, ite_eq_right hn] at hh
      exact hlevel hh.symm
    refine mem_iUnion.mpr ⟨⟨W.y₀, hmem⟩, ⟨⟨_, W.walk⟩, ?_, rfl⟩⟩
    have hle := (attain_length_le_walkCost _ hσ W.walk).trans hW.2
    exact_mod_cast ((NNReal.coe_le_coe.mpr hle).trans hn.le)
  obtain ⟨W, hW, hmin⟩ := Set.exists_min_image S
    (fun W => walkCost (secondaryField ω) W.walk) hs ⟨W₀, hW₀, le_rfl⟩
  refine ⟨W, hW.1, fun V hV => ?_⟩
  by_cases hv : walkCost (secondaryField ω) V.walk ≤ M
  · exact hmin V ⟨hV, hv⟩
  · exact hW.2.trans (le_of_not_ge hv)

private theorem attain_isPath_of_isLexOptimal {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (hm : 1 ≤ pr.m)
    (hσ : ∀ e, 1 ≤ secondaryField ω e) (W : FullWalk L pr.m)
    (hW : IsLexOptimal μ t L pr J ω W) : W.walk.IsPath := by
  classical
  by_contra hn
  let V : FullWalk L pr.m := ⟨W.y₀, W.y₁, W.walk.bypass, attain_layered_bypass W.layered⟩
  have hV : fullValue μ t L pr J (primaryField ω) V ≤ fullValue μ t L pr J (primaryField ω) W := by
    simp only [attain_fullValue_eq, V]
    split_ifs
    · rw [EReal.coe_le_coe_iff]
      exact sub_le_sub_right (add_le_add_left (sub_le_sub_right
        (NNReal.coe_le_coe.mpr (walkCost_bypass_le _ _)) _) _) _
    · exact le_rfl
  have hv := (hV.trans_eq hW.1).antisymm (attain_levelMin_le_fullValue hL μ t pr J _ hm V)
  exact (not_lt_of_ge (hW.2 V hv)) (attain_walkCost_bypass_lt _ hσ hn)


private theorem attain_start_eq_of_edges {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m)
    (V W : FullWalk L m) (hV : V.walk.IsPath) (hW : W.walk.IsPath)
    (he : V.walk.edges.toFinset = W.walk.edges.toFinset) : V.y₀ = W.y₀ := by
  let u := cutSite L 0 V.y₀
  let u' := cutSite L 0 W.y₀
  have hmL : (0 : ℤ) < (m : ℤ) * L := mul_pos (by omega) (by omega)
  have hne (a b : ℤ) : cutSite L 0 a ≠ cutSite L m b := by
    intro hx
    have hc := congrArg Prod.fst hx
    change 0 * (L : ℤ) = (m : ℤ) * L at hc
    omega
  have hperm := List.perm_of_nodup_nodup_toFinset_eq
    hV.isTrail.edges_nodup hW.isTrail.edges_nodup he
  have hn : ¬ Even (V.walk.edges.countP fun e => u ∈ e) := by
    intro h
    exact ((hV.isTrail.even_countP_edges_iff u).mp h (hne V.y₀ V.y₁)).1 rfl
  have hn' : ¬ Even (W.walk.edges.countP fun e => u ∈ e) := by
    rwa [← hperm.countP_eq]
  have hu : u = u' := by
    by_contra hu
    exact hn' ((hW.isTrail.even_countP_edges_iff u).mpr
      (fun _ => ⟨hu, hne V.y₀ W.y₁⟩))
  exact congrArg (fun z : Vertex 1 => z.2 0) hu

private theorem attain_fullWalk_eq_of_secondary_eq {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m)
    (ω : RSample)
    (hsums : ∀ A B : Finset (Edge 1), A ≠ B →
      ∑ e ∈ A, (secondaryField ω e : ℝ) ≠ ∑ e ∈ B, (secondaryField ω e : ℝ))
    (hties : ∀ (u v v' : Vertex 1) (p : (latticeGraph 1).Walk u v)
      (q : (latticeGraph 1).Walk u v'), p.IsPath → q.IsPath →
      (⟨v, p⟩ : Σ w, (latticeGraph 1).Walk u w) ≠ ⟨v', q⟩ →
      walkCost (secondaryField ω) p ≠ walkCost (secondaryField ω) q)
    (V W : FullWalk L m) (hV : V.walk.IsPath) (hW : W.walk.IsPath)
    (hc : walkCost (secondaryField ω) V.walk = walkCost (secondaryField ω) W.walk) : V = W := by
  classical
  let A := (V.walk.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset
  let B := (W.walk.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset
  have hAB : A = B := by
    by_contra hne
    apply hsums A B hne
    rw [walkCost_eq_sum_of_isPath _ hV, walkCost_eq_sum_of_isPath _ hW] at hc
    exact_mod_cast hc
  have he : V.walk.edges.toFinset = W.walk.edges.toFinset := by
    have he := congrArg (Finset.image (Subtype.val : Edge 1 → _)) hAB
    simpa only [A, B, List.toFinset, Finset.image_toFinset, Multiset.map_coe, List.map_map,
      Function.comp_def, Walk.edges] using he
  have hy := attain_start_eq_of_edges hL hm V W hV hW he
  obtain ⟨y, w, p, hp⟩ := V
  obtain ⟨y', w', p', hp'⟩ := W
  change y = y' at hy
  subst y'
  have hend : (⟨cutSite L m w, p⟩ : Σ z, (latticeGraph 1).Walk (cutSite L 0 y) z) =
      ⟨cutSite L m w', p'⟩ := by
    by_contra hne
    exact hties _ _ _ p p' hV hW hne hc
  have hw : w = w' := congrArg (fun z : Vertex 1 => z.2 0) (Sigma.mk.inj_iff.mp hend).1
  subst w'
  have hpq : p = p' := eq_of_heq (Sigma.mk.inj_iff.mp hend).2
  subst p'
  rfl

/-- Almost sure attainment and uniqueness of the lexicographic optimizers, given h:layer. -/
theorem ae_existsUnique_isLexOptimal_of_inputs
    (h_layeredProfile_attain_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤ := by
  obtain ⟨k₀, h⟩ := h_layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  refine ⟨max 2 k₀, fun k hk t ht x hx pr hq hm hgrp => ?_⟩
  have hk₂ : 2 ≤ k := (le_max_left 2 k₀).trans hk
  have hL : 2 ≤ k ^ 19 := hk₂.trans (Nat.le_self_pow (by decide) _)
  have ha := (h k ((le_max_right 2 k₀).trans hk) t ht x hx pr.m hm).1
  rw [← hq] at ha
  have hp := FPPCurvature.measurePreserving_primaryField F hP
  have hprof := hp.quasiMeasurePreserving.ae (ae_all_iff.mpr ha)
  filter_upwards [hprof, ae_finite_isPath_walkCost_le F hU.assumptionW,
    attain_ae_secondary_ge_one F, ae_sum_secondary_injective F,
    ae_walkCost_secondary_ne_of_isPath F] with ω hω hfin hσ hsums hties J
  have hreal (z : ℤ) :
      ∃ r : ℝ, layeredProfile (k ^ 19) pr.m pr.q (primaryField ω) z = (r : EReal) := by
    obtain ⟨w, hw, htop⟩ := hω z
    rw [hw, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_add]
    exact ⟨_, rfl⟩
  have hlevel := attain_levelMin_groupValue hL μ t pr (primaryField ω) hm hreal J (hgrp J)
  have hbot : levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊥ := hlevel ▸ EReal.coe_ne_bot _
  have htop : levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊤ := hlevel ▸ EReal.coe_ne_top _
  obtain ⟨W₀, _, hW₀⟩ := attain_fullValue_exists_path hL μ t pr J ω hm (hgrp J) hω hfin
  obtain ⟨W, hW⟩ := attain_exists_isLexOptimal μ t pr J ω htop hσ W₀ hW₀
  refine ⟨⟨W, hW, fun V hV => ?_⟩, hbot, htop⟩
  exact attain_fullWalk_eq_of_secondary_eq hL hm ω hsums hties V W
    (attain_isPath_of_isLexOptimal hL μ t pr J ω hm hσ V hV)
    (attain_isPath_of_isLexOptimal hL μ t pr J ω hm hσ W hW)
    ((hV.2 W hW.1).antisymm (hW.2 V hV.1))

end FPPCurvature
