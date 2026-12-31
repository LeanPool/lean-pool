/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGridMixture
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryBridgeComparison
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopCellModulusCore
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryWallConfinement
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
import Mathlib.Analysis.PSeries

/-! Summable oscillations of the top Airy rows on the DOV mesh. -/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeGridMixture
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

open DVAiryTopCellModulusCore

noncomputable section

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

private theorem measureReal_exists_le {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ : Measure E) (p : ι → E → Prop) (b : ℝ)
    (h : ∀ j, μ.real {z | p j z} ≤ b) :
    μ.real {z | ∃ j, p j z} ≤ (Fintype.card ι : ℝ) * b := by
  rw [Set.ofPred_exists]
  exact (measureReal_iUnion_fintype_le _).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j))

private theorem log_pow_eventually_le (D : ℝ) (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ K : ℝ in atTop, D * Real.log K ^ p ≤ K ^ a := by
  have h := ((isLittleO_log_rpow_rpow_atTop (p : ℝ) ha).const_mul_left D).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with K hK h1
  rw [Real.rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hK
  exact (le_abs_self _).trans hK

private theorem log_scale_eventually (x : ℝ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ Real.log K ∧
      Real.sqrt (K ^ (-(6 : ℝ) / 7) *
        (1 + Real.log (2 * max 1 x / K ^ (-(6 : ℝ) / 7)))) ≤
        K ^ (-(3 : ℝ) / 7) * Real.log K := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (1 + Real.log (2 * max 1 x))),
    eventually_gt_atTop (1 : ℝ)] with K hq hk
  have hq2 := (le_max_left _ _).trans hq
  refine ⟨hq2, ?_⟩
  rw [Real.sqrt_mul (Real.rpow_nonneg (by linarith) _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by linarith), show -(6 : ℝ) / 7 * (1 / 2) = -(3 : ℝ) / 7 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by linarith)]
  nlinarith [le_trans (le_max_right 2 _) hq, mul_nonneg (show 0 ≤ Real.log K by linarith)
    (show 0 ≤ Real.log K - 2 by linarith)]

-- Use the rank of the row for rigidity, but permit more rows in the
-- comparison when that rank is too small for the auxiliary mesh.
private theorem auxiliary_rank (k i : ℕ) (hi : i < k) (hk : 1 ≤ (k : ℝ))
    (hcut : (k : ℝ) ^ ((1 : ℝ) / 3) + 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 2)) :
    let j := max (i + 1) ⌈(k : ℝ) ^ ((1 : ℝ) / 3)⌉₊
    i < j ∧ j ≤ k ∧ (k : ℝ) ^ ((1 : ℝ) / 3) ≤ j ∧
      (j : ℝ) ^ ((5 : ℝ) / 7) * (i + 1 : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (k : ℝ) ^ ((8 : ℝ) / 21) := by
  intro j
  have hcut' : (⌈(k : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans hcut
  have hcutle : ⌈(k : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ≤ k := by
    exact_mod_cast hcut'.trans (Real.rpow_le_self_of_one_le hk (show (1 : ℝ) / 2 ≤ 1 by norm_num))
  refine ⟨lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
    max_le (by omega) hcutle, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _), ?_⟩
  rcases le_total ⌈(k : ℝ) ^ ((1 : ℝ) / 3)⌉₊ (i + 1) with h | h
  · rw [show j = i + 1 from max_eq_left h, Nat.cast_succ, ← Real.rpow_add (by positivity)]
    rw [show (5 : ℝ) / 7 + -(1 : ℝ) / 3 = 8 / 21 by norm_num]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hi) (by norm_num)
  · rw [show j = ⌈(k : ℝ) ^ ((1 : ℝ) / 3)⌉₊ from max_eq_right h]
    calc
      _ ≤ ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ ((5 : ℝ) / 7) * 1 :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) hcut' (by norm_num))
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])
            (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_one, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)


-- Auxiliary meshes with exponent 5/7 suffice when the requested increments
-- have length at most K^(-6/7). Use a fixed component cap in (47).
private theorem auxiliary_budgets (x C c d : ℝ) (hx : 0 < x) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ J : ℝ in atTop, 3 ≤ J ∧
      c * Real.log (Real.log J) / Real.log J < (1 : ℝ) / 21 ∧
      let l := ⌈x * J ^ ((5 : ℝ) / 7)⌉₊
      let ε := (2 : ℝ) ^ ((1 : ℝ) / 3) * J ^ (-((1 : ℝ) / 84))
      0 < l ∧ (l : ℝ) ≤ (x + 1) * J ^ ((5 : ℝ) / 7) ∧ ε ≤ 1 ∧
        (l : ℝ) * Real.exp (-d * (1 / 21) * J ^ ((1 : ℝ) / 252)) ≤ J ^ (-(15 : ℝ)) ∧
        (l : ℝ) * (2 * J) * (C * 6048 * Real.log (2 * J / ε)) ^ 6048 * ε ^ 3024 ≤
          J ^ (-(15 : ℝ)) := by
  have ho : (fun J : ℝ => Real.log (Real.log J)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hsmall := ((ho.const_mul_left c).bound (show 0 < (1 : ℝ) / 42 by norm_num))
  have hoTV := (isLittleO_exp_neg_mul_rpow_atTop (a := d / 21) (by positivity) (-4032)).comp_tendsto
    (tendsto_rpow_atTop (show 0 < (1 : ℝ) / 252 by norm_num))
  have htv := (hoTV.const_mul_left (x + 1)).bound (show (0 : ℝ) < 1 by norm_num)
  let D := (x + 1) * 2 * (C * 6048 * 3) ^ 6048 * (2 : ℝ) ^ 3024
  filter_upwards [eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall, htv, log_pow_eventually_le D 6048 (a := 1) (by norm_num),
    log_pow_eventually_le 2 0 (a := 1 / 84) (by norm_num)] with J hJ hlog hc' ht hcpt hε
  have hj : 0 < J := by linarith
  have hj1 : 1 ≤ J := by linarith
  have hlog0 : 0 < Real.log J := by linarith
  let l := ⌈x * J ^ ((5 : ℝ) / 7)⌉₊
  let ε := (2 : ℝ) ^ ((1 : ℝ) / 3) * J ^ (-((1 : ℝ) / 84))
  have hl : (l : ℝ) ≤ (x + 1) * J ^ ((5 : ℝ) / 7) := by
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans
      (by rw [add_mul, one_mul]; gcongr; exact Real.one_le_rpow hj1 (by norm_num))
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hε' : ε ≤ 1 := by
    dsimp [ε]
    rw [Real.rpow_neg hj.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    simpa only [pow_zero, mul_one] using h2.trans (by simpa using hε)
  refine ⟨hJ, (div_lt_iff₀ hlog0).2 ?_, Nat.ceil_pos.2 (by positivity), hl, hε', ?_, ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog0] at hc'
    linarith [le_abs_self (c * Real.log (Real.log J))]
  · change ‖(x + 1) * Real.exp (-(d / 21) * J ^ ((1:ℝ)/252))‖ ≤
      1 * ‖(J ^ ((1:ℝ)/252)) ^ (-(4032:ℝ))‖ at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), one_mul, ← Real.rpow_mul hj.le] at ht
    have htl : (x + 1) * Real.exp (-d * (1 / 21) * J ^ ((1 : ℝ) / 252)) ≤
        J ^ (-(16 : ℝ)) := by simpa only [show -(d/21) = -d*(1/21) by ring,
          show (1:ℝ)/252*(-4032) = -16 by norm_num] using ht
    calc
      _ ≤ ((x+1) * J^((5:ℝ)/7)) * Real.exp (-d*(1/21)*J^((1:ℝ)/252)) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = ((x+1) * Real.exp (-d*(1/21)*J^((1:ℝ)/252))) * J^((5:ℝ)/7) := mul_right_comm _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_right htl (by positivity)).trans (by
        rw [← Real.rpow_add hj]; exact Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num))
  · let m : ℕ := 6048
    let p : ℕ := 3024
    change (l:ℝ) * (2*J) * (C * (m:ℝ) * Real.log (2*J/ε)) ^ m * ε ^ p ≤ _
    have hpow := show -((1:ℝ)/84)*(p:ℝ) = -36 by norm_num [p]
    have hlogε : Real.log (2 * J / ε) ≤ 3 * Real.log J := by
      dsimp [ε]
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hj.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_rpow hj]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    have hlogε0 : 0 ≤ Real.log (2 * J / ε) := Real.log_nonneg
      ((le_div_iff₀ (by dsimp [ε]; positivity)).2 (by linarith))
    have hp : ε ^ p ≤ (2 : ℝ)^p * J ^ (-(36 : ℝ)) := by
      dsimp [ε]
      rw [mul_pow, ← Real.rpow_natCast (J ^ (-((1:ℝ)/84))) p, ← Real.rpow_mul hj.le,
        hpow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
    calc
      _ ≤ ((x+1) * J^((5:ℝ)/7)) * (2 * J) *
          (C * (m:ℝ) * (3 * Real.log J)) ^ m * (2^p * J^(-(36:ℝ))) := by
        have h₁ := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * J by positivity)
        have h₂ := pow_le_pow_left₀ (show 0 ≤ C * (m:ℝ) * Real.log (2 * J / ε) by positivity)
          (mul_le_mul_of_nonneg_left hlogε (show 0 ≤ C * (m:ℝ) by positivity)) m
        exact mul_le_mul (mul_le_mul h₁ h₂ (pow_nonneg (mul_nonneg (by positivity) hlogε0) _) (by
          positivity)) hp
          (pow_nonneg (by dsimp [ε]; positivity) _) (by positivity)
      _ = (D * Real.log J ^ m) * (J ^ ((5 : ℝ)/7) * J * J^(-(36:ℝ))) := by
        change _ = (((x+1) * 2 * (C*(m:ℝ)*3)^m * (2:ℝ)^p) * Real.log J^m) * _
        rw [show C * (m:ℝ) * (3 * Real.log J) = (C * (m:ℝ) * 3) * Real.log J by ring, mul_pow]
        generalize (C * (m:ℝ) * 3)^m = c₁
        generalize (Real.log J)^m = c₂
        generalize (2:ℝ)^p = c₃
        ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hcpt (by positivity)).trans ?_
        conv_lhs => enter [2,1,2]; rw [← Real.rpow_one J]
        rw [← Real.rpow_add hj, ← Real.rpow_add hj, ← Real.rpow_add hj]
        exact Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num)

local macro "BridgeComparison" : term =>
  `(∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (hk : 3 ≤ k) (γ : ℝ),
        c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
        t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ →
        let μ := P.toMeasure
        let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
        ∃ hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ,
          let B := gridMixture k ℓ t ht hℓ δ μ hlegal
          let _ : IsProbabilityMeasure B := gridMixture_isProbability k ℓ t ht hℓ δ μ hlegal
          let projectTop := fun (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) (i : Fin k) =>
            f ⟨i.val, by omega⟩
          let A := μ.map (fun (L : LineEnsemble) (i : Fin k) => (L i.val).restrict (Icc 0 t))
          (((B.map projectTop).toSignedMeasure - A.toSignedMeasure).totalVariation univ) / 2 ≤
            ENNReal.ofReal ((ℓ : ℝ) * Real.exp (-d * γ * (k : ℝ) ^ (γ / 12))))


local macro "RectangularLimit(" P:term ")" : term =>
  `(∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
    ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (($P : ProbabilityMeasure LineEnsemble).map (fun f (i : Fin (k * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1)))))

private theorem node_deviation_bound : ∃ β D : ℝ, 0 < β ∧ 0 < D ∧
    ∀ (P : ProbabilityMeasure LineEnsemble) (_ : RectangularLimit(P))
      {j l : ℕ} (x : ℝ) (i : Fin (2*j)) (b : ℝ),
      β * Real.log ((i.val:ℝ) + 1 + 1) < b →
      ((P : Measure LineEnsemble).map (observations (2*j) l x)).real
        {z | ∃ r, b * ((i.val:ℝ)+1)^(-(1:ℝ)/3) <
          |z i r + meshTime x l r ^ 2 +
            (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * ((i.val : ℝ) + 1) ^ ((2 : ℝ) / 3)|} ≤
        (l+1 : ℝ)*D*Real.exp (-b/5) := by
  obtain ⟨β,D,hβ,hD,hrank⟩ := dv_airy_actual_path_rank_tail
  refine ⟨β,D,hβ,hD,?_⟩
  intro P hrect j l x i b hb
  let ρ : ℕ+ := ⟨i.val+1,Nat.succ_pos _⟩
  have hi : (ρ.val:ℝ) = (i.val:ℝ)+1 := Nat.cast_succ _
  have hρ : ρ.val - 1 = i.val := Nat.add_sub_cancel _ _
  have h := measureReal_exists_le ((P : Measure LineEnsemble).map (observations (2*j) l x))
    (fun r : Fin (l+1) => fun z => b * ((i.val:ℝ)+1)^(-(1:ℝ)/3) <
      |z i r + meshTime x l r ^ 2 +
            (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * ((i.val : ℝ) + 1) ^ ((2 : ℝ) / 3)|)
    (D*Real.exp (-b/5))
  simpa only [Fintype.card_fin, Nat.cast_succ, mul_assoc] using h (fun r => by
    rw [map_measureReal_apply (measurable_observations _ _ _) (by
      exact measurableSet_lt measurable_const ((((measurable_pi_apply r).comp
        (measurable_pi_apply i)).add_const _).add_const _).abs)]
    have hr := hrank P hrect (meshTime x l r) ρ b (by rwa [hi])
    rw [hi, hρ] at hr
    refine (measureReal_mono (s₂ := {L : LineEnsemble |
      b * ((i.val:ℝ)+1)^(-(1:ℝ)/3) ≤
      |L i.val (meshTime x l r) + meshTime x l r ^ 2 +
        (3*Real.pi/2)^((2:ℝ)/3) * ((i.val:ℝ)+1)^((2:ℝ)/3)|})
      (fun L hL => ?_) (measure_ne_top _ _)).trans hr
    exact le_of_lt (show _ < |L i.val (meshTime x l r) + meshTime x l r ^ 2 +
      (3*Real.pi/2)^((2:ℝ)/3) * ((i.val:ℝ)+1)^((2:ℝ)/3)| from hL))

-- The chord slope in (79) is multiplied by the DOV cell width.
private theorem auxiliary_increment_budget {K x b y J rank : ℝ} {l : ℕ}
    (hx : 0 < x) (hkn : 1 ≤ K) (hl : 0 < l) (hb : 0 < b) (hy : 2 ≤ y)
    (hr : 0 < rank)
    (hlup : (l : ℝ) ≤ (x + 1) * J ^ ((5 : ℝ) / 7))
    (hℓk : (l : ℝ) ≤ (x + 1) * K ^ ((5 : ℝ) / 7))
    (hslope : J ^ ((5 : ℝ) / 7) * rank ^ (-(1 : ℝ) / 3) ≤ K ^ ((8 : ℝ) / 21))
    (hlogpow : (2 * b * (x + 1) / x + 2 * x) * y ≤ K ^ ((1 : ℝ) / 21))
    (hmeshpow : 2 * (x + 1) / x ≤ K ^ ((1 : ℝ) / 7)) :
    let H := K^(-(6:ℝ)/7)
    let V := K^(-(3:ℝ)/7)
    H < x/l ∧ (2*(b*y*rank^(-(1:ℝ)/3))/(x/l)+2*x)*H ≤ V := by
  intro H V
  have hkpos : 0 < K := by linarith
  let a := b*y*rank^(-(1:ℝ)/3)
  let S := 2*a/(x/l)+2*x
  let A₀ := 2*b*(x+1)/x+2*x
  have hy0 : 0 < y := by linarith
  have hshort : H < x/l := by
    apply (lt_div_iff₀ (by exact_mod_cast hl)).2
    refine (mul_le_mul_of_nonneg_left hℓk (by positivity)).trans_lt ?_
    dsimp [H]
    rw [mul_left_comm, ← Real.rpow_add hkpos, show -(6:ℝ)/7+5/7 = -((1:ℝ)/7) by norm_num,
      Real.rpow_neg hkpos.le, ← div_eq_mul_inv]
    have hp : x+1 ≤ x/2 * K^((1:ℝ)/7) := by
      have := mul_le_mul_of_nonneg_left (hmeshpow)
        (show 0 ≤ x/2 by positivity)
      rwa [show x/2*(2*(x+1)/x) = x+1 by field_simp] at this
    exact ((div_le_iff₀ (by positivity)).2 hp).trans_lt (by linarith)
  have hS : S * H ≤ V := by
    have hs := mul_le_mul_of_nonneg_right hlup (show 0 ≤ rank^(-(1:ℝ)/3) by positivity)
    have hs' : (l:ℝ)*rank^(-(1:ℝ)/3) ≤ (x+1)*K^((8:ℝ)/21) :=
      hs.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hslope (by positivity))
    have hlevel : S ≤ (A₀*y)*K^((8:ℝ)/21) := by
      have hl0 : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
      have h₁ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2*b*y/x by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hkn (show 0 ≤ (8:ℝ)/21 by norm_num))
        (show 0 ≤ 2*x*y by positivity)
      have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ y by linarith) (show 0 ≤ 2*x by positivity)
      calc
        _ = (2*b*y/x)*((l:ℝ)*rank^(-(1:ℝ)/3)) + 2*x := by
          dsimp [S,a]
          field_simp
        _ ≤ (2*b*y/x)*((x+1)*K^((8:ℝ)/21)) + (2*x*y)*K^((8:ℝ)/21) :=
          add_le_add h₁ ((by simpa only [mul_one] using h₃ : 2*x ≤ 2*x*y).trans
            (by simpa only [mul_one] using h₂))
        _ = _ := by dsimp only [A₀]; ring
    refine (mul_le_mul_of_nonneg_right hlevel (by positivity)).trans ?_
    dsimp [H,V]
    rw [mul_assoc, ← Real.rpow_add hkpos]
    refine (mul_le_mul_of_nonneg_right hlogpow (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hkpos]; norm_num
  exact ⟨hshort,hS⟩

private theorem eventual_short_bound (hComparison : BridgeComparison)
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x) :
    let k (n : ℕ) := n + 2
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ i : Fin (k n),
      let K := (k n : ℝ)
      P.toMeasure.real (restrictedRow x i.val ⁻¹' shortBad (K ^ (-(6 : ℝ)/7))
        (K ^ (-(3 : ℝ)/7) * Real.log K^4)) ≤ D * K ^ (-(5 : ℝ)) := by
  classical
  intro k
  let μ := P.toMeasure
  obtain ⟨c,d,_,hd,hTV⟩ := hComparison
  obtain ⟨cc,dd,hcc,hdd,hcomp⟩ := comparison_short_tail
  obtain ⟨C,hC,hcomponent⟩ := airy_component_tail
  obtain ⟨β,D,hβ,hD,hrank⟩ := node_deviation_bound
  obtain ⟨P',hP',_,hrect⟩ := rescaledMelon_actual_ordered_padded_path_limit paddedLaw
    (fun _ => ProbabilityMeasure.toMeasure_map _)
  have heq : P' = P := tendsto_nhds_unique hP' hP
  subst P'
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (auxiliary_budgets x C c d hx hC hd)
  let b := 2 * β + 30
  let A₀ := 2 * b * (x+1) / x + 2*x
  let D₀ := (x+2)*D + (x+1) + 3
  let K (n : ℕ) : ℝ := k n
  let H (n : ℕ) := K n ^ (-(6 : ℝ)/7)
  let V (n : ℕ) := K n ^ (-(3 : ℝ)/7)
  have hK : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 2)
  have hlog := Real.tendsto_log_atTop.comp hK
  refine ⟨D₀, ?_⟩
  filter_upwards [hK.eventually (log_scale_eventually x),
    hK.eventually (log_pow_eventually_le A₀ 1 (a := 1/21) (by norm_num)),
    hK.eventually (log_pow_eventually_le (2*(x+1)/x) 0 (a := 1/7) (by norm_num)),
    hlog.eventually_ge_atTop ((cc*6048+6)/dd + 1),
    ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/3)).comp hK).eventually_ge_atTop J₀,
    ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/6)).comp hK).eventually_ge_atTop 2]
    with n ⟨hy,hw⟩ hlogpow hmeshpow hM hJcut hcut
  let y := Real.log (K n)
  change 2 ≤ y at hy
  have hk2 : (2 : ℝ) ≤ K n := by dsimp [K,k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hkn : (1 : ℝ) ≤ K n := by linarith only [hk2]
  have hkpos : 0 < K n := by linarith
  have hhalf : K n ^ ((1 : ℝ)/3) + 1 ≤ K n ^ ((1 : ℝ)/2) := by
    have h₁ := Real.one_le_rpow hkn (show 0 ≤ (1:ℝ)/3 by norm_num)
    change 2 ≤ K n ^ ((1:ℝ)/6) at hcut
    have h₂ := mul_le_mul_of_nonneg_left hcut (show 0 ≤ K n ^ ((1 : ℝ)/3) by positivity)
    rw [← Real.rpow_add hkpos] at h₂
    norm_num at h₂
    linarith
  intro i
  -- Use enough comparison rows even when the tested row is near the top.
  let j := max (i.val + 1) ⌈K n ^ ((1:ℝ)/3)⌉₊
  obtain ⟨hij,hjk,hjlo,hslope⟩ := auxiliary_rank (k n) i.val i.isLt hkn hhalf
  obtain ⟨hj3,hγ,hl,hlup,hε,htv,hcp⟩ := hJ₀ (j : ℝ) (hJcut.trans hjlo)
  let l := ⌈x * (j:ℝ)^((5:ℝ)/7)⌉₊
  let δ := (j:ℝ)^(-(29:ℝ)/84)
  let ε := (2:ℝ)^((1:ℝ)/3) * (j:ℝ)^(-((1:ℝ)/84))
  let ρ : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
  let I : Fin j := ⟨i.val,hij⟩
  let a := b * y * (ρ.val : ℝ)^(-(1:ℝ)/3)
  let q := (3 * Real.pi / 2)^((2:ℝ)/3) * (ρ.val : ℝ)^((2:ℝ)/3)
  let err := (l:ℝ)*Real.exp (-d * (1/21) * (j:ℝ)^((1:ℝ)/252))
  let S := 2*a/(x/l)+2*x
  have hjpos : (0:ℝ) < j := by linarith
  have hjK : (j:ℝ) ≤ K n := by
    change (j:ℝ) ≤ (k n:ℝ)
    exact_mod_cast (show j ≤ k n from hjk)
  have hℓk : (l:ℝ) ≤ (x+1)*K n^((5:ℝ)/7) := hlup.trans (by gcongr)
  have hℓk' : (l:ℝ) ≤ (x+1)*K n := hℓk.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hkn (by norm_num)) (by positivity))
  have hpow : (j:ℝ)^(-(15:ℝ)) ≤ K n^(-(5:ℝ)) := by
    rw [show -(5:ℝ) = (1/3)*(-15) by norm_num, Real.rpow_mul hkpos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hjlo (by norm_num)
  have hδ : δ = ε * ((2*j:ℕ):ℝ)^(-(1:ℝ)/3) := by
    dsimp [δ, ε]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hjpos.le]
    rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add hjpos]
    norm_num
  have hbudget := auxiliary_increment_budget hx hkn hl (show 0 < b by positivity) hy
    (show 0 < (ρ.val:ℝ) by positivity) hlup hℓk
    (by simpa [j, K, ρ] using hslope) (by simpa only [pow_one] using hlogpow)
    (by simpa only [pow_zero, mul_one] using hmeshpow)
  have hshort : H n < x/l := hbudget.1
  have hS : S * H n ≤ V n := hbudget.2
  have hγmesh : x*(j:ℝ)^((2:ℝ)/3+1/21) ≤ (l:ℝ) := by
    rw [show (2:ℝ)/3+1/21 = 5/7 by norm_num]; exact Nat.le_ceil _
  obtain ⟨hlegal,ht⟩ := hTV P hP j l x hx hl (by exact_mod_cast hj3) (1/21) hγ (by norm_num) hγmesh
  have h := hcomp P (m := 6048) (δ := δ) (H := H n) (W := V n*y) (R := y)
    (A := a) (q := q) (b := err) hx hl I (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hkn (by norm_num)) hshort (by linarith)
    (by positivity) (by positivity) hw hlegal (by
      simpa only [δ, restrictedRow, err, show -(1:ℝ)/3-(1/21)/4= -(29:ℝ)/84 by norm_num,
        show (1:ℝ)/21/12=1/252 by norm_num] using ht)
  -- Sum the rank rigidity bound over the auxiliary grid as in DV (78).
  have hnode : (μ.map (observations (2*j) l x)).real
      {z | ∃ r, a < |z (⟨i.val, by omega⟩ : Fin (2 * j)) r + meshTime x l r ^ 2 + q|} ≤
      (x+2)*D*K n^(-(5:ℝ)) := by
    have hν : β*Real.log ((i.val:ℝ)+1+1) < b*y := by
      have hρ : (i.val:ℝ)+1 ≤ K n := by
        rw [← Nat.cast_succ]
        change ((i.val+1:ℕ):ℝ) ≤ (k n:ℝ)
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hlogρ := Real.log_le_log (by positivity : 0 < (i.val:ℝ)+1+1)
        (show (i.val:ℝ)+1+1 ≤ K n^2 by nlinarith only [hρ,hk2, sq_nonneg (K n-2)])
      rw [Real.log_pow] at hlogρ
      have hβ' := mul_le_mul_of_nonneg_left hlogρ hβ.le
      change β * Real.log ((i.val:ℝ)+1+1) ≤ β*(2*y) at hβ'
      exact hβ'.trans_lt (by dsimp only [b]; nlinarith only [hy])
    have hb := hrank P hrect (j:=j) (l:=l) x ⟨i.val,by omega⟩ (b*y) hν
    have he : Real.exp (-(b*y)/5) ≤ K n^(-(6:ℝ)) := by
      rw [Real.rpow_def_of_pos hkpos]
      apply Real.exp_le_exp.mpr
      change -(b*y)/5 ≤ y * (-(6:ℝ))
      dsimp only [b]
      nlinarith only [mul_nonneg hβ.le (show 0 ≤ y by linarith only [hy])]
    have hl' : (l+1:ℝ) ≤ (x+2)*K n := by nlinarith only [hℓk',hkn]
    have hb' : (μ.map (observations (2*j) l x)).real
        {z | ∃ r, a < |z (⟨i.val, by omega⟩ : Fin (2 * j)) r + meshTime x l r ^ 2 + q|} ≤
        (l+1:ℝ)*D*Real.exp (-(b*y)/5) := by
      have hcast : (ρ.val:ℝ) = (i.val:ℝ)+1 := Nat.cast_succ _
      simpa only [a,q,hcast] using hb
    refine hb'.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul hl' (mul_le_mul_of_nonneg_left he hD.le)
      (by positivity) (by positivity)).trans_eq ?_
    rw [show (x+2)*K n*(D*K n^(-(6:ℝ))) = (x+2)*D*(K n*K n^(-(6:ℝ))) by ring]
    conv_lhs => enter [2,1]; rw [← Real.rpow_one (K n)]
    rw [← Real.rpow_add hkpos]; norm_num
  -- Retain the large component event, then bound the residual on its complement.
  have hgraph := hcomponent P hrect (2*j) l (by omega) hl x hx ε (by positivity) hε 6048
  rw [← hδ] at hgraph
  have hg : (μ.map (observations (2*j) l x)).real (largeComponent δ 6048) ≤ K n^(-(5:ℝ)) := by
    rw [largeComponent, airy_component_event_grid_law P (2*j) l 6048 x δ]
    exact hgraph.trans ((by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcp : _ ≤ _).trans hpow)
  have hexp : (l:ℝ)*Real.exp (cc*6048-dd*y^2) ≤ (x+1)*K n^(-(5:ℝ)) := by
    have he : Real.exp (cc*6048-dd*y^2) ≤ K n^(-(6:ℝ)) := by
      rw [Real.rpow_def_of_pos hkpos]
      apply Real.exp_le_exp.mpr
      change (cc*6048+6)/dd + 1 ≤ y at hM
      have hh := (div_le_iff₀ hdd).1 (show (cc*6048+6)/dd ≤ y by linarith)
      change cc*6048-dd*y^2 ≤ y*(-6)
      have h₁ := mul_le_mul_of_nonneg_right hh (show 0 ≤ y by linarith only [hy])
      have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ y by linarith only [hy])
        (show 0 ≤ cc*6048 by positivity)
      nlinarith only [h₁,h₂]
    refine (mul_le_mul hℓk' he (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc]
    conv_lhs => enter [2,1]; rw [← Real.rpow_one (K n)]
    rw [← Real.rpow_add hkpos]; norm_num
  have hB : 2*(y*(V n*y)+S*H n) ≤ V n*y^4 := by
    have hy2 : 4 ≤ y^2 := by nlinarith only [hy, sq_nonneg (y-2)]
    have hh : 2*(y^2+1) ≤ y^4 := by nlinarith only [hy2,sq_nonneg (y^2-3)]
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ V n by positivity), hS,
      show V n*(2*(y^2+1)) = 2*(y*(V n*y)+V n) by ring]
  have hsub : restrictedRow x (i.val) ⁻¹' shortBad (H n) (V n*y^4) ⊆
      restrictedRow x (i.val) ⁻¹' shortBad (H n) (2*(y*(V n*y)+S*H n)) := by
    rintro L ⟨u,v,hu,hv,hab⟩
    exact ⟨u,v,hu,hv,hB.trans_lt hab⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (h.trans ?_)
  let E : Set (Fin (2*j) → Fin (l+1) → ℝ) :=
    {z | ∃ r, a < |z (⟨i.val, by omega⟩ : Fin (2 * j)) r + meshTime x l r ^ 2 + q|}
  let M := μ.map (observations (2*j) l x)
  have hu := measureReal_union_le (μ := M) E (largeComponent δ 6048)
  change M.real (E ∪ largeComponent δ 6048) + (l:ℝ)*Real.exp (cc*6048-dd*y^2) + 2*err ≤
    D₀ * K n^(-(5:ℝ))
  change M.real E ≤ _ at hnode
  change M.real (largeComponent δ 6048) ≤ _ at hg
  have htv' : err ≤ K n^(-(5:ℝ)) := htv.trans hpow
  calc
    _ ≤ (M.real E + M.real (largeComponent δ 6048)) +
        (l:ℝ)*Real.exp (cc*6048-dd*y^2) + 2*err :=
      add_le_add_left (add_le_add_left hu _) _
    _ ≤ ((x+2)*D*K n^(-(5:ℝ)) + K n^(-(5:ℝ))) +
        (x+1)*K n^(-(5:ℝ)) + 2*K n^(-(5:ℝ)) :=
      add_le_add (add_le_add (add_le_add hnode hg) hexp)
        (mul_le_mul_of_nonneg_left htv' (by norm_num))
    _ = _ := by dsimp only [D₀]; ring

/-- The full oscillations of the top rows on the mesh of DOV Theorem 6.3,
Steps 2–3, have a summable tail. The chord slope in DV Theorem 8.1,
(78)–(80), and its conditioned residual estimate following (83) give a
short increment bound on a coarser auxiliary mesh.
The assumed comparison is `parabolicAiry_top_gridMixture_totalVariation`
from DL-PROVE-DV-AIRY-ACTUAL-BRIDGE-COMPARISON (DV Theorem 7.2). -/
theorem airy_top_cell_oscillation_summable_of_deps
    (h_parabolicAiry_top_gridMixture_totalVariation :
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (hk : 3 ≤ k) (γ : ℝ),
        c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
        t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ →
        let μ := P.toMeasure
        let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
        ∃ hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ,
          let B := gridMixture k ℓ t ht hℓ δ μ hlegal
          let _ : IsProbabilityMeasure B := gridMixture_isProbability k ℓ t ht hℓ δ μ hlegal
          let projectTop := fun (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) (i : Fin k) =>
            f ⟨i.val, by omega⟩
          let A := μ.map (fun (L : LineEnsemble) (i : Fin k) => (L i.val).restrict (Icc 0 t))
          (((B.map projectTop).toSignedMeasure - A.toSignedMeasure).totalVariation univ) / 2 ≤
            ENNReal.ofReal ((ℓ : ℝ) * Real.exp (-d * γ * (k : ℝ) ^ (γ / 12))))
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x) :
    let k (n : ℕ) := n + 2
    let ℓ (n : ℕ) := ⌈x * (k n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
    ∃ d : ℕ, Summable (fun n => P.toMeasure.real {L |
      ∃ (i : Fin (k n)) (r : Fin (ℓ n))
        (u v : Icc (meshTime x (ℓ n) r.castSucc) (meshTime x (ℓ n) r.succ)),
        (k n : ℝ) ^ (-(3 : ℝ) / 7) * (Real.log (k n : ℝ)) ^ d <
          |L i.val u - L i.val v|}) := by
  intro k ℓ
  let μ := P.toMeasure
  let K (n : ℕ) : ℝ := k n
  let H (n : ℕ) := K n ^ (-(6 : ℝ)/7)
  let V (n : ℕ) := K n ^ (-(3 : ℝ)/7)
  obtain ⟨D₀,hrow⟩ := eventual_short_bound h_parabolicAiry_top_gridMixture_totalVariation P hP x hx
  refine ⟨4, ?_⟩
  have hsum : Summable (fun n => D₀ * K n ^ (-(4 : ℝ))) := by
    apply Summable.mul_left
    have hs : Summable (fun n : ℕ => (n:ℝ)^(-(4:ℝ))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), one_div] using
        (Real.summable_one_div_nat_rpow (p := 4)).2 (by norm_num)
    exact (summable_nat_add_iff 2).2 hs
  -- Discard the finite initial segment and sum over the top rows.
  obtain ⟨N,hN⟩ := eventually_atTop.mp hrow
  apply (summable_nat_add_iff N).1
  refine ((summable_nat_add_iff N).2 hsum).of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
  intro n
  let f := n+N
  -- Every pair in a DOV cell lies within the short increment scale.
  have hsub :
      {L : LineEnsemble | ∃ (i : Fin (k f)) (r : Fin (ℓ f))
        (u v : Icc (meshTime x (ℓ f) r.castSucc) (meshTime x (ℓ f) r.succ)),
        V f * Real.log (K f)^4 < |L i.val u - L i.val v|} ⊆
      {L | ∃ i : Fin (k f), restrictedRow x i.val L ∈ shortBad (H f) (V f * Real.log (K f)^4)} := by
    rintro L ⟨i,r,u,v,hab⟩
    have hl : 0 < ℓ f := Nat.ceil_pos.2 (by positivity)
    have hm (u : Icc (meshTime x (ℓ f) r.castSucc) (meshTime x (ℓ f) r.succ)) :
        u.val ∈ Icc 0 x :=
      ⟨(meshTime_mem x hx _ hl _).1.trans u.property.1,
          u.property.2.trans (meshTime_mem x hx _ hl _).2⟩
    have hh : x / (ℓ f : ℝ) ≤ H f := by
      rw [div_le_iff₀ (by exact_mod_cast hl)]
      have hc := mul_le_mul_of_nonneg_left (Nat.le_ceil (x*K f^((6:ℝ)/7)))
        (show 0 ≤ H f by positivity)
      rwa [mul_left_comm, ← Real.rpow_add (by positivity), show -(6:ℝ)/7+6/7=0 by norm_num,
        Real.rpow_zero, mul_one] at hc
    have hone (u v : Icc (meshTime x (ℓ f) r.castSucc) (meshTime x (ℓ f) r.succ))
        (hu : u.val < v.val) (ht : V f * Real.log (K f)^4 < |L i.val v - L i.val u|) :
        ∃ i : Fin (k f), restrictedRow x i.val L ∈ shortBad (H f) (V f * Real.log (K f)^4) :=
      ⟨i, ⟨u,hm u⟩, ⟨v,hm v⟩, sub_pos.mpr hu, (by
        exact (sub_le_sub v.property.2 u.property.1).trans
          ((meshTime_succ_sub_castSucc x (ℓ f) r).le.trans hh)), ht⟩
    rcases lt_trichotomy u.val v.val with hu | hu | hu
    · exact hone u v hu (by rwa [abs_sub_comm])
    · have hu' : u = v := Subtype.ext hu
      rw [hu', sub_self, abs_zero] at hab
      exact (not_lt_of_ge (by positivity) hab).elim
    · exact hone v u hu hab
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_exists_le μ _ _ (hN f (by dsimp [f]; omega))).trans ?_)
  simp only [Fintype.card_fin]
  change K f * (D₀ * K f^(-(5:ℝ))) ≤ D₀*K f^(-(4:ℝ))
  rw [mul_left_comm]
  conv_lhs => enter [2,1]; rw [← Real.rpow_one (K f)]
  rw [← Real.rpow_add (by positivity)]
  norm_num

/-- DOV `T:airy-lp`, Steps 2–3: summable oscillations of the top Airy rows
follow from the actual-to-mixture comparison of DV Theorem 7.2. -/
theorem airy_top_cell_oscillation_summable
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x) :
    let k (n : ℕ) := n + 2
    let ℓ (n : ℕ) := ⌈x * (k n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
    ∃ d : ℕ, Summable (fun n => P.toMeasure.real {L |
      ∃ (i : Fin (k n)) (r : Fin (ℓ n))
        (u v : Icc (meshTime x (ℓ n) r.castSucc) (meshTime x (ℓ n) r.succ)),
        (k n : ℝ) ^ (-(3 : ℝ) / 7) * (Real.log (k n : ℝ)) ^ d <
          |L i.val u - L i.val v|}) := by
  exact airy_top_cell_oscillation_summable_of_deps
    PathLaws.LastPassage.parabolicAiry_top_gridMixture_totalVariation P hP x hx

end

end PathLaws.DL
