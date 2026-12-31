/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.CorFill.Refill
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent confined crossings give the prescribed saving on a candidate box (pl:4483–4488). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph MeasureTheory
  ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

private def priceTrial (μ : PtNorm 1) (t : ℝ) (L : ℕ) (a b : ℤ)
    (x y : Vertex 1) (V : Set (Vertex 1)) (A : ℝ) : Set (Config 1) :=
  {ω | ∃ p : (latticeGraph 1).Walk x y, IsLayeredWalk L a b p ∧
    (∀ v ∈ p.support, v ∈ V) ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ -A}

private theorem priceTrial_measurable (μ : PtNorm 1) (t : ℝ) (L : ℕ) (a b : ℤ)
    (x y : Vertex 1) (V : Set (Vertex 1)) (A : ℝ) :
    MeasurableSet (priceTrial μ t L a b x y V A) := by
  unfold priceTrial
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter
      (measurableSet_le ((measurable_walkCost p).coe_nnreal_real.sub_const _) measurable_const))

private theorem priceTrial_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (a b : ℤ)
    (x y : Vertex 1) (V : Set (Vertex 1)) (A : ℝ) {ω ω' : Config 1}
    (h : ∀ e ∈ layerBand L a b, ω e = ω' e) :
    ω ∈ priceTrial μ t L a b x y V A ↔ ω' ∈ priceTrial μ t L a b x y V A := by
  have he (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p) :
      reducedCost μ t (deriv (slopeCost μ) t) ω p =
      reducedCost μ t (deriv (slopeCost μ) t) ω' p := by
    have hc : walkCost ω p = walkCost ω' p := by
      unfold walkCost
      congr 1
      exact List.map_congr_left fun d hd => h ⟨d.edge, d.edge_mem⟩ (hp.1 d hd)
    unfold reducedCost
    rw [hc]
  constructor
  · rintro ⟨p, hp, hV, hA⟩
    exact ⟨p, hp, hV, he p hp ▸ hA⟩
  · rintro ⟨p, hp, hV, hA⟩
    exact ⟨p, hp, hV, (he p hp).symm ▸ hA⟩

private noncomputable def priceExtend (S : Set (Edge 1)) (x : S → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if he : e ∈ S then x ⟨e, he⟩ else 0

private theorem priceExtend_measurable (S : Set (Edge 1)) : Measurable (priceExtend S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ S
  · simpa only [priceExtend, dite_eq_left he] using (measurable_pi_apply (⟨e, he⟩ : S))
  · simpa only [priceExtend, dite_eq_right he] using
      (measurable_const : Measurable (fun _ : S → ℝ≥0 => (0 : ℝ≥0)))

private theorem priceTrial_measure_iInter {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L J : ℕ) (cut : ℕ → ℤ) (hcut : Monotone cut)
    (z : ℕ → Vertex 1) (V : Set (Vertex 1)) (A : ℝ) :
    let E := fun i : Fin J => priceTrial μ t L (cut i) (cut ((i : ℕ) + 1)) (z i) (z ((i : ℕ) + 1))
      V A
    P (⋂ i, E i) = ∏ i, P (E i) := by
  dsimp only
  let S (i : Fin J) := layerBand L (cut i) (cut ((i : ℕ) + 1))
  have hS : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    have hi' : e ∈ layerBand L (cut i) (cut ((i : ℕ) + 1)) := hi
    have hj' : e ∈ layerBand L (cut j) (cut ((j : ℕ) + 1)) := hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi'.2.2.not_ge ((hcut (show (i : ℕ) + 1 ≤ j from h)).trans hj'.2.1)
    · exact hj'.2.2.not_ge ((hcut (show (j : ℕ) + 1 ≤ i from h)).trans hi'.2.1)
  apply (corFill_iIndepFun_restrict F P hP S hS).meas_iInter
  intro i
  let E := priceTrial μ t L (cut i) (cut ((i : ℕ) + 1)) (z i) (z ((i : ℕ) + 1)) V A
  change MeasurableSet[MeasurableSpace.comap (fun (ω : Config 1) (e : S i) => ω e.val) _] E
  refine ⟨priceExtend (S i) ⁻¹' E, (priceTrial_measurable ..).preimage (priceExtend_measurable _),
    ?_⟩
  ext ω
  change priceExtend (S i) (fun d => ω d.val) ∈ E ↔ ω ∈ E
  apply priceTrial_congr
  intro e he
  classical
  exact dite_eq_left (show e ∈ S i from he)

private theorem priceTrial_append_all (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (cut : ℕ → ℤ) (hcut : Monotone cut) (z : ℕ → Vertex 1) (V : Set (Vertex 1))
    (A : ℝ) (ω : Config 1) (hz : z 0 ∈ V) (J : ℕ)
    (h : ∀ i < J, ω ∈ priceTrial μ t L (cut i) (cut (i + 1)) (z i) (z (i + 1)) V A) :
    ω ∈ priceTrial μ t L (cut 0) (cut J) (z 0) (z J) V (J * A) := by
  induction J with
  | zero =>
    refine ⟨Walk.nil, ?_, ?_, ?_⟩
    · simp [IsLayeredWalk]
    · simpa only [Walk.support_nil, List.mem_singleton, forall_eq] using hz
    · simp [reducedCost, tangentLine, walkCost]
  | succ J ih =>
    obtain ⟨p, hp, hVp, hAp⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨q, hq, hVq, hAq⟩ := h J (Nat.lt_succ_self J)
    refine ⟨p.append q, hp.append (hcut (Nat.zero_le J)) (hcut (Nat.le_succ J)) hq, ?_, ?_⟩
    · intro v hv
      exact ((Walk.mem_support_append_iff _ _).mp hv).elim (hVp v) (hVq v)
    · rw [reducedCost_append, Nat.cast_succ, add_mul, one_mul, neg_add]
      exact add_le_add hAp hAq

private theorem priceTrial_dyadic {x : ℝ} (hx : 2 ≤ x) :
    ∃ a : ℕ, 0 < a ∧ x ≤ ((2 ^ a : ℕ) : ℝ) ∧ ((2 ^ a : ℕ) : ℝ) ≤ 2 * x := by
  let n := ⌈x⌉₊
  let a := Nat.clog 2 n
  have hn : 1 < n := Nat.lt_ceil.mpr (by norm_num; linarith only [hx])
  have ha : 0 < a := Nat.clog_pos (by decide) hn
  have hp : (2 : ℕ) ^ (a - 1) < n := Nat.pow_pred_clog_lt_self 2 hn
  have hp' : ((2 ^ (a - 1) : ℕ) : ℝ) < x := Nat.lt_ceil.mp hp
  refine ⟨a, ha, (Nat.le_ceil x).trans ?_, ?_⟩
  · exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  · have he : a = (a - 1) + 1 := by omega
    calc
      ((2 ^ a : ℕ) : ℝ) = ((2 ^ (a - 1) : ℕ) : ℝ) * 2 := by
        conv_lhs => rw [he, pow_succ]
        push_cast
        norm_num
      _ ≤ 2 * x := by linarith only [hp']

private theorem priceTrial_exp_bound {ε M H : ℝ} {J : ℕ} (hε : 0 < ε) (hε' : ε < 1)
    (hJ : (J : ℝ) ≤ 2 * M * H ^ 2) :
    ENNReal.ofReal (Real.exp (-((2 * M * (-Real.log ε)) * H ^ 2))) ≤ ENNReal.ofReal ε ^ J := by
  have hm := mul_le_mul_of_nonneg_right hJ (neg_nonneg.mpr (Real.log_neg hε hε').le)
  calc
    _ ≤ ENNReal.ofReal (Real.exp ((J : ℝ) * Real.log ε)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hm]))
    _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log hε, ENNReal.ofReal_pow hε.le]

private theorem priceTrial_saving (μ : PtNorm 1) (t : ℝ) {s l c H : ℝ} {J : ℕ}
    (hl : 0 < l) (hJ : 1 ≤ J) (hs : s = (4 * J) * l)
    (hc : 0 < c) (hH : 1 ≤ H) (hsize : 4 / c ^ 2 * H ^ 2 ≤ (J : ℝ)) :
    H * scaleR μ s t ≤ (J : ℝ) * (c * scaleR μ l t) := by
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs' : l ≤ s := by
    rw [hs]
    exact le_mul_of_one_le_left hl.le (by linarith only [hJR])
  have hq := scaleR_le_sqrt_mul μ hl hs' t
  have hratio : s / l = 4 * (J : ℝ) := by rw [hs]; field_simp
  rw [hratio] at hq
  have hsqrt := Real.sq_sqrt (show 0 ≤ 4 * (J : ℝ) by positivity)
  have hQ := (FPPLattice.Provider.scaleR_spec μ hl t).1
  calc
    H * scaleR μ s t ≤ H * (Real.sqrt (4 * (J : ℝ)) * scaleR μ l t) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (H * Real.sqrt (4 * (J : ℝ))) * scaleR μ l t := by ring
    _ ≤ ((J : ℝ) * c) * scaleR μ l t := by
      apply mul_le_mul_of_nonneg_right _ hQ.le
      have hfour : 4 * H ≤ c * Real.sqrt (4 * (J : ℝ)) := by
        have hsq := (div_le_iff₀ (sq_pos_of_pos hc)).mp
          (show 4 * H ^ 2 / c ^ 2 ≤ (J : ℝ) by rw [div_mul_eq_mul_div] at hsize; exact hsize)
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
        rw [mul_pow, mul_pow, hsqrt]
        nlinarith only [hsq]
      have hmul := mul_le_mul_of_nonneg_right hfour (Real.sqrt_nonneg (4 * (J : ℝ)))
      rw [show (c * Real.sqrt (4 * (J : ℝ))) * Real.sqrt (4 * (J : ℝ)) = c * (4 * J) by
        rw [mul_assoc, ← pow_two, hsqrt]] at hmul
      linarith only [hmul]
    _ = _ := by ring

private theorem priceTrial_geometry (L ℓ K j u m : ℕ) (i₀ : ℤ) (hK : 0 < K)
    (hℓ : ℓ = 4 * (2 * u) * K * m) :
    let b := shortCut i₀ ℓ K j
    shortLen L ℓ K = 8 * (u * m * L) ∧
    boxLo L i₀ ℓ K j = (b + (3 * (u * m) : ℕ)) * L ∧
    boxHi L i₀ ℓ K j = (b + (5 * (u * m) : ℕ)) * L ∧
    shortCut i₀ ℓ K (j + 1) = b + (8 * (u * m) : ℕ) := by
  have hdiv : ℓ / K = 8 * (u * m) := by
    rw [show ℓ = (8 * (u * m)) * K by rw [hℓ]; ring, Nat.mul_div_cancel _ hK]
  have hs : shortLen L ℓ K = 8 * (u * m * L) := by rw [shortLen, hdiv]; ring
  have hlo : 3 * shortLen L ℓ K / 8 = 3 * (u * m * L) := by rw [hs]; omega
  have hhi : 5 * shortLen L ℓ K / 8 = 5 * (u * m * L) := by rw [hs]; omega
  dsimp only
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [boxLo, hlo]
    push_cast
    ring
  · rw [boxHi, hhi]
    push_cast
    ring
  · simp only [shortCut, hdiv, Nat.cast_mul, Nat.cast_succ]
    ring

private theorem priceTrial_mark_upper (h₀ : ℝ) (hh₀ : 0 < h₀) {k r : ℕ} (hk : 1 ≤ k)
    (hr : r ∈ markRadii h₀ k) : (r : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
  have hbase : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast hk)
  obtain ⟨_, _, _, _, hupper⟩ := (mem_markRadii_iff h₀ k r).mp hr
  rw [Nat.cast_pow]
  calc
    (r : ℝ) ≤ ((k : ℝ) ^ 20) ^ (1 - h₀ / 8) := hupper
    _ ≤ ((k : ℝ) ^ 20) ^ (1.01 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hh₀])
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- A power-of-two sequence of independent trials in the middle quarter realizes strength `H`
with probability at least `exp (−C₂ H²)` (pl:4483–4488). -/
theorem strengthEvent_prob_ge_of_inputs
    (h_layered_trial_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
          ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
            |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
            ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
                (cutSite (k ^ 19) (κ + m) y₁),
              IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
              ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) :
    ∃ C₂ D₁min : ℝ, 0 < C₂ ∧ 1 ≤ D₁min ∧ ∀ D₁ H : ℝ, D₁min ≤ D₁ → 1 ≤ H →
      ∃ J : ℕ, 1 ≤ J ∧ (∃ a : ℕ, J = 2 ^ a) ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ (i₀ : ℤ) (ℓ K j : ℕ) (y₀ g : ℤ), 1 ≤ K → 4 * J * K ∣ ℓ → (ℓ : ℝ) * (k ^ 19 : ℕ) ≤ r →
      j < K → ((ℓ / K * k ^ 19 : ℕ) : ℝ) ≥ (r : ℝ) / (2 * K) →
        ENNReal.ofReal (Real.exp (-(C₂ * H ^ 2))) ≤
          P (strengthEvent μ t (k ^ 19) i₀ y₀ ℓ K j g (scaleW μ (shortLen (k ^ 19) ℓ K) t)
            (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (H * scaleR μ (shortLen (k ^ 19) ℓ K) t)) :=
            by
  obtain ⟨c, C, hc, hC, k₀, htrial⟩ := h_layered_trial_of_useful F hU P hP μ hμ
  let ε := min c (1 / 2)
  have hε : 0 < ε := lt_min hc (by norm_num)
  have hε' : ε < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  let M := max 2 (4 / c ^ 2)
  have hM : 2 ≤ M := le_max_left _ _
  have hlog : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε hε')
  refine ⟨2 * M * (-Real.log ε), C + 2, by positivity, by linarith only [hC], ?_⟩
  intro D H hD hH
  have hHsq : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hx : 2 ≤ M * H ^ 2 := hM.trans (le_mul_of_one_le_right (by positivity) hHsq)
  obtain ⟨a, ha, hJlo, hJhi⟩ := priceTrial_dyadic hx
  let J := 2 ^ a
  have hJ : 1 ≤ J := one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  have hJhi' : (J : ℝ) ≤ 2 * M * H ^ 2 := by simpa only [J, mul_assoc] using hJhi
  have hsize : 4 / c ^ 2 * H ^ 2 ≤ (J : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right 2 _) (sq_nonneg _)).trans hJlo
  -- Evenness of the dyadic piece count puts both box faces on cuts.
  obtain ⟨u, hu⟩ : ∃ u : ℕ, J = 2 * u := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2 ^ b, by simp only [J, hb, pow_succ, mul_comm]⟩
  refine ⟨J, hJ, ⟨a, rfl⟩, max 1 k₀, ?_⟩
  intro k hk t ht r hr i₀ ℓ K j y₀ g hK hdiv hℓ _ hshort
  let L := k ^ 19
  let s := shortLen L ℓ K
  let w := scaleW μ s t
  let V := candidateBox t L i₀ y₀ ℓ K j g w (D * w)
  have hk₁ : 1 ≤ k := (le_max_left 1 k₀).trans hk
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hrpos : 0 < r := by
    obtain ⟨b, _, hb, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
    rw [hb]
    positivity
  have hspos : 0 < (s : ℝ) :=
    (div_pos (by exact_mod_cast hrpos) (by positivity : 0 < (2 : ℝ) * K)).trans_le hshort
  obtain ⟨m, hm⟩ := hdiv
  have hm₁ : 1 ≤ m := by
    by_contra! h
    have hm₀ : m = 0 := by omega
    have hℓ₀ : ℓ = 0 := by rw [hm, hm₀, mul_zero]
    simp [s, shortLen, hℓ₀] at hspos
  have hℓ' : ℓ = 4 * (2 * u) * K * m := by rw [hm, hu]
  obtain ⟨hs, hlo, hhi, hcutEnd⟩ := priceTrial_geometry L ℓ K j u m i₀ (by omega) hℓ'
  let l := m * L
  have hsl : s = 4 * J * l := by dsimp [s, l]; rw [hs, hu]; ring
  have hlpos : 0 < (l : ℝ) := by dsimp [l]; positivity
  have hls : (l : ℝ) ≤ s := by
    exact_mod_cast (show l ≤ s by rw [hsl]; exact Nat.le_mul_of_pos_left _ (by positivity))
  have hlmax : (l : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
    apply hls.trans (le_trans ?_ (hℓ.trans (priceTrial_mark_upper h₀ hh₀ hk₁ hr)))
    exact_mod_cast (Nat.mul_le_mul_right L (Nat.div_le_self ℓ K))
  let A := c * scaleR μ l t
  have hA : H * scaleR μ s t ≤ (J : ℝ) * A := by
    apply priceTrial_saving μ t hlpos hJ ?_ hc hH hsize
    exact_mod_cast hsl
  have hw : 0 < w := scaleW_pos μ hspos t
  have hW : C * scaleW μ l t ≤ D * w := by
    have hmono : scaleW μ l t ≤ w :=
      pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hlpos t).1.le
        (scaleR_mono μ hlpos hls t) 2
    exact (mul_le_mul_of_nonneg_left hmono hC.le).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hD]) hw.le)
  let b := shortCut i₀ ℓ K j
  let cut (i : ℕ) : ℤ := b + (3 * (u * m) : ℕ) + (i * m : ℕ)
  let h := lineOffset t 0 (cutSite L i₀ y₀) + (g : ℝ) * ⌊w⌋
  let Y (i : ℕ) := y₀ + round (t * ((cut i * L - i₀ * L : ℤ) : ℝ) + g * ⌊w⌋)
  let z (i : ℕ) := cutSite L (cut i) (Y i)
  have hcut : Monotone cut := fun i j hij => add_le_add_right
    (Int.ofNat_le.mpr (Nat.mul_le_mul_right m hij)) _
  have hstep (i : ℕ) : cut (i + 1) = cut i + m := by push_cast [cut]; ring
  have hstart : cut 0 = b + (3 * (u * m) : ℕ) := by simp [cut]
  have hend : cut J = b + (5 * (u * m) : ℕ) := by
    simp only [cut, hu]
    push_cast
    ring
  have hfaces₀ : cut 0 * (L : ℤ) = boxLo L i₀ ℓ K j := by rw [hstart, hlo]
  have hfaces₁ : cut J * (L : ℤ) = boxHi L i₀ ℓ K j := by rw [hend, hhi]
  have hoff (v : Vertex 1) : lineOffset t h v = chanOffset t L i₀ y₀ v - g * ⌊w⌋ := by
    rw [chanOffset, ← lineOffset_sub t 0 (cutSite L i₀ y₀) v]
    simp only [lineOffset, h, sub_zero]
    ring
  have hround (i : ℕ) : |lineOffset t h (z i)| ≤ 1 := by
    let x := t * ((cut i * L - i₀ * L : ℤ) : ℝ) + g * ⌊w⌋
    have he : lineOffset t h (z i) = (round x : ℝ) - x := by
      change ((↑(y₀ + round x) : ℝ) - h - t * ↑(cut i * (L : ℤ))) = _
      simp only [h, lineOffset, sub_zero, show (cutSite L i₀ y₀).2 0 = y₀ from rfl,
        show (cutSite L i₀ y₀).1 = i₀ * L from rfl]
      dsimp only [x]
      push_cast
      ring
    rw [he, abs_sub_comm]
    exact (abs_sub_round x).trans (by norm_num)
  let E (i : Fin J) := priceTrial μ t L (cut i) (cut ((i : ℕ) + 1)) (z i) (z ((i : ℕ) + 1)) V A
  have hE (i : Fin J) : ENNReal.ofReal ε ≤ P (E i) := by
    have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
    have he := htrial k ((le_max_right 1 k₀).trans hk) t ht' m hm₁ hlmax
      (cut i) h (Y i) (Y ((i : ℕ) + 1)) (hround i) (by rw [← hstep]; exact hround _)
    rw [← hstep] at he
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (he.trans (measure_mono ?_))
    rintro ω ⟨p, hp, hcost, hwidth⟩
    refine ⟨p, hp, ?_, hcost⟩
    intro v hv
    have hcols := renew_support_columns hL p hp
      ⟨le_rfl, mul_le_mul_of_nonneg_right (hcut (Nat.le_succ _)) (Int.natCast_nonneg L)⟩ v hv
    have hleft := mul_le_mul_of_nonneg_right (hcut (Nat.zero_le (i : ℕ))) (Int.natCast_nonneg L)
    have hright := mul_le_mul_of_nonneg_right (hcut (Nat.succ_le_of_lt i.isLt)) (Int.natCast_nonneg
    L)
    rw [hfaces₀] at hleft
    rw [hfaces₁] at hright
    refine ⟨hleft.trans hcols.1, hcols.2.trans hright, ?_⟩
    rw [← hoff]
    exact (hwidth v hv).trans hW
  calc
    _ ≤ ENNReal.ofReal ε ^ J := priceTrial_exp_bound hε hε' hJhi'
    _ = ∏ _i : Fin J, ENNReal.ofReal ε := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i, P (E i) := Finset.prod_le_prod fun i _ => hE i
    _ = P (⋂ i, E i) := (priceTrial_measure_iInter hP μ t L J cut hcut z V A).symm
    _ ≤ _ := by
      apply measure_mono
      intro ω hω
      have htr (i : ℕ) (hi : i < J) :
          ω ∈ priceTrial μ t L (cut i) (cut (i + 1)) (z i) (z (i + 1)) V A :=
        mem_iInter.mp hω (⟨i, hi⟩ : Fin J)
      obtain ⟨p₀, _, hp₀, _⟩ := htr 0 hJ
      obtain ⟨p, hp, hV, hcost⟩ :=
        priceTrial_append_all μ t L cut hcut z V A ω (hp₀ _ p₀.start_mem_support) J htr
      have hz₀ : z 0 = gridSite t L i₀ y₀ g w (boxLo L i₀ ℓ K j) := by
        change gridSite t L i₀ y₀ g w (cut 0 * L) = _
        rw [hfaces₀]
      have hz₁ : z J = gridSite t L i₀ y₀ g w (boxHi L i₀ ℓ K j) := by
        change gridSite t L i₀ y₀ g w (cut J * L) = _
        rw [hfaces₁]
      have hleft : shortCut i₀ ℓ K j ≤ cut 0 := by rw [hstart]; exact le_add_of_nonneg_right (by
      positivity)
      have hright : cut J ≤ shortCut i₀ ℓ K (j + 1) := by
        rw [hend, hcutEnd]
        exact add_le_add_right (Int.ofNat_le.mpr (by omega)) _
      have hbox (d : (latticeGraph 1).Dart) (hd : d ∈ p.darts) :
          (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ edgesWithin L V := by
        refine ⟨(hp.1 d hd).1, ?_⟩
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hV _ (p.dart_fst_mem_support_of_mem_darts hd)
        · exact hV _ (p.dart_snd_mem_support_of_mem_darts hd)
      change ω ∈ strengthEvent μ t L i₀ y₀ ℓ K j g w (D * w) (H * scaleR μ s t)
      unfold strengthEvent
      simp only [Set.mem_ofPred_eq]
      rw [← hz₀, ← hz₁]
      exact ⟨p, hp.mono hleft hright, hbox, hcost.trans (neg_le_neg hA)⟩

end FPPCurvature
