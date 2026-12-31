/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.BadPieces
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.BK
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval

/-! Counting cell chains and summing the BK bounds for all lengths (pl:2361–2366). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private noncomputable def allWalk_stepBox (θ D : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-⌊1 + 1 / θ⌋) ⌊1 + 1 / θ⌋) ×ˢ
    (Finset.Icc (-⌊1 + (D + 1) / θ⌋) ⌊1 + (D + 1) / θ⌋)

private theorem allWalk_mem_stepBox {θ D : ℝ} {a b : ℤ × ℤ}
    (h₁ : |(b.1 : ℝ) - a.1| ≤ 1 + 1 / θ)
    (h₂ : |(b.2 : ℝ) - a.2| ≤ 1 + (D + 1) / θ) :
    b - a ∈ allWalk_stepBox θ D := by
  have int_mem (z : ℤ) (u : ℝ) (hz : |(z : ℝ)| ≤ u) :
      z ∈ Finset.Icc (-⌊u⌋) ⌊u⌋ := by
    refine Finset.mem_Icc.mpr ⟨neg_le.mp ?_, Int.le_floor.mpr ((le_abs_self _).trans hz)⟩
    exact Int.le_floor.mpr (by rw [Int.cast_neg]; exact (neg_le_abs _).trans hz)
  apply Finset.mem_product.mpr
  constructor
  · apply int_mem
    simpa only [Prod.fst_sub, Int.cast_sub] using h₁
  · apply int_mem
    simpa only [Prod.snd_sub, Int.cast_sub] using h₂

private theorem allWalk_card_stepBox {θ D : ℝ} (hθ : 0 < θ) (hD : 1 ≤ D) :
    2 * ((allWalk_stepBox θ D).card : ℝ) ≤
      (2 * (3 + 2 / θ) * (3 + 4 / θ)) * D := by
  have hcard (u : ℝ) (hu : 0 ≤ u) :
      ((Finset.Icc (-⌊u⌋) ⌊u⌋).card : ℝ) ≤ 2 * u + 1 := by
    have hu' : (0 : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa only [Int.cast_zero] using hu)
    have he := Int.card_Icc_of_le (-⌊u⌋) ⌊u⌋ (by omega)
    have he' : ((Finset.Icc (-⌊u⌋) ⌊u⌋).card : ℝ) = (⌊u⌋ : ℤ) + 1 - (-⌊u⌋ : ℤ) := by
      exact_mod_cast he
    rw [Int.cast_neg] at he'
    linarith only [he', Int.floor_le u]
  have h₁ := hcard (1 + 1 / θ) (by positivity)
  have h₂ := hcard (1 + (D + 1) / θ) (by positivity)
  rw [allWalk_stepBox, Finset.card_product, Nat.cast_mul]
  have hi : 0 ≤ θ⁻¹ := inv_nonneg.mpr hθ.le
  have hD' : 0 ≤ D - 1 := sub_nonneg.mpr hD
  have h₃ : 2 * (1 + (D + 1) / θ) + 1 ≤ (3 + 4 / θ) * D := by
    simp only [div_eq_mul_inv]
    nlinarith only [mul_nonneg hD' hi, hD]
  have h₄ : 2 * (1 + 1 / θ) + 1 = 3 + 2 / θ := by ring
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁.trans_eq h₄) (h₂.trans h₃)
    (by positivity) (by positivity)) (by norm_num) |>.trans_eq (by ring)

private theorem allWalk_choose_cells {θ A c α D₀ : ℝ}
    (hθ : 0 < θ) (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hD₀ : 1 ≤ D₀) :
    ∃ D ρ : ℝ, D₀ ≤ D ∧ 2 ≤ ρ ∧
      2 * ((allWalk_stepBox θ D).card : ℝ) ≤ Real.exp (ρ - 2) ∧
      A * Real.exp (-(c * D ^ α)) ≤ Real.exp (-(100 * ρ)) := by
  let L : ℝ := 2 * (3 + 2 / θ) * (3 + 4 / θ)
  have hL : 1 ≤ L := by
    have h₁ : (3 : ℝ) ≤ 3 + 2 / θ := le_add_of_nonneg_right (by positivity)
    have h₂ : (3 : ℝ) ≤ 3 + 4 / θ := le_add_of_nonneg_right (by positivity)
    have hh := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 3) (by positivity)
    dsimp [L]
    linarith only [hh]
  have hlog := (isLittleO_log_rpow_atTop hα).def (show 0 < c / 200 by positivity)
  have hpow : ∀ᶠ D : ℝ in atTop, Real.log A + 100 * Real.log L + 200 ≤ c / 2 * D ^ α := by
    exact (tendsto_atTop.1 ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < c / 2)).2
      (tendsto_rpow_atTop hα))) _
  obtain ⟨D, hD, hlogD, hpowD⟩ := ((eventually_ge_atTop D₀).and (hlog.and hpow)).exists
  have hD₁ := hD₀.trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD₁
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let ρ := Real.log (L * D) + 2
  have hρ : 2 ≤ ρ := le_add_of_nonneg_left (Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hL hD₁))
  refine ⟨D, ρ, hD, hρ, ?_, ?_⟩
  · rw [show ρ - 2 = Real.log (L * D) by dsimp [ρ]; ring, Real.exp_log (by positivity)]
    exact allWalk_card_stepBox hθ hD₁
  · rw [← Real.exp_log hA, ← Real.exp_add, Real.exp_le_exp]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD₁),
      abs_of_nonneg (Real.rpow_nonneg hDpos.le _)] at hlogD
    dsimp [ρ]
    rw [Real.log_mul hLpos.ne' hDpos.ne']
    linarith only [hlogD, hpowD]

private def allWalk_cellChain {j : ℕ} (a : ℤ × ℤ) (step : Fin j → ℤ × ℤ)
    (i : Fin (j + 1)) : ℤ × ℤ :=
  a + ∑ l ∈ Finset.range i.val, if hl : l < j then step ⟨l, hl⟩ else 0

private theorem allWalk_cellChain_of_cells {j : ℕ} (cells : Fin (j + 1) → ℤ × ℤ)
    (i : Fin (j + 1)) :
    allWalk_cellChain (cells 0) (fun l => cells l.succ - cells l.castSucc) i = cells i := by
  induction i using Fin.induction with
  | zero => simp [allWalk_cellChain]
  | succ i ih =>
      have h := i.isLt
      unfold allWalk_cellChain at ih ⊢
      rw [Fin.val_succ, Finset.sum_range_succ, dite_eq_left h, ← add_assoc]
      change _ + (cells i.succ - cells i.castSucc) = _
      simp only [Fin.val_castSucc] at ih
      rw [ih]
      abel

private theorem allWalk_geometric (a : ℝ) (ha : 0 ≤ a) :
    (∑' j : ℕ, ENNReal.ofReal (a * Real.exp (-(2 * (j : ℝ))))) ≤ ENNReal.ofReal (2 * a) := by
  have he : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2 : ℝ)]
  have heq (j : ℕ) : Real.exp (-(2 * (j : ℝ))) = Real.exp (-2 : ℝ) ^ j := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (a * ((1 : ℝ) / 2) ^ j) := by
      apply tsum_le_tsum
      intro j
      dsimp only
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_nonneg _) he _) ha)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left a),
        tsum_mul_left, tsum_geometric_two, mul_comm]

private theorem allWalk_measure_chain {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {t θ D ρ v : ℝ} {m j : ℕ} (hρ : 2 ≤ ρ)
    (hstep : 2 * ((allWalk_stepBox θ D).card : ℝ) ≤ Real.exp (ρ - 2))
    (hcell : ∀ a : ℤ × ℤ,
      P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m a)) ≤
        ENNReal.ofReal (Real.exp (-(100 * ρ)))) (I : Finset (ℤ × ℤ)) :
    P {ω | ∃ (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        (j : ℝ) + v < 100 * J.card ∧ cells 0 ∈ I ∧
        (∀ l : Fin j, cells l.succ - cells l.castSucc ∈ allWalk_stepBox θ D) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card => regCheapWitnesses μ t
          (deriv (slopeCost μ) t) θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc))} ≤
      ENNReal.ofReal ((I.card : ℝ) * Real.exp (-(ρ * v)) * Real.exp (-(2 * (j : ℝ)))) := by
  classical
  let T := I × ((Fin j → ↥(allWalk_stepBox θ D)) × Finset (Fin j))
  let C (a : T) := allWalk_cellChain a.1.val (fun l => (a.2.1 l).val)
  let W (a : T) (l : Fin a.2.2.card) := regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m
    (C a ((a.2.2.orderIsoOfFin rfl l).val).castSucc)
  let E (a : T) := if (j : ℝ) + v < 100 * a.2.2.card then disjointWitnessEvent (W a) else ∅
  have hsub : {ω | ∃ (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        (j : ℝ) + v < 100 * J.card ∧ cells 0 ∈ I ∧
        (∀ l : Fin j, cells l.succ - cells l.castSucc ∈ allWalk_stepBox θ D) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card => regCheapWitnesses μ t
          (deriv (slopeCost μ) t) θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc))}
      ⊆ ⋃ a : T, E a := by
    rintro ω ⟨cells, J, hJ, hstart, hsteps, hW⟩
    let a : T := (⟨cells 0, hstart⟩, fun l => ⟨_, hsteps l⟩, J)
    have hC : C a = cells := by
      funext i
      change allWalk_cellChain (cells 0) _ i = _
      exact allWalk_cellChain_of_cells cells i
    refine mem_iUnion.mpr ⟨a, ?_⟩
    have hJa : (j : ℝ) + v < 100 * a.2.2.card := hJ
    dsimp only [E]
    rw [ite_eq_left hJa]
    simpa only [W, hC] using hW
  have hE (a : T) : P (E a) ≤ ENNReal.ofReal (Real.exp (-(ρ * ((j : ℝ) + v)))) := by
    by_cases hJ : (j : ℝ) + v < 100 * a.2.2.card
    · have hJ' : (j : ℝ) + v ≤ 100 * (a.2.2.card : ℝ) := hJ.le
      dsimp only [E]
      rw [ite_eq_left hJ]
      refine (measure_disjointWitnessEvent_le hP (W a)).trans
        ((Finset.prod_le_prod fun l _ => hcell _).trans ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow
        (Real.exp_nonneg _), ← Real.exp_natCast_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hJ' (show 0 ≤ ρ by linarith)]))
    · dsimp only [E]
      rw [ite_eq_right hJ, measure_empty]
      exact bot_le
  have hcard : Fintype.card T = I.card * (2 * (allWalk_stepBox θ D).card) ^ j := by
    simp only [T, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_finset, mul_pow, mul_comm]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P E).trans ?_)
  calc
    _ ≤ ∑ _a : T, ENNReal.ofReal (Real.exp (-(ρ * ((j : ℝ) + v)))) :=
      Finset.sum_le_sum fun a _ => hE a
    _ = ENNReal.ofReal ((I.card : ℝ) * (2 * ((allWalk_stepBox θ D).card : ℝ)) ^ j *
          Real.exp (-(ρ * ((j : ℝ) + v)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      simp [hcard]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (I.card : ℝ) * (Real.exp (ρ - 2)) ^ j * Real.exp (-(ρ * ((j : ℝ) + v))) := by gcongr
        _ = _ := by
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring

private theorem allWalk_floor_mem {x a w θ : ℝ} {i : ℤ}
    (hw : 0 < w) (hθ : 0 < θ) (hx : x ∈ Icc a (a + w))
    (hi : x ∈ Ico ((i : ℝ) * (w * θ)) (((i : ℝ) + 1) * (w * θ))) :
    i ∈ Finset.Icc ⌊a / (w * θ)⌋ ⌊a / (w * θ) + 1 / θ⌋ := by
  have hwθ : 0 < w * θ := mul_pos hw hθ
  have he : (a + w) / (w * θ) = a / (w * θ) + 1 / θ := by field_simp
  have hi' : ⌊x / (w * θ)⌋ = i := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hwθ).2 hi.1, (div_lt_iff₀ hwθ).2 hi.2⟩
  rw [← hi', ← he, Finset.mem_Icc]
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hx.1 hwθ.le),
    Int.floor_mono (div_le_div_of_nonneg_right hx.2 hwθ.le)⟩

theorem allWalk_measure_amplified {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {θ A c α D₀ c₀ : ℝ}
    (hθ : 0 < θ) (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hD₀ : 1 ≤ D₀) (hc₀ : 0 < c₀)
    (hscale : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℕ, 1 ≤ m →
      c₀ * (m : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ m t)
    (hlocal : ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
      ∀ m : ℕ, N ≤ m → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ a : ℤ × ℤ,
        P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m a)) ≤
          ENNReal.ofReal (A * Real.exp (-(c * D ^ α)))) :
    ∃ c' C K : ℝ, 0 < c' ∧ 0 < C ∧ 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ m : ℕ, N ≤ m → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ a b v : ℝ, 1 ≤ v →
        P (allWalkFailure μ t m a b c' C v) ≤ ENNReal.ofReal (K * Real.exp (-v)) := by
  obtain ⟨D, ρ, hD, hρ, hstep, hcheap⟩ := allWalk_choose_cells hθ hA hc hα hD₀
  obtain ⟨N₁, hN₁, hlocal⟩ := hlocal D hD
  have hD₁ := hD₀.trans hD
  let k := D ^ (4 / 5 : ℝ)
  have hk : 1 ≤ k := Real.one_le_rpow hD₁ (by norm_num)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hbig : Tendsto (fun m : ℕ => c₀ * (m : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop |>.const_mul_atTop hc₀
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hbig.eventually_ge_atTop (max 2 (allWalkEdgeBound μ)))
  refine ⟨k / (D + 1), 20 * k, 2 * (1 / θ + 2) ^ 2, by positivity, by positivity, by positivity,
    max N₁ N₂, hN₁.trans (le_max_left ..), ?_⟩
  intro m hm t ht a b v hv
  have hm₁ : 1 ≤ m := (by omega : 1 ≤ N₁).trans ((le_max_left ..).trans hm)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let q := scaleR μ m t
  have hq : 0 < q := (Provider.scaleR_spec μ hmR t).1
  have hbigQ := (hN₂ m ((le_max_right ..).trans hm)).trans (hscale t ht m hm₁)
  have hq₂ : 3 ≤ q ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ((le_max_left ..).trans hbigQ) 2
    norm_num at hh
    exact (by norm_num : (3 : ℝ) ≤ 4).trans hh
  have hEdge : allWalkEdgeBound μ ≤ k * q :=
    ((le_max_right ..).trans hbigQ).trans (le_mul_of_one_le_left hq.le hk)
  let I₁ := Finset.Icc ⌊a / (m * θ)⌋ ⌊a / (m * θ) + 1 / θ⌋
  let I₂ := Finset.Icc ⌊b / (q ^ 2 * θ)⌋ ⌊b / (q ^ 2 * θ) + 1 / θ⌋
  let I := I₁ ×ˢ I₂
  let E (j : ℕ) := {ω | ∃ (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        (j : ℝ) + v < 100 * J.card ∧ cells 0 ∈ I ∧
        (∀ l : Fin j, cells l.succ - cells l.castSucc ∈ allWalk_stepBox θ D) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card => regCheapWitnesses μ t
          (deriv (slopeCost μ) t) θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc))}
  have hsub : allWalkFailure μ t m a b (k / (D + 1)) (20 * k) v ⊆ ⋃ j, E j := by
    intro ω hω
    obtain ⟨j, cells, J, hJ, ⟨x, hx, hxt, hcell⟩, hsteps, hW⟩ :=
      allWalk_failure_disjoint_pieces ht hθ hD₁ hm₁ hq₂ hEdge hv hω
    have hfirst : cells 0 ∈ I := Finset.mem_product.mpr
      ⟨allWalk_floor_mem hmR hθ hx hcell.1, allWalk_floor_mem (sq_pos_of_pos hq) hθ hxt hcell.2⟩
    exact mem_iUnion.mpr ⟨j, cells, J, hJ, hfirst,
      fun l => allWalk_mem_stepBox (hsteps l).1 (hsteps l).2, hW⟩
  have hprob (j : ℕ) := allWalk_measure_chain hP μ hρ hstep
    (fun a => (hlocal m ((le_max_left ..).trans hm) t ht a).trans (ENNReal.ofReal_le_ofReal hcheap))
    I (j := j) (v := v)
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans
    ((tsum_le_tsum hprob).trans ((allWalk_geometric _ (by positivity)).trans ?_)))
  apply ENNReal.ofReal_le_ofReal
  have hcard : (I.card : ℝ) ≤ (1 / θ + 2) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul (regLow_card_floor_interval _ _ (by positivity))
      (regLow_card_floor_interval _ _ (by positivity)) (Nat.cast_nonneg _) (by positivity)
  have htail : Real.exp (-(ρ * v)) ≤ Real.exp (-v) := by
    rw [Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hρ (by linarith : 0 ≤ v), hv]
  calc
    _ ≤ 2 * ((1 / θ + 2) ^ 2 * Real.exp (-v)) := by gcongr
    _ = _ := by ring

end FPPCurvature
