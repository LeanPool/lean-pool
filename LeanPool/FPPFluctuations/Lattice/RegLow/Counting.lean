/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.BK
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Powerset

/-! Counting stopped cell chains and their subsets of bad indices
(regularity.tex, lines 307–311). -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

private noncomputable def regLow_stepBox (θ D : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-⌊1 + 1 / θ⌋) ⌊1 + 1 / θ⌋) ×ˢ
    (Finset.Icc (-⌊1 + (D + 1) / θ⌋) ⌊1 + (D + 1) / θ⌋)

private theorem regLow_mem_stepBox {θ D : ℝ} {a b : ℤ × ℤ}
    (h₁ : |(b.1 : ℝ) - a.1| ≤ 1 + 1 / θ)
    (h₂ : |(b.2 : ℝ) - a.2| ≤ 1 + (D + 1) / θ) :
    b - a ∈ regLow_stepBox θ D := by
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

private theorem regLow_card_stepBox {θ D : ℝ} (hθ : 0 < θ) (hD : 1 ≤ D) :
    2 * ((regLow_stepBox θ D).card : ℝ) ≤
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
  rw [regLow_stepBox, Finset.card_product, Nat.cast_mul]
  have hi : 0 ≤ θ⁻¹ := inv_nonneg.mpr hθ.le
  have hD' : 0 ≤ D - 1 := sub_nonneg.mpr hD
  have h₃ : 2 * (1 + (D + 1) / θ) + 1 ≤ (3 + 4 / θ) * D := by
    simp only [div_eq_mul_inv]
    nlinarith only [mul_nonneg hD' hi, hD]
  have h₄ : 2 * (1 + 1 / θ) + 1 = 3 + 2 / θ := by ring
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁.trans_eq h₄) (h₂.trans h₃)
    (by positivity) (by positivity)) (by norm_num) |>.trans_eq (by ring)

private theorem regLow_choose_cells {θ A c α D₀ : ℝ}
    (hθ : 0 < θ) (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hD₀ : 1 ≤ D₀) :
    ∃ D ρ : ℝ, D₀ ≤ D ∧ 2 ≤ ρ ∧
      2 * ((regLow_stepBox θ D).card : ℝ) ≤ Real.exp (ρ - 2) ∧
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
    exact regLow_card_stepBox hθ hD₁
  · rw [← Real.exp_log hA, ← Real.exp_add, Real.exp_le_exp]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD₁),
      abs_of_nonneg (Real.rpow_nonneg hDpos.le _)] at hlogD
    dsimp [ρ]
    rw [Real.log_mul hLpos.ne' hDpos.ne']
    linarith only [hlogD, hpowD]

private def regLow_cellChain {j : ℕ} (a : ℤ × ℤ) (step : Fin j → ℤ × ℤ)
    (i : Fin (j + 1)) : ℤ × ℤ :=
  a + ∑ l ∈ Finset.range i.val, if hl : l < j then step ⟨l, hl⟩ else 0

private theorem regLow_cellChain_of_cells {j : ℕ} (cells : Fin (j + 1) → ℤ × ℤ)
    (i : Fin (j + 1)) :
    regLow_cellChain (cells 0) (fun l => cells l.succ - cells l.castSucc) i = cells i := by
  induction i using Fin.induction with
  | zero => simp [regLow_cellChain]
  | succ i ih =>
      have h := i.isLt
      unfold regLow_cellChain at ih ⊢
      rw [Fin.val_succ, Finset.sum_range_succ, dite_eq_left h, ← add_assoc]
      change _ + (cells i.succ - cells i.castSucc) = _
      simp only [Fin.val_castSucc] at ih
      rw [ih]
      abel

private theorem regLow_first_cell {μ : PtNorm 1} {t θ : ℝ} {s m : ℕ} {h : ℝ}
    (hm : 0 < m) (hθ : 0 < θ) {a : ℤ × ℤ} {x : ℤ}
    (hx : (x : ℝ) ∈ Icc h (h + scaleR μ s t ^ 2))
    (ha : regInCell m μ t θ a (vtx 0 x)) :
    a.1 = 0 ∧ a.2 ∈ Finset.Icc ⌊h / (scaleR μ m t ^ 2 * θ)⌋
      ⌊(h + scaleR μ s t ^ 2) / (scaleR μ m t ^ 2 * θ)⌋ := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have htime : 0 < (m : ℝ) * θ := by positivity
  have hq := (Provider.scaleR_spec μ hmR t).1
  have hwidth : 0 < scaleR μ m t ^ 2 * θ := by positivity
  have h₁ := ha.1.1
  have h₂ := ha.1.2
  simp only [vtx, Int.cast_zero] at h₁ h₂
  have h₁' : a.1 ≤ 0 := by exact_mod_cast nonpos_of_mul_nonpos_left h₁ htime
  have h₂' : (0 : ℤ) < a.1 + 1 := by exact_mod_cast pos_of_mul_pos_left h₂ htime.le
  have htx : regTransverse t 0 (vtx 0 x) = (x : ℝ) := by simp [vtx, regTransverse]
  have hxlo := ha.2.1
  have hxhi := ha.2.2
  rw [htx] at hxlo hxhi
  refine ⟨by omega, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have hh := (div_lt_iff₀ hwidth).2 (hx.1.trans_lt hxhi)
    have hi : ⌊h / (scaleR μ m t ^ 2 * θ)⌋ < a.2 + 1 := Int.floor_lt.mpr (by simpa only
      [Int.cast_add, Int.cast_one] using hh)
    omega
  · exact Int.le_floor.mpr ((le_div_iff₀ hwidth).2 (hxlo.trans hx.2))

private theorem regLow_card_start {μ : PtNorm 1} {t θ : ℝ} {s k : ℕ} {h : ℝ}
    (hk : 0 < k) (hks : k ≤ s) (hθ : 0 < θ) :
    let m := s / k
    ((Finset.Icc ⌊h / (scaleR μ m t ^ 2 * θ)⌋
      ⌊(h + scaleR μ s t ^ 2) / (scaleR μ m t ^ 2 * θ)⌋).card : ℝ) ≤
        (2 / θ + 2) * k := by
  dsimp only
  let m := s / k
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by simpa only [one_mul] using hks)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsR : (0 : ℝ) < s := by exact_mod_cast (hk.trans_le hks)
  have hs : (s : ℝ) ≤ 2 * k * m := by
    have hdiv := Nat.mod_add_div s k
    have hmod := Nat.mod_lt s hk
    have hmul := Nat.mul_le_mul_left k hm
    rw [Nat.mul_one] at hmul
    rw [two_mul, add_mul]
    exact_mod_cast (show s ≤ k * m + k * m by dsimp [m] at *; omega)
  let q := scaleR μ m t
  let Q := scaleR μ s t
  have hq : 0 < q := (Provider.scaleR_spec μ hmR t).1
  have hQ : 0 < Q := (Provider.scaleR_spec μ hsR t).1
  have hms : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.div_le_self s k
  have hqQ := scaleR_le_sqrt_mul μ hmR hms t
  have hsq := pow_le_pow_left₀ hQ.le hqQ 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hratio : (s : ℝ) / m ≤ 2 * k := (div_le_iff₀ hmR).mpr hs
  have hwidth : 0 < q ^ 2 * θ := by positivity
  have hlen : Q ^ 2 / (q ^ 2 * θ) ≤ (2 / θ) * k := by
    apply (div_le_iff₀ hwidth).mpr
    calc
      _ ≤ ((s : ℝ) / m) * q ^ 2 := hsq
      _ ≤ (2 * k) * q ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = _ := by field_simp
  change ((Finset.Icc ⌊h / (q ^ 2 * θ)⌋ ⌊(h + Q ^ 2) / (q ^ 2 * θ)⌋).card : ℝ) ≤ _
  rw [add_div]
  refine (regLow_card_floor_interval _ _ (by positivity)).trans ?_
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hlen, hkR]

private theorem regLow_geometric (a : ℝ) (ha : 0 ≤ a) :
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

private theorem regLow_measure_chain {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {t θ D ρ : ℝ} {m k j : ℕ} (hρ : 2 ≤ ρ)
    (hstep : 2 * ((regLow_stepBox θ D).card : ℝ) ≤ Real.exp (ρ - 2))
    (hcell : ∀ a : ℤ × ℤ,
      P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m a)) ≤
        ENNReal.ofReal (Real.exp (-(100 * ρ)))) (I : Finset ℤ) :
    P {ω | ∃ (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        j + k < 100 * J.card ∧ (cells 0).1 = 0 ∧ (cells 0).2 ∈ I ∧
        (∀ l : Fin j, cells l.succ - cells l.castSucc ∈ regLow_stepBox θ D) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card => regCheapWitnesses μ t
          (deriv (slopeCost μ) t) θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc))} ≤
      ENNReal.ofReal ((I.card : ℝ) * Real.exp (-(ρ * k)) * Real.exp (-(2 * (j : ℝ)))) := by
  classical
  let T := I × ((Fin j → ↥(regLow_stepBox θ D)) × Finset (Fin j))
  let C (a : T) := regLow_cellChain (0, a.1.val) (fun l => (a.2.1 l).val)
  let W (a : T) (l : Fin a.2.2.card) := regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m
    (C a ((a.2.2.orderIsoOfFin rfl l).val).castSucc)
  let E (a : T) := if j + k < 100 * a.2.2.card then disjointWitnessEvent (W a) else ∅
  have hsub : {ω | ∃ (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        j + k < 100 * J.card ∧ (cells 0).1 = 0 ∧ (cells 0).2 ∈ I ∧
        (∀ l : Fin j, cells l.succ - cells l.castSucc ∈ regLow_stepBox θ D) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card => regCheapWitnesses μ t
          (deriv (slopeCost μ) t) θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc))}
      ⊆ ⋃ a : T, E a := by
    rintro ω ⟨cells, J, hJ, hzero, hstart, hsteps, hW⟩
    let a : T := (⟨(cells 0).2, hstart⟩, fun l => ⟨_, hsteps l⟩, J)
    have hC : C a = cells := by
      funext i
      have ha : (0, (cells 0).2) = cells 0 := Prod.ext hzero.symm rfl
      change regLow_cellChain (0, (cells 0).2) _ i = _
      rw [ha]
      exact regLow_cellChain_of_cells cells i
    refine mem_iUnion.mpr ⟨a, ?_⟩
    have hJa : j + k < 100 * a.2.2.card := hJ
    dsimp only [E]
    rw [ite_eq_left hJa]
    simpa only [W, hC] using hW
  have hE (a : T) : P (E a) ≤ ENNReal.ofReal (Real.exp (-(ρ * ((j : ℝ) + k)))) := by
    by_cases hJ : j + k < 100 * a.2.2.card
    · have hJ' : (j : ℝ) + k ≤ 100 * (a.2.2.card : ℝ) := by exact_mod_cast hJ.le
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
  have hcard : Fintype.card T = I.card * (2 * (regLow_stepBox θ D).card) ^ j := by
    simp only [T, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_finset, mul_pow, mul_comm]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P E).trans ?_)
  calc
    _ ≤ ∑ _a : T, ENNReal.ofReal (Real.exp (-(ρ * ((j : ℝ) + k)))) :=
      Finset.sum_le_sum fun a _ => hE a
    _ = ENNReal.ofReal ((I.card : ℝ) * (2 * ((regLow_stepBox θ D).card : ℝ)) ^ j *
          Real.exp (-(ρ * ((j : ℝ) + k)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      simp [hcard]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (I.card : ℝ) * (Real.exp (ρ - 2)) ^ j * Real.exp (-(ρ * ((j : ℝ) + k))) := by gcongr
        _ = _ := by
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring

theorem regLow_measure_amplified_large {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) {θ A c α D₀ : ℝ}
    (hθ : 0 < θ) (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hD₀ : 1 ≤ D₀)
    (hlocal : ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
      ∀ m : ℕ, N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ a : ℤ × ℤ,
        P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m a)) ≤
          ENNReal.ofReal (A * Real.exp (-(c * D ^ α)))) :
    ∃ c' C K : ℝ, 0 < c' ∧ 0 < C ∧ 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (s k : ℕ), 1 ≤ k → k ≤ s → N ≤ s / k →
        ∀ t : ℝ, |t| ≤ 1 → ∀ h : ℝ,
          P (regLowFailure μ t (deriv (slopeCost μ) t) s h (c' / scaleR μ s t)
              (C * k * scaleR μ ((s : ℝ) / k) t)) ≤ ENNReal.ofReal (K * Real.exp (-(k : ℝ))) := by
  obtain ⟨D, ρ, hD, hρ, hstep, hcheap⟩ := regLow_choose_cells hθ hA hc hα hD₀
  obtain ⟨N₁, hN₁, hlocal⟩ := hlocal D hD
  obtain ⟨c', C, hc', hC, N₂, _, hstop⟩ :=
    reg_lowFailure_disjoint_pieces μ hd θ D hθ (hD₀.trans hD)
  refine ⟨c', C, 2 * (2 / θ + 2), hc', hC, by positivity, max N₁ N₂,
    hN₁.trans (le_max_left ..), ?_⟩
  intro s k hk hks hm t ht h
  let m := s / k
  let q := scaleR μ m t
  let I := Finset.Icc ⌊h / (q ^ 2 * θ)⌋ ⌊(h + scaleR μ s t ^ 2) / (q ^ 2 * θ)⌋
  let E (j : ℕ) := {ω | ∃ (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        j + k < 100 * J.card ∧ (cells 0).1 = 0 ∧ (cells 0).2 ∈ I ∧
        (∀ l : Fin j, cells l.succ - cells l.castSucc ∈ regLow_stepBox θ D) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card => regCheapWitnesses μ t
          (deriv (slopeCost μ) t) θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc))}
  have hsub : regLowFailure μ t (deriv (slopeCost μ) t) s h (c' / scaleR μ s t)
      (C * k * scaleR μ ((s : ℝ) / k) t) ⊆ ⋃ j, E j := by
    intro ω hω
    obtain ⟨j, cells, J, _, hJ, ⟨x, hx, hcell⟩, hsteps, hW⟩ :=
      hstop s k hk hks ((le_max_right ..).trans hm) t ht h ω hω
    have ⟨hfirst, hsecond⟩ := regLow_first_cell
      (show 0 < m from lt_of_lt_of_le (by omega : 0 < N₁) ((le_max_left ..).trans hm)) hθ hx hcell
    exact mem_iUnion.mpr ⟨j, cells, J, hJ, hfirst, hsecond,
      fun l => regLow_mem_stepBox (hsteps l).1 (hsteps l).2, hW⟩
  have hprob (j : ℕ) := regLow_measure_chain hP μ hρ hstep
    (fun a => (hlocal m ((le_max_left ..).trans hm) t ht a).trans (ENNReal.ofReal_le_ofReal hcheap))
    I (j := j) (k := k)
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans
    ((tsum_le_tsum hprob).trans ((regLow_geometric _ (by positivity)).trans ?_)))
  apply ENNReal.ofReal_le_ofReal
  have hkR : (0 : ℝ) ≤ k := by positivity
  have hK : (k : ℝ) ≤ Real.exp k := by linarith only [Real.add_one_le_exp (k : ℝ)]
  have h' : (k : ℝ) * Real.exp (-(ρ * k)) ≤ Real.exp (-(k : ℝ)) := calc
    _ ≤ Real.exp k * Real.exp (-(ρ * k)) := mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hρ hkR])
  calc
    _ ≤ 2 * (((2 / θ + 2) * k) * Real.exp (-(ρ * k))) := by
      gcongr
      exact regLow_card_start hk hks hθ
    _ = (2 * (2 / θ + 2)) * ((k : ℝ) * Real.exp (-(ρ * k))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

end FPPLattice
