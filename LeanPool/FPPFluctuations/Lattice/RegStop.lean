/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegStop.Scale
import LeanPool.FPPFluctuations.Lattice.RegStop.Witness
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! # Stopping and counting for full-plane violations

A path violating the lower bound in regularity.tex, lines 254–265, contains
many disjoint bad pieces, by the stopping argument on lines 291–305.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Full-plane violation with a starting height in [h,h+W_s]. -/
@[expose] noncomputable def regLowFailure (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h c d : ℝ) :
    Set (Config 1) :=
  {ω | ∃ (x y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 x) (vtx s y)),
    (x : ℝ) ∈ Set.Icc h (h + scaleR μ s t ^ 2) ∧
    (walkCost ω p : ℝ) - regLinear μ t b (vtx 0 x) (vtx s y) <
      c * |regTransverse t (vtx 0 x) (vtx s y)| - d}

/-- Full-plane violation with a terminal height in [h,h+W_s]. -/
@[expose] noncomputable def regLowTerminalFailure (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h c d : ℝ) :
    Set (Config 1) :=
  {ω | ∃ (x y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 x) (vtx s y)),
    (y : ℝ) ∈ Set.Icc h (h + scaleR μ s t ^ 2) ∧
    (walkCost ω p : ℝ) - regLinear μ t b (vtx 0 x) (vtx s y) <
      c * |regTransverse t (vtx 0 x) (vtx s y)| - d}

private theorem regStop_floor_bounds {s k : ℕ} (hk : 0 < k) (hm : 1 ≤ s / k) :
    ((s / k : ℕ) : ℝ) ≤ (s : ℝ) / k ∧ (s : ℝ) < 2 * k * ((s / k : ℕ) : ℝ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdiv := Nat.mod_add_div s k
  have hmod := Nat.mod_lt s hk
  have hmul := Nat.mul_le_mul_left k hm
  have hsmall : k * (s / k) ≤ s := by omega
  have hlarge : s < k * (s / k) + k * (s / k) := by
    rw [Nat.mul_one] at hmul
    omega
  constructor
  · apply (le_div_iff₀ hkR).2
    rw [mul_comm]
    exact_mod_cast hsmall
  · rw [two_mul, add_mul]
    exact_mod_cast hlarge

private theorem regStop_count_lt_succ {s j g B k : ℕ} {m : ℝ} (hm : 0 < m)
    (hs : (s : ℝ) < 2 * k * m)
    (h : (j : ℝ) * m ≤ s + (2 * g + 2 * B + 2) * m) :
    j ≤ 2 * k + 2 * g + 2 * B + 1 := by
  have hstrict : (j : ℝ) * m < (2 * k + 2 * g + 2 * B + 2) * m := by
    linarith only [h, hs]
  have hnat : j < 2 * k + 2 * g + 2 * B + 2 := by
    exact_mod_cast lt_of_mul_lt_mul_right hstrict hm.le
  omega

private theorem regStop_scaled_displacement {a D q Q P : ℝ} {j : ℕ}
    (ha : 0 < a) (hD : 0 < D + 1) (hq : 0 < q) (hqQ : q ≤ Q)
    (hP : |P| ≤ (j : ℝ) * (D + 1) * q ^ 2) :
    (a / (D + 1)) / Q * |P| ≤ a * q * j := by
  have hQ := hq.trans_le hqQ
  calc
    (a / (D + 1)) / Q * |P| ≤ (a / (D + 1)) / Q * ((j : ℝ) * (D + 1) * q ^ 2) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (a * q * j) * (q / Q) := by field_simp
    _ ≤ a * q * j := mul_le_of_le_one_right (by positivity) ((div_le_one hQ).2 hqQ)

theorem reg_lowFailure_disjoint_pieces (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (θ D : ℝ) (hθ : 0 < θ) (hD : 1 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (s k : ℕ), 1 ≤ k → k ≤ s → N ≤ s / k →
      ∀ t : ℝ, |t| ≤ 1 → ∀ h : ℝ, ∀ ω : Config 1,
      let m := s / k
      let b := deriv (slopeCost μ) t
      ω ∈ regLowFailure μ t b s h (c / scaleR μ s t) (C * k * scaleR μ ((s : ℝ) / k) t) →
      ∃ (j : ℕ) (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
        0 < j ∧ j + k < 100 * J.card ∧
        (∃ x : ℤ, (x : ℝ) ∈ Set.Icc h (h + scaleR μ s t ^ 2) ∧
          regInCell m μ t θ (cells 0) (vtx 0 x)) ∧
        (∀ l : Fin j,
          |((cells l.succ).1 : ℝ) - (cells l.castSucc).1| ≤ 1 + 1 / θ ∧
          |((cells l.succ).2 : ℝ) - (cells l.castSucc).2| ≤ 1 + (D + 1) / θ) ∧
        ω ∈ disjointWitnessEvent (fun l : Fin J.card =>
          regCheapWitnesses μ t b θ D m (cells ((J.orderIsoOfFin rfl l).val).castSucc)) := by
  classical
  let a := D ^ (4 / 5 : ℝ)
  have ha₁ : 1 ≤ a := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hD (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hR : 0 < regStopEdgeBound μ + 2 := by
    linarith only [regStop_edgeBound_nonneg μ]
  obtain ⟨N, hN, hscale⟩ := regStop_scaleR_uniform_lower μ hd hR
  refine ⟨a / (D + 1), 20 * a, by positivity, by positivity, N, hN, ?_⟩
  intro s k hk hks hmN t ht h ω m b hfail
  let q := scaleR μ m t
  let A := a * q
  have hm₂ : 2 ≤ m := hN.trans hmN
  have hm : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < s := hk.trans hks
  have hm_le_s : m ≤ s := Nat.div_le_self _ _
  have ⟨hm_le_frac, hslt⟩ := regStop_floor_bounds hk (show 1 ≤ s / k from by omega)
  have hq : 0 < q := (Provider.scaleR_spec μ hmR t).1
  have hqlo : regStopEdgeBound μ + 2 ≤ q := hscale m hmN t ht
  have hA : 0 < A := mul_pos ha hq
  have hq₂ : 2 ≤ q ^ 2 := by
    have hq2 : 2 ≤ q := by linarith only [hqlo, regStop_edgeBound_nonneg μ]
    nlinarith only [hq2, mul_le_mul_of_nonneg_right hq2 hq.le]
  have hEdge : regStopEdgeBound μ ≤ A :=
    (show regStopEdgeBound μ ≤ q by linarith only [hqlo]).trans
      (by simpa only [one_mul, A] using mul_le_mul_of_nonneg_right ha₁ hq.le)
  obtain ⟨x, y, p, hx, hp⟩ := hfail
  let γ : (latticeGraph 1).Walk (vtx 0 x) (vtx s y) := p.toPath
  have hγ : γ.IsPath := p.toPath.property
  have hγp : (walkCost ω γ : ℝ) ≤ walkCost ω p := by
    exact_mod_cast walkCost_toPath_le ω p
  have hγpos : 0 < γ.length := by
    by_contra! hlen
    have he := congrArg Prod.fst (γ.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
    change (0 : ℤ) = (s : ℤ) at he
    omega
  obtain ⟨T⟩ := regStop_partition μ ht (regStop_abs_deriv_le μ (hd t)) ω hm hDp hq₂ hA hEdge γ hγ
  obtain ⟨g, hcount, hcost, htrans⟩ := regStop_partition_bounds T hmR
  have hdx : regStopDx (vtx 0 x) (vtx s y) = (s : ℝ) := by
    simp only [regStopDx, vtx, Int.cast_natCast, Int.cast_zero, sub_zero]
  rw [hdx] at hcount
  have hjbound := regStop_count_lt_succ hmR hslt hcount
  have hbad : T.size + k < 100 * (regStopBadIndices T).card := by
    by_contra! hB
    have hlow := regStop_cost_lower_of_few_bad hA hk hjbound hcost hB
    have hqm : q ≤ scaleR μ s t := scaleR_mono μ hmR (by exact_mod_cast hm_le_s) t
    have hqk : q ≤ scaleR μ ((s : ℝ) / k) t := scaleR_mono μ hmR hm_le_frac t
    have hposTerm := regStop_scaled_displacement ha (by positivity : 0 < D + 1) hq hqm htrans
    have hnegTerm : 20 * A * k ≤ 20 * a * k * scaleR μ ((s : ℝ) / k) t := by
      have hh := mul_le_mul_of_nonneg_left hqk (by positivity : 0 ≤ 20 * a * (k : ℝ))
      simpa only [A, mul_assoc, mul_comm, mul_left_comm] using hh
    change (walkCost ω γ : ℝ) - regLinear μ t b (vtx 0 x) (vtx s y) ≥ _ at hlow
    change (walkCost ω p : ℝ) - regLinear μ t b (vtx 0 x) (vtx s y) <
      (a / (D + 1)) / scaleR μ s t * |regTransverse t (vtx 0 x) (vtx s y)| -
        20 * a * k * scaleR μ ((s : ℝ) / k) t at hp
    change _ ≤ A * T.size at hposTerm
    linarith only [hγp, hp, hlow, hposTerm, hnegTerm]
  obtain ⟨cells, hstart, hstep, hwitness⟩ := regStop_partition_witnesses T hmR hq hθ hA
  exact ⟨T.size, cells, regStopBadIndices T, T.nonempty hγpos, hbad,
    ⟨x, hx, hstart⟩, hstep, hwitness⟩

end FPPLattice
