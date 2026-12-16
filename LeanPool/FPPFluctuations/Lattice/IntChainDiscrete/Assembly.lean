/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Costs
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import LeanPool.FPPFluctuations.Lattice.IntCuts.Localization
import Mathlib.Tactic.Linarith

/-! Deterministic estimates for the strip costs at first-hit cuts. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- The longitudinal column of a face of the chain. -/
@[expose] def intChainColumn (n i : ℕ) : ℤ := (i : ℤ) * n

theorem int_chain_column_succ (n i : ℕ) : intChainColumn n (i + 1) = intChainColumn n i + n := by
  simp only [intChainColumn, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem int_chain_gap {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    intChainColumn n i + 2 ≤ intChainColumn n (i + 1) := by
  rw [int_chain_column_succ]
  exact add_le_add_right (by exact_mod_cast hn) _

theorem int_chain_disjoint (n k : ℕ) :
    Pairwise fun i j : Fin k => intChainColumn n (i.val + 1) ≤ intChainColumn n j.val ∨
      intChainColumn n (j.val + 1) ≤ intChainColumn n i.val := by
  have hh (i j : Fin k) (h : i < j) : intChainColumn n (i.val + 1) ≤ intChainColumn n j.val :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Int.natCast_nonneg n)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hh i j h)
  · exact Or.inr (hh j i h)

theorem int_chain_floor_mem_interval {R : ℝ} {x : ℝ} (hx : |x| ≤ R) :
    ⌊x⌋ ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉ := by
  exact Finset.mem_Icc.mpr
    ⟨Int.le_floor.mpr (by push_cast; linarith only [(abs_le.mp hx).1, Int.le_ceil R]),
      by exact_mod_cast ((Int.floor_le x).trans ((abs_le.mp hx).2.trans (Int.le_ceil R)))⟩

theorem int_chain_bounds_of_cuts
    (μ : PtNorm 1) (t b q w γ c C H R v : ℝ) (hq : 0 < q) (hw : 0 < w)
    (hw₁ : 1 ≤ w) (hc : 0 < c) (hH : 0 ≤ H) (hR : 0 ≤ R) (hv : 0 ≤ v) (hγ : |γ| ≤ 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (W : IntCutWalks n k) (ω : Config 1)
    (hu₀ : W.height 0 = 0)
    (huₖ : W.height (Fin.last k) = round (((k * n : ℕ) : ℝ) * t))
    (hmin : (∑ j : Fin k, walkCost ω (W.piece j)) = passageTime ω 0
      (vtx (k * n : ℕ) (round (((k * n : ℕ) : ℝ) * t)))) :
    let y := vtx (k * n : ℕ) (round (((k * n : ℕ) : ℝ) * t))
    let x := fun i : Fin (k + 1) => intSpace t w hw (intChainColumn n i.val) (W.height i)
    let L := fun i : Fin k => intChainColumn n i.val
    let N := fun i : Fin k => intChainColumn n (i.val + 1)
    let Z := fun (i : Fin k) (a : ℤ) =>
      intStripDeficit μ t b q w c hq hw (L i) (N i) a (int_chain_gap hn i.val) ω
    let M := v + 2 * R
    let D := (H + 1 + C + c) / (c / 2)
    let B := (H + 2) * Real.sqrt k + M * k + M
    ((passageTime ω 0 y : ℝ) - scLinear μ t b y) / q ≤ H * Real.sqrt k →
    (∀ i, |x i| ≤ R) →
    (∀ i a, Z i a < ⊤) →
    (∀ a : Fin (k + 1) → ℤ, a 0 = 0 →
      ∑ i : Fin k, (Z i (a i.castSucc)).toReal ≤ C * k + (c / 2) * intVariation a) →
    (∀ i a, a ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉ → (Z i a).toReal ≤ v) →
    (∀ i : Fin k,
      stripTime (L i) (N i) ω (vtx (L i) (W.height i.castSucc)) (vtx (N i) (W.height i.succ)) ≤
        (passageTime ω (vtx (L i) (W.height i.castSucc)) (vtx (N i) (W.height i.succ)) : ℝ≥0∞) +
          ENNReal.ofReal ((1 / (k : ℝ)) * q)) →
    ∃ (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
      a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
      (∀ i, |z i| ≤ B ∧ intEpiReach (intGridEpi μ t b q w hq hw (L i) (N i) ω)
        (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
      ∑ i : Fin k, z i ≤ (H + 2) * Real.sqrt k := by
  intro y x L N Z M D B htotal hx hfin hsparse hlocal hcompare
  let a (i : Fin (k + 1)) := ⌊x i⌋
  let r (i : Fin k) := intChainStripCost μ t b q (L i) (N i)
    (W.height i.castSucc) (W.height i.succ) ω
  let z (i : Fin k) := r i - γ * (x i.succ - x i.castSucc)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hkR
  have hsk : 1 ≤ Real.sqrt (k : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hkR
  have hsle : Real.sqrt (k : ℝ) ≤ k := by
    conv_rhs => rw [← Real.sq_sqrt hk₀.le]
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hsk (Real.sqrt_nonneg (k : ℝ))
  have hx₀ : x 0 = 0 := by simp [x, intChainColumn, hu₀, intSpace, scCoordY, vtx]
  have ha₀ : a 0 = 0 := by simp [a, hx₀]
  have hl (i : Fin k) : c * |x i.succ - x i.castSucc| - (Z i (a i.castSucc)).toReal ≤ r i := by
    simpa only [r, x, L, N, Z, Fin.val_castSucc, Fin.val_succ] using
      int_chain_stripCost_lower μ t b q w c hq hw (L i) (N i)
        (W.height i.castSucc) (W.height i.succ) (a i.castSucc) (int_chain_gap hn i.val) ω
        (intCut_mem_floor_cell (x i.castSucc)) (hfin i (a i.castSucc))
  have hr (i : Fin k) : r i ≤
      ((walkCost ω (W.piece i) : ℝ) -
        scLinear μ t b (vtx ((i.val : ℤ) * n + n) (W.height i.succ) -
          vtx ((i.val : ℤ) * n) (W.height i.castSucc))) / q + 1 / k := by
    have h := hcompare i
    dsimp only [N, L] at h
    rw [int_chain_column_succ, intChainColumn] at h
    simpa only [r, L, N, intChainColumn, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      int_chain_stripCost_le_walkCost μ t b q (1 / (k : ℝ)) hq (by positivity)
        _ _ _ _ ω (W.piece i) h
  have hrsum : ∑ i, r i ≤ H * Real.sqrt k + 1 := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hr i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, mul_one_div, div_self hk₀.ne'] at h
    rw [intCut_sum_reduced μ t b q W ω hu₀ huₖ hmin] at h
    exact h.trans (add_le_add_left htotal _)
  have hvar : (intVariation a : ℝ) ≤ D * k :=
    int_chain_variation_le x r (fun i => (Z i (a i.castSucc)).toReal) hc
      (hrsum.trans (by linarith only [mul_le_mul_of_nonneg_left hsle hH, hkR]))
      (hsparse a ha₀) hl
  have hround : |x (Fin.last k)| ≤ 1 := by
    change |((W.height (Fin.last k) : ℝ) - t * (intChainColumn n k : ℤ)) / w| ≤ 1
    rw [huₖ, intChainColumn, ← Nat.cast_mul, abs_div, abs_of_nonneg hw.le, div_le_iff₀ hw, one_mul]
    exact (intCut_round_error (k * n) t).trans (by linarith only [hw₁])
  have hzsum : (∑ i, z i) ≤ (H + 2) * Real.sqrt k := by
    have htilt : |γ * x (Fin.last k)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hγ hround (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, int_chain_sum_diff, hx₀, sub_zero]
    linarith only [hrsum, (abs_le.mp htilt).1, hsk]
  have hzlo (i : Fin k) : -M ≤ z i := by
    have hcell := int_chain_floor_mem_interval (hx i.castSucc)
    have hcut : |x i.succ - x i.castSucc| ≤ 2 * R := by
      linarith only [abs_sub_le (x i.succ) 0 (x i.castSucc), hx i.succ, hx i.castSucc,
        show |x i.succ - 0| = |x i.succ| by rw [sub_zero],
        show |0 - x i.castSucc| = |x i.castSucc| by rw [zero_sub, abs_neg]]
    have htilt : γ * (x i.succ - x i.castSucc) ≤ 2 * R := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hγ hcut (abs_nonneg _) zero_le_one
    dsimp only [M, z]
    linarith only [hlocal i _ hcell, hl i, htilt, mul_nonneg hc.le (abs_nonneg (x i.succ - x
      i.castSucc))]
  refine ⟨z, a, ha₀, fun i => intCut_mem_floor_cell (x i), hvar, ?_, hzsum⟩
  intro i
  refine ⟨int_chain_abs_le_of_sum z M ((H + 2) * Real.sqrt k)
    (by dsimp only [M]; positivity) (by positivity) hzlo hzsum i, ?_⟩
  apply (int_chain_gridEpi_reach_iff μ t b q w hq hw (int_chain_gap hn i.val)
    (W.height i.castSucc) (W.height i.succ) ω _).2
  simp only [z, sub_add_cancel]
  exact le_rfl

end FPPLattice
