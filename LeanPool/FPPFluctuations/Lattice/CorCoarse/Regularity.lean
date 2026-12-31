/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Probability
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Bounds
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Finite edge support and dyadic regularity for the coarse corridor tests. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corInternalEdges_finite {B : Set (Vertex 1)} (hB : B.Finite) :
    (corInternalEdges B).Finite := by
  let f (z : Vertex 1 × Vertex 1) : Sym2 (Vertex 1) := s(z.1, z.2)
  refine (((hB.prod hB).image f).preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  change (e : Sym2 (Vertex 1)) ∈ f '' (B ×ˢ B)
  have he' : ∀ x ∈ (e : Sym2 (Vertex 1)), x ∈ B := he
  clear he
  revert he'
  induction (e : Sym2 (Vertex 1)) using Sym2.inductionOn with
  | _ u v =>
    intro h
    exact ⟨(u, v), ⟨h u (Sym2.mem_mk_left _ _), h v (Sym2.mem_mk_right _ _)⟩, rfl⟩

theorem corRegularAbove_congr {μ : PtNorm 1} {k N : ℤ} {ε C : ℝ} {K : ℕ}
    {ω ξ : Config 1} {p : Vertex 1} {r : ℕ}
    (h : ∀ j : ℕ, r ≤ 2 ^ j → ∀ e ∈ corInternalEdges (corBox k p (K * 2 ^ j)), ω e = ξ e) :
    corRegularAbove μ k N ε C K ω p r ↔ corRegularAbove μ k N ε C K ξ p r := by
  constructor
  · intro hω j hj
    exact (corCoarse_congr (h j hj)).mp (hω j hj)
  · intro hξ j hj
    exact (corCoarse_congr (h j hj)).mpr (hξ j hj)

theorem corRegularAbove_finite_failures {μ : PtNorm 1} {k N : ℤ} {ε C : ℝ} {K : ℕ}
    {ω : Config 1} {p : Vertex 1} {r : ℕ} (h : corRegularAbove μ k N ε C K ω p r) :
    {j : ℕ | ¬corCoarse μ k N ε C K ω p (2 ^ j)}.Finite := by
  refine (Finset.range r).finite_toSet.subset ?_
  intro j hj
  apply Finset.mem_range.mpr
  by_contra! hle
  exact hj (h j (hle.trans j.lt_two_pow_self.le))

/-- Almost surely, each center in the strip passes the certificates from some dyadic scale onward.
-/
theorem corCoarse_ae_exists_regularAbove (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ 2 ≤ K ∧
      ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ᵐ ω ∂P, ∀ p : Vertex 1, corInStrip k 0 N p →
          ∃ j : ℕ, corRegularAbove μ k N ε C K ω p (2 ^ j) := by
  obtain ⟨D, c, C, K, r₀, hD, hc, hC, hK, _, htail⟩ :=
    corCoarse_measure_compl_le F hexp hzero P hP μ hμ ε hε
  refine ⟨C, K, hC, hK, fun k N hk hN => ae_all_iff.mpr ?_⟩
  intro p
  by_cases hp : corInStrip k 0 N p
  · let E (j : ℕ) := {ω | ¬corCoarse μ k N ε C K ω p (2 ^ (j + r₀))}
    let f (j : ℕ) := D * Real.exp (-(c * (j : ℝ)))
    have hf : Summable f := by
      have he := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
      simpa only [f, mul_comm _ (-c), neg_mul] using he.mul_left D
    have hsum : (∑' j, P (E j)) ≤ ENNReal.ofReal (∑' j, f j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hD.le (Real.exp_nonneg _)) hf]
      apply tsum_le_tsum
      intro j
      have hrad : j + r₀ ≤ 2 ^ (j + r₀) := (j + r₀).lt_two_pow_self.le
      refine ((htail k N hk hN p hp _ (by omega)).2).trans (ENNReal.ofReal_le_ofReal ?_)
      have hj : (j : ℝ) ≤ ((2 ^ (j + r₀) : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ 2 ^ (j + r₀) by omega)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hj hc.le))) hD.le
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)]
      with ω hω _
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hω
    refine ⟨j₀ + r₀, fun j hj => ?_⟩
    have hj' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hj
    have h := hj₀ (j - r₀) (by omega)
    have hshift : j - r₀ + r₀ = j := by omega
    simpa only [E, hshift, mem_ofPred_eq, not_not] using h
  · exact Eventually.of_forall fun _ h => (hp h).elim

private theorem corCoarse_exists_dyadic_ge {s : ℕ} (hs : 1 ≤ s) :
    ∃ j : ℕ, s ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * s := by
  classical
  have hex : ∃ j : ℕ, s ≤ 2 ^ j := ⟨s, s.lt_two_pow_self.le⟩
  let j := Nat.find hex
  refine ⟨j, Nat.find_spec hex, ?_⟩
  by_cases hj : j = 0
  · rw [hj, pow_zero]
    omega
  · have hj' : j - 1 + 1 = j := by omega
    have hlt : 2 ^ (j - 1) < s := lt_of_not_ge (Nat.find_min hex (by omega))
    calc
      _ = 2 ^ (j - 1) * 2 := by rw [← pow_succ, hj']
      _ ≤ _ := by omega

/-- At intermediate radii, use the next tested radius to bound the tolerance and cost. -/
theorem corRegularAbove_time_bounds {μ : PtNorm 1} {k N : ℤ} {ε C : ℝ} {K : ℕ}
    {ω : Config 1} {p : Vertex 1} {r s : ℕ} (hk : |k| ≤ 1) (hK : 2 ≤ K)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (h : corRegularAbove μ k N ε C K ω p r)
    (hrs : r ≤ s) (hs : 1 ≤ s)
    {x y : Vertex 1} (hx : x ∈ corBox k p s) (hy : y ∈ corBox k p s)
    (hxs : corInStrip k 0 N x) (hys : corInStrip k 0 N y) :
    ((μ.val (point (y - x)) - 2 * ε * s : ℝ) : EReal) ≤ (corTime k 0 N ω x y : EReal) ∧
    corTime k 0 N ω x y ≤ ENNReal.ofReal (2 * C * s) := by
  obtain ⟨j, hj, hj'⟩ := corCoarse_exists_dyadic_ge hs
  obtain ⟨hlo, hup⟩ := corCoarse_time_bounds hk hK (hs.trans hj) (h j (hrs.trans hj))
    (corCoarse_box_mono hj hx) (corCoarse_box_mono hj hy) hxs hys
  have hs' : ((2 ^ j : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hj'
  refine ⟨(EReal.coe_le_coe_iff.mpr ?_).trans hlo, hup.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · linarith only [mul_le_mul_of_nonneg_left hs' hε]
  · linarith only [mul_le_mul_of_nonneg_left hs' hC]

end FPPLattice
