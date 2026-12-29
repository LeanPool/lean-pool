/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.VdBK.Witnesses
import LeanPool.FPPFluctuations.Lattice.BK
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Disjoint occurrence bound for run chains

A chain either consists of one run, or starts with a run whose edges are
disjoint from the chain following the first defect. The BK inequality
bounds the probability of the second case by a convolution. Reserving half
of the single-run exponent makes its convolution kernel summable.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set FPPLattice
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.FPP

namespace FPPCurvature.Oriented

private theorem oriented_tsum_int_natAbs (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑' k : ℤ, ENNReal.ofReal q ^ k.natAbs) = ENNReal.ofReal ((1 + q) / (1 - q)) := by
  let f (i : ℕ ⊕ ℕ) := ENNReal.ofReal q ^ (Equiv.intEquivNatSumNat.symm i).natAbs
  calc
    _ = ∑' i, f i := (Equiv.intEquivNatSumNat.symm.tsum_eq _).symm
    _ = (∑' n : ℕ, ENNReal.ofReal q ^ n) + ∑' n : ℕ, ENNReal.ofReal q ^ (n + 1) :=
      Summable.tsum_sum (f := f) CompleteLattice.summable CompleteLattice.summable
    _ = _ := by
      have hden : 0 < 1 - q := sub_pos.mpr hq₁
      have hcast : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
        rw [ENNReal.ofReal_sub 1 hq₀, ENNReal.ofReal_one]
      rw [ENNReal.tsum_geometric, ENNReal.tsum_geometric_add_one, hcast,
        ← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul hq₀,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hden.le) (mul_nonneg hq₀ (inv_nonneg.mpr hden.le))]
      congr 1
      rw [div_eq_mul_inv, add_mul, one_mul]

private theorem oriented_tsum_lattice_exp {a : ℝ} (ha : 0 < a) (x : Vertex 1) :
    (∑' y : Vertex 1, ENNReal.ofReal (Real.exp (-(a * (l1Dist x y : ℝ))))) =
      ENNReal.ofReal (((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ 2) := by
  let xy : Vertex 1 ≃ ℤ × ℤ :=
    { toFun := fun y => (y.1 - x.1, y.2 0 - x.2 0)
      invFun := fun z => vtx (z.1 + x.1) (z.2 + x.2 0)
      left_inv := fun y => Prod.ext (sub_add_cancel _ _) (funext fun j => by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact sub_add_cancel _ _)
      right_inv := fun z => Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _) }
  let q := Real.exp (-a)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hd (y : Vertex 1) : l1Dist x y = (xy y).1.natAbs + (xy y).2.natAbs := by
    rw [l1Dist_comm x y]
    simp [l1Dist, xy]
  have hterms (y : Vertex 1) :
      ENNReal.ofReal (Real.exp (-(a * (l1Dist x y : ℝ)))) =
        ENNReal.ofReal q ^ (xy y).1.natAbs * ENNReal.ofReal q ^ (xy y).2.natAbs := by
    rw [← pow_add, ← ENNReal.ofReal_pow hq₀, ← hd, ← Real.exp_natCast_mul]
    congr 1
    congr 1
    ring
  let f (k : ℤ) := ENNReal.ofReal q ^ k.natAbs
  calc
    _ = ∑' y : Vertex 1, f (xy y).1 * f (xy y).2 := tsum_congr hterms
    _ = ∑' z : ℤ × ℤ, f z.1 * f z.2 := xy.tsum_eq (fun z => f z.1 * f z.2)
    _ = (∑' i : ℤ, f i) ^ 2 := by
      rw [tsum_prod']
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]
    _ = _ := by
      change ((∑' k : ℤ, ENNReal.ofReal q ^ k.natAbs)) ^ 2 = _
      rw [oriented_tsum_int_natAbs q hq₀ hq₁, ← ENNReal.ofReal_pow (by positivity)]

theorem one_le_chainConst (c : ℝ) : 1 ≤ chainConst c := by
  unfold chainConst
  exact le_add_of_nonneg_right (by positivity)

private def oriented_pairWitness (x y v : Vertex 1) (d : Fin 4) (j : ℕ) :
    Fin 2 → Set (Finset (Edge 1) × ℝ) :=
  ![runWitness x y, chainWitness (y + unitStep4 d) v j]

private theorem oriented_chainWitness_zero_subset (x v : Vertex 1) :
    witnessEvent (chainWitness x v 0) ⊆ witnessEvent (runWitness x v) := by
  rintro ω ⟨⟨A, t⟩, ⟨hA, rfl⟩, hcost⟩
  cases hA with
  | run γ hγ => exact ⟨(_, 1 / 2), ⟨⟨γ, hγ, rfl⟩, rfl⟩, hcost⟩

private theorem oriented_chainWitness_succ_subset (x v : Vertex 1) (j : ℕ) :
    witnessEvent (chainWitness x v (j + 1)) ⊆ witnessEvent (runWitness x v) ∪
      ⋃ i : Vertex 1 × Fin 4, disjointWitnessEvent (oriented_pairWitness x i.1 v i.2 j) := by
  rintro ω ⟨⟨A, t⟩, ⟨hA, rfl⟩, hcost⟩
  change ∑ e ∈ A, (ω e : ℝ) < 1 / 2 at hcost
  cases hA with
  | run γ hγ =>
    exact Or.inl ⟨(_, 1 / 2), ⟨⟨γ, hγ, rfl⟩, rfl⟩, hcost⟩
  | @cons a y z j' B γ hγ d hB hdisj =>
    change ∑ e ∈ walkEdgeFinset γ ∪ B, (ω e : ℝ) < 1 / 2 at hcost
    rw [Finset.sum_union hdisj] at hcost
    have hrun : ∑ e ∈ walkEdgeFinset γ, (ω e : ℝ) < 1 / 2 :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => NNReal.coe_nonneg (ω e))).trans_lt hcost
    have htail : ∑ e ∈ B, (ω e : ℝ) < 1 / 2 :=
      (le_add_of_nonneg_left (Finset.sum_nonneg fun e _ => NNReal.coe_nonneg (ω e))).trans_lt hcost
    apply Or.inr
    apply mem_iUnion.2
    refine ⟨(y, d), ![(walkEdgeFinset γ, 1 / 2), (B, 1 / 2)], ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨⟨γ, hγ, rfl⟩, rfl⟩
      · exact ⟨hB, rfl⟩
    · intro k l hkl
      fin_cases k <;> fin_cases l
      · exact (hkl rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hkl rfl).elim
    · intro k
      fin_cases k
      · exact hrun
      · exact htail

private theorem oriented_chain_kernel_le {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (x y v : Vertex 1) (d : Fin 4) :
    Real.exp (-(c * (l1Dist x y : ℝ))) *
        (L * Real.exp (-(c / 2 * (l1Dist (y + unitStep4 d) v : ℝ)))) ≤
      (Real.exp (c / 2) * L * Real.exp (-(c / 2 * (l1Dist x v : ℝ)))) *
        Real.exp (-(c / 2 * (l1Dist x y : ℝ))) := by
  have hdist : (l1Dist x v : ℝ) ≤ l1Dist x y + 1 + l1Dist (y + unitStep4 d) v := by
    have h₁ := l1Dist_triangle x y v
    have h₂ := l1Dist_triangle y (y + unitStep4 d) v
    rw [l1Dist_of_adj (adj_add_unitStep4 y d)] at h₂
    exact_mod_cast (show l1Dist x v ≤ l1Dist x y + 1 + l1Dist (y + unitStep4 d) v by omega)
  have hexp : -(c * (l1Dist x y : ℝ)) - c / 2 * (l1Dist (y + unitStep4 d) v : ℝ) ≤
      c / 2 - c / 2 * (l1Dist x v : ℝ) - c / 2 * (l1Dist x y : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hdist (show 0 ≤ c / 2 by positivity)]
  calc
    _ = L * Real.exp (-(c * (l1Dist x y : ℝ)) - c / 2 * (l1Dist (y + unitStep4 d) v : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ L * Real.exp (c / 2 - c / 2 * (l1Dist x v : ℝ) - c / 2 * (l1Dist x y : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hL
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add]
      ring

private theorem oriented_tsum_chain_kernel {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (x v : Vertex 1) :
    (∑' i : Vertex 1 × Fin 4,
      ENNReal.ofReal ((Real.exp (c / 2) * L * Real.exp (-(c / 2 * (l1Dist x v : ℝ)))) *
        Real.exp (-(c / 2 * (l1Dist x i.1 : ℝ))))) =
      ENNReal.ofReal ((4 * Real.exp (c / 2) *
        ((1 + Real.exp (-(c / 2))) / (1 - Real.exp (-(c / 2)))) ^ 2) *
        L * Real.exp (-(c / 2 * (l1Dist x v : ℝ)))) := by
  let A := Real.exp (c / 2) * L * Real.exp (-(c / 2 * (l1Dist x v : ℝ)))
  let f (y : Vertex 1) := ENNReal.ofReal (Real.exp (-(c / 2 * (l1Dist x y : ℝ))))
  change (∑' i : Vertex 1 × Fin 4, ENNReal.ofReal (A * Real.exp (-(c / 2 * (l1Dist x i.1 : ℝ))))) =
    _
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ A by positivity)]
  change (∑' i : Vertex 1 × Fin 4, ENNReal.ofReal A * f i.1) = _
  rw [tsum_prod']
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_assoc]
  change 4 * ENNReal.ofReal A * (∑' y : Vertex 1, ENNReal.ofReal
    (Real.exp (-(c / 2 * (l1Dist x y : ℝ))))) = _
  rw [oriented_tsum_lattice_exp (by positivity : 0 < c / 2) x]
  have h4 : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  rw [← h4, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [A]
  ring

theorem measure_witnessEvent_chainWitness_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {Q : Measure (Config 1)} (hQ : IsIIDWeights Q F) {c : ℝ} (hc : 0 < c)
    (hrun : ∀ x y : Vertex 1,
      Q (witnessEvent (runWitness x y)) ≤ ENNReal.ofReal (Real.exp (-(c * (l1Dist x y : ℝ)))))
    (j : ℕ) (x v : Vertex 1) :
    Q (witnessEvent (chainWitness x v j)) ≤
      ENNReal.ofReal (chainConst c ^ j * Real.exp (-(c / 2 * (l1Dist x v : ℝ)))) := by
  have hbase (x : Vertex 1) : Q (witnessEvent (runWitness x v)) ≤
      ENNReal.ofReal (Real.exp (-(c / 2 * (l1Dist x v : ℝ)))) :=
    (hrun x v).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Nat.cast_nonneg _)))))
  have hK := one_le_chainConst c
  induction j generalizing x with
  | zero =>
    simpa only [pow_zero, one_mul] using
      (measure_mono (oriented_chainWitness_zero_subset x v)).trans (hbase x)
  | succ j ih =>
    let L := chainConst c ^ j
    have hL : 1 ≤ L := one_le_pow₀ hK
    let B (i : Vertex 1 × Fin 4) := disjointWitnessEvent (oriented_pairWitness x i.1 v i.2 j)
    have hB (i : Vertex 1 × Fin 4) : Q (B i) ≤
        ENNReal.ofReal ((Real.exp (c / 2) * L * Real.exp (-(c / 2 * (l1Dist x v : ℝ)))) *
          Real.exp (-(c / 2 * (l1Dist x i.1 : ℝ)))) := by
      have hbk := measure_disjointWitnessEvent_le hQ (oriented_pairWitness x i.1 v i.2 j)
      rw [Fin.prod_univ_two] at hbk
      refine hbk.trans ?_
      refine (mul_le_mul' (hrun x i.1) (ih (i.1 + unitStep4 i.2))).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (oriented_chain_kernel_le hc (zero_le_one.trans hL) x i.1 v i.2)
    let E := Real.exp (-(c / 2 * (l1Dist x v : ℝ)))
    let R := 4 * Real.exp (c / 2) *
      ((1 + Real.exp (-(c / 2))) / (1 - Real.exp (-(c / 2)))) ^ 2
    have hsum : Q (⋃ i, B i) ≤ ENNReal.ofReal (R * L * E) :=
      (measure_iUnion_le B).trans ((tsum_le_tsum hB).trans_eq
        (oriented_tsum_chain_kernel hc (zero_le_one.trans hL) x v))
    calc
      _ ≤ Q (witnessEvent (runWitness x v) ∪ ⋃ i, B i) :=
        measure_mono (oriented_chainWitness_succ_subset x v j)
      _ ≤ Q (witnessEvent (runWitness x v)) + Q (⋃ i, B i) := measure_union_le _ _
      _ ≤ ENNReal.ofReal E + ENNReal.ofReal (R * L * E) := add_le_add (hbase x) hsum
      _ ≤ _ := by
        have hE : 0 ≤ E := Real.exp_nonneg _
        have hR : 0 ≤ R := by positivity
        have hL₀ : 0 ≤ L := zero_le_one.trans hL
        rw [← ENNReal.ofReal_add hE (mul_nonneg (mul_nonneg hR hL₀) hE)]
        apply ENNReal.ofReal_le_ofReal
        rw [pow_succ]
        change E + R * L * E ≤ L * (1 + R) * E
        calc
          _ ≤ L * E + R * L * E := add_le_add_left (le_mul_of_one_le_left hE hL) _
          _ = _ := by ring

end FPPCurvature.Oriented
