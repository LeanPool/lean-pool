/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorFill.UpperPair
import LeanPool.FPPFluctuations.Lattice.CorFill.Chord
import LeanPool.FPPFluctuations.Lattice.CorFill.Lower
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Geometry.Classical
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Simultaneous control of all confined paths needed for the fine upper certificate. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Paper.Proofs.Geometry

private theorem corFill_mem_cheapPath_append {A : Set (Edge 1)} {x y z : Vertex 1}
    {ω : Config 1} {a b : ℝ} (hx : ω ∈ corCheapPath A x y a)
    (hy : ω ∈ corCheapPath A y z b) :
    ω ∈ corCheapPath A x z (a + b) := by
  obtain ⟨γ, _, hγ, hγcost⟩ := hx
  obtain ⟨η, _, hη, hηcost⟩ := hy
  refine ⟨(γ.append η).bypass, (γ.append η).bypass_isPath, (hγ.append hη).bypass, ?_⟩
  refine (NNReal.coe_le_coe.mpr (walkCost_bypass_le ω (γ.append η))).trans ?_
  rw [walkCost_append, NNReal.coe_add]
  exact add_le_add hγcost hηcost

private theorem corFill_cheapPath_mono_cost {A : Set (Edge 1)} {x y : Vertex 1}
    {ω : Config 1} {a b : ℝ} (hab : a ≤ b) (hω : ω ∈ corCheapPath A x y a) :
    ω ∈ corCheapPath A x y b := by
  obtain ⟨γ, hp, hγ, hc⟩ := hω
  exact ⟨γ, hp, hγ, hc.trans hab⟩

private theorem corFill_cheapPath_chord {A : Set (Edge 1)} (μ : PtNorm 1) (k : ℤ)
    (hk : |k| ≤ 1) (x y : Vertex 1) {n : ℕ} (hn : 0 < n) (δ : ℝ) (ω : Config 1)
    (hω : ∀ i < n, ω ∈ corCheapPath A (corFillChordVertex k x y n i)
      (corFillChordVertex k x y n (i + 1))
      (μ.val (point (corFillChordVertex k x y n (i + 1) - corFillChordVertex k x y n i)) + δ)) :
    ω ∈ corCheapPath A x y (μ.val (point (y - x)) + n * (2 * μ.val (pt2 1 0) + μ.val (pt2 0 1) +
        δ)) := by
  let V := corFillChordVertex k x y n
  let e := 2 * μ.val (pt2 1 0) + μ.val (pt2 0 1) + δ
  let b := μ.val (point (y - x)) / n + e
  have H (i : ℕ) (hi : i ≤ n) : ω ∈ corCheapPath A x (V i) (i * b) := by
    induction i with
    | zero =>
      rw [show V 0 = x from corFillChordVertex_zero k x y n, Nat.cast_zero, zero_mul]
      exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, corWalkIn.nil A x, le_refl (0 : ℝ)⟩
    | succ i ih =>
      have hstep := corFillChordVertex_seminorm_step μ.val hk x y hn i
      have hw : ω ∈ corCheapPath A (V i) (V (i + 1)) b :=
        corFill_cheapPath_mono_cost (show _ ≤ b by dsimp only [b, e]; linarith) (hω i (by omega))
      convert corFill_mem_cheapPath_append (ih (by omega)) hw using 2
      push_cast
      ring
  have hend : V n = y := corFillChordVertex_end k x y hn
  have hbudget : (n : ℝ) * b = μ.val (point (y - x)) + n * e := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    dsimp only [b]
    field_simp
  simpa only [hend, hbudget, e] using H n le_rfl

private theorem corFill_offset_norm_le {k : ℤ} (hk : |k| ≤ 1) {y z : Vertex 1} {m : ℕ}
    (hl : |corColumn k z - corColumn k y| ≤ m) (hj : |z.2 0 - y.2 0| ≤ m) :
    ‖point z - point y‖ ≤ 3 * m := by
  have hrad : corRadius k (z - y) ≤ m := by
    unfold corRadius
    rw [corColumn_sub, Prod.snd_sub, Pi.sub_apply]
    rw [← Int.natCast_natAbs] at hl hj
    exact max_le (by exact_mod_cast hl) (by exact_mod_cast hj)
  have heq : l1Dist 0 (z - y) = l1Norm (z - y) := by
    change (0 - (z - y).1).natAbs + (∑ i : Fin 1, (0 - (z - y).2 i).natAbs) = _
    simp only [zero_sub, Int.natAbs_neg, l1Norm]
  rw [← point_sub]
  refine (norm_point_le_l1Dist _).trans ?_
  rw [heq]
  exact_mod_cast (cor_l1Norm_le hk (z - y)).trans (Nat.mul_le_mul_left 3 hrad)

theorem corFill_measure_not_upper_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a B c : ℝ, 0 < a ∧ 0 < B ∧ 0 < c ∧
      ∀ {k N : ℤ} {p : Vertex 1} {r m n : ℕ} {u v δ d : ℝ},
        |k| ≤ 1 → 2 * (m : ℤ) ≤ N → corInStrip k 0 N p →
        1 ≤ m → 2 * m ≤ r → 0 < n → 1 ≤ v →
        6 * (r : ℝ) / n + 3 ≤ d → B * d + δ ≤ a * m →
        B * (Real.sqrt (d * v) + v + (1 + d) ^ (3 / 4 : ℝ)) ≤ δ →
        B * m + n * (B + δ) ≤ u →
        P {ω | ¬corFineUpper μ k N p r u ω} ≤
          ENNReal.ofReal ((2 * (r : ℝ) + 1)^4) *
            (ENNReal.ofReal (Real.exp (-v)) + ENNReal.ofReal (B * Real.exp (-(c * m)))) := by
  obtain ⟨B₀, c₀, hB₀, hc₀, hconnector⟩ := corFill_measure_not_connector_le F hexp P hP
  obtain ⟨a, B₁, c₁, ha, hB₁, hc₁, hshort⟩ :=
    corFill_measure_not_short_path_le F hexp hzero P hP μ hμ
  obtain ⟨M, hM, hnorm⟩ := locTest_timeConstant_le F ⟨hexp, hzero⟩
  let e := 2 * μ.val (pt2 1 0) + μ.val (pt2 0 1)
  let B := max (B₀ + B₁) (max (2 * B₀ + 6 * M) e)
  let c := min c₀ c₁
  have hBB : B₀ + B₁ ≤ B := le_max_left ..
  have hB := (show 0 < B₀ + B₁ by positivity).trans_le hBB
  have hB₁' : B₁ ≤ B := by linarith
  have hc : 0 < c := lt_min hc₀ hc₁
  refine ⟨a, B, c, ha, hB, hc, ?_⟩
  intro k N p r m n u v δ d hk hN hp hm hr hn hv hdist hcost hthreshold hu
  have hd : 0 ≤ d := (by positivity : 0 ≤ 6 * (r : ℝ) / n + 3).trans hdist
  have hv₀ : 0 ≤ v := by linarith
  let A := corFillEdges k N p r
  let E (x y : Vertex 1) : Set (Config 1) :=
    {ω | corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
      |corColumn k y - corColumn k x| ≤ m ∧ |y.2 0 - x.2 0| ≤ m ∧
      ω ∉ corCheapPath A x y (B₀ * m)}
  let G (x y : Vertex 1) : Set (Config 1) :=
    {ω | corFillInterior k N p r m x ∧ ‖point y - point x‖ ≤ d ∧
      ω ∉ corCheapPath A x y (μ.val (point (y - x)) + δ)}
  have hrate (b : ℝ) (hb : c ≤ b) : Real.exp (-(b * m)) ≤ Real.exp (-(c * m)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
  have hsub : {ω | ¬corFineUpper μ k N p r u ω} ⊆
      {ω | ∃ x ∈ corBox k p r, ∃ y ∈ corBox k p r, ω ∈ E x y ∪ G x y} := by
    intro ω hbad
    by_contra hgood
    apply hbad
    have htests (x : Vertex 1) (hx : x ∈ corBox k p r) (y : Vertex 1) (hy : y ∈ corBox k p r) :
        ω ∉ E x y ∧ ω ∉ G x y :=
      ⟨fun h => hgood ⟨x, hx, y, hy, Or.inl h⟩, fun h => hgood ⟨x, hx, y, hy, Or.inr h⟩⟩
    intro x hx y hy hxs hys
    obtain ⟨x', hx', hxl, hxj⟩ := corFill_exists_interior hr hN hp hx hxs
    obtain ⟨y', hy', hyl, hyj⟩ := corFill_exists_interior hr hN hp hy hys
    obtain ⟨hx'b, hx's⟩ := corFillInterior_mem hx'
    obtain ⟨hy'b, hy's⟩ := corFillInterior_mem hy'
    have hleft : ω ∈ corCheapPath A x x' (B₀ * m) := by
      by_contra hf
      exact (htests x hx x' hx'b).1 ⟨hxs, hx's, hxl, hxj, hf⟩
    rw [abs_sub_comm] at hyl hyj
    have hright : ω ∈ corCheapPath A y' y (B₀ * m) := by
      by_contra hf
      exact (htests y' hy'b y hy).1 ⟨hy's, hys, hyl, hyj, hf⟩
    have hchord := corFill_cheapPath_chord (A := A) μ k hk x' y' hn δ ω (fun i hi => by
      have hWi := corFillChordVertex_interior hn hi.le hx' hy'
      have hWj := corFillChordVertex_interior hn hi hx' hy'
      have hnorm' := corFillChordVertex_norm_step hk x' y' hn i
      have hdist' := corCoarse_chord_norm_le hk hx'b hy'b
      have hstep := hnorm'.trans ((add_le_add
        (div_le_div_of_nonneg_right hdist' (Nat.cast_nonneg _)) (le_refl 3)).trans hdist)
      by_contra hf
      exact (htests _ (corFillInterior_mem hWi).1 _ (corFillInterior_mem hWj).1).2 ⟨hWi, hstep, hf⟩)
    have htriangle : μ.val (point (y' - x')) ≤
        μ.val (point (y - x)) + 6 * M * m := by
      have heq : y' - x' = (y' - y) + (y - x) + (x - x') := by abel
      have hu₁ := (hnorm P hP μ hμ y y').trans (mul_le_mul_of_nonneg_left
        (corFill_offset_norm_le hk (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])) hM.le)
      have hu₂ := (hnorm P hP μ hμ x' x).trans (mul_le_mul_of_nonneg_left
        (corFill_offset_norm_le hk (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])) hM.le)
      rw [← point_sub] at hu₁ hu₂
      rw [heq, point_add, point_add]
      have h₁ := map_add_le_add μ.val (point (y' - y)) (point (y - x))
      have h₂ := map_add_le_add μ.val (point (y' - y) + point (y - x)) (point (x - x'))
      linarith
    refine corFill_cheapPath_mono_cost ?_ (corFill_mem_cheapPath_append
      (corFill_mem_cheapPath_append hleft hchord) hright)
    have h₁ := mul_le_mul_of_nonneg_right
      ((le_max_left (2 * B₀ + 6 * M) e).trans (le_max_right (B₀ + B₁) _)) (Nat.cast_nonneg (α :=
        ℝ) m)
    have h₂ := mul_le_mul_of_nonneg_left
      (add_le_add_right ((le_max_right (2 * B₀ + 6 * M) e).trans (le_max_right (B₀ + B₁) _)) δ)
      (Nat.cast_nonneg (α := ℝ) n)
    change B₀ * m + (μ.val (point (y' - x')) + n * (e + δ)) + B₀ * m ≤ _
    nlinarith only [htriangle, h₁, h₂, hu]
  refine (measure_mono hsub).trans (corFill_measure_box_pair_union_le P k p r
    (fun x y => E x y ∪ G x y) fun x hx y hy => ?_)
  have hEb : P (E x y) ≤ ENNReal.ofReal (B₀ * Real.exp (-(c * m))) := by
    by_cases hxy : corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
        |corColumn k y - corColumn k x| ≤ m ∧ |y.2 0 - x.2 0| ≤ m
    · obtain ⟨hxs, hys, hl, hj⟩ := hxy
      refine (measure_mono (s := E x y) (fun _ hw => hw.2.2.2.2)).trans
        ((hconnector hk (by omega) (by omega) hm hp hx hy hxs hys hl hj).trans ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hrate _ (min_le_left ..)) hB₀.le)
    · have hEmpty : E x y = ∅ := by
        ext ω
        exact ⟨fun hw => (hxy ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩).elim, False.elim⟩
      rw [hEmpty, measure_empty]
      exact bot_le
  have hGb : P (G x y) ≤ ENNReal.ofReal (Real.exp (-v)) +
      ENNReal.ofReal (B₁ * Real.exp (-(c * m))) := by
    by_cases hxy : corFillInterior k N p r m x ∧ ‖point y - point x‖ ≤ d
    · have hcost' : B₁ * d + δ ≤ a * m :=
        (add_le_add (mul_le_mul_of_nonneg_right hB₁' hd) (le_refl δ)).trans hcost
      have hth' : B₁ * (Real.sqrt (d * v) + v + (1 + d) ^ (3 / 4 : ℝ)) ≤ δ :=
        (mul_le_mul_of_nonneg_right hB₁' (by positivity)).trans hthreshold
      refine (measure_mono (s := G x y) (fun _ hw => hw.2.2)).trans
        ((hshort hk hxy.1 hm hv hd hxy.2 hcost' hth').trans (add_le_add_right ?_ _))
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hrate _ (min_le_right ..)) hB₁.le)
    · have hEmpty : G x y = ∅ := by
        ext ω
        exact ⟨fun hw => (hxy ⟨hw.1, hw.2.1⟩).elim, False.elim⟩
      rw [hEmpty, measure_empty]
      exact bot_le
  refine (measure_union_le _ _).trans ((add_le_add hEb hGb).trans ?_)
  rw [add_left_comm, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact add_le_add_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBB (Real.exp_nonneg _))) _

end FPPLattice
