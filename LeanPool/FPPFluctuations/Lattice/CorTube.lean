/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorTube.Correction
import LeanPool.FPPFluctuations.Lattice.CorTube.Scales
import LeanPool.FPPFluctuations.Lattice.CorTube.Schedule
import LeanPool.FPPFluctuations.Lattice.CorTube.Types
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import Mathlib.Algebra.Order.Floor.Semiring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Finite lower bound for a cheap path confined to a corridor tube (corridors.tex, lines 232–271
and 566–569). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corTube_weighted_floors_le {d : ℕ} (u v : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {s : ℝ} (hs : 0 ≤ s) :
    (∑ i, (⌊s * u i⌋₊ : ℝ) * v i) ≤ s * ∑ i, u i * v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hs (hu i))) (hv i)

theorem corCheapPath_tube_lower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ aMax rMax C D : ℝ, 0 < aMax ∧ 0 < rMax ∧ 1 ≤ C ∧ 1 ≤ D ∧
      ∀ k : ℤ, |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0}, ∀ a ∈ Ioo 0 aMax,
      ∀ δ ∈ Ioo (0 : ℝ) (1 / 10), ∀ h : ℝ,
        C * δ ^ (-D) ≤ h → h ≤ corRadius k z.val →
        corRate P μ k z a ≤ (rMax : EReal) →
        let ℓ : ℝ := corRadius k z.val
        ENNReal.ofReal (Real.exp (-ℓ * ((corRate P μ k z a).toReal + δ))) ≤
          P (corCheapPath (corInternalEdges (corTube k z.val h)) 0 z.val
              (μ.val (point z.val) - a * ℓ + δ * ℓ)) := by
  obtain ⟨A, M, K, hA, _hM, _hK, hshort⟩ := corTube_eventually_short F hexp hzero hgap P hP μ hμ
  obtain ⟨J, hJ, hcorrection⟩ := corTube_measure_correction F
  let V := max 1 (max ((K : ℝ) + 2) (12 * ((K : ℝ) + 1) + (M + K + 2)))
  let W := 20 + (K : ℝ) + 2 * J
  have hW : 1 ≤ W := by dsimp [W]; linarith only [hJ, Nat.cast_nonneg K (α := ℝ)]
  obtain ⟨C, hC, hscale⟩ := corTube_exists_scale (le_max_left _ _ : 1 ≤ V) hW
  refine ⟨A, 1, C, 4, hA, by norm_num, hC, by norm_num, ?_⟩
  intro k hk z a ha δ hδ h hwidth hℓ hr ℓ
  let ε := δ / 10
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ε]; linarith only [hδ.1], by dsimp [ε]; linarith only [hδ.2]⟩
  have hδ₁ : δ ≤ 1 := by linarith only [hδ.2]
  obtain ⟨m, hm, hmε, hmRate, hmwidth⟩ := hscale hδ.1 hδ₁ hwidth
  let b := μ.val (point z.val) - a * ℓ
  let r := (corRate P μ k z a).toReal
  have hℓ₀ : 0 < ℓ := by
    change 0 < (corRadius k z.val : ℝ)
    exact_mod_cast corRadius_pos k z.property
  obtain ⟨hb, hRay⟩ := hshort k hk z a ha.1.le ha.2 hr
  have h₁ : (K : ℝ) + 2 ≤ V := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 12 * ((K : ℝ) + 1) + (M + K + 2) ≤ V :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d, hd, u, w, t, ρ, hu, hw, ht, hρ, hmass, hv, hcost, hrate⟩ :=
    corTube_exists_types hP hk z hm b r M ε hb
      ((div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans hmε)
      ((div_le_div_of_nonneg_right h₂ (Real.sqrt_nonneg _)).trans hmRate) (hRay ε hε)
  have hh₀ : 0 ≤ h := (mul_nonneg (by linarith only [hC])
    (Real.rpow_nonneg hδ.1.le _)).trans hwidth
  have hmw : W * m ≤ h :=
    hmwidth.trans (mul_le_of_le_one_left hh₀ hδ₁)
  have hcw : (20 : ℝ) * m ≤ h := (mul_le_mul_of_nonneg_right
    (by dsimp [W]; linarith only [hJ, Nat.cast_nonneg K (α := ℝ)]) (Nat.cast_nonneg _)).trans hmw
  have hsw : (((K + 1) + 2 * d + 1 : ℕ) : ℝ) * m ≤ h := by
    refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hmw
    have hd' : (d : ℝ) ≤ 5 := by exact_mod_cast hd
    push_cast
    dsimp [W]
    linarith only [hd', hJ]
  have hJm : J * m ≤ δ * ℓ / 2 := by
    have hc : 2 * J ≤ W := by dsimp [W]; linarith only [Nat.cast_nonneg K (α := ℝ)]
    have hh := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)).trans
      (hmwidth.trans (mul_le_mul_of_nonneg_left hℓ hδ.1.le))
    linarith only [hh]
  let n (i : Fin d) := ⌊ℓ * w i⌋₊
  let x := corTubePosition u n
  let T : Set (Edge 1) := corInternalEdges (corTube k z.val h)
  let c : ℝ := ∑ i, (n i : ℝ) * t i
  have hmass' : (∑ i, w i) ≤ ((K + 1 : ℕ) : ℝ) / m := by exact_mod_cast hmass
  obtain ⟨hx, hPseg⟩ := corTube_measure_schedule hP hm z u hu w t hw hmass' hv h hsw
  have hx' : corRadius k (x - z.val) ≤ 5 * m :=
    hx.trans (Nat.mul_le_mul_right m hd)
  have hPcor := hcorrection hP hk x z.val hx' h hcw
  have hc : c ≤ b + ε * ℓ := by
    have hcost' : ∑ i, w i * t i ≤ b / ℓ + ε := hcost
    calc c ≤ ℓ * (b / ℓ + ε) := (corTube_weighted_floors_le w t hw ht hℓ₀.le).trans
          (mul_le_mul_of_nonneg_left hcost' hℓ₀.le)
      _ = b + ε * ℓ := by
        have hcancel : ℓ * (b / ℓ) = b := by field_simp
        rw [mul_add, hcancel, mul_comm ℓ ε]
  have hρ' : (∑ i, (n i : ℝ) * ρ i) ≤ ℓ * (r + 2 * ε) :=
    (corTube_weighted_floors_le w ρ hw (fun i => (hρ i).1) hℓ₀.le).trans
      (mul_le_mul_of_nonneg_left hrate hℓ₀.le)
  have hprod :
      (∏ i, P (corTubeSegment k m 0 (u i) (t i)) ^ n i) =
        ENNReal.ofReal (Real.exp (-(∑ i, (n i : ℝ) * ρ i))) := by
    simp_rw [← fun i => (hρ i).2, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    rw [corTube_prod_exp, ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  change (∏ i, P (corTubeSegment k m 0 (u i) (t i)) ^ n i) ≤ P (corCheapPath T 0 x c) at hPseg
  rw [hprod] at hPseg
  have hcat := measure_corTube_cheapPath_append hP (A := T) (B := T) (D := T)
    Subset.rfl Subset.rfl 0 x z.val c (J * m)
  have hbudget : c + J * m ≤ b + δ * ℓ := by
    have he : ε * ℓ = δ * ℓ / 10 := by dsimp [ε]; ring
    linarith only [hc, hJm, he, mul_nonneg hδ.1.le hℓ₀.le]
  refine le_trans ?_ ((mul_le_mul' hPseg hPcor).trans (hcat.trans
    (corTube_measure_cheapPath_mono Subset.rfl hbudget)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have he : ℓ * (r + 2 * ε) = ℓ * r + δ * ℓ / 5 := by dsimp [ε]; ring
  change -ℓ * (r + δ) ≤ _
  nlinarith only [hρ', hJm, he, mul_nonneg hδ.1.le hℓ₀.le]

end FPPLattice
