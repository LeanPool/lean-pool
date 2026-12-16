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
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Geometry
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Far
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Near
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Tactic.Linarith

/-! Transverse confinement of every walk in the reduced-cost budget. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-- All visits between the longitudinal faces of a bounded-cost walk lie in a
fixed transverse window, except on an event of arbitrarily small measure. -/
theorem sc_measure_exists_low_cost_walk_leaves_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ H : ℝ) (_hX₀ : 1 ≤ X₀) (hH : 0 < H) :
    ∀ B D ε : ℝ, 0 < B → 0 < D → 0 < ε →
      ∃ (L ε₀ : ℝ) (n₀ : ℕ), 0 < L ∧ 0 < ε₀ ∧ 2 ≤ n₀ ∧
    ∀ (c : ScStripFrame) (A x : ℝ), n₀ ≤ c.n → 1 ≤ A → 1 ≤ x → x ≤ X₀ → |c.t| ≤ 2 →
      ScRecordTail P μ ρ c.n A → c.Q = envelopeB μ ρ (A * x) c.n c.t →
      c.width μ ≤ ε₀ * c.n →
      ∀ (o : Vertex 1) (N : ℕ), 2 ≤ N → (N : ℝ) ≤ H * c.n →
        P {ω | ∃ i j : ℤ, |c.startHeight μ i| ≤ B ∧ |c.endHeight μ N j| ≤ B ∧
          ∃ γ : (latticeGraph 1).Walk (o + vtx 0 i) (o + vtx N j),
            c.reduced μ (o + vtx 0 i) (o + vtx N j) (walkCost ω γ : ℝ) ≤ D ∧
              ∃ q ∈ γ.support, o.1 ≤ q.1 ∧ q.1 ≤ o.1 + (N : ℤ) ∧
                L < |scCoordY c.t (c.width μ) (q - o)|} ≤ ENNReal.ofReal ε := by
  intro B D ε hB hD hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨c₀, hc₀, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨L, e₁, n₁, hL, he₁, hn₁, hnear⟩ :=
    sc_tight_loc_near F hexp hatom P hP μ hμ ρ hρ hρ' H B D η hH hB hD hη
  obtain ⟨e₂, n₂, he₂, hfar⟩ :=
    sc_tight_loc_far F hexp hatom P hP μ hμ (1 / 8) H B D η c₀
      (by norm_num) hH hB hD hη hc₀
  refine ⟨L, min e₁ e₂, max n₁ n₂, hL, lt_min he₁ he₂, hn₁.trans (le_max_left _ _), ?_⟩
  intro c A x hn hA hx _ ht hreg hQ hw o N _ hN
  have hnpos : 0 ≤ (c.n : ℝ) := Nat.cast_nonneg _
  have hw₁ := hw.trans (mul_le_mul_of_nonneg_right (min_le_left e₁ e₂) hnpos)
  have hw₂ := hw.trans (mul_le_mul_of_nonneg_right (min_le_right e₁ e₂) hnpos)
  have hQw : c₀ * c.Q ≤ c.width μ := by
    rw [ScStripFrame.width, hQ]
    exact (hwidth c.n (A * x) c.t c.hn (one_le_mul_of_one_le_of_one_le hA hx)
      (ht.trans (by norm_num))).2.1
  let E (far rev : Bool) (a : ℤ) : Set (Config 1) := {ω | ∃ i l k : ℤ,
    0 ≤ l ∧ (l : ℝ) ≤ H * c.n ∧ (if rev then l ≤ a else a ≤ l) ∧
    |scCoordY c.t (c.width μ) (vtx a i)| ≤ B ∧
    (if far then (1 / 8) * (c.n : ℝ) < |(k : ℝ) - c.t * l|
      else L < |scCoordY c.t (c.width μ) (vtx l k)| ∧ |(k : ℝ) - c.t * l| ≤ c.n / 8) ∧
    (if rev then c.reduced μ (o + vtx l k) (o + vtx a i)
      (passageTime ω (o + vtx l k) (o + vtx a i) : ℝ)
    else c.reduced μ (o + vtx a i) (o + vtx l k)
      (passageTime ω (o + vtx a i) (o + vtx l k) : ℝ)) ≤ D}
  have hnear' (a : ℤ) (ha : 0 ≤ a) (haH : (a : ℝ) ≤ H * c.n) (rev : Bool) :
      P (E false rev a) ≤ ENNReal.ofReal η := by
    simpa only [E, Bool.false_eq_true, ite_false, and_assoc] using
      hnear c A x ((le_max_left n₁ n₂).trans hn) hA hx ht hreg hQ hw₁ o a ha haH rev
  have hfar' (a : ℤ) (ha : 0 ≤ a) (haH : (a : ℝ) ≤ H * c.n) (rev : Bool) :
      P (E true rev a) ≤ ENNReal.ofReal η :=
    hfar c ((le_max_right n₁ n₂).trans hn) ht hQw hw₂ o a ha haH rev
  have hzero : ((0 : ℤ) : ℝ) ≤ H * c.n := by rw [Int.cast_zero]; positivity
  have hN' : ((N : ℤ) : ℝ) ≤ H * c.n := by simpa only [Int.cast_natCast] using hN
  let U₁ := E false false 0 ∪ E false true N
  let U₂ := E true false 0 ∪ E true true N
  have h₁ : P U₁ ≤ ENNReal.ofReal η + ENNReal.ofReal η :=
    (measure_union_le _ _).trans (add_le_add (hnear' 0 le_rfl hzero false)
      (hnear' N (Int.natCast_nonneg N) hN' true))
  have h₂ : P U₂ ≤ ENNReal.ofReal η + ENNReal.ofReal η :=
    (measure_union_le _ _).trans (add_le_add (hfar' 0 le_rfl hzero false)
      (hfar' N (Int.natCast_nonneg N) hN' true))
  refine (measure_mono ?_).trans ((measure_union_le U₁ U₂).trans ((add_le_add h₁ h₂).trans ?_))
  · rintro ω ⟨i, j, hi, hj, γ, hγ, q, hq, hl₁, hl₂, hZ⟩
    let l := (q - o).1
    let k := (q - o).2 0
    have hq' : o + vtx l k = q := by
      rw [show vtx l k = q - o from scCell_vtx_self (q - o), add_sub_cancel]
    have hl₀ : 0 ≤ l := by
      change 0 ≤ q.1 - o.1
      omega
    have hlN : l ≤ (N : ℤ) := by
      change q.1 - o.1 ≤ (N : ℤ)
      omega
    have hlH : (l : ℝ) ≤ H * c.n := (show (l : ℝ) ≤ (N : ℝ) by exact_mod_cast hlN).trans hN
    have hi' : |scCoordY c.t (c.width μ) (vtx 0 i)| ≤ B := by
      simpa only [scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero, ScStripFrame.startHeight] using
      hi
    have hj' : |scCoordY c.t (c.width μ) (vtx N j)| ≤ B := by
      simpa only [scCoordY, vtx, Int.cast_natCast, ScStripFrame.endHeight] using hj
    have hZ' : L < |scCoordY c.t (c.width μ) (vtx l k)| := by
      rw [show vtx l k = q - o from scCell_vtx_self (q - o)]
      exact hZ
    have hs := (sc_tight_loc_split c μ ω γ hq).trans hγ
    rw [← hq'] at hs
    have hcases :
        c.reduced μ (o + vtx 0 i) (o + vtx l k) (passageTime ω (o + vtx 0 i) (o + vtx l k) : ℝ) ≤ D
        ∨
        c.reduced μ (o + vtx l k) (o + vtx N j) (passageTime ω (o + vtx l k) (o + vtx N j) : ℝ) ≤ D
        := by
      by_contra! h
      linarith only [hs, h.1, h.2, hD]
    rcases le_or_gt |(k : ℝ) - c.t * l| ((1 / 8) * (c.n : ℝ)) with h | h
    · have h' : |(k : ℝ) - c.t * l| ≤ c.n / 8 := by
        simpa only [div_eq_mul_inv, one_mul, mul_comm (8 : ℝ)⁻¹] using h
      rcases hcases with hcost | hcost
      · exact Or.inl (Or.inl ⟨i, l, k, hl₀, hlH, hl₀, hi', ⟨hZ', h'⟩, hcost⟩)
      · exact Or.inl (Or.inr ⟨j, l, k, hl₀, hlH, hlN, hj', ⟨hZ', h'⟩, hcost⟩)
    · rcases hcases with hcost | hcost
      · exact Or.inr (Or.inl ⟨i, l, k, hl₀, hlH, hl₀, hi', h, hcost⟩)
      · exact Or.inr (Or.inr ⟨j, l, k, hl₀, hlH, hlN, hj', h, hcost⟩)
  · have hη₀ := hη.le
    rw [← ENNReal.ofReal_add hη₀ hη₀,
      ← ENNReal.ofReal_add (add_nonneg hη₀ hη₀) (add_nonneg hη₀ hη₀)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [η]
    linarith only

end FPPLattice
