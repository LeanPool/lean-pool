/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Compact
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Identification of the signed discrete objectives with infima over finite epigraph points. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Set
open scoped ENNReal NNReal

namespace FPPLattice

private theorem int_zero_softLength_one (n : ℕ+) : intNomeetLength n 1 = (n : ℕ) := by
  simp only [intNomeetLength, one_mul, Nat.floor_natCast]

private theorem int_zero_soft_displacement (n : ℕ) (i j : ℤ) :
    vtx (n : ℤ) j - vtx 0 i = vtx (n : ℤ) (j - i) := by
  exact Prod.ext (sub_zero _) (by funext k; rfl)

private theorem int_zero_soft_strip_ne_top {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (i j : ℤ) : stripTime 0 n ω (vtx 0 i) (vtx n j) ≠ ⊤ := by
  have hn' : (0 : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hn
  exact (stripTime_lt_top hn' ω ⟨le_rfl, Int.natCast_nonneg n⟩
    ⟨Int.natCast_nonneg n, le_rfl⟩).ne

private theorem int_zero_soft_strip_coe {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (i j : ℤ) :
    ((stripTime 0 n ω (vtx 0 i) (vtx n j)).toReal : EReal) =
      (stripTime 0 n ω (vtx 0 i) (vtx n j) : EReal) := by
  rw [← EReal.toReal_coe_ennreal]
  exact EReal.coe_toReal (fun h => int_zero_soft_strip_ne_top hn ω i j
    (EReal.coe_ennreal_eq_top_iff.mp h)) (by simp)

private theorem int_zero_soft_grid_cost_le (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (n : ℕ) (ω : Config 1)
    (x y z : ℝ) (hr : intEpiReach (intGridEpi μ t b q w hq hw 0 n ω) x y z) :
    ∃ i j : ℤ, x = intSpace t w hw 0 i ∧ y = intSpace t w hw n j ∧
      ((stripTime 0 n ω (vtx 0 i) (vtx n j)).toReal - scLinear μ t b (vtx n (j - i))) / q ≤ z := by
  rcases (int_gridEpi_reach_iff μ t b q w hq hw 0 n ω x y z).1 hr with ⟨i, j, hx, hy, hz, htime⟩
  rw [int_zero_soft_displacement] at hz htime
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top htime
  rw [ENNReal.toReal_ofReal hz] at hh
  exact ⟨i, j, hx, hy, (div_le_iff₀ hq).2 (by linarith only [hh])⟩

private theorem int_zero_soft_grid_reach_bottom (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (i j : ℤ) :
    let z := ((stripTime 0 n ω (vtx 0 i) (vtx n j)).toReal -
      scLinear μ t b (vtx n (j - i))) / q
    intEpiReach (intGridEpi μ t b q w hq hw 0 n ω)
      (intSpace t w hw 0 i) (intSpace t w hw n j) z := by
  dsimp only
  apply (int_gridEpi_reach_iff μ t b q w hq hw 0 n ω _ _ _).2
  refine ⟨i, j, rfl, rfl, ?_⟩
  dsimp only
  rw [int_zero_soft_displacement, mul_div_cancel₀ _ hq.ne', sub_add_cancel]
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal
    (int_zero_soft_strip_ne_top hn ω i j)).ge⟩

private theorem int_zero_soft_grid_cutoff (t q : ℝ) (hq : 0 < q) (i : ℤ) (A : ℕ) :
    |intSpace t (q ^ 2) (sq_pos_of_pos hq) 0 i| ≤ (A : ℝ) / q ^ 2 ↔ |i| ≤ (A : ℤ) := by
  simp only [intSpace, scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero, abs_div,
    abs_of_pos (sq_pos_of_pos hq)]
  rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hq), ← Int.cast_abs]
  exact_mod_cast (show ((|i| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) ↔ |i| ≤ (A : ℤ) from Int.cast_le)

private theorem int_zero_soft_grid_score (μ : PtNorm 1) (n : ℕ+) (t γ M ε : ℝ)
    (hq : 0 < scaleR μ (n : ℕ) t) (I Y : Set ℝ)
    (i j : ℤ) (T : ℝ) :
    let q := scaleR μ (n : ℕ) t
    let x := intSpace t (q ^ 2) (sq_pos_of_pos hq) 0 i
    let y := intSpace t (q ^ 2) (sq_pos_of_pos hq) (n : ℕ) j
    let z := (T - scLinear μ t (symmSecant μ t (q ^ 2 / (n : ℕ))) (vtx (n : ℕ) (j - i))) / q
    (T + (-scLinear μ t (intNomeetTilt μ n t γ) (vtx (n : ℕ) (j - i)) +
      q * M * (Metric.infDist x I + Metric.infDist y Y) + ε * i)) / q =
        intZeroSoftCost I Y γ M (x, y, z) + (ε * q) * x := by
  dsimp only [intZeroSoftCost, intNomeetTilt, intSpace, scLinear, scCoordY, vtx,
    Int.cast_sub, Int.cast_natCast, Int.cast_zero, mul_zero, sub_zero]
  field_simp [hq.ne']
  rw [Int.cast_sub]
  ring

/-- On strips of length at least two, the discrete soft sample is the restricted
natural-epigraph infimum with a linear perturbation in the entrance coordinate. -/
theorem int_zero_softSample_eq_restricted (μ : PtNorm 1) (n : ℕ+) (t γ ξ M : ℝ)
    (positive : Bool) (I Y : Set ℝ) (hI : I.Nonempty) (hY : Y.Nonempty)
    (hq : 0 < scaleR μ (n : ℕ) t) (hn : 2 ≤ (n : ℕ)) (ω : Config 1) :
    let q := scaleR μ (n : ℕ) t
    let ε := if positive then intNomeetPerturbation n else -intNomeetPerturbation n
    intZeroSoftSample μ n t γ ξ M positive I Y hI hY hq ω =
      intZeroSoftRestricted (intNaturalEpi μ (n : ℕ) t hq (n : ℕ) ω)
        (intZeroSoftCost I Y γ M) ((intNomeetCutoff n ξ : ℝ) / q ^ 2)
        (fun x => (ε * q) * x) := by
  dsimp only
  let q := scaleR μ (n : ℕ) t
  let b := symmSecant μ t (q ^ 2 / (n : ℕ))
  let ε := if positive then intNomeetPerturbation n else -intNomeetPerturbation n
  let A := intNomeetCutoff n ξ
  let x (i : ℤ) := intSpace t (q ^ 2) (sq_pos_of_pos hq) 0 i
  let y (j : ℤ) := intSpace t (q ^ 2) (sq_pos_of_pos hq) (n : ℕ) j
  let T (i j : ℤ) := (stripTime 0 (n : ℕ) ω (vtx 0 i) (vtx (n : ℕ) j)).toReal
  let z (i j : ℤ) := (T i j - scLinear μ t b (vtx (n : ℕ) (j - i))) / q
  let E := intNaturalEpi μ (n : ℕ) t hq (n : ℕ) ω
  let f (i j : ℤ) := intZeroSoftCost I Y γ M (x i, y j, z i j) + ε * q * x i
  have heq : intZeroSoftSample μ n t γ ξ M positive I Y hI hY hq ω =
      ⨅ (i : ℤ) (_ : |i| ≤ (A : ℤ)) (j : ℤ), (f i j : EReal) := by
    unfold intZeroSoftSample
    rw [int_zero_softLength_one]
    unfold intSoftMinimum
    refine iInf_congr fun i => iInf_congr fun _ => iInf_congr fun j => ?_
    dsimp only
    rw [← int_zero_soft_strip_coe hn, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      inv_mul_eq_div]
    exact int_zero_soft_grid_score μ n t γ M ε hq I Y i j (T i j)
  rw [heq]
  change (⨅ (i : ℤ) (_ : |i| ≤ (A : ℤ)) (j : ℤ), (f i j : EReal)) =
    intZeroSoftRestricted E (intZeroSoftCost I Y γ M) ((A : ℝ) / q ^ 2) (fun v => ε * q * v)
  unfold intZeroSoftRestricted
  apply le_antisymm
  · apply le_sInf
    rintro a ⟨⟨u, v, r⟩, hr, hR, rfl⟩
    obtain ⟨i, j, rfl, rfl, hz⟩ := int_zero_soft_grid_cost_le μ t b q (q ^ 2) hq
      (sq_pos_of_pos hq) (n : ℕ) ω u v r hr
    have hi := (int_zero_soft_grid_cutoff t q hq i A).1 hR
    refine iInf_le_of_le i (iInf_le_of_le hi ((iInf_le _ j).trans ?_))
    apply EReal.coe_le_coe_iff.mpr
    change z i j ≤ r at hz
    dsimp only [f, intZeroSoftCost]
    linarith only [hz]
  · refine le_iInf fun i => le_iInf fun hi => le_iInf fun j => ?_
    apply sInf_le
    exact ⟨(x i, y j, z i j), int_zero_soft_grid_reach_bottom μ t b q (q ^ 2) hq
      (sq_pos_of_pos hq) hn ω i j, (int_zero_soft_grid_cutoff t q hq i A).2 hi, rfl⟩

theorem int_zero_soft_natEpi_free_lower (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    (hq : 0 < scaleR μ n t) (ω : Config 1) (p : ℝ × ℝ × ℝ)
    (hr : intEpiReach (intNaturalEpi μ n t hq n ω) p.1 p.2.1 p.2.2) :
    let q := scaleR μ n t
    let w := q ^ 2
    let b := symmSecant μ t (w / n)
    ∃ i j : ℤ, p.1 = intSpace t w (sq_pos_of_pos hq) 0 i ∧
      p.2.1 = intSpace t w (sq_pos_of_pos hq) n j ∧
      intFreeCost μ t b q hq ω (vtx 0 i) (vtx n j) ≤ p.2.2 := by
  dsimp only
  let q := scaleR μ n t
  let b := symmSecant μ t (q ^ 2 / n)
  obtain ⟨i, j, hx, hy, hz, htime⟩ :=
    (int_gridEpi_reach_iff μ t b q (q ^ 2) hq (sq_pos_of_pos hq) 0 n ω _ _ _).1 hr
  have hf := (passageTime_le_stripTime 0 n ω (vtx 0 i) (vtx n j)).trans htime
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal hz] at h
  refine ⟨i, j, hx, hy, (div_le_iff₀ hq).2 ?_⟩
  linarith only [h]

end FPPLattice
