/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitzAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Helpers for `meanPassage_lipschitz`: the probabilistic part

Source: Part V, Section 2. Let `w = E W_b`, the common mean of the detour costs of all bonds (the
law of `W_b` does
not depend on the bond). Then:

* `w < ∞`: `W_b` is at most the weight of the bond, whose mean is finite by the `p`-th moment
hypothesis (`p > 1`);
* `T(x, y)` is at most a sum of `|y - x|₁` detour costs along a coordinate path from `x` to `y`, so
its mean is at most
  `w |y - x|₁`; in particular `g(z) ≤ w |z|₁`;
* `g(z) ≤ g(z') + E T(z', z) ≤ g(z') + w |z - z'|₁`, by the triangle inequality, and symmetrically.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.MeanPassageLipschitz

/-! ### Measurability of the detour costs -/

theorem measurable_chainCost (u : ℤ × ℤ) :
    ∀ (vs : List (ℤ × ℤ)) (h : vs.IsChain grid.Adj), Measurable fun ω : Config => chainCost ω u vs h
  | [], _ => measurable_const
  | [_], _ => measurable_const
  | _ :: b :: vs, h =>
    (measurable_pi_apply _).add (measurable_chainCost u (b :: vs) h.of_cons)

theorem measurable_detourCost (u : ℤ × ℤ) (vertical : Bool) :
    Measurable fun ω : Config => detourCost ω u vertical := by
  have : (fun ω : Config => detourCost ω u vertical) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 4 => fun ω : Config => routeCost ω u (detourRoute vertical i)) := by
    funext ω
    simp [detourCost, Finset.inf'_apply]
  rw [this]
  exact Finset.inf'_induction (p := fun f : Config → ℝ≥0 => Measurable f) Finset.univ_nonempty _
    (fun _ h₁ _ h₂ => h₁.inf h₂) fun i _ => measurable_chainCost u _ _

/-! ### Finiteness of `w` -/

/-- A probability law on `[0, ∞)` with a finite `p`-th moment, `p > 1`, has a finite mean: `t ≤ 1 +
t ^ p`.
-/
theorem lintegral_id_lt_top (F : Measure ℝ≥0) [IsProbabilityMeasure F] {p : ℝ} (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞ := by
  have hpt : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ 1 + (t : ℝ≥0∞) ^ p := by
    intro t
    rcases le_total (t : ℝ≥0∞) 1 with h | h
    · exact h.trans le_self_add
    · calc (t : ℝ≥0∞) = (t : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ (t : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le h hp.le
        _ ≤ 1 + (t : ℝ≥0∞) ^ p := le_add_self
  calc ∫⁻ t, (t : ℝ≥0∞) ∂F ≤ ∫⁻ t, (1 + (t : ℝ≥0∞) ^ p) ∂F := lintegral_mono hpt
    _ = 1 + ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F := by simp
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hMoment⟩

/-- `E W_b < ∞`: `W_b` is at most the weight of the bond itself. -/
theorem lintegral_detourCost_lt_top (P : Measure Config) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P < ⊤ := by
  have h1 : ∫⁻ ω, (ω (hEdge 0) : ℝ≥0∞) ∂P = ∫⁻ t, (t : ℝ≥0∞) ∂F :=
    (hPF.2 (hEdge 0)).lintegral_comp (f := fun t : ℝ≥0 => (t : ℝ≥0∞))
      measurable_coe_nnreal_ennreal.aemeasurable
  calc ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P ≤ ∫⁻ ω, (ω (hEdge 0) : ℝ≥0∞) ∂P :=
        lintegral_mono fun ω => ENNReal.coe_le_coe.2 (detourCost_le_bond ω 0)
    _ = ∫⁻ t, (t : ℝ≥0∞) ∂F := h1
    _ < ⊤ := lintegral_id_lt_top F hp hMoment

/-! ### Domination along coordinate paths -/

/-- The passage time from `x` to `y` is dominated, in every environment, by a measurable cost whose
mean is at most
`n * W`. -/
def Dominated (P : Measure Config) (W : ℝ≥0∞) (x y : ℤ × ℤ) (n : ℕ) : Prop :=
  ∃ B : Config → ℝ≥0∞, Measurable B ∧ ∫⁻ ω, B ω ∂P ≤ n * W ∧
    ∀ ω, (passageTime ω x y : ℝ≥0∞) ≤ B ω

theorem Dominated.refl (P : Measure Config) (W : ℝ≥0∞) (x : ℤ × ℤ) : Dominated P W x x 0 :=
  ⟨0, measurable_const, by simp, fun ω => by simp [passageTime_self]⟩

theorem Dominated.trans {P : Measure Config} {W : ℝ≥0∞} {x y z : ℤ × ℤ} {n m : ℕ}
    (h₁ : Dominated P W x y n) (h₂ : Dominated P W y z m) : Dominated P W x z (n + m) := by
  obtain ⟨B₁, hB₁, hi₁, hle₁⟩ := h₁
  obtain ⟨B₂, hB₂, hi₂, hle₂⟩ := h₂
  refine ⟨B₁ + B₂, hB₁.add hB₂, ?_, fun ω => ?_⟩
  · calc ∫⁻ ω, (B₁ + B₂) ω ∂P = ∫⁻ ω, B₁ ω ∂P + ∫⁻ ω, B₂ ω ∂P := lintegral_add_left hB₁ B₂
      _ ≤ n * W + m * W := add_le_add hi₁ hi₂
      _ = ((n + m : ℕ) : ℝ≥0∞) * W := by push_cast; ring
  · calc (passageTime ω x z : ℝ≥0∞) ≤ (passageTime ω x y : ℝ≥0∞) + (passageTime ω y z : ℝ≥0∞) := by
          exact_mod_cast passageTime_triangle ω x y z
      _ ≤ (B₁ + B₂) ω := add_le_add (hle₁ ω) (hle₂ ω)

/-- If every bond has detour mean `W`, the passage time between adjacent vertices is dominated with
mean `W`.
-/
theorem Dominated.step {P : Measure Config} {W : ℝ≥0∞}
    (hW : ∀ (u : ℤ × ℤ) (vertical : Bool), ∫⁻ ω, (detourCost ω u vertical : ℝ≥0∞) ∂P = W)
    {x y : ℤ × ℤ} (h : grid.Adj x y) : Dominated P W x y 1 := by
  obtain ⟨u, vertical, hle⟩ := exists_detourCost_ge_passageTime h
  refine ⟨fun ω => (detourCost ω u vertical : ℝ≥0∞),
    (measurable_detourCost u vertical).coe_nnreal_ennreal, by simp [hW u vertical], fun ω => ?_⟩
  exact ENNReal.coe_le_coe.2 (hle ω)

/-- Along the coordinate path from `x` to `y`, the passage time is dominated by a sum of `|y - x|₁`
detour costs.
-/
theorem dominated_coordinate {P : Measure Config} {W : ℝ≥0∞}
    (hW : ∀ (u : ℤ × ℤ) (vertical : Bool), ∫⁻ ω, (detourCost ω u vertical : ℝ≥0∞) ∂P = W)
    (x y : ℤ × ℤ) : Dominated P W x y ((y.1 - x.1).natAbs + (y.2 - x.2).natAbs) :=
  coordinate_path (R := fun x y n => Dominated P W x y n) (Dominated.refl P W)
    (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ h => Dominated.step hW h) x y

/-! ### Lattice `ℓ¹` length -/

theorem latticeL1_eq (z : ℤ × ℤ) : latticeL1 z = ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
  simp [latticeL1, planeL1, toPlane]

theorem latticeL1_nonneg (z : ℤ × ℤ) : 0 ≤ latticeL1 z := by
  rw [latticeL1_eq]; positivity

theorem latticeL1_sub_comm (z z' : ℤ × ℤ) : latticeL1 (z' - z) = latticeL1 (z - z') := by
  rw [latticeL1_eq, latticeL1_eq]
  have h₁ : (z'.1 - z.1).natAbs = (z.1 - z'.1).natAbs := by omega
  have h₂ : (z'.2 - z.2).natAbs = (z.2 - z'.2).natAbs := by omega
  simp [h₁, h₂]

theorem natCast_mul_ofReal {w : ℝ} (hw : 0 ≤ w) (z : ℤ × ℤ) :
    ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ≥0∞) * ENNReal.ofReal w = ENNReal.ofReal (w * latticeL1 z) :=
    by
  rw [latticeL1_eq, ENNReal.ofReal_mul hw, ENNReal.ofReal_natCast, mul_comm]

/-! ### The conclusion -/

/-- Cost domination with the mean written as `ofReal (w * |y - x|₁)`. -/
theorem exists_dominating {P : Measure Config} {w : ℝ} (hw : 0 ≤ w)
    (hW : ∀ (u : ℤ × ℤ) (vertical : Bool),
      ∫⁻ ω, (detourCost ω u vertical : ℝ≥0∞) ∂P = ENNReal.ofReal w) (x y : ℤ × ℤ) :
    ∃ B : Config → ℝ≥0∞, Measurable B ∧ ∫⁻ ω, B ω ∂P ≤ ENNReal.ofReal (w * latticeL1 (y - x)) ∧
      ∀ ω, (passageTime ω x y : ℝ≥0∞) ≤ B ω := by
  obtain ⟨B, hB, hi, hle⟩ := dominated_coordinate hW x y
  refine ⟨B, hB, ?_, hle⟩
  rw [← natCast_mul_ofReal hw (y - x)]
  exact hi

/-- If every bond has detour mean `ofReal w`, then `g(z) ≤ g(z') + w |z - z'|₁` for all `z, z'`, and
`g(z) ≤ w |z|₁`.
-/
theorem meanPassage_le_of_bondMean {P : Measure Config} {w : ℝ} (hw : 0 ≤ w)
    (hW : ∀ (u : ℤ × ℤ) (vertical : Bool),
      ∫⁻ ω, (detourCost ω u vertical : ℝ≥0∞) ∂P = ENNReal.ofReal w) (z z' : ℤ × ℤ) :
    meanPassage P z ≤ ENNReal.ofReal (w * latticeL1 z) ∧
      meanPassage P z ≤ meanPassage P z' + ENNReal.ofReal (w * latticeL1 (z - z')) := by
  constructor
  · obtain ⟨B, hB, hi, hle⟩ := exists_dominating hw hW 0 z
    rw [sub_zero] at hi
    exact (lintegral_mono hle).trans hi
  · obtain ⟨B, hB, hi, hle⟩ := exists_dominating hw hW z' z
    calc meanPassage P z = ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂P := rfl
      _ ≤ ∫⁻ ω, ((passageTime ω 0 z' : ℝ≥0∞) + B ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          calc (passageTime ω 0 z : ℝ≥0∞) ≤ (passageTime ω 0 z' : ℝ≥0∞) + (passageTime ω z' z :
          ℝ≥0∞) := by
                exact_mod_cast passageTime_triangle ω 0 z' z
            _ ≤ (passageTime ω 0 z' : ℝ≥0∞) + B ω := add_le_add le_rfl (hle ω)
      _ = meanPassage P z' + ∫⁻ ω, B ω ∂P := lintegral_add_right _ hB
      _ ≤ meanPassage P z' + ENNReal.ofReal (w * latticeL1 (z - z')) := add_le_add le_rfl hi

theorem toReal_le_toReal_add {a b : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hb : b ≠ ⊤)
    (h : a ≤ b + ENNReal.ofReal c) : a.toReal ≤ b.toReal + c := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at this

/-- The two bounds of the conclusion of `meanPassage_lipschitz`, given that every bond has detour
mean `ofReal w`.
-/
theorem lipschitz_of_bondMean {P : Measure Config} {w : ℝ} (hw : 0 ≤ w)
    (hW : ∀ (u : ℤ × ℤ) (vertical : Bool),
      ∫⁻ ω, (detourCost ω u vertical : ℝ≥0∞) ∂P = ENNReal.ofReal w) (z z' : ℤ × ℤ) :
    meanPassage P z ≤ ENNReal.ofReal (w * latticeL1 z) ∧
      |(meanPassage P z).toReal - (meanPassage P z').toReal| ≤ w * latticeL1 (z - z') := by
  obtain ⟨h₁, h₂⟩ := meanPassage_le_of_bondMean hw hW z z'
  obtain ⟨h₁', h₃⟩ := meanPassage_le_of_bondMean hw hW z' z
  rw [latticeL1_sub_comm] at h₃
  refine ⟨h₁, ?_⟩
  have hz : meanPassage P z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁
  have hz' : meanPassage P z' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁'
  have hc : 0 ≤ w * latticeL1 (z - z') := mul_nonneg hw (latticeL1_nonneg _)
  have e₁ := toReal_le_toReal_add hc hz' h₂
  have e₂ := toReal_le_toReal_add hc hz h₃
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end AhlbergHoffman.Strict.Improvement.MeanPassageLipschitz
