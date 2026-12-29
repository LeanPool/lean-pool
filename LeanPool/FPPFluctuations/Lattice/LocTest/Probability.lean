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
public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.LocTest.Aperture
import LeanPool.FPPFluctuations.Lattice.LocTest.Consequences
import LeanPool.FPPFluctuations.Lattice.LocTest.Chord
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.LocTest.StripCrude
import LeanPool.FPPFluctuations.Lattice.LocTest.StripShape
import LeanPool.FPPFluctuations.Lattice.LocTest.Tail
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Classical probability estimates for the certified local tests and their consequences. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem locGood_of_path_tests {μ : PtNorm 1} {v : ℝ≥0}
    {θ aS A B C c₁ Cs L R : ℝ} {N : ℤ} {p : Vertex 1} {ω : Config 1}
    (haS₁ : aS < 0.6) (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hc₁ : 0 < c₁) (hCs : 12 ≤ Cs) (hL : 1 ≤ L) (hLmul : c₁ * L = c₁ + B + 1)
    (h₄ : 4 ≤ R) (hs : 1 ≤ R ^ aS) (hs6 : R ^ aS ≤ R ^ (0.6 : ℝ))
    (hwide : 2 * (16 * L + 1) * R ^ (0.8 : ℝ) ≤ R ^ (0.9 : ℝ))
    (hlog : 1 ≤ Real.log R) (hN : 2 ≤ N) (hCA : A ≤ C)
    (hCshape : 2 * A * (16 * L + 2) + 2 * B * (16 * L + 1) + 5 * (4 * B + 1) ≤ C)
    (hCap : 2 * A * (96 * L + 3) + 2 * B * (96 * L + 2) +
      2 * (4 * B + 1) * (24 * L + 1) / Real.log 2 ≤ C)
    (hcutoff : R ^ aS ≤ (⌈Cs / 2 * R⌉₊ : ℝ) ∧ (⌈Cs / 2 * R⌉₊ : ℝ) + 2 * R ≤ Cs * R ∧
      B * (4 * R) + R ^ aS < c₁ * (⌈Cs / 2 * R⌉₊ : ℝ))
    (hnorm : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖)
    (hgeo : ∀ x y : Vertex 1, ∃ γ : (latticeGraph 1).Walk x y,
      γ.IsPath ∧ walkCost ω γ = passageTime ω x y)
    (hgF : ∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ R ^ aS)
    (hgK : ∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R →
      ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → R ^ aS ≤ γ.length →
        c₁ * γ.length < (walkCost ω γ : ℝ))
    (hgS : ∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
      InStrip 0 N x → InStrip 0 N y →
        (squareTime Cs p R N true ω x y).toReal ≤ A * (‖point y - point x‖ + R ^ aS))
    (hgH : ∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R →
      ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → R ^ aS ≤ γ.length →
        θ * γ.length ≤ (heavyCount v ω γ : ℝ)) :
    LocGood μ v θ aS C c₁ Cs N p R ω := by
  let s := R ^ aS
  have hR₁ : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hmid (x y : Vertex 1) (hx : ‖point x - point p‖ ≤ 2 * R)
      (hy : ‖point y - point p‖ ≤ 2 * R) :
      ∃ γ : (latticeGraph 1).Walk x y, (γ.length : ℝ) ≤ L * (‖point y - point x‖ + s) ∧
        walkCost ω γ = passageTime ω x y ∧
        (passageTime ω x y : ℝ) ≤ μ.val (point y - point x) + s := by
    obtain ⟨γ, hp, heq⟩ := hgeo x y
    have hfree' : (passageTime ω x y : ℝ) ≤ μ.val (point y - point x) + s := by
      linarith only [(abs_le.mp (hgF x y hx hy)).2]
    refine ⟨γ, ?_, heq, hfree'⟩
    by_cases hl : s ≤ (γ.length : ℝ)
    · apply le_of_lt (lt_of_mul_lt_mul_left _ hc₁.le)
      have hh := hgK x y hx γ hp hl
      rw [heq] at hh
      have hnμ := hnorm (point y - point x)
      rw [← mul_assoc, hLmul]
      nlinarith only [hh, hfree', hnμ,
        mul_nonneg (show 0 ≤ c₁ + B + 1 - B by linarith) (norm_nonneg (point y - point x)),
        mul_nonneg (show 0 ≤ c₁ + B + 1 - 1 by linarith) (show 0 ≤ s by linarith)]
    · exact (le_of_not_ge hl).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) hL))
  refine ⟨?_, fun x y hx γ hp _ hl => hgK x y hx γ hp hl, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨hm₁, hm₂, hm₃⟩ := hcutoff
    have hc' : (passageTime ω x y : ℝ) < c₁ * (⌈Cs / 2 * R⌉₊ : ℝ) := by
      have hh : μ.val (point y - point x) ≤ B * (4 * R) :=
        (hnorm (point y - point x)).trans (mul_le_mul_of_nonneg_left (by
          linarith only [locTest_norm_displacement_le hx hy]) hB)
      change B * (4 * R) + s < _ at hm₃
      linarith only [(abs_le.mp (hgF x y hx hy)).2, hh, hm₃]
    rw [locTest_squareTime_eq_passageTime N hx hm₁ hm₂
      (fun z γ hp _ hl => hgK x z hx γ hp hl) hc', ENNReal.coe_toReal]
    exact hgF x y hx hy
  · intro x y hx hy hxs hys
    have hfin := locTest_squareTime_strip_finite (ω := ω) hCs hR₁ hN hx hy hxs hys
    refine ⟨(hgS x y hx hy hxs hys).trans (mul_le_mul_of_nonneg_right hCA (by positivity)), ?_,
    ?_, hfin⟩
    · intro hx' hy' hN'
      have hr9 : R ^ (0.9 : ℝ) ≤ R := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hR₁ (show (0.9 : ℝ) ≤ 1 by norm_num)
      have hlarge := le_min (hwide.trans hr9) (hwide.trans hN')
      have hup := locTest_wide_strip_upper (by linarith only [hA] : 0 ≤ A)
        hB hnorm hL h₄ hCs hN hs hs6 hlarge hmid hgS hx' hy' hxs hys
      have hlo := ENNReal.toReal_mono hfin.ne (passageTime_le_squareTime Cs p R N true ω x y)
      rw [ENNReal.coe_toReal] at hlo
      have hpow : s ≤ R ^ (0.85 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
      have hlow := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hRpos.le (0.85 : ℝ))
      have hupper := mul_le_mul hCshape
        (Real.rpow_le_rpow_of_exponent_le hR₁ (show (0.8 : ℝ) ≤ 0.85 by norm_num))
        (Real.rpow_nonneg hRpos.le _) (by linarith : 0 ≤ C)
      exact abs_le.mpr ⟨by linarith only [hlo, (abs_le.mp (hgF x y hx hy)).1, hpow, hlow],
        by linarith only [hup, hupper]⟩
    · intro hx' hy' _ hslope
      have hup := locTest_aperture_strip_upper (by linarith only [hA] : 0 ≤ A)
        hB hnorm hL hs h₄ hlog hCs hN hmid hgS hx' hy' hxs hys hslope
      exact hup.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCap (by linarith)) (by linarith)))
  · intro x y hx γ hp _ hl
    exact hgH x y hx γ hp hl

private theorem locTest_absorb_count {R e k a : ℝ} (ht : R ^ 4 * e ≤ 1) (he : 0 ≤ e)
    (hk₀ : 0 ≤ k) (hk : k ≤ (7 * R) ^ 4) (ha : 0 ≤ a) :
    ENNReal.ofReal k * ENNReal.ofReal (a * (e * e)) ≤ ENNReal.ofReal (7 ^ 4 * a * e) := by
  have hfactor := mul_le_mul_of_nonneg_left ht (show 0 ≤ 7 ^ 4 * a * e by positivity)
  rw [← ENNReal.ofReal_mul hk₀]
  apply ENNReal.ofReal_le_ofReal
  calc
    k * (a * (e * e)) ≤ (7 * R) ^ 4 * (a * (e * e)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = (7 ^ 4 * a * e) * (R ^ 4 * e) := by ring
    _ ≤ _ := by simpa only [mul_one] using hfactor

/-- The conclusion of `locGood_consequences`. -/
private abbrev LocGoodConsequencesConclusion (F : Measure ℝ≥0) (aS : ℝ) : Prop :=
    ∃ v : ℝ≥0, minWeight F < v ∧
      ∃ θ C c₁ Cs c c₂ R₀ C' : ℝ, 0 < θ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < Cs ∧ 0 < c ∧ 0 < c₂ ∧ 0 < R₀ ∧
        0 < C' ∧
        (∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (R : ℝ), R₀ ≤ R →
            P {ω | ¬ LocGood μ v θ aS C c₁ Cs N p R ω} ≤
              ENNReal.ofReal (C * Real.exp (-(c * R ^ c₂)))) ∧
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (R : ℝ), R₀ ≤ R →
            ∀ ω, LocGood μ v θ aS C c₁ Cs N p R ω →
              (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
                |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ R ^ aS ∧
                ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → walkCost ω γ = passageTime ω x y →
                  (γ.length : ℝ) ≤ C' * (‖point y - point x‖ + R ^ aS)) ∧
              (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
                InStrip 0 N x → InStrip 0 N y →
                  (stripTime 0 N ω x y).toReal ≤ C * (‖point y - point x‖ + R ^ aS) ∧
                  (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R → R ^ (0.9 : ℝ) ≤ N →
                    |(stripTime 0 N ω x y).toReal - μ.val (point y - point x)| ≤
                      C * R ^ (0.85 : ℝ)) ∧
                  (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R →
                    R ≤ C * ‖point y - point x‖ →
                    |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)| →
                    (stripTime 0 N ω x y).toReal ≤
                      μ.val (point y - point x) + C * R ^ aS * Real.log R)) ∧
              (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ∀ γ : (latticeGraph 1).Walk x y,
                γ.IsPath → R ^ aS ≤ γ.length → (γ.length : ℝ) ≤ Cs * R / 2 →
                  θ * γ.length ≤ heavyCount v ω γ)

private theorem locGood_consequences_core_part1 (F : Measure ℝ≥0) (aS : ℝ)
    (_haS : (1 / 2 : ℝ) < aS) (_haS₁ : aS < (0.6 : ℝ)) (cH : ℝ) (_hcH : (0 : ℝ) < cH) (c₁ cK : ℝ)
    (_hc₁ : (0 : ℝ) < c₁) (_hcK : (0 : ℝ) < cK) (A KS cS : ℝ) (hKS : (0 : ℝ) < KS)
    (_hcS : (0 : ℝ) < cS)
    (hcrude : ∀ (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P], IsIIDWeights P F → ∀ {Cs
        R s : ℝ} {N : ℤ} {p x y : Vertex (1 : ℕ)}, (12 : ℝ) ≤ Cs → (1 : ℝ) ≤ R → (1 : ℝ) ≤ s → (2
        : ℤ) ≤ N → ‖point x - point p‖ ≤ (2 : ℝ) * R → ‖point y - point p‖ ≤ (2 : ℝ) * R → InStrip
        (0 : ℤ) N x → InStrip (0 : ℤ) N y → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ)
        | A * (‖point y - point x‖ + s) < (squareTime Cs p R N true ω x y).toReal} ≤
        ENNReal.ofReal (KS * Real.exp (-(cS * s)))) (B₀ : ℝ) (_hB₀ : (0 : ℝ) < B₀) :
    let B : ℝ := (2 : ℝ) * B₀
    let Cs : ℝ := (12 : ℝ) + (2 : ℝ) * (((4 : ℝ) * B + (2 : ℝ)) / c₁)
    let q : ℝ := aS - (1 / 2 : ℝ)
    let c : ℝ := min (1 : ℝ) (min cK (min cS cH)) / (2 : ℝ)
    ∀ (_hCs : (12 : ℝ) ≤ Cs) (_hc : (0 : ℝ) < c)
      (_hrate : (2 : ℝ) * c ≤ (1 : ℝ) ∧ (2 : ℝ) * c ≤ cK ∧ (2 : ℝ) * c ≤ cS ∧ (2 : ℝ) * c ≤ cH)
      (Rf : ℝ) (Rg : ℝ) (Rt : ℝ),
    let R₀ : ℝ := max Rf (max Rg (max Rt (max (4 : ℝ) (Real.exp (1 : ℝ)))))
    ∀ (_hR₀ : (4 : ℝ) ≤ R₀) (P : Measure (Config (1 : ℕ))) [_aux1 : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (N : ℤ) (_hN : (2 : ℤ) ≤ N) (p : Vertex (1 : ℕ)) (R : ℝ)
      (_hR : R₀ ≤ R) (_hs : (1 : ℝ) ≤ R ^ aS) (_hR₁ : (1 : ℝ) ≤ R) (_hRpos : (0 : ℝ) < R),
    let s : ℝ := R ^ aS
    ∀ (_hRq : R ^ q ≤ s),
    let e : ℝ := Real.exp (-(c * R ^ q))
    let BadS : Vertex (1 : ℕ) → Vertex (1 : ℕ) → Set (Config (1 : ℕ)) := fun (x y : Vertex (1 :
        ℕ)) ↦ {ω : Config (1 : ℕ) | InStrip (0 : ℤ) N x ∧ InStrip (0 : ℤ) N y ∧ A * (‖point y -
        point x‖ + s) < (squareTime Cs p R N true ω x y).toReal}
    ∀ (_hres : ∀ {d T : ℝ}, (2 : ℝ) * c ≤ d → R ^ q ≤ T → Real.exp (-(d * T)) ≤ e * e),
    ∀ (x y : Vertex (1 : ℕ)), ‖point x - point p‖ ≤ (2 : ℝ) * R → ‖point y - point p‖ ≤ (2 : ℝ) *
        R → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (BadS x y) ≤ ENNReal.ofReal (KS * (e * e)) := by
  intro B Cs q c hCs hc hrate Rf Rg Rt R₀ hR₀ P _ hP N hN p R hR hs hR₁ hRpos s hRq e BadS hres x
    y hx hy
  by_cases hg : InStrip 0 N x ∧ InStrip 0 N y
  · have heq : BadS x y =
        {ω | A * (‖point y - point x‖ + s) < (squareTime Cs p R N true ω x y).toReal} := by
      ext ω
      simp [BadS, hg.1, hg.2]
    rw [heq]
    exact (hcrude P hP hCs hR₁ hs hN hx hy hg.1 hg.2).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hres hrate.2.2.1 hRq) hKS.le))
  · have heq : BadS x y = ∅ := by
      ext ω
      exact ⟨fun h => (hg ⟨h.1, h.2.1⟩).elim, False.elim⟩
    rw [heq, measure_empty]
    exact bot_le

/-- The proof of `locGood_consequences`, stated with names for its long hypotheses and its
conclusion. -/
private theorem locGood_consequences_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (aS : ℝ) (haS : 1 / 2 < aS) (haS₁ : aS < 0.6) :
    LocGoodConsequencesConclusion F aS := by
  unfold LocGoodConsequencesConclusion
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨v, hv, _, θ, cH, KH, hθ, hcH, hKH, hheavy⟩ :=
    exists_strictComparison_of_atom_lt_half F hexp hatom
  obtain ⟨c₁, cK, KK, hc₁, hcK, hKK, hkesten⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨A, KS, cS, hA, hKS, hcS, hcrude⟩ := locTest_measure_strip_crude_pair_le F hexp
  obtain ⟨B₀, hB₀, hnorm₀⟩ := locTest_timeConstant_le F hW
  let B := 2 * B₀
  let L := 1 + (B + 1) / c₁
  let Cs := 12 + 2 * ((4 * B + 2) / c₁)
  let q := aS - 1 / 2
  let c := min 1 (min cK (min cS cH)) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hCs : 12 ≤ Cs := le_add_of_nonneg_right (by positivity)
  have hLmul : c₁ * L = c₁ + B + 1 := by dsimp [L]; field_simp [hc₁.ne']; ring
  have hCsmul : c₁ * (Cs / 2) = 6 * c₁ + 4 * B + 2 := by dsimp [Cs]; field_simp [hc₁.ne']; ring
  have hq : 0 < q := by dsimp [q]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hrate : 2 * c ≤ 1 ∧ 2 * c ≤ cK ∧ 2 * c ≤ cS ∧ 2 * c ≤ cH := by
    dsimp [c]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨Rf, _, hfree⟩ := locTest_measure_free_pair_le (aS := aS) F hW hq
    (by dsimp [q]; linarith) (by dsimp [q]; linarith)
  obtain ⟨Rg, hRg⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < (0.1 : ℝ) by norm_num)).eventually_ge_atTop (2 * (16 * L + 1)))
  obtain ⟨Rt, hRt⟩ := eventually_atTop.mp (locTest_eventually_power_mul_exp_le hq hc 4)
  let R₀ := max Rf (max Rg (max Rt (max 4 (Real.exp 1))))
  have hR₀ : 4 ≤ R₀ := by dsimp [R₀]; exact le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _)))
  let Cshape := 2 * A * (16 * L + 2) + 2 * B * (16 * L + 1) + 5 * (4 * B + 1)
  let Cap := 2 * A * (96 * L + 3) + 2 * B * (96 * L + 2) +
    2 * (4 * B + 1) * (24 * L + 1) / Real.log 2
  let C := max (1 + 7 ^ 4 * (1 + KK + KS + KH)) (max A (max Cshape Cap))
  have hC : 1 ≤ C := le_max_of_le_left (le_add_of_nonneg_right (by positivity))
  have hCA : A ≤ C := le_max_of_le_right (le_max_left A (max Cshape Cap))
  have hCshape : Cshape ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_left Cshape Cap))
  have hCap : Cap ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right Cshape Cap))
  have hradius (R : ℝ) (hR : R₀ ≤ R) :
      4 ≤ R ∧ 1 ≤ R ^ aS ∧ R ^ aS ≤ R ^ (0.6 : ℝ) ∧ R ^ (0.6 : ℝ) ≤ R := by
    have hr : 1 ≤ R := by linarith only [hR₀.trans hR]
    exact ⟨hR₀.trans hR, Real.one_le_rpow hr (by linarith),
      Real.rpow_le_rpow_of_exponent_le hr haS₁.le, by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr
          (show (0.6 : ℝ) ≤ 1 by norm_num)⟩
  have hcutoff (R : ℝ) (hR : R₀ ≤ R) :
      R ^ aS ≤ (⌈Cs / 2 * R⌉₊ : ℝ) ∧ (⌈Cs / 2 * R⌉₊ : ℝ) + 2 * R ≤ Cs * R ∧
        B * (4 * R) + R ^ aS < c₁ * (⌈Cs / 2 * R⌉₊ : ℝ) := by
    obtain ⟨h₄, _, hs, hs'⟩ := hradius R hR
    have hm := Nat.le_ceil (Cs / 2 * R)
    have hbound := Nat.ceil_lt_add_one (show 0 ≤ Cs / 2 * R by positivity)
    have hsize := mul_le_mul_of_nonneg_right hCs (show 0 ≤ R by linarith)
    have hcost := mul_le_mul_of_nonneg_left hm hc₁.le
    rw [← mul_assoc, hCsmul] at hcost
    refine ⟨by linarith only [hm, hsize, hs, hs', h₄], by linarith only [hbound, hsize, h₄], ?_⟩
    nlinarith only [hcost, hs, hs', h₄, mul_nonneg hc₁.le (show 0 ≤ R by linarith)]
  refine ⟨v, hv, θ, C, c₁, Cs, c, q, R₀, L, hθ, by linarith, hc₁, by linarith,
    hc, hq, by linarith, by linarith, ?_, ?_⟩
  · intro P _ hP μ hμ N hN p R hR
    obtain ⟨h₄, hs, hs6, hsR⟩ := hradius R hR
    have hR₁ : 1 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    let s := R ^ aS
    let m := ⌈s⌉₊
    have hm : 1 ≤ m := by exact_mod_cast hs.trans (Nat.le_ceil s)
    have hRq : R ^ q ≤ s := Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [q]; linarith)
    have hnorm := locTest_norm_le_of_lattice hB₀.le (hnorm₀ P hP μ hμ)
    have hwide : 2 * (16 * L + 1) * R ^ (0.8 : ℝ) ≤ R ^ (0.9 : ℝ) := by
      have hh := hRg R (le_trans (le_max_of_le_right (le_max_left _ _)) hR)
      have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hRpos.le (0.8 : ℝ))
      rw [← Real.rpow_add hRpos] at hh'
      norm_num at hh' ⊢
      exact hh'
    have hlog : 1 ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).2
      ((le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).trans hR)
    let e := Real.exp (-(c * R ^ q))
    let BadF (x y : Vertex 1) : Set (Config 1) :=
      {ω | s < |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}
    let BadK (x : Vertex 1) : Set (Config 1) :=
      {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧ m ≤ γ.length ∧
        (walkCost ω γ : ℝ) ≤ c₁ * γ.length}
    let BadS (x y : Vertex 1) : Set (Config 1) :=
      {ω | InStrip 0 N x ∧ InStrip 0 N y ∧
        A * (‖point y - point x‖ + s) < (squareTime Cs p R N true ω x y).toReal}
    let BadH (x : Vertex 1) : Set (Config 1) :=
      {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧ m ≤ γ.length ∧
        (heavyCount v ω γ : ℝ) < θ * γ.length}
    let EF : Set (Config 1) := {ω | ∃ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧
      ‖point y - point p‖ ≤ 2 * R ∧ ω ∈ BadF x y}
    let EK : Set (Config 1) := {ω | ∃ x : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧ ω ∈ BadK x}
    let ES : Set (Config 1) := {ω | ∃ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧
      ‖point y - point p‖ ≤ 2 * R ∧ ω ∈ BadS x y}
    let EH : Set (Config 1) := {ω | ∃ x : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧ ω ∈ BadH x}
    have hres {d T : ℝ} (hd : 2 * c ≤ d) (hT : R ^ q ≤ T) :
        Real.exp (-(d * T)) ≤ e * e := by
      dsimp [e]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul hd hT (Real.rpow_nonneg hRpos.le _) (by linarith : 0 ≤ d)
      linarith only [hh]
    have ht : R ^ 4 * e ≤ 1 :=
      hRt R (le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR)
    have he : 0 ≤ e := Real.exp_nonneg _
    have hscale {k a : ℝ} (hk₀ : 0 ≤ k) (hk : k ≤ (7 * R) ^ 4) (ha : 0 ≤ a) :=
      locTest_absorb_count ht he hk₀ hk ha
    have hk₂ : (7 * R) ^ 2 ≤ (7 * R) ^ 4 :=
      pow_le_pow_right₀ (by linarith : 1 ≤ 7 * R) (by norm_num : (2 : ℕ) ≤ 4)
    have hbF : P EF ≤ ENNReal.ofReal (7 ^ 4 * 1 * e) := by
      refine (locTest_measure_bad_pairs_le P p hR₁ BadF ?_).trans (hscale (by positivity) (le_refl
      _) zero_le_one)
      intro x y hx hy
      exact (hfree P hP μ hμ R ((le_max_left _ _).trans hR) x y
        (by linarith only [locTest_norm_displacement_le hx hy])).trans
          (ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hres hrate.1 (le_refl (R ^ q))))
    have hbK : P EK ≤ ENNReal.ofReal (7 ^ 4 * KK * e) := by
      refine (locTest_measure_bad_vertices_le P p hR₁ BadK ?_).trans (hscale (by positivity) hk₂
      hKK.le)
      intro x _
      exact (hkesten P hP x m).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hres hrate.2.1 (hRq.trans (Nat.le_ceil _))) hKK.le))
    have hbS : P ES ≤ ENNReal.ofReal (7 ^ 4 * KS * e) := by
      refine (locTest_measure_bad_pairs_le P p hR₁ BadS ?_).trans (hscale (by positivity) (le_refl
      _) hKS.le)
      exact locGood_consequences_core_part1 F aS haS haS₁ cH hcH c₁ cK hc₁ hcK A KS cS hKS hcS
        hcrude B₀ hB₀ hCs hc hrate Rf Rg Rt hR₀ P hP N hN p R hR hs hR₁ hRpos hRq hres
    have hbH : P EH ≤ ENNReal.ofReal (7 ^ 4 * KH * e) := by
      refine (locTest_measure_bad_vertices_le P p hR₁ BadH ?_).trans (hscale (by positivity) hk₂
      hKH.le)
      intro x _
      have hh := (hheavy P hP).1 {x} m hm
      simp only [Finset.mem_singleton, exists_eq_left, Finset.card_singleton, Nat.cast_one, mul_one]
      at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hres hrate.2.2.2 (hRq.trans (Nat.le_ceil _))) hKH.le))
    have hsub : {ω | ¬ LocGood μ v θ aS C c₁ Cs N p R ω} ≤ᵐ[P] EF ∪ EK ∪ ES ∪ EH := by
      filter_upwards [ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP] with ω hgeo hbad
      by_contra hn
      apply hbad
      have hgF (x y : Vertex 1) (hx : ‖point x - point p‖ ≤ 2 * R)
          (hy : ‖point y - point p‖ ≤ 2 * R) :
          |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ s :=
        le_of_not_gt fun h => hn (Or.inl (Or.inl (Or.inl ⟨x, y, hx, hy, h⟩)))
      have hgK (x y : Vertex 1) (hx : ‖point x - point p‖ ≤ 2 * R)
          (γ : (latticeGraph 1).Walk x y) (hp : γ.IsPath) (hl : s ≤ γ.length) :
          c₁ * γ.length < (walkCost ω γ : ℝ) :=
        lt_of_not_ge fun h => hn (Or.inl (Or.inl (Or.inr
          ⟨x, hx, y, γ, hp, Nat.ceil_le.mpr hl, h⟩)))
      have hgS (x y : Vertex 1) (hx : ‖point x - point p‖ ≤ 2 * R)
          (hy : ‖point y - point p‖ ≤ 2 * R) (hxs : InStrip 0 N x) (hys : InStrip 0 N y) :
          (squareTime Cs p R N true ω x y).toReal ≤ A * (‖point y - point x‖ + s) :=
        le_of_not_gt fun h => hn (Or.inl (Or.inr ⟨x, y, hx, hy, hxs, hys, h⟩))
      refine locGood_of_path_tests haS₁ hA hB.le hC hc₁ hCs hL hLmul h₄ hs hs6 hwide hlog
        hN hCA hCshape hCap (hcutoff R hR) hnorm hgeo hgF hgK hgS ?_
      intro x y hx γ hp hl
      exact le_of_not_gt fun h => hn (Or.inr ⟨x, hx, y, γ, hp, Nat.ceil_le.mpr hl, h⟩)
    refine (measure_mono_ae hsub).trans (((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hbF hbK)) hbS)) hbH)).trans ?_)
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;>
      try (dsimp [e]; positivity)
    apply ENNReal.ofReal_le_ofReal
    have hCZ : (7 : ℝ) ^ 4 * (1 + KK + KS + KH) ≤ C := by
      dsimp [C]
      exact le_max_of_le_left (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hCZ (show 0 ≤ e by dsimp [e]; positivity)]
  · intro P _ hP μ hμ N _ p R hR ω hgood
    obtain ⟨h₄, _, _, _⟩ := hradius R hR
    obtain ⟨hm₁, hm₂, hm₃⟩ := hcutoff R hR
    have hnorm := locTest_norm_le_of_lattice hB₀.le (hnorm₀ P hP μ hμ)
    have hfree' (x y : Vertex 1) (hx : ‖point x - point p‖ ≤ 2 * R)
        (hy : ‖point y - point p‖ ≤ 2 * R) :=
      locTest_free_consequences (by linarith : 0 ≤ R) (by linarith : 10 ≤ Cs)
        hc₁ hm₁ hm₂ hm₃ hB.le hL (by linarith only [hLmul, hc₁]) (by linarith only [hLmul, hc₁, hB])
        (hnorm (point y - point x)) hgood hx hy
    refine ⟨hfree', ?_, fun x y hx γ hp hl hu =>
      locTest_heavy_consequence (by linarith : 0 ≤ R) (by linarith : 4 ≤ Cs) hgood hx γ hp hl hu⟩
    intro x y hx hy hxs hys
    exact locTest_strip_consequences (by linarith) (by linarith) hC hgood
      (hfree' x y hx hy).1 hx hy hxs hys

/-- **Consequences with the true passage times** (lattice.tex items 1–2 l.171–176 and l.180;
aperture.tex l.170–175): on the tests at `R` (with `Cs` large, as produced above), free times on
`B(p, 2R)` are within `R^{a_*}` of `μ`, free geodesics have at most `C'(|y − x| + R^{a_*})` edges,
strip times obey the three strip bounds, and long self-avoiding walks from `B(p, 2R)` of at most
`Cs R/2` edges carry `θ` heavy edges per edge. -/
theorem locGood_consequences (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (aS : ℝ) (haS : 1 / 2 < aS) (haS₁ : aS < 0.6) :
    ∃ v : ℝ≥0, minWeight F < v ∧
      ∃ θ C c₁ Cs c c₂ R₀ C' : ℝ, 0 < θ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < Cs ∧ 0 < c ∧ 0 < c₂ ∧ 0 < R₀ ∧
        0 < C' ∧
        (∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (R : ℝ), R₀ ≤ R →
            P {ω | ¬ LocGood μ v θ aS C c₁ Cs N p R ω} ≤
              ENNReal.ofReal (C * Real.exp (-(c * R ^ c₂)))) ∧
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (R : ℝ), R₀ ≤ R →
            ∀ ω, LocGood μ v θ aS C c₁ Cs N p R ω →
              (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
                |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ R ^ aS ∧
                ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → walkCost ω γ = passageTime ω x y →
                  (γ.length : ℝ) ≤ C' * (‖point y - point x‖ + R ^ aS)) ∧
              (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
                InStrip 0 N x → InStrip 0 N y →
                  (stripTime 0 N ω x y).toReal ≤ C * (‖point y - point x‖ + R ^ aS) ∧
                  (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R → R ^ (0.9 : ℝ) ≤ N →
                    |(stripTime 0 N ω x y).toReal - μ.val (point y - point x)| ≤
                      C * R ^ (0.85 : ℝ)) ∧
                  (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R →
                    R ≤ C * ‖point y - point x‖ →
                    |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)| →
                    (stripTime 0 N ω x y).toReal ≤
                      μ.val (point y - point x) + C * R ^ aS * Real.log R)) ∧
              (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ∀ γ : (latticeGraph 1).Walk x y,
                γ.IsPath → R ^ aS ≤ γ.length → (γ.length : ℝ) ≤ Cs * R / 2 →
                  θ * γ.length ≤ heavyCount v ω γ) :=
  locGood_consequences_core F hexp hatom aS haS haS₁

/-- **The test probabilities** (lattice.tex l.166–178; aperture.tex l.168–173), in the regime of
the roots: one threshold `v > τ_*` and density `θ` (from FPP-Geodesics' high-edge density, as in
X-SC), and constants such that the tests fail with probability at most `C e^{−c R^{c₂}}`,
uniformly in the center and the width. -/
theorem exists_measure_not_locGood_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (aS : ℝ) (haS : 1 / 2 < aS) (haS₁ : aS < 0.6) :
    ∃ v : ℝ≥0, minWeight F < v ∧
      ∃ θ C c₁ Cs c c₂ R₀ : ℝ, 0 < θ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < Cs ∧ 0 < c ∧ 0 < c₂ ∧ 0 < R₀ ∧
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (R : ℝ), R₀ ≤ R →
            P {ω | ¬ LocGood μ v θ aS C c₁ Cs N p R ω} ≤
              ENNReal.ofReal (C * Real.exp (-(c * R ^ c₂))) := by
  obtain ⟨v, hv, θ, C, c₁, Cs, c, c₂, R₀, _, hθ, hC, hc₁, hCs, hc, hc₂, hR₀, _, hprob, _⟩ :=
    locGood_consequences F hexp hatom aS haS haS₁
  exact ⟨v, hv, θ, C, c₁, Cs, c, c₂, R₀, hθ, hC, hc₁, hCs, hc, hc₂, hR₀, hprob⟩

end FPPLattice
