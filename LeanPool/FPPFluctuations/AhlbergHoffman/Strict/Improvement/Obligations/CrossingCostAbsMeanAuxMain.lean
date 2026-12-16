/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CostBounds
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowPriceSubLink
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxPointwise

/-!
# Helpers for `crossingCost_abs_mean`: the assembly

Source: Part V, Section 9.1. The constants are chosen as follows. `δ₀` is the least of the
neighborhoods of `costBounds`,
`link_negPart_mean` and `rowPrice_sub_link`. The family of roads `G, W_j, W_{j+1}` has three
members, windows of length at most `38` and nominal points within `38` of `j A`, which fixes the
constants of
`costBounds`; `C` is its constant at `s = 8000 / q_s`. `Cn` is the constant of `link_negPart_mean`
at `q_s` and `C₁`
that of `rowPrice_sub_link`. Then `C₀ = 3 C + 2 (Cn + C₁)`. The scale `(N, q)` collects those of the
three
dependencies and the scale of exact wall origins.

For a column `j` and the phase `φ = a σ` the cost `Z_j` of the master world is the cost of the
primary completion, a
world of the grid roads (`crossingCost_eq_gCost`), so by `completionWorld_law` its law is that of
`gCost`.
It is measurable (`measurable_gCost`). Pointwise (`pointwise_bound`)
`|Z_j| ≤ β⁻¹ (3 U) + β⁻¹ (L_∓)⁻ + β⁻¹ (L_±)⁻` (negative parts of the two row prices), with `U` the
majorant of `costBounds`; and
`(L/β)⁻ ≤ β⁻¹ X⁻ + |L/β - X/β|` for each row price `L` (`row_neg_le`) with `X` the link of the row.
Integrating, `∫ U ≤ C β`
(`costBounds`), `∫ X⁻ ≤ Cn β` (`link_negPart_mean`) and `∫ |L_±/β - X/β| ≤ C₁ s`
(`rowPrice_sub_link`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux

open CrossingCostLocalAux

/-- The real arithmetic of the final bound. -/
theorem final_arith {β C Cn C₁ s : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hCn : 0 ≤ Cn) (hC₁ : 0 ≤ C₁)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (ENNReal.ofReal β⁻¹ * 3) * ENNReal.ofReal (C * β) +
      ((ENNReal.ofReal β⁻¹ * ENNReal.ofReal (Cn * β) + ENNReal.ofReal (C₁ * s)) +
        (ENNReal.ofReal β⁻¹ * ENNReal.ofReal (Cn * β) + ENNReal.ofReal (C₁ * s))) ≤
      ENNReal.ofReal (3 * C + 2 * (Cn + C₁)) := by
  have hβi : 0 ≤ β⁻¹ := inv_nonneg.2 hβ.le
  have e1 : (ENNReal.ofReal β⁻¹ * 3) * ENNReal.ofReal (C * β) = ENNReal.ofReal (3 * C) := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3, ← ENNReal.ofReal_mul hβi, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have e2 : ENNReal.ofReal β⁻¹ * ENNReal.ofReal (Cn * β) = ENNReal.ofReal Cn := by
    rw [← ENNReal.ofReal_mul hβi]
    congr 1
    field_simp
  have hCs0 : 0 ≤ C₁ * s := mul_nonneg hC₁ hs0
  have hCs : C₁ * s ≤ C₁ := by nlinarith
  rw [e1, e2, ← ENNReal.ofReal_add hCn hCs0, ← ENNReal.ofReal_add (add_nonneg hCn hCs0) (add_nonneg
    hCn hCs0),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The assembly of `crossingCost_abs_mean`: the same statement, proved from the pieces below. -/
theorem crossingCostAbsMean_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
        ∀ j : ℤ,
          letI := worldMeasurableSpace π.U BlockLabel
          Measurable (crossingCost π L ((a : ℝ) * rowSpacing g) j) ∧
          ∫⁻ x, ENNReal.ofReal |crossingCost π L ((a : ℝ) * rowSpacing g) j x|
            ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal C₀ := by
  obtain ⟨δ₁, hδ₁, hcb⟩ := costBounds P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, hneg⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, C₁, hC₁, hrow⟩ := rowPrice_sub_link P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro q_s hq hq'
  obtain ⟨R, hR, hCB⟩ := hcb 3 (36 * ((1 : ℕ) : ℝ) + 2) (36 * ((1 : ℕ) : ℝ) + 2)
  obtain ⟨C, hC0, hCB⟩ := hCB ((8000 : ℚ) / q_s)
  obtain ⟨Cn, hCn0, hnegC⟩ := hneg q_s hq
  refine ⟨3 * C + 2 * (Cn + C₁), by positivity, ?_⟩
  intro g hgs hnear
  have hgs' : g.s = (8000 : ℚ) / q_s := by
    have : ((g.s : ℚ) : ℝ) = (((8000 : ℚ) / q_s : ℚ) : ℝ) := by rw [hgs]; push_cast; rfl
    exact_mod_cast this
  have hs10 : (g.s : ℝ) < 1 / 10 := by rw [hgs]; exact hq'
  have hn1 : NearFaceEndpoints δ₁ g := hnear.mono (min_le_left _ _)
  have hn2 : NearFaceEndpoints δ₂ g := hnear.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hn3 : NearFaceEndpoints δ₃ g := hnear.mono ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ncb, hNcb⟩ := hCB g hgs' hn1
  obtain ⟨Nneg, qneg, hNneg⟩ := hnegC g hgs hn2
  obtain ⟨Nrow, qrow, hNrow⟩ := hrow q_s hq g hgs hs10 hn3
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨qex, hqex⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hgs
  refine ⟨max Ncb (max Nneg Nrow), qneg * qrow * qex, ?_⟩
  intro n hn hqn π L a ha j
  have hn1' : Ncb ≤ n := (le_max_left _ _).trans hn
  have hn2' : Nneg ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3' : Nrow ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hqn' : (qneg : ℕ) * (qrow : ℕ) * (qex : ℕ) ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hqn1 : (qneg : ℕ) ∣ (n : ℕ) := (Dvd.intro ((qrow : ℕ) * (qex : ℕ)) (by ring)).trans hqn'
  have hqn2 : (qrow : ℕ) ∣ (n : ℕ) := (Dvd.intro ((qneg : ℕ) * (qex : ℕ)) (by ring)).trans hqn'
  have hqn3 : (qex : ℕ) ∣ (n : ℕ) := (Dvd.intro ((qneg : ℕ) * (qrow : ℕ)) (by ring)).trans hqn'
  -- the phase
  set φ : ℝ := (a : ℝ) * rowSpacing g with hφ
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := PrimaryNodeSpecAux.rowSpacing_eq hq0 hgs
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ0 : 0 ≤ φ := by rw [hφ, hσ]; positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ, hσ, mul_one_div, div_le_one hqpos]
    exact_mod_cast ha.le
  have hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ,
      ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z := fun j i => hqex n hqn3 j a i
  have hβ : 0 < π.value := LinkNegPartMeanAux.value_pos P F hPF p hp hMoment hAtom μ hμ f π
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have hgm := measurable_gCost π φ j
  refine ⟨hgm.comp hmp.measurable, ?_⟩
  -- the majorant of `costBounds`
  have hcard : (OfferDecompositionAux.winSet g n φ j (j + 1)).card ≤ 3 := by
    have := OfferDecompositionAux.card_winSet_le (g := g) (n := n) φ j (j + 1)
    omega
  have hwin := OfferDecompositionAux.winSet_bounds φ hφ0 hφ1 hex 1 le_rfl j (j + 1) (by omega) (by
    omega)
  obtain ⟨U, hUm, -, hUint, hUae⟩ := hNcb n hn1' π (OfferDecompositionAux.winSet g n φ j (j + 1))
    ((j : ℝ) • directionA g) (OfferDecompositionAux.winLo j (10 * ((1 : ℕ) : ℝ)))
    (OfferDecompositionAux.winHi (j + 1) (10 * ((1 : ℕ) : ℝ))) hcard hwin
  have hKb : 6 * ((g.s : ℝ) / 1000) + 1 ≤ 10 * ((1 : ℕ) : ℝ) := by
    have := CommonPointExistsAux.s_lt' g
    norm_num
    linarith
  -- measurable pieces
  have hNm (u : Bool) : Measurable (fun w : World π.U (Bool × ℤ) =>
      (-(link π φ j (primaryRow j u) w)).toENNReal) :=
    measurable_ereal_toENNReal.comp (measurable_neg.comp (LinkMeasurableAux.measurable_link π φ j
      _))
  have hDm (u : Bool) : Measurable (fun w : World π.U (Bool × ℤ) => ENNReal.ofReal
      |(gRow π φ j u w).toReal / π.value - (link π φ j (primaryRow j u) w).toReal / π.value|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((((measurable_gRow π φ j u).ereal_toReal).div_const _).sub
        (((LinkMeasurableAux.measurable_link π φ j _).ereal_toReal).div_const _)))
  set c : ℝ≥0∞ := ENNReal.ofReal π.value⁻¹ * 3 with hc
  have hcne : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  let T : Bool → World π.U (Bool × ℤ) → ℝ≥0∞ := fun u w =>
    ENNReal.ofReal π.value⁻¹ * (-(link π φ j (primaryRow j u) w)).toENNReal +
      ENNReal.ofReal |(gRow π φ j u w).toReal / π.value - (link π φ j (primaryRow j u) w).toReal /
        π.value|
  have hTm (u : Bool) : Measurable (T u) := ((hNm u).const_mul _).add (hDm u)
  -- the pointwise bound
  have hae : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      ENNReal.ofReal |gCost π φ j w| ≤ c * U w + (T false w + T true w) := by
    filter_upwards [hUae] with w hw
    refine (pointwise_bound π φ j w hβ (hex j) (hex (j + 1)) hφ0 hφ1 hKb hw).trans ?_
    gcongr
    · exact row_neg_le π φ j false w hβ
    · exact row_neg_le π φ j true w hβ
  -- the integral of a row term
  have hTint (u : Bool) : ∫⁻ w, T u w ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal π.value⁻¹ * ENNReal.ofReal (Cn * π.value) + ENNReal.ofReal (C₁ * (g.s : ℝ)) :=
        by
    have h1 : ∫⁻ w, T u w ∂(worldLaw P π.U (Bool × ℤ)) =
        ENNReal.ofReal π.value⁻¹ * ∫⁻ w, (-(link π φ j (primaryRow j u) w)).toENNReal
            ∂(worldLaw P π.U (Bool × ℤ)) +
          ∫⁻ w, ENNReal.ofReal |(gRow π φ j u w).toReal / π.value -
            (link π φ j (primaryRow j u) w).toReal / π.value| ∂(worldLaw P π.U (Bool × ℤ)) := by
      change ∫⁻ w, (ENNReal.ofReal π.value⁻¹ * (-(link π φ j (primaryRow j u) w)).toENNReal +
        ENNReal.ofReal |(gRow π φ j u w).toReal / π.value -
          (link π φ j (primaryRow j u) w).toReal / π.value|) ∂(worldLaw P π.U (Bool × ℤ)) = _
      rw [lintegral_add_left ((hNm u).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h2 := hNneg n hn2' hqn1 π a ha j (primaryRow j u)
    have h3 : ∫⁻ w, ENNReal.ofReal |(gRow π φ j u w).toReal / π.value -
        (link π φ j (primaryRow j u) w).toReal / π.value| ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ENNReal.ofReal (C₁ * (g.s : ℝ)) := by
      rw [← hmp.lintegral_comp (hDm u)]
      exact hNrow n hn3' hqn2 π L a ha j u
    rw [h1]
    gcongr
  have hmeas_h : Measurable (fun w : World π.U (Bool × ℤ) => ENNReal.ofReal |gCost π φ j w|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm)
  have hs0 : (0 : ℝ) ≤ g.s := (CommonPointExistsAux.s_pos' g).le
  have hs1 : (g.s : ℝ) ≤ 1 := by linarith
  calc ∫⁻ x, ENNReal.ofReal |crossingCost π L φ j x| ∂(worldLaw P π.U BlockLabel)
      = ∫⁻ w, ENNReal.ofReal |gCost π φ j w| ∂(worldLaw P π.U (Bool × ℤ)) :=
        hmp.lintegral_comp hmeas_h
    _ ≤ ∫⁻ w, (c * U w + (T false w + T true w)) ∂(worldLaw P π.U (Bool × ℤ)) := lintegral_mono_ae
      hae
    _ = c * ∫⁻ w, U w ∂(worldLaw P π.U (Bool × ℤ)) +
          (∫⁻ w, T false w ∂(worldLaw P π.U (Bool × ℤ)) + ∫⁻ w, T true w ∂(worldLaw P π.U (Bool ×
            ℤ))) := by
        rw [lintegral_add_left (hUm.const_mul c), lintegral_const_mul' c _ hcne,
          lintegral_add_left (hTm false)]
    _ ≤ c * ENNReal.ofReal (C * π.value) +
          ((ENNReal.ofReal π.value⁻¹ * ENNReal.ofReal (Cn * π.value) + ENNReal.ofReal (C₁ * (g.s :
            ℝ))) +
            (ENNReal.ofReal π.value⁻¹ * ENNReal.ofReal (Cn * π.value) + ENNReal.ofReal (C₁ * (g.s :
              ℝ)))) := by
        gcongr
        · exact hTint false
        · exact hTint true
    _ ≤ ENNReal.ofReal (3 * C + 2 * (Cn + C₁)) := final_arith hβ hC0.le hCn0.le hC₁ hs0 hs1

end AhlbergHoffman.Strict.Improvement.CrossingCostAbsMeanAux
