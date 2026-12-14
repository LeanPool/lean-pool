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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Percolation.LongPathsHighEdges
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.StripLongWord
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTop
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxArith
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic

/-!
# Helpers for `priceDifference_small`: the proof of the statement

Source: Part V, Section 9.1. The master event is the preimage of the grid event under the primary
completion
(`completionWorld_law`); the grid event is bounded by `gridBad_le`. The nodes exist almost surely
(`primaryNode_spec`), the lower link is finite almost surely (`link_lt_top`, `link_negPart_mean`),
every edge occurrence of the walls lies in its strip (`prepare_tracking`), the admissible crossings
contain long
simple words in the region (`stripLongWord`), and a deficient simple word in the region is rare
(`measure_longPaths_fewHigh_le`). The constants `δ₀` and `s₀` depend only on the data before the
geometry.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Almost sure statements transfer from the master world to the grid world through the primary
completion.
-/
theorem ae_grid_of_ae_master (π : RoadPair P g n) (L : ℕ)
    (hmp : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L Completion.primary) (worldLaw P π.U BlockLabel)
        (worldLaw P π.U (Bool × ℤ)))
    {S : Set (World π.U (Bool × ℤ))} (hS : letI := worldMeasurableSpace π.U (Bool × ℤ);
      MeasurableSet S)
    (h : letI := worldMeasurableSpace π.U BlockLabel
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), completionWorld π L Completion.primary x ∈ S) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), w ∈ S := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := (ae_map_iff hmp.measurable.aemeasurable (p := fun w => w ∈ S) hS).mpr h
  rwa [hmp.map_eq] at this

theorem measurableSet_nodes (π : RoadPair P g n) (φ : ℝ) (j : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    MeasurableSet {w : World π.U (Bool × ℤ) |
      (∃ k, gNode π φ j w = some k) ∧ (∃ k, gNode π φ (j + 1) w = some k)} := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have h1 := CrossingCostAbsMeanAux.measurableSet_gNode_eq π φ j none
  have h2 := CrossingCostAbsMeanAux.measurableSet_gNode_eq π φ (j + 1) none
  have : {w : World π.U (Bool × ℤ) | (∃ k, gNode π φ j w = some k) ∧ (∃ k, gNode π φ (j + 1) w =
    some k)} =
      {w | gNode π φ j w = none}ᶜ ∩ {w | gNode π φ (j + 1) w = none}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    rw [← Option.ne_none_iff_exists', ← Option.ne_none_iff_exists']
  rw [this]
  exact h1.compl.inter h2.compl

/-- The master event is contained in the preimage of the grid event under the primary completion. -/
theorem master_le_grid (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (c : ℝ)
    (hmp : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L Completion.primary) (worldLaw P π.U BlockLabel)
        (worldLaw P π.U (Bool × ℤ))) :
    letI := worldMeasurableSpace π.U BlockLabel
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    worldLaw P π.U BlockLabel
        {x | |(rowPrice π L φ j true x).toReal - (rowPrice π L φ j false x).toReal| ≤ c} ≤
      worldLaw P π.U (Bool × ℤ) {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤
        c} := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  calc worldLaw P π.U BlockLabel
        {x | |(rowPrice π L φ j true x).toReal - (rowPrice π L φ j false x).toReal| ≤ c}
      = worldLaw P π.U BlockLabel (completionWorld π L Completion.primary ⁻¹'
          {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ c}) := rfl
    _ ≤ (Measure.map (completionWorld π L Completion.primary) (worldLaw P π.U BlockLabel))
          {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ c} :=
        Measure.le_map_apply hmp.measurable.aemeasurable _
    _ = worldLaw P π.U (Bool × ℤ) {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤
      c} := by
        rw [hmp.map_eq]

/-- The grid event has probability at most `1/4` at a good scale. -/
theorem bound_grid_at_scale (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (φ : ℝ) (j : ℤ) {bHi ℓ : ℝ≥0} {Δ θ c' C' c₀ C₀ M : ℝ} {V : Finset (ℤ × ℤ)}
    {R : ℤ × ℤ → Prop} (hΔ : 0 < Δ) (hℓΔ : (ℓ : ℝ) + Δ = bHi) (hL : 0 < F (Set.Iic ℓ)) (hθ : 0 < θ)
    (hc' : 0 < c') (hC' : 0 ≤ C') (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hMdef : M = (2 * (2 * 16 + Δ) / (θ * c₀ * Δ)) * Real.sqrt (C₀ *
      ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal) + 1))
    (hM : 0 < M) (hs₀ : (g.s : ℝ) < (1 / (8 * M)) ^ 2) (hs0 : 0 < (g.s : ℝ))
    (hexp : 2 * C' * C₀ * (g.s : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(c' * c₀) * n) ≤ 1 / 8)
    (hKs : 10 * latticeConstant g ≤ (g.s : ℝ) * n) (hsn : 1 ≤ (g.s : ℝ) * n)
    (hsmall : 2 * ((g.s : ℝ) / 1000) + 3 * latticeConstant g / n ≤ 1 / 16)
    (hV : ∀ v, v ∈ V ↔ R v)
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤
          (g.s : ℝ) / 40))
    (hVcard : (V.card : ℝ) ≤ C₀ * ((g.s : ℝ) * (n : ℝ) ^ 2 + n))
    (hex : ∀ (j' : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j' : ℝ) • directionA g + φ • directionB
      g)) i = z)
    (hword : ∀ (x y : ℤ × ℤ) (γ : grid.Walk x y), IsAdmissibleCrossing g n φ j (primaryRow j false)
      γ →
      abCoord g ((1 / (n : ℝ)) • toPlane x) 0 ≤ (j : ℝ) + 1 / 16 →
      (j : ℝ) + 15 / 16 ≤ abCoord g ((1 / (n : ℝ)) • toPlane y) 0 →
      ∃ (a b : ℤ × ℤ) (γ' : grid.Walk a b), γ'.IsPath ∧ (∀ v ∈ γ'.support, R v) ∧
        c₀ * (n : ℝ) ≤ (γ'.length : ℝ) ∧ ∀ e ∈ γ'.edges, e ∈ γ.edges)
    (hperc : P (ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi) ≤
      ENNReal.ofReal (C' * V.card * Real.exp (-c' * ⌈c₀ * (n : ℝ)⌉₊)))
    (hnode : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
        (∃ k, gNode π φ j w = some k) ∧ (∃ k, gNode π φ (j + 1) w = some k))
    (hlink : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
        link π φ j (primaryRow j false) w ≠ ⊤ ∧ link π φ j (primaryRow j false) w ≠ ⊥)
    (htrA : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), Track π (gridRoad g n φ (true, j)) w)
    (htrB : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), Track π (gridRoad g n φ (true, j + 1)) w) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    worldLaw P π.U (Bool × ℤ)
      {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ 16} ≤ (1 / 4 : ℝ≥0∞) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm1 : 1 ≤ ⌈c₀ * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hmain := gridBad_le F hPF π φ j (θ := θ) (c₀ := c₀) (c' := c') (C' := C') hV hR hex hKs
    hsmall hword
    (a := 16) (Δ := Δ) (by norm_num) hΔ hℓΔ hL hθ hc₀ hm1 hperc hnode hlink htrA htrB
  refine hmain.trans (ofReal_add_le_quarter ?_ ?_)
  · exact term1_bound hc' hC' hC₀ hs0 hnpos hsn hVcard (Nat.le_ceil _) hexp
  · have hK₁ : 0 ≤ (F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal
    := by
      positivity
    have h1 := sqrt_bound (B := 2 * 16 + Δ) (Δ := Δ) (θ := θ) (c₀ := c₀)
      (K₁ := (F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal) (C₀
        := C₀)
      (s := (g.s : ℝ)) (n := (n : ℝ)) (Vc := (V.card : ℝ)) (by linarith) hΔ hθ hc₀ hK₁ hC₀ hs0
        hnpos hsn hVcard
    have h2 := sqrt_term_le hM hs0 hs₀
    rw [hMdef] at h2
    exact h1.trans h2

/-- The statement of `priceDifference_small`. -/
theorem priceDifference_small_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) → (g.s : ℝ) < s₀ → (g.s : ℝ) < 1 / 10 →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
        ∀ j : ℤ,
          letI := worldMeasurableSpace π.U BlockLabel
          worldLaw P π.U BlockLabel
            {x | |(rowPrice π L ((a : ℝ) * rowSpacing g) j true x).toReal -
                (rowPrice π L ((a : ℝ) * rowSpacing g) j false x).toReal| ≤ 16} ≤ (1 / 4 : ℝ≥0∞) :=
                  by
  classical
  obtain ⟨bHi, hess, hHi, θ, c', C', hθ, hc', hC', hperc⟩ :=
    AhlbergHoffman.Strict.measure_longPaths_fewHigh_le F hAtom
  obtain ⟨δ₁, hδ₁, c₀, C₀, hc₀, hC₀, hsl⟩ := stripLongWord P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, hneg⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  -- the levels
  obtain ⟨ℓ, hℓlow, hℓhigh⟩ : ∃ ℓ : ℝ≥0, weightEssInf F < ℓ ∧ ℓ < bHi := by
    refine ⟨(weightEssInf F + bHi) / 2, ?_, ?_⟩
    all_goals
      have h1 : ((weightEssInf F : ℝ≥0) : ℝ) < bHi := NNReal.coe_lt_coe.mpr hess
      refine NNReal.coe_lt_coe.mp ?_
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      linarith
  have hL : 0 < F (Set.Iic ℓ) := measure_Iic_pos F hℓlow
  obtain ⟨Δ, hΔ, hℓΔ⟩ : ∃ Δ : ℝ, 0 < Δ ∧ (ℓ : ℝ) + Δ = bHi := by
    have : (ℓ : ℝ) < bHi := by exact_mod_cast hℓhigh
    exact ⟨(bHi : ℝ) - ℓ, by linarith, by ring⟩
  obtain ⟨M, hMdef, hM⟩ : ∃ M : ℝ, M = (2 * (2 * 16 + Δ) / (θ * c₀ * Δ)) * Real.sqrt (C₀ *
      ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal) + 1) ∧
        0 < M := by
    refine ⟨_, rfl, ?_⟩
    positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (1 / (8 * M)) ^ 2, by positivity, ?_⟩
  intro q_s hq g hg hs₀ hs hnear
  have hq0 : q_s ≠ 0 := by rintro rfl; simp at hq
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  obtain ⟨N₁, q₁, hN₁⟩ := primaryNode_spec P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg
  obtain ⟨q₂, hq₂⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  obtain ⟨N₃, hN₃⟩ := link_lt_top P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨C₂, hC₂, hneg2⟩ := hneg q_s hq
  obtain ⟨N₂, q₃, hN₂⟩ := hneg2 g hg (hnear.mono (min_le_right _ _))
  obtain ⟨N₄, hN₄⟩ := hsl g (hnear.mono (min_le_left _ _))
  -- thresholds
  have hK0 : 0 ≤ latticeConstant g := le_max_of_le_left (norm_nonneg _)
  obtain ⟨N₅, hN₅⟩ := exists_exp_small (c := c' * c₀) (C := 2 * C' * C₀ * (g.s : ℝ)) (by positivity)
    (by positivity)
  obtain ⟨N₆, hN₆⟩ := exists_nat_ge (max (10 * latticeConstant g / (g.s : ℝ))
    (max (96 * latticeConstant g) (1 / (g.s : ℝ))))
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ ⟨N₅ + N₆ + 1, by omega⟩))), q₁ * q₂ * q₃, ?_⟩
  intro n hn hqn π L a ha j
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn7 : (⟨N₅ + N₆ + 1, by omega⟩ : ℕ+) ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hqn' : (q₁ : ℕ) * q₂ * q₃ ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hq1 : (q₁ : ℕ) ∣ (n : ℕ) := dvd_trans ⟨(q₂ : ℕ) * q₃, by ring⟩ hqn'
  have hq2 : (q₂ : ℕ) ∣ (n : ℕ) := dvd_trans ⟨(q₁ : ℕ) * q₃, by ring⟩ hqn'
  have hq3 : (q₃ : ℕ) ∣ (n : ℕ) := dvd_trans ⟨(q₁ : ℕ) * q₂, by ring⟩ hqn'
  -- `n` is large
  have hn7' : N₅ + N₆ + 1 ≤ (n : ℕ) := (PNat.coe_le_coe _ _).mpr hn7
  have hn5 : N₅ ≤ (n : ℕ) := by omega
  have hn6 : (N₆ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N₆ ≤ (n : ℕ))
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hX : max (10 * latticeConstant g / (g.s : ℝ)) (max (96 * latticeConstant g) (1 / (g.s : ℝ)))
    ≤ (n : ℝ) :=
    hN₆.trans hn6
  have hKs : 10 * latticeConstant g ≤ (g.s : ℝ) * n := by
    have := (div_le_iff₀ hs0).mp ((le_max_left _ _).trans hX)
    linarith
  have hsn : 1 ≤ (g.s : ℝ) * n := by
    have := (div_le_iff₀ hs0).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
    linarith
  have h96 : 96 * latticeConstant g ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans
    hX)
  have hsmall : 2 * ((g.s : ℝ) / 1000) + 3 * latticeConstant g / n ≤ 1 / 16 := by
    have : 3 * latticeConstant g / n ≤ 1 / 32 := by
      rw [div_le_iff₀ hnpos]; linarith
    linarith
  -- the region
  obtain ⟨R, hR⟩ : ∃ R : ℤ × ℤ → Prop, ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤
          (g.s : ℝ) / 40) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨⟨V, hV, hVcard⟩, hword⟩ := hN₄ n hn4 ((a : ℝ) * rowSpacing g) j R hR
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L Completion.primary
  -- almost sure facts in the grid world
  have hnode : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      (∃ k, gNode π ((a : ℝ) * rowSpacing g) j w = some k) ∧
        (∃ k, gNode π ((a : ℝ) * rowSpacing g) (j + 1) w = some k) := by
    refine ae_grid_of_ae_master π L hmp (measurableSet_nodes π ((a : ℝ) * rowSpacing g) j) ?_
    filter_upwards [hN₁ n hn1 hq1 π L a ha] with x hx
    obtain ⟨gj, wj, gj', wj', h1, h2, -⟩ := hx.1 j
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have hlinkbot : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      (-(link π ((a : ℝ) * rowSpacing g) j (primaryRow j false) w)).toENNReal < ⊤ :=
    ae_lt_top' (LinkMeasurableAux.measurable_link π ((a : ℝ) * rowSpacing g) j
      (primaryRow j false)).neg.ereal_toENNReal.aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN₂ n hn2 hq3 π a ha j (primaryRow j false)))
  have hlink : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      link π ((a : ℝ) * rowSpacing g) j (primaryRow j false) w ≠ ⊤ ∧
        link π ((a : ℝ) * rowSpacing g) j (primaryRow j false) w ≠ ⊥ := by
    filter_upwards [hN₃ n hn3 π ((a : ℝ) * rowSpacing g) j (primaryRow j false), hlinkbot] with w
      h1 h2
    refine ⟨h1.ne, ?_⟩
    intro hbot
    rw [hbot] at h2
    simp at h2
  have hm1 : 1 ≤ ⌈c₀ * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine (master_le_grid π L ((a : ℝ) * rowSpacing g) j 16 hmp).trans ?_
  exact bound_grid_at_scale F hPF π ((a : ℝ) * rowSpacing g) j hΔ hℓΔ hL hθ hc' hC'.le hc₀ hC₀
    hMdef hM hs₀ hs0
    (hN₅ n hn5) hKs hsn hsmall hV hR hVcard (fun j' i => hq₂ n hq2 j' a i) hword
    (hperc P hPF V ⌈c₀ * (n : ℝ)⌉₊ hm1) hnode hlink
    (prepare_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n ((a : ℝ) * rowSpacing
      g) (true, j)))
    (prepare_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
      (gridRoad g n ((a : ℝ) * rowSpacing g) (true, j + 1)))

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
