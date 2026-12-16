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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyCondMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyDecomposition
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessGePotential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainJourneyBudget
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CondMeanTower
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainBoxExcessAux

/-!
# Proof of `chainBoxExcess_lower`

The statement of `chainBoxExcess_lower` is proved by instantiating the abstract chain comparison
`ChainBoxExcessAux.chain_lower_abstract` on the world of the road pair with

* the box excesses `boxExcess π S z`,
* the corner potentials `u ↦ P(gridCrossingVertex π u.1 u.2)`,
* the grid journey excesses `gridJourneyExcess π u.1 u.2 v.1 v.2` (zero if absent),
* the chains `Γ x` of the hypotheses, which form a finite set (the lattice points of the search
square without
  repetition),
* the pathwise bounds from `boxExcess_ge_potential` and `gridJourney_decomposition`, the mean of the
corner potentials
  from `gridCorner_potential_mean`, the forward aligned journeys with their budget from
  `chain_journey_budget`, and the
  fibre bound on the journey means from `gridJourney_condMean` through the tower property
  `condMean_tower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ChainBoxExcessAux

/-- The divisors of a product of five natural numbers. -/
theorem dvd_five {a b c d e n : ℕ} (h : a * b * c * d * e ∣ n) :
    a ∣ n ∧ b ∣ n ∧ c ∣ n ∧ d ∣ n ∧ e ∣ n := by
  refine ⟨dvd_trans ?_ h, dvd_trans ?_ h, dvd_trans ?_ h, dvd_trans ?_ h, dvd_trans ?_ h⟩
  · exact ⟨b * c * d * e, by ring⟩
  · exact ⟨a * c * d * e, by ring⟩
  · exact ⟨a * b * d * e, by ring⟩
  · exact ⟨a * b * c * e, by ring⟩
  · exact ⟨a * b * c * d, by ring⟩

/-- The world law is a probability measure. -/
theorem worldLaw_prob (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) (Λ : Type) :
    letI := worldMeasurableSpace U Λ
    IsProbabilityMeasure (worldLaw P U Λ) := by
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  unfold worldLaw
  infer_instance

/-- The chains of sites of a translate in a deterministic square form a finite set. -/
theorem finite_chains (S : ℕ) (hS : 0 < S) (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ) :
    {l : List (ℤ × ℤ) |
      l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) ∧
        ∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
          a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L}.Finite :=
            by
  refine (finite_nodup_lists
    (Finset.Icc ⌈a.1⌉ ⌊a.1 + L⌋ ×ˢ Finset.Icc ⌈a.2⌉ ⌊a.2 + L⌋)).subset ?_
  rintro l ⟨hpw, hmem⟩
  refine ⟨hpw.imp ?_, fun z hz => ?_⟩
  · intro u v h heq
    have := h.1
    rw [heq] at this
    omega
  · obtain ⟨-, -, h1, h2, h3, h4⟩ := hmem z hz
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Int.ceil_le.2 h1, Int.le_floor.2 h2⟩, Int.ceil_le.2 h3, Int.le_floor.2 h4⟩


/-- The chain comparison, in the form of `chainBoxExcess_lower`. -/
theorem chainBoxExcess_lower_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ ap : AccessParams, 4 < ap.m →
      ap.H = 4 * (ap.m + 2) →
      20 * (ap.H + r₀ + 10) < ap.K → ap.rObs = 4 * ap.K + 2 * r₀ + 10 → Even ap.S →
      100 * (ap.rObs + r₀) < ap.S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∀ Γ : World π.U (Bool × ℤ) → List (ℤ × ℤ),
            (∀ l : List (ℤ × ℤ), MeasurableSet {x | Γ x = l}) →
            (∀ x y, Γ (mergeWorld (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2
              - c.2},
                observationRegion g n ap.rObs z') x y) = Γ x) →
            (∀ x, (Γ x).Pairwise (fun u v => 2 * (ap.S : ℤ) ≤ v.1 - u.1 ∧ 2 * (ap.S : ℤ) ≤
              v.2 - u.2) ∧
              ∀ z ∈ Γ x, (ap.S : ℤ) ∣ z.1 - c.1 ∧ (ap.S : ℤ) ∣ z.2 - c.2 ∧
                a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L) →
            Integrable (fun x => ((Γ x).map fun z => boxExcess π ap.S z x).sum)
                (worldLaw P π.U (Bool × ℤ)) ∧
              -(π.value * C * (L + 1)) ≤
                ∫ x, ((Γ x).map fun z => boxExcess π ap.S z x).sum ∂(worldLaw P π.U (Bool × ℤ)) :=
                  by
  obtain ⟨δ₀, hδ₀, hcm⟩ := gridJourney_condMean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun s => ?_⟩
  obtain ⟨r₀₀, hr⟩ := hcm s
  refine ⟨r₀₀, fun r₀ hr₀ ap hm hH hK hrObs hSe hSr => ?_⟩
  have hS2 : 2 ≤ ap.S := by omega
  obtain ⟨C, hC0, hCb⟩ := chain_journey_budget ap.S hS2 hSe
  refine ⟨C, hC0, fun g hgs hnear => ?_⟩
  obtain ⟨q₁, N₁, h₁⟩ := hr r₀ hr₀ ap.S ap.rObs hSe hSr g hgs hnear
  obtain ⟨q₂, N₂, h₂⟩ := gridJourney_decomposition P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q₃, N₃, h₃⟩ := gridCorner_potential_mean P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q₄, N₄, h₄⟩ := boxExcess_ge_potential P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q₅, N₅, h₅⟩ := boxExcess_integrable P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨q₁ * q₂ * q₃ * q₄ * q₅, N₁ ⊔ N₂ ⊔ N₃ ⊔ N₄ ⊔ N₅, fun n hq hN π c a L hL => ?_⟩
  have hq' : ((q₁ * q₂ * q₃ * q₄ * q₅ : ℕ+) : ℕ) = (q₁ : ℕ) * q₂ * q₃ * q₄ * q₅ := by simp
  rw [hq'] at hq
  obtain ⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩ := dvd_five hq
  have hN₁ : N₁ ≤ n := le_trans (by simp) hN
  have hN₂ : N₂ ≤ n := le_trans (by simp) hN
  have hN₃ : N₃ ≤ n := le_trans (by simp) hN
  have hN₄ : N₄ ≤ n := le_trans (by simp) hN
  have hN₅ : N₅ ≤ n := le_trans (by simp) hN
  intro Γ hΓm hΓloc hΓp
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have _ : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := worldLaw_prob P π.U (Bool × ℤ)
  -- nonnegativity of `β`
  have hβ : 0 ≤ π.value := by
    have h := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have h2 : 1 + periodMean f.h π.roadA ≤ π.value := by
      unfold RoadPair.value
      exact add_le_add_right (le_max_left _ _) _
    linarith
  -- the half side and the data of the chain
  obtain ⟨s₀, e, hs1, hs2, he1, he2, hl⟩ := hCb c a L hL
  let h : ℤ := ((ap.S / 2 : ℕ) : ℤ)
  let ne : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 + h, z.2 + h)
  let sw : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 - h, z.2 - h)
  let Chain : List (ℤ × ℤ) → Prop := fun l =>
    l.Pairwise (fun u v => 2 * (ap.S : ℤ) ≤ v.1 - u.1 ∧ 2 * (ap.S : ℤ) ≤ v.2 - u.2) ∧
      ∀ z ∈ l, (ap.S : ℤ) ∣ z.1 - c.1 ∧ (ap.S : ℤ) ∣ z.2 - c.2 ∧
        a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L
  let Valid : ℤ × ℤ → ℤ × ℤ → Prop := fun u v =>
    u.1 ≤ v.1 ∧ u.2 ≤ v.2 ∧
      (ap.S : ℤ) ∣ u.1 - c.1 - h ∧ (ap.S : ℤ) ∣ u.2 - c.2 - h ∧
      (ap.S : ℤ) ∣ v.1 - c.1 - h ∧ (ap.S : ℤ) ∣ v.2 - c.2 - h
  let wt : ℤ × ℤ → ℤ × ℤ → ℝ := fun u v => ((v.1 - u.1 : ℤ) : ℝ) + ((v.2 - u.2 : ℤ) : ℝ) + 6
  let φ : ℤ × ℤ → World π.U (Bool × ℤ) → ℝ := fun u x =>
    ((gridCrossingVertex π u.1 u.2 x).map fun v => (potential f.h n x.1 v).toReal).getD 0
  let Q : ℤ × ℤ → ℤ × ℤ → World π.U (Bool × ℤ) → ℝ := fun u v x =>
    (gridJourneyExcess π u.1 u.2 v.1 v.2 x).getD 0
  have hbl : ∀ l, Chain l →
      (∀ pr ∈ (s₀ :: l.map ne).zip (l.map sw ++ [e]), Valid pr.1 pr.2) ∧
      (((s₀ :: l.map ne).zip (l.map sw ++ [e])).map fun pr => wt pr.1 pr.2).sum ≤ C * (L + 1) ∧
      ∀ ψ : ℤ × ℤ → ℝ, (((s₀ :: l.map ne).zip (l.map sw ++ [e])).map fun pr => ψ pr.2 - ψ pr.1).sum
        =
        ψ e - ψ s₀ - (l.map fun z => ψ (ne z) - ψ (sw z)).sum := fun l hch => hl l hch.1 hch.2
  -- the pathwise facts
  have hBφ : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ z : ℤ × ℤ,
      φ (ne z) x - φ (sw z) x ≤ boxExcess π ap.S z x := by
    filter_upwards [ae_all_iff.2 fun z : ℤ × ℤ => h₄ n hq₄ hN₄ π ap.S z] with x hx z
    exact hx z
  have hQae : ∀ u v : ℤ × ℤ, Valid u v →
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), φ v x - φ u x ≤ Q u v x := by
    intro u v hV
    filter_upwards [h₂ n hq₂ hN₂ π u.1 u.2 v.1 v.2 hV.1 hV.2.1] with x hx
    obtain ⟨r, D₁, D₂, a₁, a₂, b₂, b₃, hr, hD₁, hD₂, -, -, -, -, -, -, -, -, hrr⟩ := hx
    simp only [Q, φ, hr, Option.getD_some]
    rw [hrr]
    linarith
  have hQφ : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ u v : ℤ × ℤ, Valid u v → φ v x - φ u x ≤
    Q u v x := by
    refine ae_all_iff.2 fun u => ae_all_iff.2 fun v => ?_
    by_cases hV : Valid u v
    · exact (hQae u v hV).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x hx => absurd hx hV
  -- integrability
  have hBint : ∀ z : ℤ × ℤ, Integrable (boxExcess π ap.S z) (worldLaw P π.U (Bool × ℤ)) :=
    fun z => (h₅ n hq₅ hN₅ π ap.S z).2
  obtain ⟨hcI, hcM⟩ := h₃ n hq₃ hN₃ π
  -- the journeys
  have hJ : ∀ u v : ℤ × ℤ, Valid u v →
      Integrable (Q u v) (worldLaw P π.U (Bool × ℤ)) ∧
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        Integrable (fun y => (gridJourneyExcess π u.1 u.2 v.1 v.2
            (mergeWorld (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2 - c.2},
              observationRegion g n ap.rObs z') x y)).getD 0) (worldLaw P π.U (Bool × ℤ)) ∧
        condMean P (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2 - c.2},
            observationRegion g n ap.rObs z') (Q u v) x ≤ wt u v * π.value := by
    intro u v hV
    obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := hV
    exact h₁ n hq₁ hN₁ π c u.1 u.2 v.1 v.2 hv3 hv5 hv4 hv6 hv1 hv2
  have hQb : ∀ l, Chain l → ∀ pr ∈ (s₀ :: l.map ne).zip (l.map sw ++ [e]),
      ∫ x, {y | Γ y = l}.indicator (Q pr.1 pr.2) x ∂(worldLaw P π.U (Bool × ℤ)) ≤
        wt pr.1 pr.2 * π.value * (worldLaw P π.U (Bool × ℤ)).real {y | Γ y = l} := by
    intro l hch pr hpr
    have hV := (hbl l hch).1 pr hpr
    obtain ⟨hQi, hae⟩ := hJ pr.1 pr.2 hV
    have hwt : 0 ≤ wt pr.1 pr.2 := by
      have h1 : (0 : ℝ) ≤ ((pr.2.1 - pr.1.1 : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hV.1
      have h2 : (0 : ℝ) ≤ ((pr.2.2 - pr.1.2 : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hV.2.1
      simp only [wt]
      linarith
    have htow := condMean_tower P F hPF π.U
      (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2 - c.2},
        observationRegion g n ap.rObs z') (Q pr.1 pr.2) ({y | Γ y = l}.indicator (1 : World π.U
          (Bool × ℤ) → ℝ)) hQi
      (measurable_one.indicator (hΓm l))
      ⟨1, fun x => by
        by_cases hx : x ∈ {y | Γ y = l} <;> simp [Set.indicator, hx]⟩
      (fun x y => by
        have hmem : (mergeWorld (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2 -
          c.2},
            observationRegion g n ap.rObs z') x y ∈ {y | Γ y = l}) ↔ x ∈ {y | Γ y = l} := by
          change Γ _ = l ↔ Γ x = l
          rw [hΓloc x y]
        simp only [Set.indicator, hmem, Pi.one_apply])
    refine integral_indicator_le_of_condMean _ (hΓm l) (Q pr.1 pr.2)
      (condMean P (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2 - c.2},
        observationRegion g n ap.rObs z') (Q pr.1 pr.2)) (mul_nonneg hwt hβ) ?_ ?_
    · rw [← htow]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ {y | Γ y = l} <;> simp [Set.indicator, hx]
    · filter_upwards [hae] with x hx using hx.2
  have hfin : {l | Chain l}.Finite := finite_chains ap.S (by omega) c a L
  have hmain := chain_lower_abstract (worldLaw P π.U (Bool × ℤ)) ne sw s₀ e Chain hfin Valid wt
    (C * (L + 1)) π.value hβ Γ hΓm hΓp (fun z => boxExcess π ap.S z) φ Q
    (fun l hch => (hbl l hch).1) (fun l hch => (hbl l hch).2.1) (fun l hch => (hbl l hch).2.2)
    hBint (fun u v hV => (hJ u v hV).1) (hcI e.1 e.2) (hcI s₀.1 s₀.2) (hcM s₀.1 s₀.2 e.1 e.2)
    hBφ hQφ hQb
  refine ⟨hmain.1, ?_⟩
  have h2 := hmain.2
  rw [mul_assoc]
  exact h2

end AhlbergHoffman.Strict.Improvement.ChainBoxExcessAux
