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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CollectionAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainBoxExcessAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LocalMajorantAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxChargeLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainBoxExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessFieldIid
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CondMeanTower

/-!
# Proof of `collection` (Part V, Proposition 7.1): the assembly

Source: Part V, Section 7.1. The abstract argument `collection_core` of `CollectionAux` is
instantiated on the
world of the road pair, with the merge `mergeWorld I_Λ` along the union `I_Λ` of the central
observation regions of
the translate, and

* the access field `Y_z` (`accessField`), nonnegative, measurable (`accessField_iid`) and, by the
charge locality
  (`boxCharge_locality`, `F_z = β⁻¹ E[boxExcess_z | 𝓕_{I_Λ}]`), unchanged when the inputs outside
  `I_Λ` are resampled;
* the box excesses `boxExcess_z`, integrable along every admissible chain (`chainBoxExcess_lower`
for the constant chain `[z]`), their
  conditional means `condMean I_Λ (boxExcess_z)` (integrable, `integrable_condMean`) and the tower
  property (`condMean_tower`);
* the chain bound of `chainBoxExcess_lower` for the selected list, and `β = π.value ≥ 1` from
`periodMean_nonneg`.

The thresholds `δ₀`, `r₀₀`, `q`, `N` are the minimum, maximum, product and maximum of those of the
three
quantified statements used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.CollectionAux

/-- The conditional mean on `I` is a function of the inputs located in `I`. -/
theorem condMean_mergeWorld {U : PrivateField} {Λ : Type} (P : Measure Config)
    (I : Set Plane) (H : World U Λ → ℝ) (x y : World U Λ) :
    condMean P I H (mergeWorld I x y) = condMean P I H x := by
  unfold condMean
  simp only [mergeWorld_mergeWorld_right]

/-- The uniform finite-volume collection bound (the statement of `collection`). -/
theorem collection_aux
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
          ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
              (_ : l.Pairwise (fun u v => 2 * (ap.S : ℤ) ≤ v.1 - u.1 ∧ 2 * (ap.S : ℤ) ≤ v.2 - u.2) ∧
                ∀ z ∈ l, (ap.S : ℤ) ∣ z.1 - c.1 ∧ (ap.S : ℤ) ∣ z.2 - c.2 ∧
                  a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L),
              (l.map fun z => ENNReal.ofReal (accessField π ap.S ap.rObs z x)).sum
            ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C * (L + 1)) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := boxCharge_locality P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, h₂⟩ := chainBoxExcess_lower P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, h₃⟩ := accessField_iid P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s => ?_⟩
  obtain ⟨r₁, hr₁⟩ := h₁ s
  obtain ⟨r₂, hr₂⟩ := h₂ s
  obtain ⟨r₃, hr₃⟩ := h₃ s
  refine ⟨max r₁ (max r₂ r₃), fun r₀ hr₀ ap hm hH hK hrObs hSe hSr => ?_⟩
  have hr₁' : r₁ ≤ r₀ := le_trans (le_max_left _ _) hr₀
  have hr₂' : r₂ ≤ r₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr₀
  have hr₃' : r₃ ≤ r₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr₀
  obtain ⟨C, hC0, hCb⟩ := hr₂ r₀ hr₂' ap hm hH hK hrObs hSe hSr
  refine ⟨C, hC0, fun g hgs hnear => ?_⟩
  have hn₁ : NearFaceEndpoints δ₁ g := hnear.mono (min_le_left _ _)
  have hn₂ : NearFaceEndpoints δ₂ g := hnear.mono (le_trans (min_le_right _ _) (min_le_left _ _))
  have hn₃ : NearFaceEndpoints δ₃ g := hnear.mono (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨q₁, N₁, hq₁⟩ := hr₁ r₀ hr₁' ap.S ap.rObs hSr g hgs hn₁
  obtain ⟨q₂, N₂, hq₂⟩ := hCb g hgs hn₂
  obtain ⟨q₃, N₃, hq₃⟩ := hr₃ r₀ hr₃' ap.S ap.rObs hSe hSr g hgs hn₃
  refine ⟨q₁ * q₂ * q₃, N₁ ⊔ N₂ ⊔ N₃, fun n hq hN π c a L hL => ?_⟩
  have hq' : ((q₁ * q₂ * q₃ : ℕ+) : ℕ) = (q₁ : ℕ) * q₂ * q₃ := by simp
  rw [hq'] at hq
  have hq₁n : (q₁ : ℕ) ∣ (n : ℕ) := dvd_trans ⟨q₂ * q₃, by ring⟩ hq
  have hq₂n : (q₂ : ℕ) ∣ (n : ℕ) := dvd_trans ⟨q₁ * q₃, by ring⟩ hq
  have hq₃n : (q₃ : ℕ) ∣ (n : ℕ) := dvd_trans ⟨q₁ * q₂, by ring⟩ hq
  have hN₁ : N₁ ≤ n := le_trans (by simp) hN
  have hN₂ : N₂ ≤ n := le_trans (by simp) hN
  have hN₃ : N₃ ≤ n := le_trans (by simp) hN
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  -- `β ≥ 1`
  have hβ : 0 < π.value := by
    have h := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have h2 : 1 + periodMean f.h π.roadA ≤ π.value := by
      unfold RoadPair.value
      exact add_le_add_right (le_max_left _ _) _
    linarith
  -- the translate, the admissible chains and the region of the central observations
  let I : Set Plane := ⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2 - c.2},
    observationRegion g n ap.rObs z'
  let V : Set (List (ℤ × ℤ)) := {l | l.Pairwise (fun u v => 2 * (ap.S : ℤ) ≤ v.1 - u.1 ∧
        2 * (ap.S : ℤ) ≤ v.2 - u.2) ∧
      ∀ z ∈ l, (ap.S : ℤ) ∣ z.1 - c.1 ∧ (ap.S : ℤ) ∣ z.2 - c.2 ∧
        a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L}
  have hVfin : V.Finite := ChainBoxExcessAux.finite_chains ap.S (by omega) c a L
  have h0 : [] ∈ V := ⟨List.Pairwise.nil, fun z hz => absurd hz (by simp)⟩
  have hsub : ∀ l ∈ V, ∀ l' : List (ℤ × ℤ), l'.Sublist l → l' ∈ V := fun l hl l' hl' =>
    ⟨hl.1.sublist hl', fun z hz => hl.2 z (hl'.subset hz)⟩
  -- the access field in terms of the conditional mean over `I`
  have hcharge : ∀ z : ℤ × ℤ, (ap.S : ℤ) ∣ z.1 - c.1 → (ap.S : ℤ) ∣ z.2 - c.2 → ∀ x,
      accessField π ap.S ap.rObs z x =
        max (-(π.value⁻¹ * condMean P I (boxExcess π ap.S z) x)) 0 := by
    intro z hz1 hz2 x
    unfold accessField
    rw [hq₁ n hq₁n hN₁ π c z hz1 hz2 x]
  have hloc : ∀ z : ℤ × ℤ, (ap.S : ℤ) ∣ z.1 - c.1 → (ap.S : ℤ) ∣ z.2 - c.2 → ∀ x y,
      accessField π ap.S ap.rObs z (mergeWorld I x y) = accessField π ap.S ap.rObs z x := by
    intro z hz1 hz2 x y
    rw [hcharge z hz1 hz2 (mergeWorld I x y), hcharge z hz1 hz2 x, condMean_mergeWorld]
  -- integrability of the box excesses (the constant chain `[z]`)
  have hExI : ∀ l ∈ V, ∀ z ∈ l, Integrable (boxExcess π ap.S z) (worldLaw P π.U (Bool × ℤ)) := by
    intro l hl z hz
    have h := (hq₂ n hq₂n hN₂ π c a L hL (fun _ => [z]) (fun l' => MeasurableSet.const _)
      (fun _ _ => rfl) (fun x => ⟨List.pairwise_singleton _ _, fun z' hz' => by
        rw [List.mem_singleton] at hz'
        rw [hz']
        exact hl.2 z hz⟩)).1
    simpa using h
  have hcI : ∀ l ∈ V, ∀ z ∈ l, Integrable (condMean P I (boxExcess π ap.S z))
      (worldLaw P π.U (Bool × ℤ)) := fun l hl z hz =>
    (MarkedGaugeMeanAux.integrable_condMean P F hPF π.U I (boxExcess π ap.S z) (hExI l hl z hz)).1
  have htow : ∀ G : World π.U (Bool × ℤ) → ℝ, Measurable G → (∃ C, ∀ x, |G x| ≤ C) →
      (∀ x y, G (mergeWorld I x y) = G x) → ∀ l ∈ V, ∀ z ∈ l,
      ∫ x, G x * boxExcess π ap.S z x ∂(worldLaw P π.U (Bool × ℤ)) =
        ∫ x, G x * condMean P I (boxExcess π ap.S z) x ∂(worldLaw P π.U (Bool × ℤ)) :=
    fun G hGm hGb hGl l hl z hz =>
      condMean_tower P F hPF π.U I (boxExcess π ap.S z) G (hExI l hl z hz) hGm hGb hGl
  exact collection_core (worldLaw P π.U (Bool × ℤ)) (mergeWorld I) V hVfin h0 hsub
    (fun z x => accessField π ap.S ap.rObs z x) (fun z => boxExcess π ap.S z)
    (fun z => condMean P I (boxExcess π ap.S z)) π.value C L hβ
    (fun z x => accessField_nonneg π _ _ z x) (fun z => (hq₃ n hq₃n hN₃ π c).1 z)
    (fun l hl z hz x => hcharge z (hl.2 z hz).1 (hl.2 z hz).2.1 x)
    (fun l hl z hz x y => hloc z (hl.2 z hz).1 (hl.2 z hz).2.1 x y)
    hExI hcI htow
    (fun Γ hΓm hΓloc hΓV => hq₂ n hq₂n hN₂ π c a L hL Γ hΓm hΓloc hΓV)

end AhlbergHoffman.Strict.Improvement.CollectionAux
