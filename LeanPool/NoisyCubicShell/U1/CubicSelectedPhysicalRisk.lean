/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedFaceDecoder
public import LeanPool.NoisyCubicShell.U1.CubicSelectedMagnetization
public import LeanPool.NoisyCubicShell.U1.ThermalIndependentProduct

/-! # Cubic Selected Physical Risk -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Distinct signed shells stand outside the radius-3M center box whenever
3M<R. Edges and corners remain included, only once each. -/
theorem cubicShell_far (R M : ℕ) (h : 3 * M < R) (p : ↥(sites R)) :
    ¬cubicShort (3 * M) (0 - p.val) := by
  intro hp
  have hh : cubicShort (3 * M) p.val :=
    by
    have ht := cubicShort_negate hp
    simpa only [zero_sub, neg_neg] using ht
  have hm := (mem_filter.mp p.property).2
  rcases hm with h₁ | h₂ | h₃
  · have h' := hh .x
    change -((3 * M : ℕ) : ℤ) ≤ p.val.1 ∧ p.val.1 ≤ ((3 * M : ℕ) : ℤ) at h'
    omega
  · have h' := hh .y
    change -((3 * M : ℕ) : ℤ) ≤ p.val.2.1 ∧ p.val.2.1 ≤ ((3 * M : ℕ) : ℤ) at h'
    omega
  · have h' := hh .z
    change -((3 * M : ℕ) : ℤ) ≤ p.val.2.2 ∧ p.val.2.2 ≤ ((3 * M : ℕ) : ℤ) at h'
    omega

/-- Weighted average of an event conditional on an independent clean label instance. -/
theorem selected_shell_clean_risk_average {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ}
    (Q : Z → Site) (a : ↥(sites R) → Z) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (ν : G → ℝ) (g : G → RF →+ Bit) (d : CubeOutput R → Bit) :
    bitRisk
        (spinDataProduct (selectedThermalAtom u hu hs Q)
          (spinDataProduct ν (physicalDetectorMass δ)))
        (fun p => d (selectedShellOutput (g p.2.1) (p.1 ∘ a) p.2.2)) (fun p => g p.2.1 1) =
      ∑ c,
        ν c *
          finiteEventMass (selectedShellMass Q a u hu hs δ (g c)) (fun y => d y ≠ g c 1) :=
  by
  let T := selectedThermalAtom u hu hs Q
  let D := physicalDetectorMass (W := ↥(sites R)) δ
  let E (h : Z → Bit) (c : G) (e : ↥(sites R) → Bool) : Prop :=
    d (selectedShellOutput (g c) (h ∘ a) e) ≠ g c 1
  have hl :=
    spinDataProduct_event T (spinDataProduct ν D)
      (fun h (ce : G × (↥(sites R) → Bool)) => E h ce.1 ce.2)
  unfold bitRisk
  change _ = _
  refine hl.trans ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  unfold selectedShellMass
  rw [finiteEventMass_push]
  have hr := spinDataProduct_event T D (fun h e => E h c e)
  change
    (∑ e, spinDataProduct ν D (c, e) * finiteEventMass T (fun h => E h c e)) =
      ν c * finiteEventMass (spinDataProduct T D) (fun p => E p.1 c p.2)
  rw [hr, mul_sum]
  apply sum_congr rfl
  intro e _
  unfold spinDataProduct
  ring

/-- Physical loss of a shell decision with the actual selected thermal and
independently sampled clean and detector factors. -/
def selectedPhysicalRisk {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ} (Q : Z → Site) (z : Z)
    (a : ↥(sites R) → Z) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (ν : G → ℝ)
    (g : G → RF →+ Bit) (d : CubeOutput R → Bit) : ℝ :=
  bitRisk
    (spinDataProduct (selectedThermalAtom u hu hs Q)
      (spinDataProduct ν (physicalDetectorMass δ)))
    (fun p => d (selectedShellOutput (g p.2.1) (p.1 ∘ a) p.2.2)) (fun p => g p.2.1 1 + p.1 z)

/-- Physical risk sandwich on the actual shell at the inverse-radius scale.
Only the fixed, already proved finite product detector theorem is passed as
a dependency, allowing this route to check on the light Cloud kernel. -/
theorem selected_physical_risk_sandwich {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ}
    (hDet : NativeDetectorContest) (A : FaceLayout R) (Q : Z → Site) (z : Z)
    (a : ↥(sites R) → Z) (hz : Q z = 0) (hQ : ∀ p, Q (a p) = p.val) (M : ℕ) (hFar : 3 * M < R)
    (u B δ : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (hScale : 52428800 ≤ δ ^ 2 * (R : ℝ)) (ν : G → ℝ) (hν : ∀ c, 0 ≤ ν c)
    (hN : ∑ c, ν c = 1) (g : G → RF →+ Bit) (best : CubeOutput R → Bit)
    (hBest :
      selectedPhysicalRisk Q z a u hu hs δ ν g best ≤
        selectedPhysicalRisk Q z a u hu hs δ ν g (faceCenterDecode A)) :
    let m := selectedMagnetization u hu hs
    let e := (629856 * u) ^ M / (1 - 629856 * u)
    let risk := selectedPhysicalRisk Q z a u hu hs δ ν g best
    (1 - m) / 2 - e ≤ risk ∧ risk ≤ (1 - m) / 2 + m * faceErrorEnvelope R (δ ^ 2) B + e :=
  by
  let T := selectedThermalAtom u hu hs Q
  let D := physicalDetectorMass (W := ↥(sites R)) δ
  let Gd := spinDataProduct ν D
  let P := spinDataProduct T Gd
  let rd (v : CubeOutput R) (c : G × (↥(sites R) → Bool)) := selectedShellOutput (g c.1) v c.2
  let obs (p : (Z → Bit) × (G × (↥(sites R) → Bool))) := rd (p.1 ∘ a) p.2
  let clean (p : (Z → Bit) × (G × (↥(sites R) → Bool))) := g p.2.1 1
  let center (p : (Z → Bit) × (G × (↥(sites R) → Bool))) := p.1 z
  let m := selectedMagnetization u hu hs
  let e := (629856 * u) ^ M / (1 - 629856 * u)
  let E := faceErrorEnvelope R (δ ^ 2) B
  have hT := selectedThermalAtom_nonneg u hu hs Q
  have hG := spinDataProduct_nonneg ν D hν (physicalDetectorMass_nonneg δ hδ₀ hδ₁)
  have hGN := spinDataProduct_total ν D hN (physicalDetectorMass_total δ)
  have hP := spinDataProduct_nonneg T Gd hT hG
  have hPN := spinDataProduct_total T Gd (selectedThermalAtom_total u hu hs Q) hGN
  have hm := (selectedMagnetization_pos u hu hs).le
  have hFar' (p : ↥(sites R)) : ¬cubicShort (3 * M) (Q z - Q (a p)) :=
    by
    rw [hz, hQ]
    exact cubicShell_far R M hFar p
  have hMix (d : CubeOutput R → Bit) :
    |thermalAlignment P (d ∘ obs) clean center - m * bitAlignment P (d ∘ obs) clean| ≤
      2 * e :=
    by
    let f := averagedSpinDecision Gd rd (fun c => g c.1 1) d
    have hf := averagedSpinDecision_bound Gd hG hGN rd (fun c => g c.1 1) d
    have hb := selectedThermal_covariance u hu hs Q z a M hFar' f hf
    have he :=
      spinDataProduct_alignment_covariance T Gd (fun v => v ∘ a) rd (fun c => g c.1 1)
        (fun v => v z) d
    dsimp only at he
    rw [selectedMagnetization_readback u hu hs Q z hz] at he
    change
      thermalAlignment P (d ∘ obs) clean center - m * bitAlignment P (d ∘ obs) clean =
        fCovariance T (fun h => bitSign (h z)) (fun h => f (h ∘ a)) at he
    rw [he]
    exact hb
  have hFace : bitRisk P (faceCenterDecode A ∘ obs) clean ≤ E :=
    by
    refine
      (selected_shell_clean_risk_average Q a u hu hs δ ν g (faceCenterDecode A)).le.trans ?_
    calc
      _ ≤ ∑ c, ν c * E :=
        sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left
            (selectedFace_clean_error hDet A (g c) Q a hQ u B δ hu hs hAct hB hδ₀ hδ₁ hScale)
            (hν c)
      _ = _ := by rw [← sum_mul, hN, one_mul]
  exact physical_risk_sandwich P hP hPN obs clean center m e E hm hMix _ _ hFace hBest

/-- The finite MAP risk is attained by some shell-only decision. -/
theorem selected_physical_risk_has_min {Z G : Type*} [Fintype Z] [Fintype G] {R : ℕ}
    (Q : Z → Site) (z : Z) (a : ↥(sites R) → Z) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (ν : G → ℝ) (g : G → RF →+ Bit) :
    ∃ d : CubeOutput R → Bit,
      ∀ d',
        selectedPhysicalRisk Q z a u hu hs δ ν g d ≤
          selectedPhysicalRisk Q z a u hu hs δ ν g d' :=
  by
  have h :=
    Set.exists_min_image (Set.univ : Set (CubeOutput R → Bit))
      (selectedPhysicalRisk Q z a u hu hs δ ν g) (Set.toFinite _) ⟨fun _ => 0, Set.mem_univ _⟩
  obtain ⟨d, _, hd⟩ := h
  exact ⟨d, fun e => hd e (Set.mem_univ _)⟩

end
end U1.Chi
