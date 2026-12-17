/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedMagnetization
public import LeanPool.NoisyCubicShell.U1.ThermalIndependentProduct

/-! # Cubic Selected Thermal Risk Transfer -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Center heat transfers the clean-target loss to physical-target loss for
any decision that sees only the prescribed remote heat and independent data. -/
theorem selectedThermal_risk_transfer {Z W G O : Type*} [Fintype Z] [Fintype G] (u : ℝ)
    (hu : 0 ≤ u) (hs : 629856 * u < 1) (Q : Z → Site) (z : Z) (a : W → Z) (hz : Q z = 0)
    (M : ℕ) (hfar : ∀ w, ¬cubicShort (3 * M) (Q z - Q (a w))) (ν : G → ℝ) (hν : ∀ g, 0 ≤ ν g)
    (hN : ∑ g, ν g = 1) (read : (W → Bit) → G → O) (clean : G → Bit) (d : O → Bit) :
    let P := spinDataProduct (selectedThermalAtom u hu hs Q) ν
    let obs (p : (Z → Bit) × G) := read (p.1 ∘ a) p.2
    let m := selectedMagnetization u hu hs
    |bitRisk P (d ∘ obs) (fun p => clean p.2 + p.1 z) -
          ((1 - m) / 2 + m * bitRisk P (d ∘ obs) (clean ∘ Prod.snd))| ≤
      (629856 * u) ^ M / (1 - 629856 * u) :=
  by
  let T := selectedThermalAtom u hu hs Q
  let P := spinDataProduct T ν
  let obs (p : (Z → Bit) × G) := read (p.1 ∘ a) p.2
  let c (p : (Z → Bit) × G) := clean p.2
  let center (p : (Z → Bit) × G) := p.1 z
  let m := selectedMagnetization u hu hs
  let e := (629856 * u) ^ M / (1 - 629856 * u)
  have hP := spinDataProduct_total T ν (selectedThermalAtom_total u hu hs Q) hN
  let f := averagedSpinDecision ν read clean d
  have hf := averagedSpinDecision_bound ν hν hN read clean d
  have hb := selectedThermal_covariance u hu hs Q z a M hfar f hf
  have he :=
    spinDataProduct_alignment_covariance T ν (fun v => v ∘ a) read clean (fun v => v z) d
  dsimp only at he
  rw [selectedMagnetization_readback u hu hs Q z hz] at he
  change
    thermalAlignment P (d ∘ obs) c center - m * bitAlignment P (d ∘ obs) c =
      fCovariance T (fun h => bitSign (h z)) (fun h => f (h ∘ a)) at he
  have hMix :
    |thermalAlignment P (d ∘ obs) c center - m * bitAlignment P (d ∘ obs) c| ≤ 2 * e :=
    by
    rw [he]
    exact hb
  change
    |bitRisk P (d ∘ obs) (fun p => c p + center p) -
          ((1 - m) / 2 + m * bitRisk P (d ∘ obs) c)| ≤
      e
  rw [← sub_sub]
  exact heat_risk_transfer P hP (d ∘ obs) c center m e hMix

/-- The transfer passes to the attained minimum over rules using the same
finite observed word, for both the clean and physical targets. -/
theorem selectedThermal_risk_transfer_min {Z W G O : Type*} [Fintype Z] [Fintype G] [Finite O]
    (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (Q : Z → Site) (z : Z) (a : W → Z)
    (hz : Q z = 0) (M : ℕ) (hfar : ∀ w, ¬cubicShort (3 * M) (Q z - Q (a w))) (ν : G → ℝ)
    (hν : ∀ g, 0 ≤ ν g) (hN : ∑ g, ν g = 1) (read : (W → Bit) → G → O) (clean : G → Bit) :
    let P := spinDataProduct (selectedThermalAtom u hu hs Q) ν
    let obs (p : (Z → Bit) × G) := read (p.1 ∘ a) p.2
    let physical (d : O → Bit) := bitRisk P (d ∘ obs) (fun p => clean p.2 + p.1 z)
    let reference (d : O → Bit) := bitRisk P (d ∘ obs) (clean ∘ Prod.snd)
    let m := selectedMagnetization u hu hs
    ∃ rp rc : ℝ,
      IsLeast (Set.range physical) rp ∧
        IsLeast (Set.range reference) rc ∧
          |rp - ((1 - m) / 2 + m * rc)| ≤ (629856 * u) ^ M / (1 - 629856 * u) :=
  by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  dsimp only
  let P := spinDataProduct (selectedThermalAtom u hu hs Q) ν
  let obs (p : (Z → Bit) × G) := read (p.1 ∘ a) p.2
  let physical (d : O → Bit) := bitRisk P (d ∘ obs) (fun p => clean p.2 + p.1 z)
  let reference (d : O → Bit) := bitRisk P (d ∘ obs) (clean ∘ Prod.snd)
  let m := selectedMagnetization u hu hs
  let e := (629856 * u) ^ M / (1 - 629856 * u)
  have hall (d : O → Bit) : |physical d - ((1 - m) / 2 + m * reference d)| ≤ e :=
    selectedThermal_risk_transfer u hu hs Q z a hz M hfar ν hν hN read clean d
  have hnonempty : (Set.univ : Set (O → Bit)).Nonempty := ⟨fun _ => 0, Set.mem_univ _⟩
  obtain ⟨dp, _, hp⟩ := Set.exists_min_image Set.univ physical (Set.toFinite _) hnonempty
  obtain ⟨dc, _, hc⟩ := Set.exists_min_image Set.univ reference (Set.toFinite _) hnonempty
  refine ⟨physical dp, reference dc, ⟨⟨dp, rfl⟩, ?_⟩, ⟨⟨dc, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact hp d (Set.mem_univ _)
  · rintro _ ⟨d, rfl⟩
    exact hc d (Set.mem_univ _)
  · have hm : 0 ≤ m := (selectedMagnetization_pos u hu hs).le
    have hl := mul_le_mul_of_nonneg_left (hc dp (Set.mem_univ _)) hm
    have h₁ := (abs_le.mp (hall dp)).1
    have h₂ := (abs_le.mp (hall dc)).2
    have hh := hp dc (Set.mem_univ _)
    change |physical dp - ((1 - m) / 2 + m * reference dc)| ≤ e
    exact abs_le.mpr ⟨by linarith only [h₁, hl], by linarith only [h₂, hh]⟩

end
end U1.Chi
