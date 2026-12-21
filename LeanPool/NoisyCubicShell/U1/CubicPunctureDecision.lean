/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPunctureLaw
public import LeanPool.NoisyCubicShell.FiniteDecision

/-! # Cubic Puncture Decision -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section

attribute [local instance] Classical.propDecidable

/-- A signed atom is calculated by summing the native product mass times the target sign. -/
def punctureSignedAtom {S : Finset Site} (μ : PunctureLatent S → ℝ) (f : PunctureLatent S → ℝ)
    (d : ↥S → Bit) : ℝ := by exact ∑ z with punctureData z = d, μ z * f z

private theorem punctureSignedAtom_eq_sum {S : Finset Site} (μ : PunctureLatent S → ℝ)
    (f : PunctureLatent S → ℝ) (d : ↥S → Bit)
    (hd : DecidablePred (fun z => punctureData z = d)) :
    punctureSignedAtom μ f d =
      ∑ z ∈ @Finset.filter _ (fun z => punctureData z = d) hd univ, μ z * f z :=
  by
  unfold punctureSignedAtom
  exact
    congrArg (fun F : Finset (PunctureLatent S) => ∑ z ∈ F, μ z * f z)
      (@Finset.filter_congr_decidable _ _ _ _ hd)

theorem punctureSignedAtom_refine {S T : Finset Site} (h : S ⊆ T) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (f : PunctureLatent S → ℝ) (g : PunctureLatent T → ℝ)
    (hfg : ∀ z, f (punctureLatentRestrict h z) = g z) (d : ↥S → Bit) :
    punctureSignedAtom (punctureMass S u hu hs δ) f d =
      ∑ c with c ∘ packetInclusion h = d, punctureSignedAtom (punctureMass T u hu hs δ) g c :=
  by
  unfold punctureSignedAtom
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_filter, mem_univ, true_and]
  rw [sum_filter, sum_filter]
  simpa only [punctureData_restrict, hfg, mul_ite, mul_zero] using
    punctureMass_pullback h u hu hs δ (fun z => if punctureData z = d then f z else 0)

/-- Twice the corner-assisted clean advantage computed from the observed punctured word. -/
def punctureDecision (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (x y : RF) : ℝ :=
  let μ := punctureMass S u hu hs δ
  ∑ d,
    posteriorScore δ (punctureSignedAtom μ (punctureTargetA x y) d)
      (punctureSignedAtom μ (punctureTargetB x) d)

theorem punctureDecision_mem_Icc (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (x y : RF) :
    punctureDecision S u hu hs δ x y ∈ Set.Icc (0 : ℝ) 1 :=
  by
  constructor
  · exact sum_nonneg (fun _ _ => posteriorScore_nonneg _ _ _)
  · let μ := punctureMass S u hu hs δ
    have hA (z : PunctureLatent S) : |punctureTargetA x y z| ≤ 1 := (abs_bitSign_eq_one _).le
    have hB (z : PunctureLatent S) : |punctureTargetB x z| ≤ 1 := (abs_bitSign_eq_one _).le
    have h :=
      posteriorScore_probability_bound (ι := PunctureLatent S) (κ := ↥S → Bit) hδ₀ hδ₁ μ
        (punctureTargetA x y) (punctureTargetB x) (punctureMass_nonneg S u hu hs δ hδ₀ hδ₁) hA
        hB punctureData
    rw [show (∑ z, μ z) = 1 from punctureMass_total S u hu hs δ] at h
    refine le_trans ?_ h
    apply le_of_eq
    unfold punctureDecision
    apply sum_congr rfl
    intro d _
    apply congrArg₂ (posteriorScore δ)
    · apply punctureSignedAtom_eq_sum
    · apply punctureSignedAtom_eq_sum

theorem punctureDecision_refine {S T : Finset Site} (h : S ⊆ T) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ : 0 ≤ δ) {x y : RF}
    (hx : x ∈ GroundSpan (puncturePacket S)) (hy : y ∈ GroundSpan (puncturePacket S)) :
    punctureDecision S u hu hs δ x y ≤ punctureDecision T u hu hs δ x y :=
  by
  let r (c : ↥T → Bit) := c ∘ packetInclusion h
  let A (c : ↥T → Bit) :=
    punctureSignedAtom (punctureMass T u hu hs δ) (punctureTargetA x y) c
  let B (c : ↥T → Bit) := punctureSignedAtom (punctureMass T u hu hs δ) (punctureTargetB x) c
  have hf := posteriorScore_refinement (ι := ↥T → Bit) (κ := ↥S → Bit) hδ r A B
  refine le_trans ?_ hf
  apply le_of_eq
  unfold punctureDecision
  apply sum_congr rfl
  intro d _
  apply congrArg₂ (posteriorScore δ)
  · refine
      (punctureSignedAtom_refine h u hu hs δ _ _ (punctureTargetA_restrict h hx hy) d).trans
        ?_
    apply sum_congr
    · ext c
      simp only [mem_filter, mem_univ, true_and, r]
    · intro c _
      rfl
  · refine
      (punctureSignedAtom_refine h u hu hs δ _ _ (punctureTargetB_restrict h hx) d).trans ?_
    apply sum_congr
    · ext c
      simp only [mem_filter, mem_univ, true_and, r]
    · intro c _
      rfl

end
end U1.N5
