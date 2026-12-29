/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Setup
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Rule
import Mathlib.Tactic.Linarith

/-! The selected boxes indexed by curve and short interval (pl:4462–4467, 4523–4529). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Fixed data of the channel choice. Each curve uses the same scales and original field. -/
structure RunSetup (c : ℕ) where
  /-- Shared geometry, scales and input field for all the channels. -/
  base : TubeSetup
  /-- Centerline followed by each channel. -/
  f : Fin c → ℝ → ℝ
  /-- Normalized cost offset for each channel. -/
  b : Fin c → ℝ
  /-- Common saving used to set the cost threshold. -/
  S : ℝ

namespace RunSetup

variable {c : ℕ}

/-- The tube setup for channel `l`, with its own centerline. -/
def tube (T : RunSetup c) (l : Fin c) : TubeSetup := { T.base with f := T.f l }

/-- Cost threshold for the choices in channel `l`, scaled to the channel length. -/
noncomputable def target (T : RunSetup c) (l : Fin c) : ℝ :=
  (-T.S + T.b l) * scaleR T.base.μ T.base.r T.base.t

/-- Strength scheduled at the `j`th site of channel `l`. -/
noncomputable def schedule (T : RunSetup c) (l : Fin c) (j : ℕ) : Fin 2 :=
  (T.tube l).tubesRuleSchedule (T.target l) j

/-- The index, grid location and strength of a scheduled replacement candidate. -/
noncomputable def candidate (T : RunSetup c) (l : Fin c) (j : ℕ) : ℕ × ℤ × Fin 2 :=
  (j, (T.tube l).grid j, T.schedule l j)

/-- The finite set of replacement choices over all channels. -/
noncomputable def choice (T : RunSetup c) : Finset (ℕ × ℤ × Fin 2) :=
  Finset.univ.biUnion fun l => (T.tube l).tubesChoices (T.schedule l) T.base.K

/-- The field after gluing the selected replacements to the original sample. -/
noncomputable def field (T : RunSetup c) : Config 1 :=
  gluedField T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K T.base.w T.base.R
    T.base.ω T.base.fresh T.choice

variable (T : RunSetup c)

theorem runs_choice_eq :
    T.choice = channelChoice T.base.μ T.base.t T.base.r T.base.α T.base.δ₀ T.base.L T.base.i₀
      T.base.ℓ T.base.y₀ T.base.K T.base.w T.base.R T.base.W T.S T.f T.b T.base.ω T.base.fresh := by
  unfold choice channelChoice
  congr 1
  funext l
  exact (T.tube l).tubes_rule_choices (T.target l) T.base.K

theorem runs_mem_choice {a : ℕ × ℤ × Fin 2} :
    a ∈ T.choice ↔ ∃ l j, j < T.base.K ∧ T.candidate l j = a := by
  simp only [choice, Finset.mem_biUnion, Finset.mem_univ, true_and, TubeSetup.tubesChoices,
    Finset.mem_image, Finset.mem_range]
  rfl

theorem runs_tubes_disjoint
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hδ : 0 < T.base.δ₀) {l l' : Fin c} (hne : l ≠ l') {z : Vertex 1}
    (hz : channelTime T.base.L T.base.r T.base.i₀ z ∈ Set.Icc (0 : ℝ) T.base.α)
    (hl : (T.tube l).inTube z) (hl' : (T.tube l').inTube z) : False := by
  unfold TubeSetup.inTube at hl hl'
  dsimp only [tube] at hl hl'
  rw [abs_le] at hl hl'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith only [hδ, hl.2, hl'.1, hsep l l' hlt _ hz]
  · linarith only [hδ, hl.1, hl'.2, hsep l' l hgt _ hz]

theorem runs_box_time {l : Fin c} (h : (T.tube l).Fits) {j : ℕ} (hj : j < T.base.K)
    {z : Vertex 1} (hz : z ∈ (T.tube l).sites j) :
    channelTime T.base.L T.base.r T.base.i₀ z ∈ Set.Icc (0 : ℝ) T.base.α := by
  obtain ⟨hl, hr⟩ := TubeSetup.tubes_box_cols hz
  exact TubeSetup.tubes_globalTime_mem h
    ((mul_le_mul_of_nonneg_right ((T.tube l).tubes_cut_mono (Nat.zero_le j)) (Int.natCast_nonneg
      _)).trans hl)
    (hr.trans (mul_le_mul_of_nonneg_right ((T.tube l).tubes_cut_mono (Nat.succ_le_of_lt hj))
      (Int.natCast_nonneg _)))

theorem runs_choice_valid (hfit : ∀ l, (T.tube l).Fits)
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hδ : 0 < T.base.δ₀) (hc : c ≤ 2) :
    IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
      T.base.w T.base.R T.base.W T.base.D T.choice := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨l, j, hj, rfl⟩ := (T.runs_mem_choice).mp ha
    exact TubeSetup.tubes_grid_is_candidate (hfit l) hj _
  · intro a ha a' ha' hne
    obtain ⟨l, j, hj, rfl⟩ := (T.runs_mem_choice).mp ha
    obtain ⟨l', j', hj', rfl⟩ := (T.runs_mem_choice).mp ha'
    refine Set.disjoint_left.mpr fun e he he' => ?_
    change e ∈ (T.tube l).boxEdges j at he
    change e ∈ (T.tube l').boxEdges j' at he'
    by_cases h : j = j'
    · subst j'
      have hll : l ≠ l' := fun hl => hne (congrArg (fun x => T.candidate x j) hl)
      have hex : ∃ z, z ∈ (e : Sym2 (Vertex 1)) := by
        cases (e : Sym2 (Vertex 1)) using Sym2.ind with
        | mk x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
      obtain ⟨z, hz⟩ := hex
      have h₁ := he.2 z hz
      have h₂ := he'.2 z hz
      exact T.runs_tubes_disjoint hsep hδ hll (T.runs_box_time (hfit l) hj h₁)
        (TubeSetup.tubes_box_in_tube (hfit l) hj h₁)
        (TubeSetup.tubes_box_in_tube (hfit l') hj' h₂)
    · have h₁ := TubeSetup.tubes_box_layer (hfit l) he
      have h₂ := TubeSetup.tubes_box_layer (hfit l') he'
      change shortCut T.base.i₀ T.base.ℓ T.base.K j ≤ layerOf T.base.L e ∧
        layerOf T.base.L e < shortCut T.base.i₀ T.base.ℓ T.base.K (j + 1) at h₁
      change shortCut T.base.i₀ T.base.ℓ T.base.K j' ≤ layerOf T.base.L e ∧
        layerOf T.base.L e < shortCut T.base.i₀ T.base.ℓ T.base.K (j' + 1) at h₂
      have hm := tubes_shortCut_mono T.base.i₀ T.base.ℓ T.base.K
      rcases lt_or_gt_of_ne h with h | h
      · exact (h₁.2.not_ge ((hm (Nat.succ_le_of_lt h)).trans h₂.1))
      · exact (h₂.2.not_ge ((hm (Nat.succ_le_of_lt h)).trans h₁.1))
  · intro j
    have hsub : (T.choice.filter fun a => a.1 = j) ⊆
        Finset.univ.image (fun l : Fin c => T.candidate l j) := by
      intro a ha
      obtain ⟨ham, haj⟩ := Finset.mem_filter.mp ha
      obtain ⟨l, k, _, rfl⟩ := (T.runs_mem_choice).mp ham
      change k = j at haj
      subst k
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa only
      [Finset.card_univ, Fintype.card_fin] using hc))

end RunSetup
end FPPCurvature
