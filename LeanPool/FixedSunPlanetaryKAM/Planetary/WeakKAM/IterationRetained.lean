/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.FiniteMeasure
public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.IterationFacts
public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.IterationAux

/-! # Part 11a, iteration: the retained set at an arbitrary admissible radius

The retained set of a finite chain is compact and nonempty by the common finite-stage measure
estimate for admissible schedules.
-/

@[expose] public noncomputable section
open Set Real MeasureTheory Filter Function
open scoped BigOperators Topology Pointwise
namespace KAM.Planetary
open KAM KAM.Kepler
variable {n μ : ℕ}

theorem selectionRetained_nonempty (d : SelectionData n) (s₀ ε₀ : ℝ)
    (hA : SelectionAdmissibility d (selectionSchedGen d s₀ ε₀)) (hs : 0 < s₀) (he0 : 0 < ε₀)
    {ch : SelectionChain n} {ν : ℕ}
    (hc : SelectionFiniteChain d (selectionSchedGen d s₀ ε₀) ch ν) :
    (selectionRetained (selectionSchedGen d s₀ ε₀) d ch ν).Nonempty := by
  obtain ⟨χ, -, -, hsub, -, ⟨b, hb⟩⟩ := finite_measure_gen d s₀ ε₀ hA hs he0 ch ν hc
  exact ⟨b, hsub hb⟩

/-- The retained set of a finite chain is compact: a closed subset of `K_ν`. -/
theorem selectionRetained_isCompact {d : SelectionData n} {a : SelectionSchedule n}
    (c : WeakBudgetCtx d a) {ch : SelectionChain n} {ν : ℕ}
    (hc : SelectionExtensionChain d a ch ν) : IsCompact (selectionRetained a d ch ν) := by
  have hK := hc.compact ν le_rfl
  have hcont : ContinuousOn (fun b => selectionFrequency d ch ν (selectionReal b)) (ch.K ν) := by
    refine (selection_frequency_differentiableOn c hc).continuousOn.comp
      continuous_selectionReal.continuousOn fun b hb => ?_
    refine ⟨b, hb, ?_⟩
    have : (selectionReal b - fun i => ((b i : ℝ) : ℂ)) = 0 := by
      funext i; simp [selectionReal]
    rw [this]
    simpa using wbud_t_pos c ν
  set S : Set (Fin n → ℤ) := selectionShell a ν with hS
  have hg : ∀ k : Fin n → ℤ, ContinuousOn (fun b => ‖∑ i, (k i : ℂ) * selectionFrequency d ch ν
      (selectionReal b) i‖) (ch.K ν) := fun k =>
    (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn hcont)).norm
  have hcl : IsClosed (ch.K ν ∩ ⋂ k ∈ S, (ch.K ν ∩ (fun b => ‖∑ i, (k i : ℂ) *
      selectionFrequency d ch ν (selectionReal b) i‖) ⁻¹'
        Ici (2 * a.γ / selectionModeLength k ^ a.τ))) :=
    hK.isClosed.inter (isClosed_biInter fun k _ =>
      (hg k).preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
  refine hK.of_isClosed_subset ?_ (fun b hb => hb.1)
  convert hcl using 1
  ext b
  simp only [selectionRetained, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici,
    hS]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun k hk => ⟨hb, h k hk⟩⟩
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun k hk => (h k hk).2⟩

end KAM.Planetary

end
