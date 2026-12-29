/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Connected.LocallyConnected
public import LeanPool.MandelbrotLocalConnectivity.Main

/-! # Local connectivity of the Mandelbrot set in topological and metric form -/

@[expose] public section

namespace MLC

/-- **The Mandelbrot set is locally connected.** -/
theorem mandelbrot_locallyConnected :
    LocallyConnectedSpace
      {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} :=
  MLC.mlc_unconditional

/--
In each `ε`-disk around a point `c` of the Mandelbrot set, there is a connected subset `V`
of the Mandelbrot set containing all its points sufficiently close to `c`.
-/
theorem mandelbrot_locallyConnected_metric (S : Set ℂ)
    (hS : ∀ c : ℂ, c ∈ S ↔ ∃ C : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖ ≤ C) :
    ∀ c ∈ S,
      ∀ ε > 0,
        ∃ V : Set ℂ,
          V ⊆ S ∧
            IsConnected V ∧
              c ∈ V ∧ (∀ w ∈ V, ‖w - c‖ < ε) ∧ ∃ δ > 0, ∀ w ∈ S, ‖w - c‖ < δ → w ∈ V := by
  have e :
      S = {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} := by
    ext c
    rw [hS, Set.mem_ofPred_eq, isBounded_iff_forall_norm_le]
    simp only [Set.forall_mem_range]
  have h := mandelbrot_locallyConnected
  rw [← e] at h
  intro c hc ε hε
  obtain ⟨V, ⟨h1, h2, h3⟩, h4⟩ :=
    (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 h ⟨c, hc⟩).mem_iff.1
      (Metric.ball_mem_nhds (⟨c, hc⟩ : S) hε)
  obtain ⟨δ, δ0, h5⟩ := Metric.isOpen_iff.1 h1 _ h2
  refine
    ⟨Subtype.val '' V, ?_, h3.image _ continuous_subtypeVal.continuousOn, ⟨_, h2, rfl⟩, ?_,
      δ, δ0, fun w hw hd => ⟨⟨w, hw⟩, h5 ?_, rfl⟩⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.property
  · rintro _ ⟨w, hw, rfl⟩
    have := h4 hw
    rwa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at this
  · rwa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]

end MLC
