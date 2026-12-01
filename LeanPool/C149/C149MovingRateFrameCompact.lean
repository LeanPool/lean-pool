/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingCrossedSpectrum
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.Compact

/-! A compactness bridge for moving sorted spectral models. The physical
crossed-floor rate bounds are separate and must be discharged from the
actual source blocks; this theorem does not assume convergence. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingRateFrameCompact

/-- Uniformly bounded finite sorted rates and full unitary eigenframes have a
common convergent subsequence, even if the frames rotate through tied spectra.
No continuous choice of eigenbasis is assumed. -/
theorem bounded_sorted_rate_frame_subsequence {n : ℕ}
    (rho : ℕ → Fin (n + 1) → ℝ)
    (E : ℕ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (lo hi : ℝ)
    (hbound : ∀ k i, lo ≤ rho k i ∧ rho k i ≤ hi) :
    ∃ (φ : ℕ → ℕ) (rhoInf : Fin (n+1) → ℝ)
      (EInf : Matrix.unitaryGroup (Fin (n+1)) ℂ),
      StrictMono φ ∧
      Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) ∧
      Tendsto (fun k => (E (φ k) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
        atTop (𝓝 (EInf : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) ∧
      (∀ i, lo ≤ rhoInf i ∧ rhoInf i ≤ hi) := by
  let R : Set (Fin (n+1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc lo hi)
  let U : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := Matrix.unitaryGroup (Fin (n+1)) ℂ
  have hR : IsCompact R := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hUclosed : IsClosed U := isClosed_unitary
  have hUball : U ⊆ Metric.closedBall 0 1 := by
    intro M hM
    let u : Matrix.unitaryGroup (Fin (n+1)) ℂ := ⟨M, hM⟩
    have hn : ‖M‖ = 1 := CStarRing.norm_coe_unitary u
    simp [Metric.mem_closedBall, dist_zero_right, hn]
  have hU : IsCompact U :=
    (ProperSpace.isCompact_closedBall (0 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 1).of_isClosed_subset
      hUclosed hUball
  have hS : IsCompact (R ×ˢ U) := hR.prod hU
  let F (k : ℕ) : (Fin (n+1) → ℝ) × Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    (rho k, (E k : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
  have hF (k : ℕ) : F k ∈ R ×ˢ U := by
    constructor
    · intro i _
      exact hbound k i
    · exact SetLike.coe_mem (E k)
  obtain ⟨q, hq, φ, hφ, hlim⟩ := hS.tendsto_subseq hF
  let EInf : Matrix.unitaryGroup (Fin (n+1)) ℂ := ⟨q.2, hq.2⟩
  have hRlim : Tendsto (rho ∘ φ) atTop (𝓝 q.1) := by
    simpa [F, Function.comp_def] using hlim.fst_nhds
  have hElim : Tendsto
      (fun k => (E (φ k) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
      atTop (𝓝 (EInf : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) := by
    simpa [F, EInf, Function.comp_def] using hlim.snd_nhds
  refine ⟨φ, q.1, EInf, hφ, hRlim, hElim, ?_⟩
  intro i
  exact hq.1 i (Set.mem_univ i)

end C149.DRE44.MovingRateFrameCompact
