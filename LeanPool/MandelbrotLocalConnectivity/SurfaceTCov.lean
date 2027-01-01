/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTCovB
public import LeanPool.MandelbrotLocalConnectivity.WeightUnif

/-! # `TCov` for actual planar pairs ([Jas26a, Sections 2.2, 3.1])

`exists_tcov_pair` takes the straightening `w` as a parameter; `exists_tcov_actual` takes it from
`WeightUnif.exists_unif`, one `w` for all times and all holes. All hypotheses about general facts
are ACCEPTED: `PlaneUnif` (uniformization
theorem), `ExtRiemann` (Riemann mapping theorem), `SmoothMRMT` (measurable Riemann mapping
theorem). -/

public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Surf
open AlignActual (Ct)

variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ℕ → Set ℂ} {n : ℕ}

/--
**The annular covers of `U_N \ A_m` for a planar pair**, at every time and every hole, for a given
straightening `w`.
-/
theorem exists_tcov_pair (hU1 : CoverFacts.PlaneUnif) (hE : Annul.ExtRiemann)
    (H : Height.PlanarPair F U x₀) (C : Height.PrimitiveCycle F U x₀ p K)
    (R : Frame F x₀ (KK K p) n) (hn : 1 ≤ n) (w : ℂ ≃ₜ ℂ)
    (hw : DifferentiableOn ℂ (fun u => F^[n] (w.symm u)) (w '' (F^[n] ⁻¹' U))) :
    ∀ m ≤ n,
      ∃ (G : R.Disk → ℂ → ℂ) (h' : R.Disk → ℝ), ∀ Y ∈ Ct R m, TCov R U m Y (G Y) (h' Y) :=
  fun m hm =>
  by
  have hUc : IsConnected U := by
    obtain ⟨ψ, a, hψ⟩ := H.disk
    rw [← hψ.image]
    exact
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
        hψ.diff.continuousOn
  exact
    exists_tcov hU1 hE (PlanarPairs.isOpen_of_unif H.disk) hUc
      (fun i z hz => (C.sub _ i.val_lt hz).2) (fun i => C.nondeg _ i.val_lt)
      (fun i => C.full _ i.val_lt) (subset_closure.trans H.sub) H.bdd hn w hw hm

/--
**`TCov` exists for actual maps** ([Jas26a, 2.2, 3.1]: "the annular covers of the ends"), at every
hole of `A_m`, `m ≤ n`. `H`, `C`, `hd` are hypotheses of `Height.Amplification`.
-/
theorem exists_tcov_actual (hU1 : CoverFacts.PlaneUnif) (hE : Annul.ExtRiemann)
    (hM : CoverFacts.SmoothMRMT) (H : Height.PlanarPair F U x₀)
    (C : Height.PrimitiveCycle F U x₀ p K) {κ : ℝ} (hκ : 1 ≤ κ) (hd : Height.DilLE F U n κ)
    (R : Frame F x₀ (KK K p) n) (hn : 1 ≤ n) :
    ∀ m ≤ n,
      ∃ (G : R.Disk → ℂ → ℂ) (h' : R.Disk → ℝ), ∀ Y ∈ Ct R m, TCov R U m Y (G Y) (h' Y) :=
  by
  obtain ⟨w, G, P⟩ := WeightUnif.exists_unif hM H hκ hd le_rfl
  exact exists_tcov_pair hU1 hE H C R hn w P.hol'

end MLC.Surf
