/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import Mathlib.Topology.Order.LeftRightNhds

/-! # A common positive domain for a finite circuit
Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2 item 5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Positive right-hand zero limits of the supplied nominal passages give a nonempty
interval on which all inputs of one circuit are admissible.

Source: manuscript §2.4, lines 269–280; the finite composition step in
G11_SeparatedPassageLocalDynamics. Induct on the prefix length: composition preserves
the right-hand zero limit. Each prefix therefore eventually lies in the common input
strip. Intersect these finitely many right neighborhoods and shrink its radius to
epsilon. Only inputs are restricted; the last output need not lie in this interval.
-/
theorem nominalPassageAdmissibility {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D} (R : TransitionMaps D N)
    (ε : ℝ) (hε : 0 < ε)
    (hdom : ∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε)
    (hlim : ∀ k, Tendsto (R.passage k 0) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ x ∈ Ioo 0 δ, IsAdmissible R 0 x := by
  have hpref (n : ℕ) :
      Tendsto (fun x ↦ prefixValue R 0 x n) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    induction n with
    | zero => exact tendsto_id
    | succ n ih => exact (hlim (cornerIndex s n)).comp ih
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), IsAdmissible R 0 x := by
    apply eventually_all.mpr
    intro k
    filter_upwards [(hpref k.val) (Ioo_mem_nhdsGT hε)] with x hx
    rw [hdom k]
    exact ⟨(D.localData k).zero_mem, hx⟩
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  refine ⟨min r ε, lt_min hr hε, min_le_right _ _, ?_⟩
  intro x hx
  exact hsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩

end Hilbert16.HostCyclicPassage
