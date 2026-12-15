/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage

/-! # Smoothness of unique supplied transitions from local transition families

Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Local smooth families of actual transitions determine the regularity of any
supplied maps with unique output and duration.

Source: manuscript §2.4, lines 269–280, the identification of the actual passage maps.
DAG: G11_UniqueTransitionSmoothness.

Proof: fix a point of a passage domain and choose a local smooth pair of output and
duration functions. At each point in its open neighborhood, its path witnesses an
actual transition with the same input. The uniqueness premise equates both scalar
functions to the supplied selectors. Transfer smoothness through these equalities
of germs, then restrict the resulting smoothness at each point to the passage domain.
The path witnesses need not depend continuously on the input. The construction
of local families, including their support conditions, is a separate hypothesis.
-/
theorem uniqueTransitionSmoothness
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    (R : TransitionMaps D N)
    (hlocal : ∀ k, ∀ z ∈ R.domain k,
      ∃ (V : Set (Parameters s × ℝ)) (f g : Parameters s × ℝ → ℝ),
        IsOpen V ∧ z ∈ V ∧ V ⊆ R.domain k ∧
        ContDiffOn ℝ ∞ f V ∧ ContDiffOn ℝ ∞ g V ∧
        ∀ w ∈ V, ∃ path : ℝ → Plane,
          IsTransition D N w.1 k w.2 (f w) (g w) path)
    (hunique : ∀ k, ∀ z ∈ R.domain k, ∀ y duration path,
      IsTransition D N z.1 k z.2 y duration path →
        y = R.passage k z.1 z.2 ∧ duration = R.flight k z.1 z.2) :
    (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
      (R.domain k)) ∧
    (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2)
      (R.domain k)) := by
  have hsmooth (k) (z) (hz : z ∈ R.domain k) :
      ContDiffAt ℝ ∞ (fun w : Parameters s × ℝ ↦ R.passage k w.1 w.2) z ∧
      ContDiffAt ℝ ∞ (fun w : Parameters s × ℝ ↦ R.flight k w.1 w.2) z := by
    obtain ⟨V, f, g, hV, hzV, hsub, hf, hg, hpaths⟩ := hlocal k z hz
    have heq : ∀ᶠ w in 𝓝 z,
        R.passage k w.1 w.2 = f w ∧ R.flight k w.1 w.2 = g w := by
      filter_upwards [hV.mem_nhds hzV] with w hw
      obtain ⟨path, hpath⟩ := hpaths w hw
      obtain ⟨hy, ht⟩ := hunique k w (hsub hw) (f w) (g w) path hpath
      exact ⟨hy.symm, ht.symm⟩
    exact ⟨(hf.contDiffAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
        (heq.mono fun _ h ↦ h.1),
      (hg.contDiffAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
        (heq.mono fun _ h ↦ h.2)⟩
  exact ⟨fun k z hz ↦ (hsmooth k z hz).1.contDiffWithinAt,
    fun k z hz ↦ (hsmooth k z hz).2.contDiffWithinAt⟩

end Hilbert16.HostCyclicPassage
