/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TransitionPathUniqueness
public import LeanPool.Hilbert16.Proof.Geometry.CenteredSectionImage
public import Mathlib.Analysis.ODE.Transform

/-!
# A shorter supported transition ends strictly inside the longer corner phase

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_TransitionStrictCornerObstruction.
This is a localization result. It does not assert uniqueness of transition endpoints
or add a geometric avoidance premise to the frozen endpoint-uniqueness theorem.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Source: manuscript §2.4, endpoint comparison expanded here.
With incoming/outgoing separation and outgoing arrival avoidance, a shorter
transition must end strictly inside the longer transition's corner phase. This
holds for every chosen decomposition of the longer transition. ODE uniqueness
identifies the endpoints. Incoming/outgoing separation excludes times up to and
including entry; the outgoing clock excludes times from exit onward. -/
theorem shorter_transition_endpoint_in_strict_corner
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    {p : Parameters s} {k : Edge s} {x y₁ y₂ L₁ L₂ : ℝ} {α β : ℝ → Plane}
    (hinout : Disjoint (N.incoming k) (N.outgoing k))
    (harrive : ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ N.outgoing k) →
      path L ∈ (D.localData k).crossSection.image →
      ∀ t ∈ Ico 0 L, path t ∉ (D.localData k).crossSection.image)
    (h₁ : IsTransition D N p k x y₁ L₁ α)
    (h₂ : IsTransition D N p k x y₂ L₂ β)
    (hlt : L₁ < L₂)
    (entry exit : ℝ) (he : 0 < entry) (hex : entry < exit) (hxL : exit < L₂)
    (hin : ∀ t ∈ Icc 0 entry, β t ∈ N.incoming k)
    (hmid : ∀ t ∈ Icc entry exit, β t ∈ N.sector p k)
    (hout : ∀ t ∈ Icc exit L₂, β t ∈ N.outgoing k) :
    entry < L₁ ∧ L₁ < exit ∧
      α L₁ ∈ N.sector p k ∩ N.outgoing k ∩ (D.localData k).crossSection.image := by
  have heq := transitionPath_eqOn h₁ h₂
  rcases h₁ with ⟨_, _, _, hy₁, hL₁, _, _, hend₁,
    ea, xa, _, _, hxa, _, _, houta⟩
  rcases h₂ with ⟨_, _, _, hy₂, _, hode, _, hend₂, _⟩
  have hab : α L₁ = β L₁ := heq ⟨hL₁.le, le_min le_rfl hlt.le⟩
  have hs : β L₁ ∈ (D.localData k).crossSection.image := by
    rw [← hab, hend₁]
    exact centeredParametrization_mem_image D p k hy₁
  have ho : β L₁ ∈ N.outgoing k := by
    rw [← hab]
    exact houta L₁ ⟨hxa.le, le_rfl⟩
  have hentry : entry < L₁ := by
    by_contra! hle
    exact Set.disjoint_left.mp hinout (hin L₁ ⟨hL₁.le, hle⟩) ho
  have hexit : L₁ < exit := by
    by_contra! hle
    let tail : ℝ → Plane := fun t ↦ β (t + exit)
    have htailode : IsIntegralCurveOn tail (fun _ ↦ parameterField d T p)
        (Icc 0 (L₂ - exit)) := by
      apply (hode.comp_add exit).mono
      intro t ht
      rw [mem_vadd_set_iff_neg_vadd_mem]
      change 0 ≤ -(-exit) + t ∧ -(-exit) + t ≤ L₂
      constructor <;> linarith [ht.1, ht.2]
    have htailmem : ∀ t ∈ Icc 0 (L₂ - exit), tail t ∈ N.outgoing k := by
      intro t ht
      exact hout (t + exit) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htailend : tail (L₂ - exit) ∈ (D.localData k).crossSection.image := by
      dsimp only [tail]
      rw [sub_add_cancel, hend₂]
      exact centeredParametrization_mem_image D p k hy₂
    have havoid := harrive (L₂ - exit) (sub_pos.mpr hxL) tail htailode htailmem
      htailend (L₁ - exit) ⟨sub_nonneg.mpr hle, by linarith⟩
    exact havoid (by simpa only [tail, sub_add_cancel] using hs)
  refine ⟨hentry, hexit, ?_⟩
  rw [hab]
  exact ⟨⟨hmid L₁ ⟨hentry.le, hexit.le⟩, ho⟩, hs⟩

end Hilbert16.HostCyclicPassage
