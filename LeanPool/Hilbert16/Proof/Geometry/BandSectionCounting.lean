/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import Mathlib.Data.Set.Card

/-! Counting actual boundary edges by a section meeting each edge once.
Source: §2.3, lines 217–222. DAG node `G04B_BandSectionCounting`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- A finite horizontal fiber counts a family of actual connected-component edges
when every fiber point belongs to that family and each edge meets the fiber once.
The bijection sends an abscissa to the connected component of its section point. -/
theorem bandSectionCounting (s : ℕ) (F : PerturbationFamily.Component)
    (𝓔 : Set (Set (ℝ × ℝ))) (y : ℝ)
    (hactive : ∀ E ∈ 𝓔, IsComponentEdge s F E)
    (hboundary : ∀ x, componentValue s F (x, y) = 0 →
      (x, y) ∈ boundary s \ vertices s)
    (hcover : ∀ x, componentValue s F (x, y) = 0 →
      connectedComponentIn (boundary s \ vertices s) (x, y) ∈ 𝓔)
    (hcross : ∀ E ∈ 𝓔, ∃! p : ℝ × ℝ, p ∈ E ∧ p.2 = y)
    (hfinite : {x : ℝ | componentValue s F (x, y) = 0}.Finite) :
    𝓔.Finite ∧ 𝓔.ncard = {x : ℝ | componentValue s F (x, y) = 0}.ncard := by
  let f := fun x : ℝ ↦ connectedComponentIn (boundary s \ vertices s) (x, y)
  let X := {x : ℝ | componentValue s F (x, y) = 0}
  have himage : f '' X = 𝓔 := by
    apply Subset.antisymm
    · rintro E ⟨x, hx, rfl⟩
      exact hcover x hx
    · intro E hE
      obtain ⟨p, hp, _⟩ := hcross E hE
      have heq : (p.1, y) = p := Prod.ext rfl hp.2.symm
      refine ⟨p.1, ?_, ?_⟩
      · change componentValue s F (p.1, y) = 0
        rw [heq]
        exact (hactive E hE).2.2 hp.1
      · obtain ⟨z, hz⟩ := (hactive E hE).1
        change connectedComponentIn _ (p.1, y) = E
        rw [heq, ← hz]
        apply (connectedComponentIn_eq ?_).symm
        simpa only [hz] using hp.1
  have hinj : InjOn f X := by
    intro x hx z hz heq
    obtain ⟨p, hp, hu⟩ := hcross (f x) (hcover x hx)
    have hxp : (x, y) = p := hu _ ⟨mem_connectedComponentIn (hboundary x hx), rfl⟩
    have hzp : (z, y) = p := hu _ ⟨heq.symm ▸ mem_connectedComponentIn (hboundary z hz), rfl⟩
    exact congrArg Prod.fst (hxp.trans hzp.symm)
  exact ⟨himage ▸ hfinite.image f, himage ▸ hinj.ncard_image⟩

end Hilbert16.SamplingData
