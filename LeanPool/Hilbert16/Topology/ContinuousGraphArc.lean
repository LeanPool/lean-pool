/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-! Continuous graph arcs used in the boundary decomposition of the source,
§2.1 Lemma geom(3), expanded using compact interval images. -/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set

/-- A continuous graph over a nonempty open interval is connected and its closure adds exactly
its two endpoints. Source: the graph-boundary argument in §2.1 Lemma geom(3).
Proof: the graph map is continuous and injective by its first coordinate. The open interval is
connected. Its closure is the compact closed interval, so continuity into the Hausdorff plane
commutes with closure. Subtracting the open graph leaves exactly the two endpoint images. -/
theorem continuousGraphArc (u v : ℝ) (f : ℝ → ℝ) (huv : u < v)
    (hf : ContinuousOn f (Icc u v)) :
    let E : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo u v ∧ p.2 = f p.1}
    IsConnected E ∧ closure E = {p | p.1 ∈ Icc u v ∧ p.2 = f p.1} ∧
      closure E \ E = {(u, f u), (v, f v)} := by
  intro E
  have himg (s : Set ℝ) : (fun z ↦ (z, f z)) '' s =
      {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 = f p.1} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, rfl⟩
    · rintro ⟨hp, hy⟩
      exact ⟨p.1, hp, Prod.ext rfl hy.symm⟩
  have hc : ContinuousOn (fun z ↦ (z, f z)) (Icc u v) := continuousOn_id.prodMk hf
  have hconn : IsConnected E := by
    change IsConnected {p : ℝ × ℝ | p.1 ∈ Ioo u v ∧ p.2 = f p.1}
    rw [← himg]
    exact ⟨(isConnected_Ioo huv).nonempty.image _,
      (isConnected_Ioo huv).isPreconnected.image _ (hc.mono Ioo_subset_Icc_self)⟩
  have hcl : closure E = {p : ℝ × ℝ | p.1 ∈ Icc u v ∧ p.2 = f p.1} := by
    have hi := image_closure_of_isCompact
      (s := Ioo u v) (by simpa only [closure_Ioo huv.ne] using (isCompact_Icc :
        IsCompact (Icc u v))) (by simpa only [closure_Ioo huv.ne] using hc)
    simpa only [closure_Ioo huv.ne, himg] using hi.symm
  refine ⟨hconn, hcl, ?_⟩
  rw [hcl]
  ext ⟨z, y⟩
  change ((u ≤ z ∧ z ≤ v) ∧ y = f z) ∧ ¬((u < z ∧ z < v) ∧ y = f z) ↔ _
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, hy⟩, hnot⟩
    have he : z = u ∨ z = v := by
      by_contra hn
      have hzu : z ≠ u := fun h ↦ hn (Or.inl h)
      have hzv : z ≠ v := fun h ↦ hn (Or.inr h)
      exact hnot ⟨⟨lt_of_le_of_ne hu hzu.symm, lt_of_le_of_ne hv hzv⟩, hy⟩
    rcases he with rfl | rfl
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr ⟨rfl, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [huv.le]
end Hilbert16
