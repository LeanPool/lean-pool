/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Topology.Separation.Hausdorff

/-! # Compact cylinders -/

@[expose] public section

open Set MeasureTheory

namespace PathLaws

/-- The compact-cylinder intersection step in Tao, 275A Notes 2, Theorem 10:
finite consistency of compact finite-coordinate constraints gives a common point. -/
theorem nonempty_iInter_compact_cylinders
    {ι : Type*} {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
    [∀ i, T2Space (α i)] [∀ i, Nonempty (α i)]
    (F : ℕ → Finset ι) (K : ∀ n, Set (∀ i : F n, α i))
    (hK : ∀ n, IsCompact (K n))
    (hfin : ∀ N : ℕ, (⋂ n ≤ N, cylinder (F n) (K n)).Nonempty) :
    (⋂ n, cylinder (F n) (K n)).Nonempty := by
  classical
  -- Bound each used coordinate by its first compact projection.
  let used (i : ι) : Prop := ∃ n, i ∈ F n
  let first (i : ι) (h : used i) : ℕ := Nat.find h
  let C (i : ι) : Set (α i) := if h : used i then
    (fun x : ∀ j : F (first i h), α j => x ⟨i, Nat.find_spec h⟩) '' K (first i h)
    else {Classical.choice (inferInstance : Nonempty (α i))}
  have hC : ∀ i, IsCompact (C i) := by
    intro i
    dsimp only [C]
    split_ifs with h
    · exact (hK _).image (continuous_apply _)
    · exact isCompact_singleton
  have hCne : ∀ i, (C i).Nonempty := by
    intro i
    dsimp only [C]
    split_ifs with h
    · obtain ⟨x, hx⟩ := hfin (first i h)
      exact ⟨_, ⟨(F _).restrict x, mem_iInter₂.mp hx _ le_rfl, rfl⟩⟩
    · exact singleton_nonempty _
  choose b hb using hCne
  -- Tychonoff supplies a compact ambient product.
  let B : Set (∀ i, α i) := {x | ∀ i, x i ∈ C i}
  have hB : IsCompact B := isCompact_pi_infinite hC
  have hclosed : ∀ n, IsClosed (cylinder (F n) (K n)) := by
    intro n
    exact (hK n).isClosed.preimage (F n).continuous_restrict
  -- Patch each finite witness outside the coordinates already encountered.
  have hpatch : ∀ N, (B ∩ ⋂ n ≤ N, cylinder (F n) (K n)).Nonempty := by
    intro N
    obtain ⟨x, hx⟩ := hfin N
    let y : ∀ i, α i := fun i => if h : ∃ n ≤ N, i ∈ F n then x i else b i
    have hy : ∀ n ≤ N, (F n).restrict y = (F n).restrict x := by
      intro n hn
      funext i
      exact dite_eq_left ⟨n, hn, i.property⟩
    refine ⟨y, ?_, ?_⟩
    · intro i
      dsimp only [y]
      split_ifs with h
      · have hu : used i := ⟨h.choose, h.choose_spec.2⟩
        have hle : first i hu ≤ N :=
          (Nat.find_min' hu h.choose_spec.2).trans h.choose_spec.1
        dsimp only [C]
        rw [dite_eq_left hu]
        exact ⟨(F _).restrict x, mem_iInter₂.mp hx _ hle, rfl⟩
      · exact hb i
    · apply mem_iInter₂.mpr
      intro n hn
      rw [mem_cylinder, hy n hn]
      exact mem_iInter₂.mp hx n hn
  -- Apply the finite-intersection property inside the compact product.
  have hfinite : ∀ s : Finset ℕ, (B ∩ ⋂ n ∈ s, cylinder (F n) (K n)).Nonempty := by
    intro s
    obtain ⟨x, hxB, hx⟩ := hpatch (s.sup id)
    refine ⟨x, hxB, mem_iInter₂.mpr ?_⟩
    intro n hn
    exact mem_iInter₂.mp hx n (Finset.le_sup (f := id) hn)
  obtain ⟨x, _, hx⟩ := hB.inter_iInter_nonempty _ hclosed hfinite
  exact ⟨x, hx⟩

end PathLaws
