/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GlobalSeries
public import LeanPool.EffectiveBGT.Statement

/-! Any coset nilprogression in an honest group lies in a
finite-by-nilpotent subgroup. We lift the entire alphabet, including
letters whose length is less than one. -/

@[expose] public noncomputable section
namespace BGT.Global
open Subgroup
open Window
variable {G : Type} [Group G] {Q : Type} {r s : ℕ} {C : ℝ} {P : Finset G}

open Classical in
theorem contains_progression (h : CosetNormal (total G) P r s C) :
    ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
      (P : Set G) ⊆ U ∧ Finite I ∧ Group.IsNilpotent (U ⧸ I) := by
  obtain ⟨Q, D, B, ⟨_, u, N, _, box, _, tri, _⟩, mem⟩ := h
  choose v hv ev using fun i => D.onto (u i)
  let U := Subgroup.closure ((kernel D : Set G) ∪ Set.range v)
  have sub : kernel D ≤ U := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have vin (i : Fin r) : v i ∈ U := Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  let I := (kernel D).subgroupOf U
  have norm : U ≤ Subgroup.normalizer (kernel D) := by
    apply (Subgroup.closure_le _).mpr
    rintro x (hx|⟨i, rfl⟩)
    · exact normalizes D (D.inW hx)
    exact normalizes D (hv i)
  let : I.Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' I
  have kill : (kernel D).subgroupOf U ≤ f.ker := (QuotientGroup.ker_mk' I).ge
  let g := fun i => f ⟨v i, vin i⟩
  have lift (i) : Represents D f (u i) (g i) := ⟨⟨v i, vin i⟩, hv i, ev i, rfl⟩
  have gen : Subgroup.closure (Set.range g) = ⊤ := by
    let H := Subgroup.closure (Set.range g)
    have all : U ≤ (H.comap f).map U.subtype := by
      apply (Subgroup.closure_le _).mpr
      rintro x (hx|⟨i, rfl⟩)
      · have e : f ⟨x, sub hx⟩ = 1 := kill hx
        exact ⟨⟨x, sub hx⟩, mem_comap.mpr (e.symm ▸ H.one_mem), rfl⟩
      exact ⟨⟨v i, vin i⟩, mem_comap.mpr (Subgroup.subset_closure ⟨i, rfl⟩), rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨z, hz, ez⟩ := all y.property
    have e : z = y := Subtype.ext ez
    exact e ▸ mem_comap.mp hz
  refine ⟨U, I, inferInstance,?_,?_, ⟨r, series sub kill lift tri gen⟩⟩
  · intro x hx
    obtain ⟨wx, bx⟩ := (mem x).mp hx
    obtain ⟨w, _, prod⟩ := (box.2 _).mp bx
    obtain ⟨b, _⟩ := transfer D f sub kill (word D f sub kill lift w prod) wx rfl
    exact b
  exact Finite.of_injective (fun i : I => (⟨i.val.val, i.property⟩ : ↥D.H))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥D.H => z.val) h)))

end BGT.Global
