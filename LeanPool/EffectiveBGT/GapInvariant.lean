/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapIndex

/-! A finite-index nilpotent subgroup invariant under the ambient conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset
open scoped Pointwise

variable {G : Type} [Group G] {H N : Subgroup G} {g : G}

open Classical in
theorem finite_hom [Group.FG G] (K : Type) [Group K] [Finite K] : Finite (G →* K) := by
  obtain ⟨S, gen, fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have := fin.to_subtype
  apply Finite.of_injective (fun f : G →* K => fun i : ↥S => f i)
  intro f q eq
  apply MonoidHom.eq_of_eqOn_dense gen
  exact fun x hx => congrFun eq ⟨x, hx⟩

open Classical in
theorem invariant_inside [Group.FG G] (H : Subgroup G) (fi : H.FiniteIndex) :
    ∃ A : Subgroup G, A ≤ H ∧ A.FiniteIndex ∧ ∀ e : G →* G, ∀ x ∈ A, e x ∈ A := by
  let K := Equiv.Perm (G ⧸ H)
  have : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp fi
  have : Finite (G →* K) := finite_hom _
  let A := ⨅ f : G →* K, f.ker
  have t : A.FiniteIndex := Subgroup.finiteIndex_iInf fun f => Subgroup.finiteIndex_ker f
  refine ⟨A,?_, t,?_⟩
  · intro x hx
    let a : G →* K := MulAction.toPermHom G (G ⧸ H)
    have b : a x = 1 := (Subgroup.mem_iInf.mp hx a : x ∈ a.ker)
    have c := DFunLike.congr_fun b (QuotientGroup.mk (s := H) 1)
    change QuotientGroup.mk (s := H) (x * 1) = QuotientGroup.mk (s := H) 1 at c
    simpa using QuotientGroup.eq.mp c.symm
  intro e x hx
  exact Subgroup.mem_iInf.mpr fun f => Subgroup.mem_iInf.mp hx (f.comp e)

open Classical in
theorem invariant_virtual [Group.FG H] (v : Virtual H) (hg : g ∈ Subgroup.normalizer H) :
    ∃ N : Subgroup G, N ≤ H ∧ Covers N H ∧ Group.IsNilpotent N ∧ g ∈ Subgroup.normalizer N := by
  obtain ⟨U, sub, fi, nil⟩ := v
  obtain ⟨A, le, t, act⟩ := invariant_inside _ (fi.index sub)
  let N := A.map H.subtype
  have nu : N ≤ U :=
    (Subgroup.map_mono (f := H.subtype) le).trans (Subgroup.map_subgroupOf_eq_of_le sub).le
  have step {s : G} (hs : s ∈ Subgroup.normalizer H) {x : G} (hx : x ∈ N) : s * x * s⁻¹ ∈ N := by
    obtain ⟨y, hy, rfl⟩ := hx
    let e := H.normalizerMonoidHom ⟨s, hs⟩
    exact ⟨e y, act e.toMonoidHom _ hy, rfl⟩
  refine ⟨N, nu.trans sub, of_index t, nilpotent_sub nu nil, Subgroup.mem_normalizer_iff.mpr ?_⟩
  intro x
  refine ⟨step hg, fun a => ?_⟩
  have hinv : g⁻¹ ∈ Subgroup.normalizer H := (Subgroup.normalizer (H : Set G)).inv_mem hg
  simpa [mul_assoc] using step hinv a

end BGT.Gap
