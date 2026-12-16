/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FlagCount

/-! A group with a finite generating set closed under commutators
and nilpotent lower central series has a largest finite normal subgroup. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup
open scoped Pointwise

variable {W H : Type} [Group W] [Group H] {S : Finset W} {r : ℕ}

open Classical in
theorem finite_pull (f : W →* H) (onto : Function.Surjective f) (small : Finite f.ker)
    (I : Subgroup H) (fin : Finite I) : Finite (I.comap f) := by
  choose g e using onto
  let m (x : I.comap f) : I := ⟨f x.val, x.property⟩
  let k (x : I.comap f) : f.ker :=
    ⟨(g (m x).val)⁻¹ * x.val, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e]
      exact inv_mul_cancel _⟩
  apply Finite.of_injective (fun x => (m x, k x))
  intro x y he
  have a : m x = m y := congrArg Prod.fst he
  have b : (g (m x).val)⁻¹ * x.val = (g (m y).val)⁻¹ * y.val := congrArg (fun z => z.2.val) he
  rw [a] at b
  exact Subtype.ext (mul_left_cancel b)

open Classical in
theorem finite_join (U V : Subgroup W) [U.Normal] (hu : Finite U) (hv : Finite V) :
    Finite ↥(U ⊔ V) := by
  have sub : (↑(U ⊔ V) : Set W) ⊆ (U : Set W) * (V : Set W) :=
    fun _ e => mem_sup_of_normal_left.mp e
  exact (((Set.toFinite (U : Set W)).mul (Set.toFinite (V : Set W))).subset sub).to_subtype

open Classical in
/-- The subgroup of elements belonging to some finite normal subgroup. -/
def finiteCore (W : Type) [Group W] : Subgroup W where
  carrier := {x | ∃ I : Subgroup W, I.Normal ∧ Finite I ∧ x ∈ I}
  one_mem' := ⟨⊥, inferInstance, inferInstance, one_mem _⟩
  mul_mem' {x y} a b := by
    obtain ⟨U, nu, fu, hx⟩ := a
    obtain ⟨V, nv, fv, hy⟩ := b
    exact ⟨U ⊔ V, inferInstance, finite_join U V fu fv, mem_sup_of_normal_left.mpr ⟨_, hx, _, hy,
        rfl⟩⟩
  inv_mem' a := by
    obtain ⟨U, n, f, b⟩ := a
    exact ⟨U, n, f, U.inv_mem b⟩

open Classical in
instance core_normal : (finiteCore W).Normal := by
  constructor
  intro x hx y
  obtain ⟨U, n, f, b⟩ := hx
  exact ⟨U, n, f, n.conj_mem _ b y⟩

open Classical in
theorem finite_capture (X : Finset W) (sub : (X : Set W) ⊆ finiteCore W) :
    ∃ I : Subgroup W, I.Normal ∧ Finite I ∧ span X ≤ I := by
  induction X using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, inferInstance, by simp [span]⟩
  | @insert x X _ ih =>
    obtain ⟨U, n, f, h⟩ := ih (fun _ hx => sub (mem_insert_of_mem hx))
    obtain ⟨V, m, g, k⟩ := sub (mem_insert_self x X)
    refine ⟨U ⊔ V, inferInstance, finite_join U V f g, (Subgroup.closure_le _).mpr ?_⟩
    intro u hu
    rcases mem_insert.mp hu with e|a
    · exact (le_sup_right : V ≤ U ⊔ V) (e.symm ▸ k)
    exact (le_sup_left : U ≤ U ⊔ V) (h (Subgroup.subset_closure a))

open Classical in
theorem Alphabet.core (a : Alphabet S r) : Finite (finiteCore W) := by
  obtain ⟨X, _, eq⟩ := a.rank (finiteCore W) le_top
  obtain ⟨I, _, fi, le⟩ := finite_capture X (fun _ e => eq.le (Subgroup.subset_closure e))
  exact Finite.of_injective _ (Subgroup.inclusion_injective (eq.ge.trans le))

open Classical in
theorem quotient_clear (h : Finite (finiteCore W)) : Aperiodic (center (W ⧸ finiteCore W)) := by
  let I := finiteCore W
  let f := QuotientGroup.mk' I
  intro x n pn e
  have c : IsOfFinOrder x.val := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, pn, congrArg Subtype.val e⟩
  have : (zpowers x.val).Normal := central_normal (zpowers_le.mpr x.property)
  have fsmall : Finite f.ker := by rw [QuotientGroup.ker_mk']; exact h
  have z := finite_pull f (QuotientGroup.mk'_surjective _) fsmall _ c.finite_zpowers
  obtain ⟨y, ey⟩ := (QuotientGroup.mk'_surjective I) x.val
  have hy : y ∈ (zpowers x.val).comap f := mem_comap.mpr (ey.symm ▸ mem_zpowers _)
  have a : y ∈ finiteCore W := ⟨_, inferInstance, z, hy⟩
  exact Subtype.ext (ey.symm.trans ((QuotientGroup.eq_one_iff _).mpr a))

end BGT.Layers
