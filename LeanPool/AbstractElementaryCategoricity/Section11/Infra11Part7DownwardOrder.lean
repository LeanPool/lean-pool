/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledMove
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
- result: Proposition 11.7, mixed Löwenheim–Skolem closure, the order step (Stage B7)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:438-447
- excerpt: "In a presentation, close the supports of a prescribed small set under finitely many
  intermediate and exterior positions in every tile and buffer, repeat countably many times,
  and pad each order to the chosen smaller eligible size. The resulting dense endpoint-free
  suborders give a small presentation containing the set. The initial pointed order is
  retained in full."

`exists_dense_suborder` is the closure in one dense endpoint-free order: pad the prescribed set
to size `ν`, then close `ω` times under one chosen intermediate point for each pair and one
chosen exterior point on each side. `TiledOrders.exists_small_embedding` applies it in every
tile and buffer; the initial order is not changed (`TiledOrders.Embedding` is the identity on
it).
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal Set

/-- A dense endpoint-free order of size at least `ν` has, around any set of size at most `ν`,
a dense endpoint-free suborder of size exactly `ν`. -/
theorem exists_dense_suborder {I : Type u} [LinearOrder I] [DenselyOrdered I] [NoMinOrder I]
    [NoMaxOrder I] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hI : ν ≤ #I) (S : Set I) (hS : #S ≤ ν) :
    ∃ S' : Set I, S ⊆ S' ∧ #S' = ν ∧ DenselyOrdered S' ∧ NoMinOrder S' ∧ NoMaxOrder S' := by
  classical
  obtain ⟨P, hP⟩ := (Cardinal.le_mk_iff_exists_set).mp hI
  choose lo hlo using fun a : I => exists_lt a
  choose hi hhi using fun a : I => exists_gt a
  have hmid : ∀ p : I × I, ∃ c, p.1 < p.2 → p.1 < c ∧ c < p.2 := fun p => by
    by_cases h : p.1 < p.2
    · obtain ⟨c, hc⟩ := exists_between h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨p.1, fun h' => (h h').elim⟩
  choose mid hmid using hmid
  let step : Set I → Set I := fun A => A ∪ lo '' A ∪ hi '' A ∪ mid '' (A ×ˢ A)
  let cl : ℕ → Set I := fun k => step^[k] (S ∪ P)
  have hsucc : ∀ k, cl (k + 1) = step (cl k) := fun k =>
    Function.iterate_succ_apply' step k _
  have hstep : ∀ A : Set I, A ⊆ step A := fun A x hx => Or.inl (Or.inl (Or.inl hx))
  have hmono : Monotone cl := monotone_nat_of_le_succ fun k => by
    rw [hsucc]
    exact hstep _
  have hcard : ∀ k, #(cl k) ≤ ν := by
    intro k
    induction k with
    | zero =>
      change #(S ∪ P : Set I) ≤ ν
      exact (mk_union_le S P).trans (Cardinal.add_le_of_le hν hS hP.le)
    | succ k ih =>
      rw [hsucc]
      have h1 : #(lo '' cl k) ≤ ν := mk_image_le.trans ih
      have h2 : #(hi '' cl k) ≤ ν := mk_image_le.trans ih
      have h3 : #(mid '' (cl k ×ˢ cl k)) ≤ ν := by
        refine mk_image_le.trans ?_
        rw [Cardinal.mk_setProd]
        exact Cardinal.mul_le_of_le hν ih ih
      exact (mk_union_le _ _).trans (Cardinal.add_le_of_le hν
        ((mk_union_le _ _).trans (Cardinal.add_le_of_le hν
          ((mk_union_le _ _).trans (Cardinal.add_le_of_le hν ih h1)) h2)) h3)
  have hin : ∀ {k} {x : I}, x ∈ cl k → x ∈ ⋃ k, cl k := fun {k} {x} hx =>
    Set.mem_iUnion.mpr ⟨k, hx⟩
  refine ⟨⋃ k, cl k, fun x hx => hin (k := 0) (Or.inl hx), le_antisymm ?_ ?_, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · have h := mk_iUnion_le_sum_mk_lift (f := cl)
    rw [Cardinal.lift_id'] at h
    refine h.trans ((Cardinal.sum_le_sum _ (fun _ => ν) hcard).trans ?_)
    rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    exact Cardinal.mul_le_of_le hν hν le_rfl
  · rw [← hP]
    exact mk_le_mk_of_subset fun x hx => hin (k := 0) (Or.inr hx)
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
    have hlt : a < b := hab
    have hc := hmid (a, b) hlt
    refine ⟨⟨mid (a, b), hin (k := max k m + 1) ?_⟩, hc.1, hc.2⟩
    rw [hsucc]
    exact Or.inr ⟨(a, b), ⟨hmono (le_max_left k m) hk, hmono (le_max_right k m) hm⟩, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    refine ⟨⟨lo a, hin (k := k + 1) ?_⟩, hlo a⟩
    rw [hsucc]
    exact Or.inl (Or.inl (Or.inr ⟨a, hk, rfl⟩))
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    refine ⟨⟨hi a, hin (k := k + 1) ?_⟩, hhi a⟩
    rw [hsucc]
    exact Or.inl (Or.inr ⟨a, hk, rfl⟩)

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ}

/-- **Small tiled suborders** (`text.md:122`). Tiled orders at `μ` have, around any `ν`
prescribed positions, tiled suborders at `ν ≤ μ`: every tile and buffer is replaced by a dense
endpoint-free suborder of size `ν`, and the initial order is retained in full. -/
theorem exists_small_embedding {μ ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνμ : ν ≤ μ)
    (d : TiledOrders J₀ σ) (hd : d.IsAt μ) {χ : Type u} (p : χ → d.Pos) (hχ : #χ ≤ ν) :
    ∃ (d' : TiledOrders J₀ σ) (e : Embedding d' d),
      d'.IsAt ν ∧ ∀ j, p j ∈ Set.range e.posMap := by
  classical
  have hbuf : ∀ i, ∃ S' : Set (d.buffer i), {b | ∃ j, p j = Pos.buf i b} ⊆ S' ∧ #S' = ν ∧
      DenselyOrdered S' ∧ NoMinOrder S' ∧ NoMaxOrder S' := by
    intro i
    obtain ⟨hdense, hmin, hmax, hcard⟩ := hd.2 i
    refine exists_dense_suborder hν (hcard ▸ hνμ) _ ?_
    have hsub : {b : d.buffer i | ∃ j, p j = Pos.buf i b} ⊆ Pos.buf i ⁻¹' Set.range p :=
      fun b ⟨j, hj⟩ => ⟨j, hj⟩
    exact (mk_le_mk_of_subset hsub).trans
      ((mk_preimage_of_injective _ _ (Pos.buf_injective i)).trans (mk_range_le.trans hχ))
  have htile : ∀ i, ∃ S' : Set (d.tile i), {x | ∃ j, p j = Pos.til i x} ⊆ S' ∧ #S' = ν ∧
      DenselyOrdered S' ∧ NoMinOrder S' ∧ NoMaxOrder S' := by
    intro i
    obtain ⟨hdense, hmin, hmax, hcard⟩ := hd.1 i
    refine exists_dense_suborder hν (hcard ▸ hνμ) _ ?_
    have hsub : {x : d.tile i | ∃ j, p j = Pos.til i x} ⊆ Pos.til i ⁻¹' Set.range p :=
      fun x ⟨j, hj⟩ => ⟨j, hj⟩
    exact (mk_le_mk_of_subset hsub).trans
      ((mk_preimage_of_injective _ _ (Pos.til_injective i)).trans (mk_range_le.trans hχ))
  choose B hB using hbuf
  choose Tl hTl using htile
  let d' : TiledOrders J₀ σ :=
    ⟨fun i => ↥(Tl i), fun i => ↥(B i), fun _ => inferInstance, fun _ => inferInstance⟩
  let e : Embedding d' d :=
    ⟨fun i => OrderEmbedding.subtype (· ∈ B i), fun i => OrderEmbedding.subtype (· ∈ Tl i)⟩
  refine ⟨d', e, ⟨fun i => ⟨(hTl i).2.2.1, (hTl i).2.2.2.1, (hTl i).2.2.2.2, (hTl i).2.1⟩,
    fun i => ⟨(hB i).2.2.1, (hB i).2.2.2.1, (hB i).2.2.2.2, (hB i).2.1⟩⟩, fun j => ?_⟩
  rcases hq : p j with j₀ | ⟨i, b | t⟩
  · exact ⟨Pos.init j₀, rfl⟩
  · exact ⟨Pos.buf i ⟨b, (hB i).1 ⟨j, hq⟩⟩, rfl⟩
  · exact ⟨Pos.til i ⟨t, (hTl i).1 ⟨j, hq⟩⟩, rfl⟩

end TiledOrders

end
end AEC
