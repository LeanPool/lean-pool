/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TopOnlyTile
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:432-436
- step: (f1) the tiled datum: over the initial order J₀ there are tiles and buffers H_i × ℚ with
  H_i a well-order of cardinality µ, dense of size µ, the top-only tile of order type µ·µ, and the
  whole order of cardinality µ.
- excerpt: aec.tex 4770 "Choose each tile and buffer as H_i × Q, where H_i is a well-order of
  cardinality µ. In the top-only tile choose H_i of order type µ . µ; its µ consecutive intervals
  of order type µ give pairwise disjoint convex substrips of cardinality µ."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum
  `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with
  `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

theorem infra_12_2_fw_datum (J₀ : Type u) {n : ℕ} {L : Set (Finset (Fin n))}
    (σ : ActiveLabel L ↪ ℕ) (htop : (Finset.univ : Finset (Fin n)) ∈ L) (μ : Cardinal.{u})
    (hμ : aleph0 ≤ μ) (hJ₀ : #J₀ ≤ μ) :
    ∃ d : TiledOrders J₀ σ, d.IsAt μ ∧ d.IsRationallyTiledAt μ ∧ d.HasTopOnlyTile htop μ ∧
      #(d.Vertex Finset.univ) = μ := by
  classical
  have hne : Nonempty (SlotLabel σ) := ⟨topSlot σ htop⟩
  let H : Type u := (μ.ord * μ.ord).ToType
  have hH : #H = μ := by
    simp only [H, Cardinal.mk_toType, Ordinal.card_mul, Cardinal.card_ord]
    exact Cardinal.mul_eq_self hμ
  let R : Type u := Lex (H × ℚ)
  have hR : #R = μ := by
    change #(H × ℚ) = μ
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, hH, Cardinal.mkRat, Cardinal.lift_aleph0]
    exact Cardinal.mul_aleph0_eq hμ
  have hRd : DenselyOrdered R ∧ NoMinOrder R ∧ NoMaxOrder R ∧ #R = μ :=
    ⟨show DenselyOrdered (Lex (H × ℚ)) from inferInstance, inferInstance, inferInstance, hR⟩
  let d : TiledOrders J₀ σ := ⟨fun _ => R, fun _ => R, fun _ => inferInstance, fun _ =>
    inferInstance⟩
  have hRat : IsRationalTileAt R μ := ⟨H, inferInstance, inferInstance, hH, ⟨OrderIso.refl _⟩⟩
  refine ⟨d, ⟨fun _ => hRd, fun _ => hRd⟩, fun _ => ⟨hRat, hRat⟩,
    ⟨H, inferInstance, inferInstance, Ordinal.type_toType _, ⟨OrderIso.refl _⟩⟩, ?_⟩
  have hV : #(d.Vertex Finset.univ) = #d.Pos :=
    Cardinal.mk_congr (Equiv.subtypeUnivEquiv (fun p i _ => Finset.subset_univ _))
  rw [hV]
  change #(J₀ ⊕ (Σ _ : SlotLabel σ, (R ⊕ R))) = μ
  rw [Cardinal.mk_sum, Cardinal.mk_congr (Equiv.sigmaEquivProd _ _), Cardinal.mk_prod,
    Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id, hR,
    Cardinal.add_eq_self hμ, Cardinal.lift_uzero]
  have hfin : Cardinal.lift.{u} #(SlotLabel σ) < aleph0 := by
    rw [Cardinal.lift_lt_aleph0]
    have : Finite (SlotLabel σ) := Subtype.finite
    exact Cardinal.lt_aleph0_of_finite _
  have hpos : Cardinal.lift.{u} #(SlotLabel σ) ≠ 0 := by
    rw [Ne, Cardinal.lift_eq_zero]; exact Cardinal.mk_ne_zero_iff.2 hne
  rw [mul_comm, Cardinal.mul_eq_left hμ (hfin.le.trans hμ) hpos]
  exact Cardinal.add_eq_right hμ hJ₀

end
end AEC
