/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GateCompose

/-! Initial and terminal comparisons of the number of short
conjugation actions. The volume loss is charged only once, in the
choice of word length. Regrouping by centers uses the original
approximate-group parameter. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch.Within
open Finset Local Local.Paths
open scoped Pointwise

variable {G H : Type} [Group H] {L : Local G} {K K' : Local.Budget} {D A U X : Finset G}
  {R : Regular L D K} {ρ : ℝ} {P : Patch R ρ H}
  {M N r n m i j k : ℕ} {h : L.Covered K' A} (V : P.Within h)
include V

open Classical in
theorem compare [Fintype (Local.Window L A)] (q : P.Ready r M N) (len : m + 1 ≤ M)
    (sub : (U : Set G) ⊆ R.inner (1 * ρ)) :
    (P.labels A M N m 2).card * U.card ≤
      Fintype.card (Local.Window L A) * (P.labels A M N 1 4).card := by
  let B := P.labels A M N m 2
  let E := P.labels A M N 1 4
  choose x hx a ha ea using fun u : ↥B => mem_labels.mp u.property
  have y (v : ↥U) := q.start (sub v.property)
  have f1 (u : ↥B) (v : ↥U) : L.total (x u) v.val ∈ L.power A 72 :=
    pad h (Window.pair_mem h (hx u) (V.loc (sub v.property)) (by decide)) (by decide) (by decide)
  have f2 (v : ↥U) : P.label N (P.q v.val) ∈ E :=
    mem_labels.mpr ⟨_, V.loc (sub v.property), _, y v, rfl⟩
  let f : ↥B × ↥U → Local.Window L A × ↥E := fun b =>
    (⟨_, f1 b.1 b.2⟩, ⟨_, f2 b.2⟩)
  have inj : Function.Injective f := by
    rintro ⟨u, v⟩ ⟨w, z⟩ eq
    have e : L.total (x u) v.val = L.total (x w) z.val :=
      congrArg (fun t => t.1.val) eq
    have b : P.label N (P.q v.val) = P.label N (P.q z.val) :=
      congrArg (fun t => t.2.val) eq
    have l := V.combine (hx u) (V.loc (sub v.property)) (by decide) (ha u) (y v)
    have d := V.combine (hx w) (V.loc (sub z.property)) (by decide) (ha w) (y z)
    rw [e] at l
    have c := V.same (Window.pair_mem h (hx w) (V.loc (sub z.property)) (by decide))
      (by decide) len len l d
    rw [map_mul, map_mul, ea, ea, b, mul_right_cancel_iff] at c
    have p : u = w := Subtype.ext c
    subst w
    exact Prod.ext rfl (Subtype.ext (Window.cancelL h (hx u) (V.loc (sub v.property))
      (V.loc (sub z.property)) (by decide) e))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f inj

open Classical in
theorem colors (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k)
    (sm : i ≤ 7) :
    (P.labels A M N m (i + 1)).card ≤ k ^ i * (P.labels A M N (m + m) 2).card := by
  obtain ⟨B, sz, sub, cover⟩ := Window.centres h cube cov card (sm.trans (by decide))
  let E := P.labels A M N m (i + 1)
  let Y := P.labels A M N (m + m) 2
  choose x hx a ha ea using fun u : ↥E => mem_labels.mp u.property
  choose center hc y hy eq using fun u : ↥E => cover _ (hx u)
  have common (u v : ↥E) (e : center u = center v) :
      u.val⁻¹ * v.val ∈ Y := by
    have d := V.combine (inverse_power h (hx u) (by omega)) (hx v)
      (by omega) (ha u).invert (ha v)
    have l := Window.diff (b := x v) h (letter (hy u) h) (letter (hy v) h)
      (sub (hc u)) (by omega) (eq u) (by rw [e]; exact eq v)
    have p : L.total (L.inv (x u)) (x v) ∈ L.power A 2 := by
      rw [l]
      exact Window.pair_mem h (inverse_power h (letter (hy u) h) (by decide))
        (letter (hy v) h) (by decide)
    exact mem_labels.mpr ⟨_, p, _, d, by rw [map_mul, map_inv, ea, ea]⟩
  let F (b : G) := univ.filter (fun u : ↥E => center u = b)
  have size (b : G) : (F b).card ≤ Y.card := by
    rcases (F b).eq_empty_or_nonempty with z|⟨u, hu⟩
    · simp [z]
    apply card_le_card_of_injOn (fun v : ↥E => u.val⁻¹ * v.val)
    · intro v hv
      exact common u v ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    exact fun _ _ _ _ e => Subtype.ext (mul_left_cancel e)
  have full : (univ : Finset ↥E) ⊆ B.biUnion F :=
    fun u _ => mem_biUnion.mpr ⟨center u, hc u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have count := (card_le_card full).trans (card_biUnion_le.trans
    ((sum_le_sum (fun b _ => size b)).trans (by simpa using Nat.mul_le_mul_right Y.card sz)))
  simpa using count

end BGT.Layers.Patch.Within
