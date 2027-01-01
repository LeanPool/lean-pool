/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Kayak.Slot

/-! # Masks and padding -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

open scoped Classical in
/-- The type `HFinset Col` of masks, finite sets of columns. -/
abbrev Mask := HFinset Col
open scoped Classical in
/-- Input randomness and shared padding randomness. -/
abbrev World := Vertex ×ᵢ Vertex

open scoped Classical in
/-- Read the input columns on S; fill remainder from aligned dummy slots. -/
@[internal] def pad (S : Mask) : World ⟶ᵢ Vertex :=
  ★(fun z r i => if i ∈ S then z.1 r i else z.2 r (Core.slot S i))

open scoped Classical in
private theorem core_balance {n : ℕ} {R : Type} (S : Finset (Fin n)) :
    Std.Balanced (fun z : (R → Fin n → Bool) × (R → Fin n → Bool) =>
      fun r i => if i ∈ S then z.1 r i else z.2 r (Core.slot S i)) := by
  let A := R → Fin n → Bool
  let l : A × A ≃ A × A :=
    ⟨fun z => (z.1, fun r i => z.2 r (Core.slot S i)),
     fun z => (z.1, fun r i => z.2 r ((Core.slot S).symm i)),
     by intro; simp, by intro; simp⟩
  let k := Function.Involutive.toPerm (α := A × A) (fun z =>
    (fun r i => if i ∈ S then z.1 r i else z.2 r i,
     fun r i => if i ∈ S then z.2 r i else z.1 r i)) (by
       intro; dsimp; ext r i <;> by_cases u : i ∈ S <;> simp [u])
  exact ⟨_,l.trans k,by intro; rfl⟩

open scoped Classical in
theorem pad_balanced (S : Mask) : Balanced (pad S) := by
  standardize; exact core_balance _

open scoped Classical in
/-- The internal permutation of worlds applying the permutation `g` of vertices and leaving the
other component fixed. -/
@[internal] def act (g : HPerm Vertex) : HPerm World :=
  ★(Equiv.prodCongr g (Equiv.refl _))

open scoped Classical in
theorem pad_reads (S : Mask) (x x' y : Vertex)
    (h : ∀ r i, i ∈ S → x r i = x' r i) :
    pad S (ipair x y) = pad S (ipair x' y) := by
  standardize with h; funext r i; dsimp; split <;> simp_all

open scoped Classical in
theorem pad_relabel {S T : Mask} (p : HPerm Col) (h : himage p S ⊆ T) :
    ∃ q : HPerm Col, ∀ z r i, i ∉ T \ himage p S →
      ren q (pad S z) r i = pad T (act (ren p) z) r i := by
  simp only [HFinset.mem_sdiff]
  unfold ren
  standardize with h
  obtain ⟨q,m,k⟩ := Core.relabel S T p h
  refine ⟨q.symm,fun z r i e => ?_⟩
  simp [Equiv.arrowCongr_apply]
  by_cases a : i ∈ T
  · obtain ⟨j,b,w⟩ := Finset.mem_map.mp (not_not.mp (fun c => e ⟨a,c⟩))
    change p j = i at w
    subst i
    simp [m j b,a,b]
  · simp [a,(k i a).1,(k i a).2]

open scoped Classical in
theorem pad_gate (S : Mask) (g : HPerm (Packet Col)) (h : Pure g S) :
    (∀ z, pad S (act (align g) z) = pad S z) ∨
    (∀ z, pad S (act (align g) z) = align g (pad S z)) := by
  unfold Pure Preserves at h
  standardize with h
  rcases h with ⟨p,q|q⟩
  · left; intro; funext r i; by_cases e : i ∈ S <;> simp [e,Equiv.arrowCongr_apply,q]
  right; intro z; funext r i
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Equiv.arrowCongr_apply,
      Equiv.refl_symm, CompTriple.comp_eq, Function.comp_apply, Prod.map_snd, id_eq]
  split
  · next a => exact (p _ _).mpr (by simp +contextual) _ a
  · next a => rw [q _ _ a]; simp [a]

end OAI.NumberTheory.RankCircuits.XTR.Kayak
