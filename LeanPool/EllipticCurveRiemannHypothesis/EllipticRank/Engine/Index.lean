/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum

/-! # Indexing finite sets by sequences -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

namespace FiniteEnum

section
variable {A : Type*} (s : Finset A)

/-- The indices `Fin s.card` of the finite set `s`. -/
abbrev Seq := Fin s.card
/-- The equivalence between `Fin s.card` and the elements of `s`. -/
def equiv : Seq s ≃ s := s.equivFin.symm
/-- The embedding of `Fin s.card` into `A` listing the elements of `s`. -/
def emb : Seq s ↪ A := ⟨fun i => equiv s i,Subtype.val_injective.comp (equiv s).injective⟩

theorem emb_mem (i) : emb s i ∈ s := (equiv s i).property
theorem hits {a} (h : a ∈ s) : ∃ i, emb s i = a :=
  ⟨(equiv s).symm ⟨a,h⟩, by simp [emb]⟩
end

variable {I : Obj} (s : HFinset I)

/-- The internal object of indices of `s`. -/
@[internal] def idx : Obj.{0} := ★(Seq s)
/-- The internal map from indices of `s` to elements, `i ↦ emb s i`. -/
@[internal] def atIdx : idx s ⟶ᵢ I := ★(fun i => emb s i)

instance : HFinite (idx s) := by standardize; infer_instance
instance (G : Scale) [G.Light s] : G.Small (idx s) := by
  have e : hcard (idx s) = HFinset.card s := by standardize; simp [Seq]
  exact .of_mod (e.symm ▸ G.light_mod s)

theorem inj : Function.Injective (atIdx s) := by
  intro i j; standardize; exact fun h => (emb s).injective h

theorem mem (i) : atIdx s i ∈ s := by standardize; exact emb_mem ..

theorem cover {a} (h : a ∈ s) : ∃ i, atIdx s i = a := by standardize with h; exact hits s h

end FiniteEnum
end OAI.NumberTheory.EllipticRank.Engine
