/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Packing

/-! # Embeddings of seats -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- Split morphism pair, for transferring all Scores. -/
structure Embed (a b : p.Seat) where
  /-- The arrow from `a.X` to `b.X`. -/
  f : a.X ⟶ₕ b.X
  /-- The retraction from `b.X` to `a.X`, a left inverse of `f`. -/
  r : b.X ⟶ₕ a.X
  forward : Moves a b f
  backward : Moves b a r
  back : r.comp f = Hom.id _

namespace Embed
variable {a b c : p.Seat}

theorem score (e : Embed a b) {v : Form p} (h : Score v) (U) :
    v b (e.f.image U) = v a U :=
  h.inject e.forward e.backward e.back U

/-- The composite of embeddings `e : a ↪ b` and `d : b ↪ c`. -/
def trans (e : Embed a b) (d : Embed b c) : Embed a c where
  f := d.f.comp e.f
  r := e.r.comp d.r
  forward := d.forward.comp e.forward
  backward := e.backward.comp d.backward
  back := by rw [Hom.comp_assoc,←Hom.comp_assoc d.r,d.back,Hom.id_comp,e.back]

/-- The identity embedding of the seat `a`. -/
def refl (a : p.Seat) : Embed a a where
  f := Hom.id _
  r := Hom.id _
  forward := .id a
  backward := .id a
  back := Hom.id_comp _

/-- The embedding of `a` into `a.pow I` as the factor at `i`. -/
def single (a : p.Seat) (i : I) : Embed a (a.pow I) where
  f := Hom.single (fun _ => a.X) i
  r := Hom.eval _ i
  forward := .single a i
  backward := .eval a i
  back := by ext; simp (disch := licit)

open Scale

theorem by_hcard (a : p.Seat) (h : hcard I ≤ hcard J) :
    Nonempty (Embed (a.pow I) (a.pow J)) := by
  have hI := z.G.small_hFinite I
  have hJ := z.G.small_hFinite J
  obtain ⟨g,hg⟩ : ∃ g : I ⟶ᵢ J, Function.Injective (fun i => g i) := by
    unfold Function.Injective
    standardize with h hI hJ
    let e := (Finite.equivFin I).toEmbedding.trans
        ((Fin.castLEEmb h).trans (Finite.equivFin J).symm.toEmbedding)
    exact ⟨e,e.injective⟩
  let F := MatZ.pick z.G (fun i => g i)
  refine ⟨⟨_,_,Moves.actZ a le_rfl F.transpose,Moves.actZ a le_rfl F,?_⟩⟩
  rw [← Hom.actZ_comp, ← Hom.actZ_id (le_refl z.G)]
  congr 1
  apply MatZ.eq_of_entries; intro i j
  refine (MatZ.pick_comp_entry ..).trans ?_
  refine (MatZ.pick_entry _ (by legal) _ _).trans ?_
  rw [MatZ.id_entry]
  split <;> split <;> first | rfl | grind [Function.Injective]

end Embed
end Job
end OAI.NumberTheory.EllipticRank.Flux
