/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32MetricTable
public import LeanPool.ShortBinaryCodes.Peer32Size

/-! Every opposite parent except the one with common parameter has a five-edge path. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

open scoped Classical in
theorem covered (E : Space 32) (e : Peer32.orbit D5 E) (v : E ≠ D5) :
    ∃ r : Witness, ∃ a i, r.reach a i = E := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  obtain ⟨S,sm,vis⟩ := part0_425
  have miss : D5 ∉ S := by
    intro x
    obtain ⟨r,_,_,a,i,k⟩ := vis _ x
    exact r.nontrivial a i k
  let U := insert D5 S
  have all (x : U) : Peer32.orbit D5 x.val := by
    rcases Finset.mem_insert.mp x.property with h|h
    · rw [h]
      exact Peer32.orbit.of_id _
    obtain ⟨r,_,_,a,i,k⟩ := vis _ h
    rw [← k]
    exact r.label a i
  let f : U → {D : Space 32 // Peer32.orbit D5 D} := fun x => ⟨x.val,all x⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun D : {D : Space 32 // Peer32.orbit D5 D} => D.val) h)
  have mass : Nat.card {D : Space 32 // Peer32.orbit D5 D} ≤ Nat.card U := by
    rw [orbit_count (A:=D5) (.inr rfl),Nat.card_eq_fintype_card,Fintype.card_coe]
    dsimp [U]
    rw [Finset.card_insert_of_notMem miss,sm]
  obtain ⟨x,hx⟩ := (inj.bijective_of_nat_card_le mass).2 ⟨E,e⟩
  have q : x.val = E := congrArg Subtype.val hx
  have y : E ∈ U := q ▸ x.property
  obtain ⟨r,_,_,h⟩ := vis E ((Finset.mem_insert.mp y).resolve_left v)
  exact ⟨r,h⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric

namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32

theorem five_steps (E : Space 32) (h : Peer32.orbit D5 E) (e : E ≠ D5) :
    ∃ U V W X : Space 32, Across D3 U ∧ Across U V ∧ Across V W ∧ Across W X ∧ Across X E := by
  obtain ⟨r,a,i,rfl⟩ := Metric.covered E h e
  exact r.visit a i

theorem rotate_moves (E : Space 32) (h : Peer32.orbit D5 E) (e : E ≠ D5) :
    R ∉ isometries E := by
  obtain ⟨r,a,i,rfl⟩ := Metric.covered E h e
  exact r.move_R a i

theorem small_stab (E : Space 32) (h : Peer32.orbit D5 E) (e : E ≠ D5) :
    ¬ isometries D3 ≤ isometries E :=
  fun i => rotate_moves E h e (i stable3)

end LeanPool.ShortBinaryCodes.General.Peer32
