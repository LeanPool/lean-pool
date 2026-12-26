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

public import LeanPool.ShortBinaryCodes.Proj32Spectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Transport the projected columns by coordinate permutations and normalize their order. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Proj32
open Finset

/-- Relabel the six coordinates on even characters (contravariantly)
and on columns modulo complement. -/
def pull (σ : Equiv.Perm (Fin 6)) (u : Vec) : Vec :=
  fun i => evenRow u (σ.symm i.castSucc)

/-- Pad by zero, permute the six entries and add the new last bit to the first five. -/
def push (σ : Equiv.Perm (Fin 6)) (x : Vec) : Vec :=
  fun i => pad x (σ i.castSucc) + pad x (σ 5)

theorem even_cast (u : Vec) (i : Fin 5) : evenRow u i.castSucc = u i := by
  simp [evenRow,i.isLt]

theorem even_last (u : Vec) : evenRow u (Fin.last 5) = ∑ i, u i := by
  simp [evenRow]

theorem pad_cast (x : Vec) (i : Fin 5) : pad x i.castSucc = x i := by simp [pad,i.isLt]

theorem pad_last (x : Vec) : pad x (Fin.last 5) = 0 := by simp [pad]

theorem pull_even (σ : Equiv.Perm (Fin 6)) (u : Vec) (i : Fin 6) :
    evenRow (pull σ u) i = evenRow u (σ.symm i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have all := Equiv.sum_comp σ.symm (evenRow u)
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (evenRow u)] at all
    have bit : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    simp only [even_cast, even_last, (bit _ _).mpr rfl] at all
    rw [even_last]
    exact (bit _ _).mp all
  · exact even_cast _ _

theorem pull_inj (σ : Equiv.Perm (Fin 6)) : Function.Injective (pull σ) := by
  intro u v h
  funext i
  have eq := congrArg (fun w => evenRow w (σ i.castSucc)) h
  simpa only [pull_even,Equiv.symm_apply_apply,even_cast] using eq

theorem pull_weight (σ : Equiv.Perm (Fin 6)) (u : Vec) :
    wt (evenRow (pull σ u)) = wt (evenRow u) := by
  have eq := Equiv.sum_comp σ.symm (fun i => if evenRow u i ≠ 0 then (1 : ℕ) else 0)
  unfold wt
  simpa only [pull_even,sum_boole,Nat.cast_id] using eq

theorem pull_zero (σ : Equiv.Perm (Fin 6)) : pull σ 0 = 0 := by
  funext i
  simp [pull,evenRow]

theorem edge_pull (σ : Equiv.Perm (Fin 6)) (i j : Fin 6) (ij : i ≠ j) :
    pull σ (edgeRow i j) = edgeRow (σ i) (σ j) := by
  funext k
  have bit : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  apply bit
  rw [← even_cast (pull σ (edgeRow i j)) k,← even_cast (edgeRow (σ i) (σ j)) k,
    pull_even,edge_zero _ _ ij,
    edge_zero _ _ (σ.injective.ne ij)]
  simp only [Equiv.symm_apply_eq]

theorem sum_pad (u x : Vec) : ∑ i, evenRow u i * pad x i = dot u x := by
  rw [Fin.sum_univ_castSucc]
  rw [pad_last,mul_zero,add_zero]
  simp only [even_cast,pad_cast,dot]

theorem dot_push (σ : Equiv.Perm (Fin 6)) (u x : Vec) :
    dot u (push σ x) = dot (pull σ u) x := by
  rw [← sum_pad (pull σ u) x, ← Equiv.sum_comp σ (fun i => evenRow (pull σ u) i * pad x i)]
  simp only [pull_even,Equiv.symm_apply_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [dot,push,mul_add,sum_add_distrib,even_cast,even_last,sum_mul]
  rfl

theorem push_add (σ : Equiv.Perm (Fin 6)) (x y : Vec) :
    push σ (x + y) = push σ x + push σ y := by
  have ap (i : Fin 6) : pad (x+y) i = pad x i + pad y i := by
    unfold pad
    split <;> simp
  funext i
  simp only [push, Pi.add_apply,ap]
  ac_rfl

theorem model_wave : ∀ u : Vec, wave model u = spectrum pentagon u := by decide +kernel

theorem model_inj : Function.Injective model := by
  unfold Function.Injective
  decide +kernel

theorem relabel (P : Finset Vec) (ps : P ⊆ W) (pc : P.card = 5)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ u, spectrum P (pull σ u) = spectrum pentagon u := by
  obtain ⟨σ,h01,h12,h23,h34,h40⟩ := cycle P ps pc pd
  have subset : pentagon.image (pull σ) ⊆ P := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    simp only [pentagon,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · rwa [edge_pull σ 0 1 (by decide)]
    · rwa [edge_pull σ 1 2 (by decide)]
    · rwa [edge_pull σ 2 3 (by decide)]
    · rwa [edge_pull σ 3 4 (by decide)]
    · rwa [edge_pull σ 4 0 (by decide)]
  have heq : pentagon.image (pull σ) = P := eq_of_subset_of_card_le subset (by
    rw [pc,card_image_of_injective _ (pull_inj σ),pentagon_card])
  refine ⟨σ,fun u => ?_⟩
  have hp : pull σ u ∈ P ↔ u ∈ pentagon := by
    rw [← heq]
    simp [mem_image,(pull_inj σ).eq_iff]
  have hw : pull σ u ∈ W ↔ u ∈ W := by rw [memW,memW,pull_weight]
  have hz : pull σ u = 0 ↔ u = 0 := by
    rw [← pull_zero σ,(pull_inj σ).eq_iff,pull_zero]
  simp only [spectrum, Hits, hp,hw,hz]

private theorem match_model (q : Fin 20 → Vec) (hq : ∀ u, wave q u = wave model u) :
    ∃ τ : Equiv.Perm (Fin 20), ∀ j, q (τ j) = model j := by
  have h (j : Fin 20) : ∃ k, q k = model j := by
    by_contra bad
    have h0 := at_missing q (model j) (fun k e => bad ⟨k,e.symm⟩)
    simp_rw [hq] at h0
    rw [at_point model model_inj] at h0
    contradiction
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j e
    apply model_inj
    rw [← hf, ← hf,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

/-- The two prescribed nontrivial character levels force one projection
up to relabeling the six positions, translating and ordering the columns. -/
theorem normalize (p : Fin 20 → Vec) (hi : Function.Injective p)
    (h2 : ∀ u : Vec, wt (evenRow u) = 2 → wt (fun k => dot u (p k)) = 10)
    (h4 : ∀ u : Vec, wt (evenRow u) = 4 →
      wt (fun k => dot u (p k)) = 8 ∨ wt (fun k => dot u (p k)) = 12) :
    ∃ (σ : Equiv.Perm (Fin 6)) (t : Vec) (τ : Equiv.Perm (Fin 20)),
      ∀ j i, pad (p (τ j)) (σ (Fin.castSucc i)) + pad (p (τ j)) (σ 5) + t i = model j i := by
  obtain ⟨t,P,ps,pc,pd,hw⟩ := get_spectrum p hi h2 h4
  obtain ⟨σ,hs⟩ := relabel P ps pc pd
  let q := fun j => push σ (p j + t)
  have hq (u : Vec) : wave q u = wave model u := by
    rw [model_wave,← hs, ← hw]
    simp only [q,wave,dot_push]
  obtain ⟨τ,ht⟩ := match_model q hq
  refine ⟨σ,push σ t,τ,fun j i => ?_⟩
  have h := ht j
  dsimp only [q] at h
  rw [push_add] at h
  exact congrFun h i

end LeanPool.ShortBinaryCodes.General.Proj32
