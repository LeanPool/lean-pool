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

public import LeanPool.ShortBinaryCodes.Peer32Walk

/-! Walks with exactly n edges between different permutation classes. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Relation

variable {D E V : Space 32} {n : ℕ}

/-- Vertex number zero through vertex number n are used. -/
def Walk (n : ℕ) (D E : Space 32) : Prop :=
  ∃ f : ℕ → Space 32, f 0 = D ∧ f n = E ∧ ∀ i < n, Across (f i) (f (i+1))

theorem Walk.nil (D : Space 32) : Walk 0 D D :=
  ⟨fun _ => D,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Walk.zero (h : Walk 0 D E) : D = E := by
  obtain ⟨_,a,b,_⟩ := h
  exact a.symm.trans b

theorem Walk.flip (h : Walk n D E) : Walk n E D := by
  obtain ⟨f,a,b,s⟩ := h
  refine ⟨fun i => f (n-i),b,by simpa using a,?_⟩
  intro i hi
  have w := (s (n-(i+1)) (by omega)).flip
  simpa only [show n-(i+1)+1 = n-i by omega] using w

theorem Walk.split (h : Walk (n + 1) D E) : ∃ U, Walk n D U ∧ Across U E := by
  obtain ⟨f,a,b,s⟩ := h
  refine ⟨f n,⟨f,a,rfl,fun i hi => s i (by omega)⟩,?_⟩
  rw [← b]
  exact s _ (by omega)

theorem Walk.start (h : Walk (n + 1) D E) : ∃ U, Across D U ∧ Walk n U E := by
  obtain ⟨U,w,g⟩ := h.flip.split
  exact ⟨U,g.flip,w.flip⟩

open scoped Classical in
theorem Walk.tail (h : Walk n D E) (s : Across E V) : Walk (n+1) D V := by
  obtain ⟨f,a,b,g⟩ := h
  refine ⟨fun i => if i = n+1 then V else f i,by simpa using a,by simp,?_⟩
  intro i hi
  dsimp only
  rw [ite_eq_right (by omega : i ≠ n+1)]
  by_cases eq : i = n
  · subst i
    simpa [b] using s
  · rw [ite_eq_right (by omega : i+1 ≠ n+1)]
    exact g i (by omega)

theorem Walk.head (h : Walk n D E) (s : Across V D) : Walk (n+1) V E :=
  (h.flip.tail s.flip).flip

theorem Walk.single (s : Across D E) : Walk 1 D E := (Walk.nil D).tail s

theorem Walk.map (h : Walk n D E) (p : P) : Walk n (acted D p) (acted E p) := by
  obtain ⟨f,a,b,s⟩ := h
  exact ⟨fun i => acted (f i) p,congrArg (acted · p) a,congrArg (acted · p) b,
    fun i hi => (s i hi).map p⟩

theorem Walk.reach (h : Walk n D E) : ReflTransGen Across D E := by
  induction n generalizing E with
  | zero => rw [h.zero]
  | succ n ih =>
    obtain ⟨U,w,s⟩ := h.split
    exact (ih w).tail s

theorem Walk.five {A B C F : Space 32} (s : Across D A) (t : Across A B)
    (u : Across B C) (v : Across C F) (w : Across F E) : Walk 5 D E :=
  ((((Walk.single s).tail t).tail u).tail v).tail w

end
end LeanPool.ShortBinaryCodes.General.Peer32
