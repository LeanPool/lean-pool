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

public import LeanPool.ShortBinaryCodes.Peer32Path
public import LeanPool.ShortBinaryCodes.Peer32Across
public import LeanPool.ShortBinaryCodes.Peer32First

/-! The two standard parents require at least seven changes of type. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Group32

variable {C D E : Space 32} {n : ℕ}

open scoped Classical in
theorem small_neighbour (h : Across D3 E) :
    Module.finrank (ZMod 2) (D5 ⊓ E : Space 32) ≤ 6 := by
  obtain ⟨p,eq,m⟩ := shared_parent h.1 (.refl _) (bridge_35 (.refl _) h)
  have a : p ∈ isometries D3 := eq
  rw [common_group card3 card5] at a
  have b : Carries (acted D5 matchPerm) E p := by
    have z := (act D5 matchPerm).symm.trans m
    simpa using z
  have e := (same (meet_move (show Carries D5 D5 p from a) b)).finrank
  exact e ▸ first_small

/-- Along a hyperplane edge, intersection with any fixed code can increase
by at most one dimension. -/
theorem rank_step (C : Space 32) (s : Adj D E) :
    Module.finrank (ZMod 2) (C ⊓ E : Space 32) ≤
    Module.finrank (ZMod 2) (C ⊓ D : Space 32) + 1 := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ E) (D ⊓ E)
  have u := Submodule.finrank_mono
    (show (C ⊓ E) ⊔ (D ⊓ E) ≤ E from sup_le inf_le_right inf_le_right)
  have v := Submodule.finrank_mono
    (show (C ⊓ E) ⊓ (D ⊓ E) ≤ C ⊓ D from
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  rw [s.2.1.2] at u
  rw [s.2.2.2] at e
  omega

theorem rank_walk (C : Space 32) (h : Walk n D E) :
    Module.finrank (ZMod 2) (C ⊓ E : Space 32) ≤
    Module.finrank (ZMod 2) (C ⊓ D : Space 32) + n := by
  induction n generalizing E with
  | zero => rw [h.zero,Nat.add_zero]
  | succ n ih =>
    obtain ⟨U,w,s⟩ := h.split
    exact (rank_step C s.1).trans (Nat.add_le_add_right (ih w) 1)

theorem parity (h : Walk n D3 E) :
    (n % 2 = 0 ∧ Equivalent E D3) ∨ (n % 2 = 1 ∧ Equivalent E D5) := by
  induction n generalizing E with
  | zero => exact .inl ⟨rfl,by rw [h.zero]; exact .refl _⟩
  | succ n ih =>
    obtain ⟨U,w,s⟩ := h.split
    rcases ih w with ⟨k,x⟩|⟨k,x⟩
    · exact .inr ⟨by omega,bridge_35 x s⟩
    · exact .inl ⟨by omega,bridge_53 x s⟩

theorem separation (h : Walk n D3 D5) : 7 ≤ n := by
  have odd : n % 2 = 1 := (parity h).resolve_left
    (fun k => inequivalent k.2.symm) |>.1
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨U,s,w⟩ := h.start
    have a := rank_walk D5 w
    rw [inf_idem,opt5.2] at a
    have b := small_neighbour s
    omega

end
end LeanPool.ShortBinaryCodes.General.Peer32
