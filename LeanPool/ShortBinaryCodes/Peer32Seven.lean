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

public import LeanPool.ShortBinaryCodes.Peer32Metric
public import LeanPool.ShortBinaryCodes.Peer32Twin
public import LeanPool.ShortBinaryCodes.Peer32Colour
public import LeanPool.ShortBinaryCodes.Peer32CoreEdge

/-! Diameter seven and the intrinsic pairing by automorphism group. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Relation Group32

theorem coverage : Five := by
  intro E h e
  obtain ⟨U,V,X,Y,a,b,c,d,f⟩ := five_steps E h e
  exact Walk.five a b c d f

theorem no_second_fixed : Moved := small_stab

theorem diameter_bound (D E : Space 32) (h : Optimal D) (g : ReflTransGen Across D E) :
    ∃ n ≤ 7, Walk n D E := max_dist coverage D E h g

theorem opposite_vertex (D : Space 32) (d : Optimal D) :
    ∃! E : Space 32, Farthest D E := unique_far coverage D d

open scoped Classical in
theorem opposite_iff (D E : Space 32) (d : Optimal D) (e : Optimal E) :
    Farthest D E ↔ E ≠ D ∧ isometries D = isometries E :=
  antipode coverage no_second_fixed D E d e

open scoped Classical in
theorem pair_by_group (D : Space 32) (d : Optimal D) :
    ∃! E, Optimal E ∧ E ≠ D ∧ isometries D = isometries E :=
  group_pair coverage no_second_fixed D d

theorem opposite_across (D E : Space 32) (d : Optimal D) (g : Farthest D E) :
    Optimal E ∧ ¬ Equivalent D E :=
  ⟨(antipode_group coverage d g).1,opposite_type coverage d g⟩

theorem core_within (D E : Space 32) (h : Within D E) :
    Nat.card (Core D ∩ Core E : Set W) = 32 := by
  obtain ⟨i,j,s,g⟩ := adjacent_swap h.1 h.2
  exact core_swap_size h.1.1 s g

end
end LeanPool.ShortBinaryCodes.General.Peer32
