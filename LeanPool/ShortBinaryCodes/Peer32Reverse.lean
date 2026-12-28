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

public import LeanPool.ShortBinaryCodes.Peer32Seven
public import LeanPool.ShortBinaryCodes.Peer32Corners

/-! Intersections at maximum distance and the effect of the opposite map on edges. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Group32
variable {D E U V : Space 32}

open scoped Classical in
theorem meet_far (d : Optimal D) (g : Farthest D E) :
    ((D ⊓ E : Space 32) : Set W) = Core D := by
  obtain ⟨p,V,s⟩ := paired d
  have e := (far_std coverage s _).mp ((far_move (act D p) (act E p)).mp g)
  have k : ((acted D p ⊓ V : Space 32) : Set W) = Core (acted D p) := by
    rw [core_base s.std]
    rcases s with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,standard_meet]
    · rw [a,b,inf_comm,standard_meet]
  ext w
  change w ∈ (D ⊓ E : Space 32) ↔ _
  rw [meet_move (act D p) (act E p) w,core_move (act D p) w,e]
  exact Set.ext_iff.mp k _

theorem corner_distance :
    Walk 5 D5 (acted D3 matchPerm) ∧
    ∀ n, Walk n D5 (acted D3 matchPerm) → 5 ≤ n := by
  constructor
  · refine opposite_five coverage (.inr ⟨rfl,rfl⟩) ⟨matchPerm,match_mem,act _ _⟩ ?_
    intro eq
    have k := opposite_exact
    rw [eq,inf_comm] at k
    exact (by have := standard_small; omega)
  · intro n w
    have a := rank_walk D5 w.flip
    rw [inf_idem,opt5.2,opposite_exact] at a
    have b := w.flip.map matchPerm⁻¹
    rw [← acted_mul,mul_inv_cancel,acted_id] at b
    have odd : n % 2 = 1 := ((parity b).resolve_left
      (fun x => inequivalent (x.2.symm.trans (same (act _ _)).symm))).1
    omega

private theorem reverse_aligned (h : Across D E) (a : Equivalent D D3)
    (u : Farthest D U) (v : Farthest E V) :
    Module.finrank (ZMod 2) (U ⊓ V : Space 32) = 7 ∧
    Walk 5 U V ∧ ∀ n, Walk n U V → 5 ≤ n := by
  obtain ⟨p,d,e⟩ := shared_parent h.1 a (bridge_35 a h)
  have s : Poles D3 D5 := .inl ⟨rfl,rfl⟩
  have h1 : Farthest D3 D5 := (far_std coverage s _).mpr rfl
  have h2 : Farthest D5 D3 := (far_std coverage s.flip _).mpr rfl
  have i := (opposite_vertex D h.1.1).unique u ((far_move d (act _ p)).mp h1)
  have j := (opposite_vertex E h.1.2.1).unique v
    ((far_move e (act _ (matchPerm*p))).mp h2)
  rw [i,j,acted_mul]
  exact ⟨(same (meet_move (act D5 p) (act (acted D3 matchPerm) p))).finrank.symm.trans
      opposite_exact,
    corner_distance.1.map p,fun n w => corner_distance.2 n
      ((Walk.transport (act _ _) (act _ _)).mpr w)⟩

/-- Reversing both ends of an edge to their unique opposite vertices
changes distance from one to five. It does not induce a graph automorphism. -/
theorem reverse_edge (h : Across D E) (u : Farthest D U) (v : Farthest E V) :
    Module.finrank (ZMod 2) (U ⊓ V : Space 32) = 7 ∧
    Walk 5 U V ∧ ∀ n, Walk n U V → 5 ≤ n := by
  rcases h.1.1.cases with a|a
  · exact reverse_aligned h a u v
  obtain ⟨k,w,t⟩ := reverse_aligned h.flip (bridge_53 a h) v u
  exact ⟨by rwa [inf_comm],w.flip,fun n g => t n g.flip⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32
