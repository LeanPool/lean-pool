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

public import LeanPool.ShortBinaryCodes.Peer32Poles
public import LeanPool.ShortBinaryCodes.Peer32Separation

/-! A single distance certificate suffices for all labelled components. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Relation Group32
variable {A B D E U V : Space 32} {p : P}

private theorem pole_reach (s : Standard D) : ReflTransGen Across D3 D := by
  rcases s with rfl|rfl
  · exact .refl
  · exact reach_five

/-- A walk of length seven together with minimality of its length. -/
def Farthest (D E : Space 32) : Prop :=
  Walk 7 D E ∧ ∀ n, Walk n D E → 7 ≤ n

theorem Walk.transport {n : ℕ} (a : Carries D U p) (b : Carries E V p) :
    Walk n D E ↔ Walk n U V := by
  constructor
  · intro h
    have x := h.map p
    rwa [fixed a,fixed b] at x
  · intro h
    have x := h.map p⁻¹
    rwa [fixed a.symm,fixed b.symm] at x

theorem far_move (a : Carries D U p) (b : Carries E V p) :
    Farthest D E ↔ Farthest U V :=
  and_congr (Walk.transport a b)
    (forall_congr' (fun _ => imp_congr (Walk.transport a b) Iff.rfl))

open scoped Classical in
theorem far_std (h : Five) (s : Poles A B) (E : Space 32) :
    Farthest A E ↔ E = B := by
  constructor
  · intro g
    have r := (pole_reach s.std).trans g.1.reach
    by_contra ne
    obtain ⟨n,hn,w⟩ := other_close h s (component_base.mp r) ne
    have := g.2 _ w
    omega
  · rintro rfl
    refine ⟨poles_seven h s,fun n w => ?_⟩
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact separation w
    · exact separation w.flip

theorem paired (d : Optimal D) : ∃ p : P, ∃ B : Space 32, Poles (acted D p) B := by
  rcases d.cases with ⟨p,hp⟩|⟨p,hp⟩
  · exact ⟨p,D5,.inl ⟨fixed (show Carries D D3 p from hp),rfl⟩⟩
  · exact ⟨p,D3,.inr ⟨fixed (show Carries D D5 p from hp),rfl⟩⟩

open scoped Classical in
theorem max_dist (h : Five) (D E : Space 32) (d : Optimal D)
    (r : ReflTransGen Across D E) : ∃ n ≤ 7, Walk n D E := by
  obtain ⟨p,V,s⟩ := paired d
  have a := component_base.mp ((pole_reach s.std).trans (reach_move r p))
  by_cases eq : acted E p = V
  · exact ⟨7,le_rfl,((far_move (act D p) (act E p)).mpr
      ((far_std h s _).mpr eq)).1⟩
  obtain ⟨k,hk,w⟩ := other_close h s a eq
  exact ⟨k,by omega,(Walk.transport (act D p) (act E p)).mpr w⟩

theorem unique_far (h : Five) (D : Space 32) (d : Optimal D) :
    ∃! E : Space 32, Farthest D E := by
  obtain ⟨p,V,s⟩ := paired d
  have t : Carries (acted V p⁻¹) V p := by
    simpa using (act V p⁻¹).symm
  refine ⟨acted V p⁻¹,(far_move (act D p) t).mpr ((far_std h s V).mpr rfl),?_⟩
  intro E g
  have v := (far_std h s _).mp ((far_move (act D p) (act E p)).mp g)
  exact perm_inj p (v.trans (fixed t).symm)

open scoped Classical in
theorem antipode_group (h : Five) (d : Optimal D) (g : Farthest D E) :
    Optimal E ∧ E ≠ D ∧ isometries D = isometries E := by
  obtain ⟨p,V,s⟩ := paired d
  have v := (far_std h s _).mp ((far_move (act D p) (act E p)).mp g)
  have t : Carries E V p := by
    have a := act E p
    rw [v] at a
    exact a
  have a := act D p
  refine ⟨s.flip.opt.transfer (same t).symm,?_,?_⟩
  · intro m
    exact s.distinct (m ▸ v)
  · apply le_antisymm
    · intro q hq
      have x : p⁻¹*q*p ∈ isometries (acted D p) :=
        (a.symm.trans (show Carries D D q from hq)).trans a
      rw [s.groups] at x
      have z := (t.trans (show Carries V V _ from x)).trans t.symm
      change Carries E E q
      simpa [mul_assoc] using z
    · intro q hq
      have x : p⁻¹*q*p ∈ isometries V :=
        (t.symm.trans (show Carries E E q from hq)).trans t
      rw [← s.groups] at x
      have z := (a.trans (show Carries _ _ _ from x)).trans a.symm
      change Carries D D q
      simpa [mul_assoc] using z

end
end LeanPool.ShortBinaryCodes.General.Peer32
