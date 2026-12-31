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

/-!
Linear checks for intersections, including the two images of an edge under the opposite
pairing.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Finset
open scoped Classical in
/-- Linear map evaluating the parity checks on the listed six-tuples. -/
private def probeMap {m : ℕ} (probes : Fin m → Fin 6 → Fin 32) :
    W →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun w i := ∑ j : Fin 6, w (probes i j)
  map_add' := by
    intro u v
    funext i
    exact Finset.sum_add_distrib
  map_smul' := by
    intro c u
    funext i
    exact (Finset.mul_sum _ _ _).symm

open scoped Classical in
private theorem via_checks {m : ℕ} (r : Fin 11 → W) (E : Space 32) (d : Optimal E)
    (checks : W →ₗ[ZMod 2] (Fin m → ZMod 2)) (extraRow : Fin m → E)
    (rows_null : ∀ (j : Fin 11) (i : Fin m), checks (r j) i = 0)
    (diagonal : ∀ (j i : Fin m), checks (extraRow j).val i = if j = i then 1 else 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range r) ⊓ E : Space 32) ≤ 11 - m := by
  have annihilates : Submodule.span (ZMod 2) (Set.range r) ≤ LinearMap.ker checks := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (funext (rows_null j))
  let f := checks.comp E.subtype
  have onto : Function.Surjective f := by
    intro x
    refine ⟨∑ j, x j • extraRow j,?_⟩
    rw [map_sum]
    funext i
    have val (j : Fin m) : f (x j • extraRow j) i =
        x j * (if j = i then 1 else 0) := by
      rw [map_smul,Pi.smul_apply]
      exact congrArg (fun z => x j * z) (diagonal j i)
    simp only [Finset.sum_apply,val]
    simp
  have sub : Submodule.span (ZMod 2) (Set.range r) ⊓ E ≤ (LinearMap.ker f).map E.subtype := by
    intro y hy
    exact ⟨⟨y,hy.2⟩,show f ⟨y,hy.2⟩ = 0 from annihilates hy.1,rfl⟩
  have h := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at h
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Fintype.card_fin,d.2] at e
  have b : m + Module.finrank (ZMod 2) (LinearMap.ker f) = 11 := e
  exact h.trans_eq ((Nat.add_sub_cancel_left m _).symm.trans (congrArg (· - m) b))

/-- The first family of five parity checks. -/
private def probes : Fin 5 → Fin 6 → Fin 32 :=
  ![![0,2,9,13,18,20],
    ![0,1,10,15,24,28],
    ![0,1,6,15,22,30],
    ![0,1,16,18,20,23],
    ![0,1,18,21,24,30]]

/-- Transport the last five generator rows of the second parent. -/
private def extraRow (j : Fin 5) : acted D5 matchPerm :=
  ⟨pull matchPerm (rows5 ⟨j.val + 6,by omega⟩),
   (act D5 matchPerm _).mp (Submodule.subset_span ⟨⟨j.val + 6,by omega⟩,rfl⟩)⟩

theorem first_small : Module.finrank (ZMod 2) (D5 ⊓ acted D5 matchPerm : Space 32) ≤ 6 :=
  via_checks rows5 _ base_cross.2.1 (probeMap probes) extraRow
    (by decide +kernel) (by decide +kernel)

/-- Four parity checks for the other intersection. -/
private def otherProbes : Fin 4 → Fin 6 → Fin 32 :=
  ![![0,1,2,15,21,25],
    ![0,1,6,8,18,29],
    ![0,1,8,11,21,23],
    ![0,1,10,15,24,28]]

/-- Indices of the four generator rows tested against those parity checks. -/
private def positions : Fin 4 → Fin 11 := ![6,7,8,10]

/-- Transport the four selected generator rows from the first parent. -/
private def otherRow (j : Fin 4) : acted D3 matchPerm :=
  ⟨pull matchPerm (rows3 (positions j)),
   (act D3 matchPerm _).mp (Submodule.subset_span ⟨positions j,rfl⟩)⟩

theorem opposite_small :
    Module.finrank (ZMod 2) (D5 ⊓ acted D3 matchPerm : Space 32) ≤ 7 :=
  via_checks rows5 _ (opt3.transfer (same (act D3 matchPerm))) (probeMap otherProbes)
    otherRow (by decide +kernel) (by decide +kernel)

/-- Five checks in the standard chart. -/
private def standardProbes : Fin 5 → Fin 6 → Fin 32 :=
  ![![0,2,4,11,20,25],
    ![0,2,4,9,21,26],
    ![1,2,5,10,17,29],
    ![0,2,5,11,19,31],
    ![0,2,8,13,26,29]]

/-- The last five standard generator rows of the second parent. -/
private def standardRow (j : Fin 5) : D5 :=
  ⟨rows5 ⟨j.val + 6,by omega⟩,Submodule.subset_span ⟨⟨j.val + 6,by omega⟩,rfl⟩⟩

theorem standard_small : Module.finrank (ZMod 2) (D3 ⊓ D5 : Space 32) ≤ 6 :=
  via_checks rows3 _ opt5 (probeMap standardProbes) standardRow
    (by decide +kernel) (by decide +kernel)

/-- Five parity checks in the other orientation. -/
private def westProbes : Fin 5 → Fin 6 → Fin 32 :=
  ![![0,2,4,11,20,25],
    ![1,2,17,22,27,31],
    ![1,2,4,12,18,25],
    ![0,1,12,15,28,30],
    ![0,2,5,13,20,30]]

/-- Transport the last five generator rows from the first parent. -/
private def westRow (j : Fin 5) : acted D3 matchPerm :=
  ⟨pull matchPerm (rows3 ⟨j.val + 6,by omega⟩),
   (act D3 matchPerm _).mp (Submodule.subset_span ⟨⟨j.val + 6,by omega⟩,rfl⟩)⟩

theorem west_small : Module.finrank (ZMod 2) (D3 ⊓ acted D3 matchPerm : Space 32) ≤ 6 :=
  via_checks rows3 _ (opt3.transfer (same (act D3 matchPerm))) (probeMap westProbes)
    westRow (by decide +kernel) (by decide +kernel)

end
end LeanPool.ShortBinaryCodes.General.Peer32
