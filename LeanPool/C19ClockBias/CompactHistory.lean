/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.LaunchRows

/-! # A free finite launch and its shrinking certificate region -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

theorem less {s n r w m} (h : holds s n r w) (e : m ≤ r) :
    holds s n m w := fun i hi => h i (inc hi e)

/-- Finite support box for the two initial layers. -/
def newsupportBox : Finset Site := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-40 : ℤ) 40)
/-- Restrict material profiles to the box and start with flat axial data. -/
def newstart (a : Col) : Slice :=
  ⟨fun i => if inside 40 i then ⟨line a.u i, line a.v i⟩ else 0, fun _ => 0⟩
/-- Scaled evolution from the first two certified rows. -/
def series (n : ℕ) (t : ℝ) := solution (newstart w0) (newstart w1) t n
/-- Native layers recovered from the scaled evolution. -/
def track (t : ℝ) (n : ℕ) := encode t (series n t)

theorem newupdate (t n) : track t (n + 2) = step h (track t n) (track t (n + 1)) := by
  simp only [track, series, solution, commute]

theorem newbaseline (t) (i : Site) : (track t 0).c i = 19 ∧ (track t 1).c i = 19 := by
  simp [track, series, solution, newstart, encode, radius]

theorem newoutside (t) {i : Site} (hi : i ∉ newsupportBox) :
    (track t 0).p i = 0 ∧ (track t 1).p i = 0 := by
  have e : ¬ inside 40 i := by
    intro h
    apply hi
    simp only [newsupportBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a
    simpa using abs_le.mp (h a)
  simp [track, series, solution, newstart, encode, e]

theorem newbegins {a : Col} (n : ℕ) (e : ∀ j k, a.f j k = 0) : holds (newstart a) n 40 a := by
  intro i hi
  simp [newstart, hi, pairs, e]

theorem newcertify {n r x y z} (c : certificate n x y z)
    (u : holds (series n 0) n r x) (v : holds (series (n + 1) 0) (n + 1) (r + 1) y) :
    holds (series (n + 2) 0) (n + 2) r z := by
  have b := lift u v c.1 c.2.1 c.2.2
  simpa only [series, solution] using b

theorem c0 : holds (series 0 0) 0 40 w0 := by
  simpa only [series, solution] using (newbegins (a := w0) 0 (by decide))
theorem c1 : holds (series 1 0) 1 40 w1 := by
  simpa only [series, solution] using (newbegins (a := w1) 1 (by decide))
theorem c2 : holds (series 2 0) 2 39 w2 :=
  newcertify row2 (less c0 (by decide)) c1
theorem c3 : holds (series 3 0) 3 38 w3 :=
  newcertify row3 (less c1 (by decide)) c2
theorem c4 : holds (series 4 0) 4 37 w4 :=
  newcertify row4 (less c2 (by decide)) c3
theorem c5 : holds (series 5 0) 5 36 w5 :=
  newcertify row5 (less c3 (by decide)) c4
theorem c6 : holds (series 6 0) 6 35 w6 :=
  newcertify row6 (less c4 (by decide)) c5
theorem c7 : holds (series 7 0) 7 34 w7 :=
  newcertify row7 (less c5 (by decide)) c6
theorem c8 : holds (series 8 0) 8 33 w8 :=
  newcertify row8 (less c6 (by decide)) c7
theorem c9 : holds (series 9 0) 9 32 w9 :=
  newcertify row9 (less c7 (by decide)) c8
theorem c10 : holds (series 10 0) 10 31 w10 :=
  newcertify row10 (less c8 (by decide)) c9
theorem c11 : holds (series 11 0) 11 30 w11 :=
  newcertify row11 (less c9 (by decide)) c10
theorem c12 : holds (series 12 0) 12 29 w12 :=
  newcertify row12 (less c10 (by decide)) c11
theorem c13 : holds (series 13 0) 13 28 w13 :=
  newcertify row13 (less c11 (by decide)) c12
theorem c14 : holds (series 14 0) 14 27 w14 :=
  newcertify row14 (less c12 (by decide)) c13
theorem c15 : holds (series 15 0) 15 26 w15 :=
  newcertify row15 (less c13 (by decide)) c14
theorem c16 : holds (series 16 0) 16 25 w16 :=
  newcertify row16 (less c14 (by decide)) c15
theorem c17 : holds (series 17 0) 17 24 w17 :=
  newcertify row17 (less c15 (by decide)) c16
theorem c18 : holds (series 18 0) 18 23 w18 :=
  newcertify row18 (less c16 (by decide)) c17
theorem c19 : holds (series 19 0) 19 22 w19 :=
  newcertify row19 (less c17 (by decide)) c18
theorem c20 : holds (series 20 0) 20 21 w20 :=
  newcertify row20 (less c18 (by decide)) c19
theorem c21 : holds (series 21 0) 21 20 w21 :=
  newcertify row21 (less c19 (by decide)) c20
theorem c22 : holds (series 22 0) 22 19 w22 :=
  newcertify row22 (less c20 (by decide)) c21
theorem c23 : holds (series 23 0) 23 18 w23 :=
  newcertify row23 (less c21 (by decide)) c22
theorem c24 : holds (series 24 0) 24 17 w24 :=
  newcertify row24 (less c22 (by decide)) c23
theorem c25 : holds (series 25 0) 25 16 w25 :=
  newcertify row25 (less c23 (by decide)) c24
theorem c26 : holds (series 26 0) 26 15 w26 :=
  newcertify row26 (less c24 (by decide)) c25
theorem c27 : holds (series 27 0) 27 14 w27 :=
  newcertify row27 (less c25 (by decide)) c26
theorem c28 : holds (series 28 0) 28 13 w28 :=
  newcertify row28 (less c26 (by decide)) c27
theorem c29 : holds (series 29 0) 29 12 w29 :=
  newcertify row29 (less c27 (by decide)) c28
theorem c30 : holds (series 30 0) 30 11 w30 :=
  newcertify row30 (less c28 (by decide)) c29
theorem c31 : holds (series 31 0) 31 10 w31 :=
  newcertify row31 (less c29 (by decide)) c30
theorem c32 : holds (series 32 0) 32 9 w32 :=
  newcertify row32 (less c30 (by decide)) c31
theorem c33 : holds (series 33 0) 33 8 w33 :=
  newcertify row33 (less c31 (by decide)) c32
theorem c34 : holds (series 34 0) 34 7 w34 :=
  newcertify row34 (less c32 (by decide)) c33
theorem c35 : holds (series 35 0) 35 6 w35 :=
  newcertify row35 (less c33 (by decide)) c34
theorem c36 : holds (series 36 0) 36 5 w36 :=
  newcertify row36 (less c34 (by decide)) c35
theorem c37 : holds (series 37 0) 37 4 w37 :=
  newcertify row37 (less c35 (by decide)) c36

theorem limit_idx {i : Site} (hi : inside 1 i) (a) : (idx i a).val ≤ 1 := by
  have hx := abs_le.mp (hi a)
  have e : i a = -1 ∨ i a = 0 ∨ i a = 1 := by omega
  rcases e with e|e|e <;> norm_num [idx, fold8, e]

theorem silent {i : Site} (hi : inside 1 i) {n r : ℕ} {a : Col}
    (w : holds (series n 0) n r a) (le : 1 ≤ r)
    (e : ∀ j : K, j.val ≤ 1 → a.u j = 0 ∧ a.v j = 0) : (series n 0).p i = 0 := by
  obtain ⟨x, y, _⟩ := w i (inc hi le)
  have b (k) := e _ (limit_idx hi k)
  apply Complex.ext <;> simp [x, y, line, (b _).1, (b _).2]

theorem quietLayers {i : Site} (hi : inside 1 i) :
    (series 34 0).p i = 0 ∧ (series 35 0).p i = 0 ∧
    (series 36 0).p i = 0 ∧ (series 37 0).p i = 0 :=
  ⟨silent hi c34 (by decide) (by decide), silent hi c35 (by decide) (by decide),
   silent hi c36 (by decide) (by decide), silent hi c37 (by decide) (by decide)⟩

end Dent.Transient
