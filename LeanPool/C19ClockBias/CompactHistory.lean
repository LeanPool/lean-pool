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
def newsupportBox : Finset Site := Dent.Dynamic.enclosure 40
/-- Restrict material profiles to the box and start with flat axial data. -/
def newstart (a : Col) : Slice :=
  ⟨fun i => if inside 40 i then ⟨line a.u i, line a.v i⟩ else 0, fun _ => 0⟩
/-- Scaled evolution from the first two certified rows. -/
def series (n : ℕ) (t : ℝ) := solution (newstart (dataAt 0)) (newstart (dataAt 1)) t n
/-- Native layers recovered from the scaled evolution. -/
def track (t : ℝ) (n : ℕ) := encode t (series n t)

theorem newupdate (t n) : track t (n + 2) = step h (track t n) (track t (n + 1)) := by
  simp only [track, series, solution, commute]

theorem newbaseline (t) (i : Site) : (track t 0).c i = 19 ∧ (track t 1).c i = 19 := by
  simp [track, series, solution, newstart, encode, radius]

theorem newoutside (t) {i : Site} (hi : i ∉ newsupportBox) :
    (track t 0).p i = 0 ∧ (track t 1).p i = 0 := by
  rw [newsupportBox, Dent.Dynamic.mem_box] at hi
  simp [track, series, solution, newstart, encode, hi]

theorem newbegins {a : Col} (n : ℕ) (e : ∀ j k, a.f j k = 0) : holds (newstart a) n 40 a := by
  intro i hi
  simp [newstart, hi, pairs, e]

theorem newcertify {n r x y z} (c : certificate n x y z)
    (u : holds (series n 0) n r x) (v : holds (series (n + 1) 0) (n + 1) (r + 1) y) :
    holds (series (n + 2) 0) (n + 2) r z := by
  have b := lift u v c.1 c.2.1 c.2.2
  simpa only [series, solution] using b

/-- The first two layers share the support box. Each subsequent step
uses one more shell, so the certified interior shrinks by one. -/
theorem certifiedHistory (n : ℕ) (hn : n ≤ 37) :
    holds (series n 0) n (min 40 (41 - n)) (dataAt n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show min 40 (41 - 0 : ℕ) = 40 by decide]
    simpa only [series, solution] using
      (newbegins (a := dataAt 0) 0 (by decide +kernel))
  | one =>
    rw [show min 40 (41 - 1 : ℕ) = 40 by decide]
    simpa only [series, solution] using
      (newbegins (a := dataAt 1) 1 (by decide +kernel))
  | more n prev curr =>
    apply newcertify (checkedSteps ⟨n, by omega⟩)
    · exact less (prev (by omega)) (by omega)
    · exact less (curr (by omega)) (by omega)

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
    (series 36 0).p i = 0 ∧ (series 37 0).p i = 0 :=
  ⟨silent hi (certifiedHistory 36 (by decide)) (by decide) (by decide +kernel),
   silent hi (certifiedHistory 37 (by decide)) (by decide) (by decide +kernel)⟩

end Dent.Transient
