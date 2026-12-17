/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Noether

/-! # Conservative routing of reciprocal bond currents to coordinate faces -/

@[expose] public section
namespace LeanGauge.Matter
open LeanDirac
noncomputable section
variable {S E : Type}

variable [AddCommGroup S]

/-- A unit positive step crossing the face at base x. -/
def faceUnit (x : S) (i j : Fin 3) (y : S) := if j = i then point y x else 0

private theorem unit_div (e : Face.Steps S) (x y : S) (i : Fin 3) :
    Face.divergence e (faceUnit x i) y = point y x - point y (x + e i) := by
  classical
  simp [Face.divergence, Face.minus, faceUnit, Finset.sum_sub_distrib, point,
    eq_sub_iff_add_eq]

/-- A signed step, possibly zero. -/
def reach (e : Face.Steps S) (x : S) (i : Fin 3) (m : ℤ) :=
  if m = 0 then x else if m = 1 then x + e i else x - e i

/-- Signed face contributions of one coordinate segment. -/
def leg (e : Face.Steps S) (x : S) (i : Fin 3) (m : ℤ) : Fin 3 → S → ℝ :=
  if m = 0 then 0 else if m = 1 then faceUnit x i else -faceUnit (x - e i) i

theorem leg_div (e : Face.Steps S) (x y : S) (i : Fin 3) (m : ℤ) :
    Face.divergence e (leg e x i m) y = point y x - point y (reach e x i m) := by
  unfold leg reach
  split
  · simp [Face.divergence, Face.minus]
  · split
    · exact unit_div _ _ _ _
    · have neg (v : Fin 3 → S → ℝ) : Face.divergence e (-v) y = -Face.divergence e v y := by
        simp [Face.divergence, Face.minus, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [neg, unit_div, sub_add_cancel, neg_sub]

/-- Travel in axis order. C19 edges have one or two nonzero steps. -/
def route (e : Face.Steps S) (b : C19Edge S) : Fin 3 → S → ℝ :=
  let x := b.1
  let y := reach e x 0 (c19Coord 0 b.2)
  let z := reach e y 1 (c19Coord 1 b.2)
  leg e x 0 (c19Coord 0 b.2) + leg e y 1 (c19Coord 1 b.2) + leg e z 2 (c19Coord 2 b.2)

/-- Endpoint after the three coordinate segments. -/
def endpoint (e : Face.Steps S) (b : C19Edge S) :=
  reach e (reach e (reach e b.1 0 (c19Coord 0 b.2)) 1 (c19Coord 1 b.2)) 2 (c19Coord 2 b.2)

theorem route_div (e : Face.Steps S) (b : C19Edge S) (x : S) :
    Face.divergence e (route e b) x = point x b.1 - point x (endpoint e b) := by
  have add (u v : Fin 3 → S → ℝ) : Face.divergence e (u + v) x =
      Face.divergence e u x + Face.divergence e v x := by
    simp only [Face.divergence, Face.minus, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [route, endpoint, add, leg_div]
  ring

/-- Positive coordinate directions on the periodic lattice. -/
def axes (L : ℕ) : Face.Steps (PeriodicCubicSite L) := fun i j => if j = i then 1 else 0

theorem periodic_route (L : ℕ) (b : C19Edge (PeriodicCubicSite L)) :
    endpoint (axes L) b = (c19Bond (periodicC19Geometry L) b).target := by
  have step (x : PeriodicCubicSite L) (i j : Fin 3) (n : C19Neighbor) :
      reach (axes L) x i (c19Coord i n) j =
        x j + if j = i then (c19Coord i n : ZMod L) else 0 := by
    have cases3 : c19Coord i n = 0 ∨ c19Coord i n = 1 ∨ c19Coord i n = -1 := by
      fin_cases i <;> fin_cases n <;> decide
    rcases cases3 with h|h|h <;> by_cases a : j = i <;>
      simp [reach, axes, h, a, sub_eq_add_neg]
  funext j
  simp only [endpoint, step, c19Bond, periodicC19Geometry, periodicC19Neighbor]
  fin_cases j <;> simp

variable [Fintype S]

/-- Sum all oriented contributions with their actual weights. -/
def routed (e : Face.Steps S) (G : C19Lattice S) (s : State S) (j : Fin 3) (x : S) :=
  ∑ b, route e b j x * flux s (c19Bond G b)

theorem routed_div (e : Face.Steps S) (G : C19Lattice S) (s : State S)
    (geom : ∀ b, endpoint e b = (c19Bond G b).target) (x : S) :
    Face.divergence e (routed e G s) x = outward s (c19Bond G) x := by
  simp only [Face.divergence, Face.minus, routed, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul]
  exact congrArg (fun z => z * flux s (c19Bond G b)) ((route_div e b x).trans
    (by rw [geom]; rfl))

/-- How a mismatch of charges evolves, independent of any transverse ambiguity in routing. -/
theorem mismatch (e : Face.Steps S) (G : C19Lattice S)
    (geom : ∀ b, endpoint e b = (c19Bond G b).target)
    (h q : ℝ) (hh : h ≠ 0) (p s t : State S) (step : t = advance h (c19Bond G) p s) (x : S) :
    ((Face.charge e h s t x - q * charge h s t x) -
      (Face.charge e h p s x - q * charge h p s x)) / h =
      q * Face.divergence e (routed e G s) x - Face.divergence e (Face.current e G s) x := by
  rw [routed_div e G s geom]
  linear_combination Face.continuity e G h hh p s t step x -
    q * continuity h hh p s t (c19Bond G) step x

end
end LeanGauge.Matter
