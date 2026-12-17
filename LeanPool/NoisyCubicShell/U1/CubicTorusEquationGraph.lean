/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallTorusLift
public import LeanPool.NoisyCubicShell.U1.CubicSyndromeComponents
public import LeanPool.NoisyCubicShell.U1.CubicTorusRealizableDeletion

/-! # Cubic Torus Equation Graph -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

/-- Map a reflected typed lattice site to its corresponding reflected torus site. -/
def projectTypedCheck (N : ℕ) (p : TypedCheckSite) : TypedTorusCheck N :=
  (p.1, torusProject N p.2)

/-- The same six typed incidences on actual torus coordinates. -/
def torusIncidentChecks (N : ℕ) (p : TorusSite N) : List (TypedTorusCheck N) :=
  [(false, p), (false, p - torusProject N (1, 1, 0)), (false, p - torusProject N (0, 0, 1)),
    (true, p), (true, p - torusProject N (1, 0, 0)), (true, p - torusProject N (0, 1, 0))]

theorem torusIncidentChecks_project (N : ℕ) (p : Site) :
    (incidentChecks p).map (projectTypedCheck N) = torusIncidentChecks N (torusProject N p) :=
  by simp [incidentChecks, projectTypedCheck, torusIncidentChecks, map_sub]

theorem incidentChecks_coordinate_bounds (p : Site) (a : TypedCheckSite)
    (ha : a ∈ incidentChecks p) (i : CubicPrime) :
    axisCoordinate i p - 1 ≤ axisCoordinate i a.2 ∧
      axisCoordinate i a.2 ≤ axisCoordinate i p :=
  by
  simp only [incidentChecks, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> cases i <;>
    simp [axisCoordinate, Prod.fst_sub, Prod.snd_sub]

/-- Every incidence edge in the actual graph is a short signed torus step, even
at the periodic seam; the step itself is taken in the unwrapped lattice. -/
theorem torusIncidentChecks_short_edge (N : ℕ) (p : TorusSite N) (a b : TypedTorusCheck N)
    (ha : a ∈ torusIncidentChecks N p) (hb : b ∈ torusIncidentChecks N p) :
    shortTorusCheckEdge N a b :=
  by
  let q := torusRepresentative N p
  have hq : torusProject N q = p := torusRepresentative_rightInv N p
  rw [← hq, ← torusIncidentChecks_project] at ha hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  refine ⟨y.2 - x.2, ?_, ?_⟩
  · intro i
    have ha := incidentChecks_coordinate_bounds q x hx i
    have hb := incidentChecks_coordinate_bounds q y hy i
    rw [sub_eq_add_neg, cubicAxis_add, cubicAxis_neg]
    exact ⟨by omega, by omega⟩
  · simp [projectTypedCheck, map_sub]

/-- Read the physical torus syndrome in the reflected coordinate convention. -/
def torusTypedBit (N : ℕ) (s : TorusCheckPair N) (v : TypedTorusCheck N) : F₂ :=
  if v.1 then s.2 (-v.2) else s.1 (-v.2)

/-- The two three-term translations commute on any additive site group. -/
theorem three_term_translations_commute {S M : Type*} [AddCommGroup S] [AddCommGroup M]
    (q : S → M) (t a b c d : S) :
    let A := fun x => q x + q (x + a) + q (x + b)
    let B := fun x => q x + q (x + c) + q (x + d)
    A t + A (t + c) + A (t + d) = B t + B (t + a) + B (t + b) :=
  by
  dsimp only
  ac_rfl

theorem torusSyndrome_actual_compatible (N : ℕ) (q : TorusSpin N) (p : TorusSite N) :
    ((torusIncidentChecks N p).map (torusTypedBit N (torusSyndrome N q))).sum = 0 :=
  by
  let A := (torusSyndrome N q).1
  let B := (torusSyndrome N q).2
  let e₁ := torusProject N (1, 0, 0)
  let e₂ := torusProject N (0, 1, 0)
  let e₃ := torusProject N (1, 1, 0)
  let e₄ := torusProject N (0, 0, 1)
  have ht : ∀ x : F₂, x + x = 0 := by decide
  have hC : A (-p) + A (-p + e₃) + A (-p + e₄) = B (-p) + B (-p + e₁) + B (-p + e₂) :=
    three_term_translations_commute q (-p) e₁ e₂ e₃ e₄
  calc
    _ = (A (-p) + A (-p + e₃) + A (-p + e₄)) + (B (-p) + B (-p + e₁) + B (-p + e₂)) :=
      by
      change
        ([A (-p), A (-(p - e₃)), A (-(p - e₄)), B (-p), B (-(p - e₁)), B (-(p - e₂))]).sum = _
      have hn (e : TorusSite N) : -(p - e) = -p + e := by abel
      simp only [List.sum_cons, List.sum_nil, add_zero, hn, ← add_assoc]
    _ = _ := by rw [hC, ht]

end
end U1.Chi
