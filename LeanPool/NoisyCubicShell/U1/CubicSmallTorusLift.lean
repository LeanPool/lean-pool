/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicLaurentTorusTransport
public import LeanPool.NoisyCubicShell.U1.CubicLaurentFillBox
public import LeanPool.NoisyCubicShell.U1.ThermalSimpleBridge

/-! # Cubic Small Torus Lift -/

@[expose] public section

namespace U1.Chi
open Finset
open U1.OpenFace
noncomputable section

/-- Signed displacement has coordinatewise absolute value at most R. -/
def cubicShort (R : ℕ) (p : Site) : Prop :=
  ∀ i : CubicPrime, -(R : ℤ) ≤ axisCoordinate i p ∧ axisCoordinate i p ≤ (R : ℤ)

theorem cubicShort_zero (R : ℕ) : cubicShort R 0 :=
  by
  intro i
  cases i <;> simp [axisCoordinate]

theorem cubicShort_mono {R S : ℕ} (h : R ≤ S) {p : Site} (hp : cubicShort R p) :
    cubicShort S p := by
  intro i
  have := hp i
  exact ⟨by omega, by omega⟩

theorem cubicShort_add {R S : ℕ} {p q : Site} (hp : cubicShort R p) (hq : cubicShort S q) :
    cubicShort (R + S) (p + q) := by
  intro i
  have h₁ := hp i
  have h₂ := hq i
  rw [cubicAxis_add]
  exact ⟨by omega, by omega⟩

/-- Two short signed displacements that are the same torus point are already equal
when the two radius budgets sum to less than the period. -/
theorem torusShort_injective (N R S : ℕ) (hN : R + S < N) (p q : Site) (hp : cubicShort R p)
    (hq : cubicShort S q) (he : torusProject N p = torusProject N q) : p = q :=
  by
  have hh (i : CubicPrime) : ((axisCoordinate i p : ℤ) : ZMod N) = axisCoordinate i q :=
    by
    cases i
    · exact congrArg (fun t : TorusSite N => t.1) he
    · exact congrArg (fun t : TorusSite N => t.2.1) he
    · exact congrArg (fun t : TorusSite N => t.2.2) he
  have hAxis (i : CubicPrime) : axisCoordinate i p = axisCoordinate i q :=
    by
    have hd :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (axisCoordinate i p) (axisCoordinate i q) N).mp
        (hh i)
    have ha := hp i
    have hb := hq i
    have hlt : (axisCoordinate i q - axisCoordinate i p).natAbs < N := by omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hlt)
    omega
  exact Prod.ext (hAxis .x) (Prod.ext (hAxis .y) (hAxis .z))

/-- A torus site together with the Boolean distinguishing the two check types. -/
abbrev TypedTorusCheck (N : ℕ) :=
  Bool × TorusSite N

/-- An admissible coordinate step between typed torus sites. The original
equation-graph incidents each differ by a step of this form. -/
def shortTorusCheckEdge (N : ℕ) (a b : TypedTorusCheck N) : Prop :=
  ∃ d : Site, cubicShort 1 d ∧ b.2 = a.2 + torusProject N d

/-- Walking a short-edge path gives a signed displacement bounded by its length. -/
theorem shortTorusPath_lift (N : ℕ) (U : Finset (TypedTorusCheck N)) (a b : TypedTorusCheck N)
    (xs : List (TypedTorusCheck N)) (path : SpeciesPath (shortTorusCheckEdge N) U a b xs) :
    ∃ d : Site, cubicShort xs.length d ∧ b.2 = a.2 + torusProject N d := by
  induction path with
  | single ha => exact ⟨0, cubicShort_zero _, by simp⟩
  | @extend b c ys p hc hbc hfresh
    ih =>
    obtain ⟨d, hd, he⟩ := ih
    obtain ⟨δ, hδ, hε⟩ := hbc
    refine ⟨d + δ, ?_, ?_⟩
    · simpa only [List.length_append, List.length_singleton] using cubicShort_add hd hδ
    · rw [hε, he, map_add, add_assoc]

/-- A connected small component has a canonical signed lift from a chosen root,
provided its span stays strictly below a half-period. -/
theorem smallConnectedTorus_lifts (N : ℕ) (U : Finset (TypedTorusCheck N))
    (a : TypedTorusCheck N) (ha : a ∈ U) (hN : 2 * U.card < N)
    (hconn :
      ∀ b ∈ U,
        Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ shortTorusCheckEdge N x y) a b) :
    ∀ b ∈ U, ∃! d : Site, cubicShort U.card d ∧ b.2 = a.2 + torusProject N d :=
  by
  intro b hb
  obtain ⟨xs, p⟩ :=
    exists_speciesPath_of_reachable (shortTorusCheckEdge N) U a b ha (hconn b hb)
  obtain ⟨d, hd, he⟩ := shortTorusPath_lift N U a b xs p
  have hsub : xs.toFinset ⊆ U := fun v hv => p.members v (List.mem_toFinset.mp hv)
  have hlen : xs.length ≤ U.card :=
    by
    have hz := card_le_card hsub
    rwa [List.toFinset_card_of_nodup p.nodup] at hz
  refine ⟨d, ⟨cubicShort_mono hlen hd, he⟩, ?_⟩
  intro y hy
  have he' : torusProject N y = torusProject N d := add_left_cancel (hy.2.symm.trans he)
  exact torusShort_injective N U.card U.card (by omega) y d hy.1 (cubicShort_mono hlen hd) he'

/-- Every possible closing edge gives the same signed difference as the independently
rooted lifts. The extra one covers an original short edge on the chart boundary. -/
theorem smallConnectedTorus_closing_edge (N B : ℕ) (hN : 2 * B + 1 < N)
    (a x y : TypedTorusCheck N) (u v d : Site) (hu : cubicShort B u) (hv : cubicShort B v)
    (hd : cubicShort 1 d) (hx : x.2 = a.2 + torusProject N u)
    (hy : y.2 = a.2 + torusProject N v) (hEdge : y.2 = x.2 + torusProject N d) : u + d = v :=
  by
  have he : torusProject N (u + d) = torusProject N v :=
    by
    apply add_left_cancel (a := a.2)
    rw [map_add, ← add_assoc, ← hx, ← hEdge, hy]
  exact torusShort_injective N (B + 1) B (by omega) _ _ (cubicShort_add hu hd) hv he

end
end U1.Chi
