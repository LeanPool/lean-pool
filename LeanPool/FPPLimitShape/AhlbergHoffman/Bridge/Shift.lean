/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.IsoWalk
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PassageTime
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv

/-!
# Lattice translations as coordinate permutations

For `v : ℤ × ℤ` the translation `x ↦ x + v` is an automorphism of `grid`; it induces the edge
permutation `edgeShift v`, and the configuration shift `ω ↦ ω ∘ edgeShift v`, which is
`compEquiv ℝ≥0 (edgeShift v)`. Sign convention: `(ω ∘ edgeShift v)` carries the weight that `ω`
puts on the translated edge, so
`passageTime (ω ∘ edgeShift v) x y = passageTime ω (x + v) (y + v)`.

For `v ≠ 0` every finite set of edges is eventually disjoint from its images under the iterates of
`edgeShift v`, so the shift is ergodic for i.i.d. weights.

* `AhlbergHoffman.Bridge.edgeShift`, `AhlbergHoffman.Bridge.edgeShift_add`
* `AhlbergHoffman.Bridge.eventually_disjoint_iterate_edgeShift`
* `AhlbergHoffman.Bridge.ergodic_edgeShift`, `AhlbergHoffman.Bridge.measurePreserving_edgeShift`
* `AhlbergHoffman.Bridge.passageTime_comp_edgeShift`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Bridge

/-- Translation by `v` as an automorphism of the grid. -/
def shiftIso (v : ℤ × ℤ) : grid ≃g grid where
  toEquiv := Equiv.addRight v
  map_rel_iff' := by
    intro a b
    obtain ⟨v1, v2⟩ := v
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.coe_addRight]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Prod.mk_add_mk, Prod.mk.injEq, ne_eq]
    omega

theorem shiftIso_apply (v x : ℤ × ℤ) : shiftIso v x = x + v := rfl

/-- The edge permutation induced by translation by `v`. -/
def edgeShift (v : ℤ × ℤ) : Equiv.Perm Edge := (shiftIso v).mapEdgeSet

theorem coe_edgeShift (v : ℤ × ℤ) (e : Edge) :
    ((edgeShift v e : Edge) : Sym2 (ℤ × ℤ)) = Sym2.map (· + v) e.val := rfl

theorem edgeShift_zero : edgeShift 0 = 1 := by
  ext e : 1
  apply Subtype.ext
  rw [coe_edgeShift]
  simp

theorem edgeShift_add (v w : ℤ × ℤ) : edgeShift (v + w) = edgeShift v * edgeShift w := by
  ext e : 1
  apply Subtype.ext
  rw [Equiv.Perm.mul_apply, coe_edgeShift, coe_edgeShift, coe_edgeShift, Sym2.map_map]
  congr 1
  funext x
  simp [add_assoc, add_comm w v]

theorem edgeShift_pow (v : ℤ × ℤ) (n : ℕ) : edgeShift v ^ n = edgeShift (n • v) := by
  induction n with
  | zero => simp [edgeShift_zero]
  | succ n ih => rw [pow_succ, ih, ← edgeShift_add, succ_nsmul]

theorem iterate_edgeShift (v : ℤ × ℤ) (n : ℕ) :
    (⇑(edgeShift v))^[n] = ⇑(edgeShift (n • v)) := by
  rw [Equiv.Perm.iterate_eq_pow, edgeShift_pow]

theorem compEquiv_edgeShift_apply (v : ℤ × ℤ) (ω : Config) :
    compEquiv ℝ≥0 (edgeShift v) ω = ω ∘ edgeShift v := by
  rw [coe_compEquiv]

/-- Every edge has a bound on the `ℓ¹` norm of its endpoints. -/
theorem exists_bound_edge (e : Edge) :
    ∃ m : ℕ, ∀ x ∈ e.val, x.1.natAbs + x.2.natAbs ≤ m := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
    refine ⟨max (a.1.natAbs + a.2.natAbs) (b.1.natAbs + b.2.natAbs), fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- For `v ≠ 0`, a finite set of edges is eventually disjoint from its images under the iterates
of `edgeShift v`. -/
theorem eventually_disjoint_iterate_edgeShift {v : ℤ × ℤ} (hv : v ≠ 0) (s : Finset Edge) :
    ∀ᶠ n in atTop, Disjoint ((edgeShift v)^[n] '' (s : Set Edge)) s := by
  choose f hf using exists_bound_edge
  refine eventually_atTop.2 ⟨2 * s.sup f + 1, fun n hn => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, rfl⟩ he'
  have hbd : ∀ e ∈ s, ∀ x ∈ e.val, x.1.natAbs + x.2.natAbs ≤ s.sup f := fun e he x hx =>
    (hf e x hx).trans (Finset.le_sup (f := f) he)
  rw [iterate_edgeShift] at he'
  obtain ⟨a, ha⟩ : ∃ a, a ∈ e.val := by
    obtain ⟨z, _⟩ := e
    induction z using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have h1 := hbd e he a ha
  have h2 := hbd _ he' (a + n • v) (by
    rw [coe_edgeShift, Sym2.mem_map]
    exact ⟨a, ha, by simp⟩)
  have hnv : 1 ≤ v.1.natAbs + v.2.natAbs := by
    rcases v with ⟨v1, v2⟩
    by_contra hcon
    apply hv
    have h1 : v1.natAbs = 0 := by omega
    have h2 : v2.natAbs = 0 := by omega
    simp [Int.natAbs_eq_zero.1 h1, Int.natAbs_eq_zero.1 h2]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨v1, v2⟩ := v
  simp only [Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul] at h1 h2 hnv
  have h3 : (n * v1 : ℤ).natAbs = n * v1.natAbs := by simp [Int.natAbs_mul]
  have h4 : (n * v2 : ℤ).natAbs = n * v2.natAbs := by simp [Int.natAbs_mul]
  have h5 : n * 1 ≤ n * (v1.natAbs + v2.natAbs) := Nat.mul_le_mul_left n hnv
  rw [Nat.mul_add] at h5
  omega

/-- The shift by `v ≠ 0` is ergodic for i.i.d. weights. -/
theorem ergodic_edgeShift {v : ℤ × ℤ} (hv : v ≠ 0) {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) :
    Ergodic (compEquiv ℝ≥0 (edgeShift v)) P :=
  ergodic_compEquiv hP.1 hP.2 (eventually_disjoint_iterate_edgeShift hv)

/-- The shift by any `v` preserves the i.i.d. law. -/
theorem measurePreserving_edgeShift (v : ℤ × ℤ) {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) :
    MeasurePreserving (compEquiv ℝ≥0 (edgeShift v)) P P :=
  measurePreserving_compEquiv hP.1 hP.2 (edgeShift v)

theorem walkCost_comp_edgeShift (ω : Config) (v : ℤ × ℤ) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    walkCost (ω ∘ edgeShift v) p =
      walkCost ω (walkEquivOfIso (shiftIso v) x y p) :=
  (dartWeightSum_map (shiftIso v) (ωG := ω ∘ edgeShift v) (ωH := ω) (fun _ => rfl) p).symm

/-- Passage times of the shifted configuration are passage times of `ω` between shifted points. -/
theorem passageTime_comp_edgeShift (ω : Config) (v x y : ℤ × ℤ) :
    passageTime (ω ∘ edgeShift v) x y = passageTime ω (x + v) (y + v) :=
  iInf_dartWeightSum_map (shiftIso v) (ωG := ω ∘ edgeShift v) (ωH := ω) (fun _ => rfl) x y

end AhlbergHoffman.Bridge
