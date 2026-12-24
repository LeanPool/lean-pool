/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.TrivialMotion

/-!
# A rigidity criterion by velocities

There are no new definitions. A *velocity* is a map `u : E → Module.Dual ℝ E`, paired with a load
`f` by `f.sum (fun y v => u y v)`; `M(Y)` is the set of velocities `y ↦ β y + b + n y` as in
`KalaiD5.mem_eqLoads_iff_forall_trivialMotion`.

* `exists_trivialMotion_of_velocity`: for finite `Y`, a velocity annihilating `Eq(Y)` agrees on `Y`
  with a velocity of `M(Y)` (`Eq(Y)^0 ⊆ M(Y)` in velocity form);
* `eqLoads_le_rowspace_of_forall_velocity`: the dual formulation. If every velocity annihilating
  the rows of `B` lies in `M(Y)`, then `Eq(Y) ⊆ Row(B)`. No finiteness of `Y` and no hypothesis on
  `B` is needed.
-/

@[expose] public section

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- (a). Velocity form of `Eq(Y)^0 ⊆ M(Y)`: for finite `Y`, a velocity
`u` whose pairing vanishes on `Eq(Y)` agrees on `Y` with `y ↦ β y + b + n y`, where `(β, b)` is a
trivial motion and `n y ∈ (vectorSpan ℝ Y)^0` for `y ∈ Y`. -/
theorem exists_trivialMotion_of_velocity [FiniteDimensional ℝ E] {Y : Set E} (hY : Y.Finite)
    (u : E → Module.Dual ℝ E) (hu : ∀ f ∈ eqLoads Y, f.sum (fun y v => u y v) = 0) :
    ∃ β : E →ₗ[ℝ] Module.Dual ℝ E, (∀ y, β y y = 0) ∧
      ∃ (b : Module.Dual ℝ E) (n : E → Module.Dual ℝ E),
        (∀ y ∈ Y, n y ∈ (vectorSpan ℝ Y).dualAnnihilator) ∧
          ∀ y ∈ Y, u y = β y + b + n y := by
  classical
  let l : Module.Dual ℝ (Finsupp.supported E ℝ Y) :=
    (Finsupp.lsum ℝ fun y => u y) ∘ₗ (Finsupp.supported E ℝ Y).subtype
  obtain ⟨β, hβ, b, n, hn, e⟩ := exists_trivialMotion_of_forall_eqLoads hY l
    (fun f hf hfe => hu f hfe)
  refine ⟨β, hβ, b, n, hn, fun y hy => ?_⟩
  ext w
  have hs : Finsupp.single y w ∈ Finsupp.supported E ℝ Y :=
    Finsupp.single_mem_supported ℝ w hy
  have := e ⟨Finsupp.single y w, hs⟩
  simpa [l] using this

/-- (b). Dual formulation: if every velocity annihilating the rows
of `B` is in `M(Y)`, then `Eq(Y) ⊆ Row(B)`. -/
theorem eqLoads_le_rowspace_of_forall_velocity [FiniteDimensional ℝ E] {Y : Set E}
    {B : Set (Sym2 E)}
    (h : ∀ u : E → Module.Dual ℝ E, (∀ e ∈ B, (barRow e).sum (fun y v => u y v) = 0) →
      ∃ β : E →ₗ[ℝ] Module.Dual ℝ E, (∀ y, β y y = 0) ∧
        ∃ (b : Module.Dual ℝ E) (n : E → Module.Dual ℝ E),
          (∀ y ∈ Y, n y ∈ (vectorSpan ℝ Y).dualAnnihilator) ∧
            ∀ y ∈ Y, u y = β y + b + n y) :
    eqLoads Y ≤ rowspace B := by
  intro f hf
  by_contra hnot
  obtain ⟨l, hlf, hl⟩ := Submodule.exists_le_ker_of_notMem hnot
  -- the velocity of `l`
  have hpair : ∀ g : E →₀ E, l g = g.sum (fun y v => (l ∘ₗ Finsupp.lsingle y) v) := by
    intro g
    conv_lhs => rw [← Finsupp.sum_single g]
    rw [map_finsuppSum]
    rfl
  obtain ⟨β, hβ, b, n, hn, e⟩ := h (fun y => l ∘ₗ Finsupp.lsingle y) (fun e he => by
    rw [← hpair]
    exact hl (Submodule.subset_span ⟨e, he, rfl⟩))
  refine hlf ?_
  have hfs : ↑f.support ⊆ Y := hf.1
  have h0 := (mem_eqLoads_iff_forall_trivialMotion hfs).1 hf β hβ b n hn
  rw [hpair, ← h0]
  exact Finsupp.sum_congr fun y hy => by
    rw [e y (hfs hy)]
    simp

end KalaiD5
