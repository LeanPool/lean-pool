/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# The linear tangent sector at a transverse corner

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (4), line 193, with transverse intersections in (3), lines 187–189.
DAG node: `G01Q_LinearSector`.

An invertible real linear coordinate map pulls the negative quadrant back to a
nonempty open convex cone. Its boundary consists of the inverse images of the
two nonpositive coordinate semiaxes. Their Euclidean angle is strictly between
zero and pi. This expands the linear tangent geometry implicit in the source's
local quadrant argument.

The domain uses the ordinary topology and norm on real pairs. For the angle only,
we realize the same coordinates in `EuclideanSpace ℝ (Fin 2)`. All auxiliary sets
and vectors below are concrete local let-bindings; no new global data definitions
or geometric assumptions are introduced.

The four angle proof dependencies are imported from Mathlib. The remaining proof
dependency `G01Q_QuadrantFrontier` is not yet stated, so its module must be imported
when the proof is implemented in stage 3.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set

/-- An invertible linear change of coordinates determines a strict convex sector
with two independent boundary rays and Euclidean aperture in `(0, π)`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (4), line 193; transverse intersections in (3), lines 187–189.
DAG node: `G01Q_LinearSector`.

The inequalities defining `C` are strict. The closure uses weak inequalities and
the two boundary rays include their common origin. The angle is between the
outgoing boundary vectors, evaluated using their Euclidean coordinate realization;
it is not an angle between the normal covectors. No orientation or acute-angle
hypothesis is imposed on `L`.

Proof (the source omits this linear-coordinate expansion):

1. Set `a = L.symm (-1, 0)` and `b = L.symm (0, -1)`. Inverse cancellation gives
   `L a = (-1, 0)` and `L b = (0, -1)`. Applying `L` to `r • a + s • b = 0`
   gives `(-r, -s) = (0, 0)`, hence `r = s = 0`. Thus the two vectors are linearly
   independent, and each is nonzero.

2. Every vector `v` satisfies
   `v = (-(L v).1) • a + (-(L v).2) • b`: applying `L` makes both sides equal
   to `L v`, and `L` is injective. Conversely, the image of `r • a + s • b` is
   `(-r, -s)`, so these coefficients are unique. Strict negative coordinates
   therefore correspond exactly to positive coefficients, and weak negative
   coordinates correspond exactly to nonnegative coefficients.

3. The vector `a + b` maps to `(-1, -1)`, proving that `C` is nonempty. Both
   coordinate functions of `L` are continuous, so their strict negative sublevel
   sets are open and their intersection `C` is open. If `x,y` belong to `C` and
   `r,s ≥ 0` with `r+s=1`, then each coordinate of `L (r • x + s • y)` is a sum
   of two nonpositive terms, at least one strictly negative because one of the
   weights is positive. This proves convexity, including the cases `r=0` or `s=0`.

4. Use `G01Q_QuadrantFrontier` with the global open partial homeomorphism induced
   by `L.toHomeomorph`, and with `D=C`. Its source and target are the whole plane.
   Membership in `C` is exactly membership of the image in the negative quadrant.
   Its closure and frontier formulas give the preimages under `L` of, respectively,
   the nonpositive quadrant and the union of the two nonpositive semiaxes.
   There is no artificial chart-edge boundary. Step 2 converts the closure into
   the stated cone of nonnegative linear combinations.

5. In the frontier formula, a zero first coordinate and a nonpositive second
   coordinate give precisely the nonnegative multiples of `b`; the other case
   gives precisely the nonnegative multiples of `a`. Thus the frontier is
   `R₁ ∪ R₂`. If `r • a = s • b`, applying `L` gives `(-r,0)=(0,-s)`, hence
   `r=s=0`. Both rays contain zero, so their intersection is exactly `{0}`.

6. The map `ι v = WithLp.toLp 2 ![v.1, v.2]` is linear and injective: applying
   `WithLp.ofLp` and evaluating at indices zero and one recovers the coordinates.
   Thus a linear relation between `ι a` and `ι b` pulls back to one between `a`
   and `b`. In particular `ι b = r • ι a` is impossible for any real `r`, since
   its pullback would have coefficients `-r` and `1` in a relation from step 1.

7. `InnerProductGeometry.angle_nonneg` and `angle_le_pi` put `θ` in `[0, π]`.
   If `θ=0`, `angle_eq_zero_iff` makes `ι b` a positive multiple of `ι a`;
   if `θ=π`, `angle_eq_pi_iff` makes it a negative multiple. Both contradict
   step 6. The weak bounds and exclusion of both endpoints give `0<θ<π`.

8. Combine these conclusions. The positive-cone equality selects the interior
   convex sector bounded by the two rays, and its aperture is their unoriented
   Euclidean angle `θ`. This is a statement about the linear tangent sector and
   makes no claim that a region bounded by curved arcs is itself convex.
-/
theorem linearSector (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    let a : ℝ × ℝ := L.symm (-1, 0)
    let b : ℝ × ℝ := L.symm (0, -1)
    let C : Set (ℝ × ℝ) := {v | (L v).1 < 0 ∧ (L v).2 < 0}
    let R₁ : Set (ℝ × ℝ) := {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • a}
    let R₂ : Set (ℝ × ℝ) := {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • b}
    let ι : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 ![v.1, v.2]
    let θ : ℝ := InnerProductGeometry.angle (ι a) (ι b)
    LinearIndependent ℝ ![a, b] ∧ a ≠ 0 ∧ b ≠ 0 ∧
    C = {v | ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ v = r • a + s • b} ∧
    C.Nonempty ∧ IsOpen C ∧ Convex ℝ C ∧
    closure C = {v | (L v).1 ≤ 0 ∧ (L v).2 ≤ 0} ∧
    closure C = {v | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ v = r • a + s • b} ∧
    frontier C = R₁ ∪ R₂ ∧ R₁ ∩ R₂ = {0} ∧
    0 < θ ∧ θ < Real.pi := by
  dsimp only
  let a : ℝ × ℝ := L.symm (-1, 0)
  let b : ℝ × ℝ := L.symm (0, -1)
  let C : Set (ℝ × ℝ) := {v | (L v).1 < 0 ∧ (L v).2 < 0}
  let R₁ : Set (ℝ × ℝ) := {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • a}
  let R₂ : Set (ℝ × ℝ) := {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • b}
  let ι : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![v.1, v.2]
  let θ : ℝ := InnerProductGeometry.angle (ι a) (ι b)
  have ha : L a = (-1, 0) := L.apply_symm_apply _
  have hb : L b = (0, -1) := L.apply_symm_apply _
  have ha0 : a ≠ 0 := by
    intro h
    have hh := congrArg L h
    simp [ha] at hh
  have hb0 : b ≠ 0 := by
    intro h
    have hh := congrArg L h
    simp [hb] at hh
  have hab (r : ℝ) : a ≠ r • b := by
    intro h
    have hh := congrArg (fun v ↦ (L v).1) h
    simp [ha, hb] at hh
  have hba (r : ℝ) : b ≠ r • a := by
    intro h
    have hh := congrArg (fun v ↦ (L v).2) h
    simp [ha, hb] at hh
  have hind : LinearIndependent ℝ ![a, b] := by
    rw [linearIndependent_fin2]
    exact ⟨hb0, fun r hr ↦ hab r hr.symm⟩
  have hcoordinates (r s : ℝ) : L (r • a + s • b) = (-r, -s) := by
    simp [ha, hb]
  have hexpansion (v : ℝ × ℝ) : v = (-(L v).1) • a + (-(L v).2) • b := by
    apply L.injective
    rw [hcoordinates]
    simp
  have hcone : C = {v | ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ v = r • a + s • b} := by
    ext v
    constructor
    · intro hv
      exact ⟨-(L v).1, -(L v).2, neg_pos.mpr hv.1, neg_pos.mpr hv.2, hexpansion v⟩
    · rintro ⟨r, s, hr, hs, rfl⟩
      change (L (r • a + s • b)).1 < 0 ∧ (L (r • a + s • b)).2 < 0
      simpa [hcoordinates] using And.intro hr hs
  have hnonempty : C.Nonempty := by
    refine ⟨a + b, ?_⟩
    simp [C, ha, hb]
  let Q : Set (ℝ × ℝ) := Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)
  have hC : C = L ⁻¹' Q := rfl
  have hopen : IsOpen C :=
    (isOpen_Iio.prod isOpen_Iio).preimage L.continuous
  have hconvex : Convex ℝ C :=
    ((convex_Iio (𝕜 := ℝ) (0 : ℝ)).prod (convex_Iio (𝕜 := ℝ) (0 : ℝ))).linear_preimage
      L.toLinearEquiv.toLinearMap
  have hclQ : closure Q = Iic (0 : ℝ) ×ˢ Iic (0 : ℝ) := by
    simp [Q, closure_prod_eq]
  have hclosure : closure C = {v | (L v).1 ≤ 0 ∧ (L v).2 ≤ 0} := by
    rw [hC, ← L.preimage_closure Q, hclQ]
    rfl
  have hclosedcone : closure C =
      {v | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ v = r • a + s • b} := by
    rw [hclosure]
    ext v
    constructor
    · intro hv
      exact ⟨-(L v).1, -(L v).2, neg_nonneg.mpr hv.1,
        neg_nonneg.mpr hv.2, hexpansion v⟩
    · rintro ⟨r, s, hr, hs, rfl⟩
      simpa [hcoordinates] using And.intro hr hs
  have hfrontier : frontier C = R₁ ∪ R₂ := by
    rw [hopen.frontier_eq, hclosure]
    ext v
    constructor
    · rintro ⟨hv, hn⟩
      rcases eq_or_lt_of_le hv.1 with hzero | hneg
      · right
        refine ⟨-(L v).2, neg_nonneg.mpr hv.2, ?_⟩
        simpa [hzero] using hexpansion v
      · have hzero : (L v).2 = 0 :=
          le_antisymm hv.2 (not_lt.mp (fun hh ↦ hn ⟨hneg, hh⟩))
        left
        refine ⟨-(L v).1, neg_nonneg.mpr hv.1, ?_⟩
        simpa [hzero] using hexpansion v
    · rintro (⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩)
      · simp [C, ha, hr]
      · simp [C, hb, hs]
  have hinter : R₁ ∩ R₂ = {0} := by
    ext v
    constructor
    · rintro ⟨⟨r, _, hv⟩, ⟨s, _, hw⟩⟩
      have hh := congrArg (fun z ↦ (L z).1) (hv.symm.trans hw)
      have hr : r = 0 := by simpa [ha, hb] using hh
      apply mem_singleton_iff.mpr
      simpa [hr] using hv
    · intro hv
      obtain rfl := mem_singleton_iff.mp hv
      exact ⟨⟨0, le_rfl, (zero_smul ℝ a).symm⟩,
        ⟨0, le_rfl, (zero_smul ℝ b).symm⟩⟩
  have hιba (r : ℝ) : ι b ≠ r • ι a := by
    intro h
    apply hba r
    apply Prod.ext
    · have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      change b.1 = r * a.1 at hh
      exact hh
    · have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      change b.2 = r * a.2 at hh
      exact hh
  have hθ0 : θ ≠ 0 := by
    intro h
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    exact hιba r hr
  have hθπ : θ ≠ Real.pi := by
    intro h
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    exact hιba r hr
  exact ⟨hind, ha0, hb0, hcone, hnonempty, hopen, hconvex, hclosure,
    hclosedcone, hfrontier, hinter,
    lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) hθ0.symm,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) hθπ⟩

end Hilbert16
