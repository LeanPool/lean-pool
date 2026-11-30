/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The quadrant frontier in a local coordinate chart

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (4), line 193; transverse intersections in (3), lines 187–189.
DAG node: `G01Q_QuadrantFrontier`.

The open negative quadrant has the nonpositive quadrant as its closure and the
two nonpositive coordinate semiaxes as its frontier. A local homeomorphism
transports these ambient closure and frontier descriptions on its open source
and target. The region outside the source is unrestricted.

The statement uses Mathlib's existing `frontier` and `OpenPartialHomeomorph.IsImage`
definitions. The three quadrant sets are concrete local let-bindings. All five
DAG dependencies are Mathlib leaves and their modules are imported here.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- A region locally corresponding to the negative quadrant has the corresponding
closure and frontier on the source of the chart.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (4), line 193; transverse intersections in (3), lines 187–189.
DAG node: `G01Q_QuadrantFrontier`.

The hypothesis `h` means that, for every `x ∈ e.source`, image membership in the
negative quadrant is equivalent to `x ∈ D`. Reversing this equivalence gives the
source's local membership condition. In particular it imposes neither `D ⊆ e.source`
nor global openness of `D`. All closures and frontiers are in the ambient plane.
Every image equality retains `e.target`, and every preimage equality retains
`e.source`; this excludes boundaries caused only by truncating the chart.

Proof (expanding the source's local quadrant argument):

1. Write `I = Iio (0 : ℝ)`. Coordinate membership gives `Q = I ×ˢ I`. The interval
   is open, so the product is open. Explicitly, at `(u,v) ∈ Q` the positive number
   `δ = min (-u) (-v) / 2` gives an open rectangle about `(u,v)` contained in `Q`.
   Thus every point of `Q` is interior, and the reverse inclusion always holds:
   `interior Q = Q`.

2. Use `closure_prod_eq` and `closure_Iio` at zero to compute
   `closure Q = closure I ×ˢ closure I = Iic 0 ×ˢ Iic 0 = Qbar`.
   The real order topology satisfies all hypotheses of `closure_Iio`, including
   dense order and absence of a minimum. No closure-of-intersection rule is used.

3. By the existing definition, `frontier Q = closure Q \ interior Q = Qbar \ Q`.
   A point in this difference has both coordinates nonpositive and cannot have
   both strictly negative. If its first coordinate is not zero it is strictly
   negative, so the second coordinate must be zero. Hence it satisfies one of
   the two alternatives defining `B`. Conversely either alternative puts the
   point in `Qbar` and outside `Q`. Thus `frontier Q = B`, including the origin.

4. The hypothesis is exactly `h : e.IsImage D Q` after unfolding the local `Q`.
   This predicate only compares membership at points of `e.source`. There is no
   assertion that `D` globally equals the preimage of `Q` under the total function
   underlying `e`.

5. Apply `OpenPartialHomeomorph.IsImage.closure` and `.frontier` to `h`.
   Substitute the quadrant formulas from steps 2–3. This gives the two local
   membership correspondences `e.IsImage (closure D) Qbar` and
   `e.IsImage (frontier D) B`. The chart's open source and target ensure that these
   are ambient closure and frontier statements even for arbitrary `D` outside
   the source.

6. For any correspondence `k : e.IsImage S T`, the image of `e.source ∩ S` is
   exactly `e.target ∩ T`. The forward inclusion follows from the chart mapping
   its source into its target and from `k`. Conversely, for `y ∈ e.target ∩ T`,
   set `x = e.symm y`. Then `x ∈ e.source`, `e x = y`, and `k` gives `x ∈ S`,
   so `x` is an image witness. Membership in `k` also gives directly
   `e.source ∩ S = e.source ∩ e ⁻¹' T`. Apply these two observations to
   `(S,T) = (D,Q)`, `(closure D,Qbar)`, and `(frontier D,B)` to obtain all six
   equalities. Mathlib's `IsImage.image_eq` and `IsImage.preimage_eq` express these
   same elementary set calculations.

7. If `p ∈ e.source` and `e p = 0`, then `e p ∈ B` because both coordinates
   of zero are zero. The frontier correspondence from step 5 gives
   `p ∈ frontier D`. Any change to `D` outside `e.source` leaves the premise
   unchanged, so the result depends only on local membership. We have computed
   the image of the source-restricted ambient frontier, not the unrestricted
   frontier of the image of the truncated region.
-/
theorem quadrantFrontier (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (D : Set (ℝ × ℝ)) (h : e.IsImage D {z | z.1 < 0 ∧ z.2 < 0}) :
    let Q : Set (ℝ × ℝ) := {z | z.1 < 0 ∧ z.2 < 0}
    let Qbar : Set (ℝ × ℝ) := {z | z.1 ≤ 0 ∧ z.2 ≤ 0}
    let B : Set (ℝ × ℝ) := {z | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)}
    closure Q = Qbar ∧ interior Q = Q ∧ frontier Q = B ∧
    e '' (e.source ∩ D) = e.target ∩ Q ∧
    e '' (e.source ∩ closure D) = e.target ∩ Qbar ∧
    e '' (e.source ∩ frontier D) = e.target ∩ B ∧
    e.source ∩ D = e.source ∩ e ⁻¹' Q ∧
    e.source ∩ closure D = e.source ∩ e ⁻¹' Qbar ∧
    e.source ∩ frontier D = e.source ∩ e ⁻¹' B ∧
    (∀ p ∈ e.source, e p = 0 → p ∈ frontier D) := by
  dsimp only
  have hcl : closure {z : ℝ × ℝ | z.1 < 0 ∧ z.2 < 0} =
      {z : ℝ × ℝ | z.1 ≤ 0 ∧ z.2 ≤ 0} := by
    change closure (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)) = Iic (0 : ℝ) ×ˢ Iic (0 : ℝ)
    rw [closure_prod_eq, closure_Iio]
  have hi : interior {z : ℝ × ℝ | z.1 < 0 ∧ z.2 < 0} =
      {z : ℝ × ℝ | z.1 < 0 ∧ z.2 < 0} :=
    (isOpen_Iio.prod isOpen_Iio).interior_eq
  have hf : frontier {z : ℝ × ℝ | z.1 < 0 ∧ z.2 < 0} =
      {z : ℝ × ℝ | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)} := by
    rw [frontier, hcl, hi]
    ext z
    change ((z.1 ≤ 0 ∧ z.2 ≤ 0) ∧ ¬(z.1 < 0 ∧ z.2 < 0)) ↔
      ((z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0))
    constructor
    · rintro ⟨⟨hx, hy⟩, hn⟩
      rcases lt_or_eq_of_le hx with hx | hx
      · exact Or.inr ⟨hx.le, le_antisymm hy (not_lt.mp fun hy' ↦ hn ⟨hx, hy'⟩)⟩
      · exact Or.inl ⟨hx, hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨⟨hx.le, hy⟩, fun hn ↦ (ne_of_lt hn.1) hx⟩
      · exact ⟨⟨hx, hy.le⟩, fun hn ↦ (ne_of_lt hn.2) hy⟩
  have hcl' : e.IsImage (closure D) {z : ℝ × ℝ | z.1 ≤ 0 ∧ z.2 ≤ 0} := by
    simpa only [hcl] using h.closure
  have hf' : e.IsImage (frontier D)
      {z : ℝ × ℝ | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)} := by
    simpa only [hf] using h.frontier
  refine ⟨hcl, hi, hf, h.image_eq, hcl'.image_eq, hf'.image_eq,
    h.preimage_eq.symm, hcl'.preimage_eq.symm, hf'.preimage_eq.symm, ?_⟩
  intro p hp he
  apply (hf' hp).mp
  simp [he]

end Hilbert16
