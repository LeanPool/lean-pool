/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Data.EReal.Operations

/-!
# The triple-ball lower Wolff estimate

For `2 < p < n`, a structural strictly monotone field `b` on an open `Q`, a ball
`T = B(x, 3R) ≤ Q` and a nonnegative superharmonic `u` on `T` with Riesz measure `μ` on `T`,
the Wolff potential satisfies `W^μ(x, R) ≤ C u(x)` with `C = C(n, p, ν, Λ)`
`PLaplace.exists_wolff_le_value`. The structural conditions and the strict monotonicity
restrict from `Q` to `T` (`PLaplace.structureOn_mono_opens`, and
`MeasureTheory.ae_restrict_of_ae_restrict_of_subset`); the closed ball `Bc(x, 2R)` lies in `T`;
the interior estimate of `PLaplace.exists_wolff_le_value_of_closed_double` on `U = T`
then gives the claim.
-/

public section

section WL1_helpers

open MeasureTheory

namespace PLaplace

end PLaplace

end WL1_helpers

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `2 < p < n` and `ν, Λ > 0` there is `C = C(n, p, ν, Λ) ≥ 1` such that for every open `Q`,
structural strictly monotone field `b` on `Q`, ball `T = B(x, 3R) ≤ Q`, `R > 0`, and nonnegative
superharmonic `u` on `T` with its Riesz measure `μ` on `T`: `W^μ(x, R) ≤ C u(x)` in `EReal`. -/
theorem exists_wolff_le_value {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn Q p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → euclidBall x (3 * R) ≤ Q →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure (euclidBall x (3 * R))),
        Positive.IsSuperharmonic (euclidBall x (3 * R)) p b u →
        Positive.IsRieszMeasure (euclidBall x (3 * R)) b u μ →
        (∀ y ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (wolff p (by linarith) (μ.map Subtype.val) x R : EReal) ≤ (C : EReal) * u x := by
  obtain ⟨C, hC, hW⟩ := exists_wolff_le_value_of_closed_double (n := n) p hp hpn ν Λ hν hΛ
  refine ⟨C, hC, ?_⟩
  intro Q b hb hm x R hR hTQ u μ hu hμ hnn
  have hTQ' : (euclidBall x (3 * R) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    SetLike.coe_subset_coe.2 hTQ
  refine hW (euclidBall x (3 * R)) b (PLaplace.structureOn_mono_opens hTQ hb)
    (ae_restrict_of_ae_restrict_of_subset hTQ' hm) x R hR ?_ u μ hu hμ ?_
  · intro y hy
    have h2 : len (y - x) ≤ 2 * R := hy
    change len (y - x) < 3 * R
    linarith
  · intro y hy
    have h2 : len (y - x) < 2 * R := hy
    exact hnn y (show len (y - x) < 3 * R by linarith)

end PLaplace

end
