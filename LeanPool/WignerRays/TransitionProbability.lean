/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool contributors for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.LinearAlgebra.Projectivization.Unitary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Transition probability on complex projective space

For two rays `p, q` in the complex projective space `ℙ ℂ E` of a complex
inner-product space `E`, the **transition probability** is the
phase-invariant quadratic form

  `transProb p q = ‖⟪p.rep, q.rep⟫‖² / (‖p.rep‖² · ‖q.rep‖²)`,

the squared overlap of the two rays normalised to representative norms. On
normalised representatives this is the Born weight `‖⟪ψ, φ⟫‖²`; the
normalisation makes it independent of the chosen representatives, hence a
genuine function of the projective points.

This file gives the transition-probability API and the easy direction of
Wigner's theorem:

* `transProbVec` — the vector-level form, with scaling invariance in each
  argument (`transProbVec_smul_left/right`), the bounds
  `transProbVec_nonneg`, `transProbVec_le_one`, and the diagonal
  normalisation `transProbVec_self`.
* `transProb` — the projective form, with the well-definedness rewriter
  `transProb_mk`, valid for *arbitrary* nonzero representatives.
* `transProb_smul_unitary` — every unitary in `Matrix.unitaryGroup ι ℂ`,
  acting on `ℂℙ^{N-1}`, preserves the transition probability.
* `transProb_eq_one_iff` / `transProb_eq_zero_iff` — the equality and
  orthogonality characterisations (coincidence and orthogonality of rays).

The converse, Wigner's theorem, is `wigner_rigidity` in `WignerRigidity.lean`:
every transition-probability-preserving map is induced by a unitary or an
antiunitary.

*Provenance:* copied from csd-lean4 (`zblore/csd-lean4`, commit `0d713bee`), file
`CsdLean4/Mathlib/LinearAlgebra/Projectivization/TransitionProbability.lean`, with imports renamed
from `CsdLean4.Mathlib` to `WignerLean`. The code is unchanged. The comments were edited for this
repository to remove csd-lean4's internal notes and references to files that are not here.

## Tags

projectivization, transition probability, Fubini-Study, Wigner theorem,
unitary group, complex projective space
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization ComplexOrder
open Matrix

namespace Projectivization

/-! ## Vector-level transition probability -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The vector-level transition probability of two vectors `ψ, φ` in a
complex inner-product space: the squared overlap normalised by the squared
norms. On unit vectors this is the Born weight `‖⟪ψ, φ⟫‖²`. The
inner-product orientation is Mathlib's: `inner ℂ ψ φ` is conjugate-linear
in `ψ` and linear in `φ`; the form is insensitive to this choice. -/
noncomputable def transProbVec (ψ φ : E) : ℝ :=
  ‖(inner ℂ ψ φ : ℂ)‖ ^ 2 / (‖ψ‖ ^ 2 * ‖φ‖ ^ 2)

/-- `transProbVec`, unfolded: the definitional equation. -/
theorem transProbVec_def (ψ φ : E) :
    transProbVec ψ φ = ‖(inner ℂ ψ φ : ℂ)‖ ^ 2 / (‖ψ‖ ^ 2 * ‖φ‖ ^ 2) := rfl

/-- Scaling the first argument by a nonzero scalar leaves `transProbVec`
unchanged: the `‖c‖²` introduced in the numerator (via `inner_smul_left`,
the conjugate factor having equal norm) cancels the one in the
denominator. -/
lemma transProbVec_smul_left {c : ℂ} (hc : c ≠ 0) (ψ φ : E) :
    transProbVec (c • ψ) φ = transProbVec ψ φ := by
  unfold transProbVec
  rw [inner_smul_left, norm_smul, norm_mul, mul_pow, RCLike.norm_conj, mul_pow]
  have : ‖c‖ ^ 2 ≠ 0 := by positivity
  field_simp

/-- Scaling the second argument by a nonzero scalar leaves `transProbVec`
unchanged. -/
lemma transProbVec_smul_right {c : ℂ} (hc : c ≠ 0) (ψ φ : E) :
    transProbVec ψ (c • φ) = transProbVec ψ φ := by
  unfold transProbVec
  rw [inner_smul_right, norm_mul, norm_smul, mul_pow, mul_pow]
  have : ‖c‖ ^ 2 ≠ 0 := by positivity
  field_simp

/-- `transProbVec` is nonnegative. -/
lemma transProbVec_nonneg (ψ φ : E) : 0 ≤ transProbVec ψ φ := by
  unfold transProbVec; positivity

/-- `transProbVec` is bounded by `1`, by Cauchy–Schwarz
(`norm_inner_le_norm`). The degenerate cases `ψ = 0` or `φ = 0` make the
denominator zero, so the quotient is `0 ≤ 1` by the `div_zero`
convention. -/
lemma transProbVec_le_one (ψ φ : E) : transProbVec ψ φ ≤ 1 := by
  unfold transProbVec
  rcases eq_or_ne ψ 0 with h | h
  · simp [h]
  rcases eq_or_ne φ 0 with h' | h'
  · simp [h']
  rw [div_le_one (by positivity)]
  calc ‖(inner ℂ ψ φ : ℂ)‖ ^ 2
      ≤ (‖ψ‖ * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ φ) 2
    _ = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by ring

/-- The diagonal value is `1` for any nonzero vector: `⟪ψ, ψ⟫ = ‖ψ‖²`. -/
lemma transProbVec_self {ψ : E} (h : ψ ≠ 0) : transProbVec ψ ψ = 1 := by
  unfold transProbVec
  have hnorm : ‖(inner ℂ ψ ψ : ℂ)‖ = ‖ψ‖ ^ 2 := by
    rw [@inner_self_eq_norm_sq_to_K ℂ, norm_pow]; simp
  rw [hnorm]
  have : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr h
  field_simp

/-! ## Projective transition probability -/

/-- The **transition probability** between two projective points, defined
on their canonical (nonzero) representatives `Projectivization.rep`. The
well-definedness across the choice of representative is `transProb_mk`. -/
noncomputable def transProb (p q : ℙ ℂ E) : ℝ :=
  transProbVec p.rep q.rep

/-- `transProb`, unfolded: the definitional equation. -/
theorem transProb_def (p q : ℙ ℂ E) : transProb p q = transProbVec p.rep q.rep := rfl

/-- A canonical representative of `mk v hv` is a nonzero scalar multiple of
`v`. -/
lemma rep_mk_eq_smul {v : E} (hv : v ≠ 0) :
    ∃ a : ℂˣ, (Projectivization.mk ℂ v hv).rep = a • v := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff ℂ (Projectivization.mk ℂ v hv).rep v
      (Projectivization.rep_ne_zero _) hv).mp (by rw [Projectivization.mk_rep])
  exact ⟨a, ha.symm⟩

/-- **Well-definedness rewriter.** For arbitrary nonzero representatives
`v, w`, the projective transition probability equals the vector-level form
on `v, w`. The canonical reps differ from `v, w` by nonzero scalars, which
the scaling-invariance lemmas absorb. -/
lemma transProb_mk {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) :
    transProb (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw)
      = transProbVec v w := by
  unfold transProb
  obtain ⟨a, ha⟩ := rep_mk_eq_smul hv
  obtain ⟨b, hb⟩ := rep_mk_eq_smul hw
  rw [ha, hb, Units.smul_def, Units.smul_def,
      transProbVec_smul_left (c := (a : ℂ)) (by exact_mod_cast a.ne_zero),
      transProbVec_smul_right (c := (b : ℂ)) (by exact_mod_cast b.ne_zero)]

/-! ## Forward (realisability) direction: `U(N) ⊆` transition-preservers -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary inner-product preservation on `EuclideanSpace ℂ n` for ANY finite index
type `ι`, not only `Fin N`:
`⟪U v, U w⟫ = ⟪v, w⟫` for `U` a matrix-unitary, where the action is the
`toEuclideanLin` of the matrix. Routes through
`EuclideanSpace.inner_eq_star_dotProduct`, `star_mulVec`, and the unitary
relation `Uᴴ * U = 1`. -/
lemma inner_toEuclideanLin_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (v w : EuclideanSpace ℂ n) :
    (inner ℂ (Matrix.toEuclideanLin U.val v)
        (Matrix.toEuclideanLin U.val w) : ℂ)
      = inner ℂ v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (U.val *ᵥ w.ofLp) ⬝ᵥ star (U.val *ᵥ v.ofLp) = w.ofLp ⬝ᵥ star v.ofLp
  rw [Matrix.star_mulVec, dotProduct_comm (U.val *ᵥ w.ofLp), ← dotProduct_mulVec,
      mulVec_mulVec, show (U.val)ᴴ * U.val = 1 from Unitary.coe_star_mul_self U,
      one_mulVec, dotProduct_comm]

/-- **A unitary matrix acts as an isometry** on `EuclideanSpace`: the norm form of
`inner_toEuclideanLin_unitary`, for any finite index type. -/
theorem norm_toEuclideanLin_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin U.val x‖ = ‖x‖ := by
  have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (Matrix.toEuclideanLin U.val x)
  have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) x
  rw [inner_toEuclideanLin_unitary] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)

/-- The unitary action sends `mk v` to `mk (toEuclideanLin U v)`. -/
lemma smul_mk_eq_mk_toEuclideanLin
    (U : Matrix.unitaryGroup ι ℂ)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    U • (Projectivization.mk ℂ v hv)
      = Projectivization.mk ℂ (Matrix.toEuclideanLin U.val v)
          (fun h ↦ hv ((Matrix.UnitaryGroup.toEuclideanLinearEquiv U).injective
            (h.trans ((Matrix.UnitaryGroup.toEuclideanLinearEquiv U).map_zero).symm))) :=
  rfl

/-- **Forward (realisability) direction.** Every unitary in
`Matrix.unitaryGroup ι ℂ`, acting on `ℂℙ^{N-1}`, preserves the
transition probability:

  `transProb (U • p) (U • q) = transProb p q`.

This is the easy direction of Wigner's theorem. The converse, every
transition-preserving self-map is induced by a unitary or an antiunitary, is
`wigner_rigidity` in `WignerRigidity.lean`. -/
theorem transProb_smul_unitary
    (U : Matrix.unitaryGroup ι ℂ)
    (p q : ℙ ℂ (EuclideanSpace ℂ ι)) :
    transProb (U • p) (U • q) = transProb p q := by
  -- Reduce both points to `mk` of their canonical reps.
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [smul_mk_eq_mk_toEuclideanLin U p.rep_ne_zero,
      smul_mk_eq_mk_toEuclideanLin U q.rep_ne_zero,
      transProb_mk]
  -- Now `transProbVec (U p.rep) (U q.rep) = transProb p q` by unitary
  -- preservation of inner products and norms.
  unfold transProb transProbVec
  rw [inner_toEuclideanLin_unitary U p.rep q.rep]
  congr 1
  -- denominator: ‖U v‖ = ‖v‖ via ‖x‖² = re ⟪x,x⟫ and inner preservation.
  have hnorm : ∀ x : EuclideanSpace ℂ ι,
      ‖(Matrix.toEuclideanLin U.val) x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ,
        inner_toEuclideanLin_unitary U x x]
  rw [hnorm, hnorm]

/-! ## Equality and orthogonality characterisations (converse hooks) -/

omit [DecidableEq ι] in
/-- **Coincidence characterisation.** The transition probability is `1` iff
the two projective points are equal. The forward implication is the
Cauchy–Schwarz equality case (`norm_inner_eq_norm_iff`): saturation forces
the representatives to be parallel, hence the same projective point. -/
theorem transProb_eq_one_iff (p q : ℙ ℂ (EuclideanSpace ℂ ι)) :
    transProb p q = 1 ↔ p = q := by
  unfold transProb transProbVec
  have hp : p.rep ≠ 0 := p.rep_ne_zero
  have hq : q.rep ≠ 0 := q.rep_ne_zero
  have hpn : (0:ℝ) < ‖p.rep‖ := norm_pos_iff.mpr hp
  have hqn : (0:ℝ) < ‖q.rep‖ := norm_pos_iff.mpr hq
  have hden : (0:ℝ) < ‖p.rep‖ ^ 2 * ‖q.rep‖ ^ 2 := by positivity
  rw [div_eq_one_iff_eq (ne_of_gt hden)]
  constructor
  · intro h
    -- ‖⟪p,q⟫‖² = ‖p‖²‖q‖²  ⇒  ‖⟪p,q⟫‖ = ‖p‖‖q‖  (both sides nonneg)
    have hnorm : ‖(inner ℂ p.rep q.rep : ℂ)‖ = ‖p.rep‖ * ‖q.rep‖ := by
      have hsq : ‖(inner ℂ p.rep q.rep : ℂ)‖ ^ 2 = (‖p.rep‖ * ‖q.rep‖) ^ 2 := by
        rw [h]; ring
      nlinarith [norm_nonneg (inner ℂ p.rep q.rep : ℂ),
        mul_nonneg hpn.le hqn.le, hsq]
    obtain ⟨r, hr0, hr⟩ := (norm_inner_eq_norm_iff hp hq).mp hnorm
    -- q.rep = r • p.rep with r ≠ 0 ⇒ mk q.rep = mk p.rep ⇒ p = q
    have hmk : Projectivization.mk ℂ q.rep hq = Projectivization.mk ℂ p.rep hp :=
      (Projectivization.mk_eq_mk_iff' ℂ q.rep p.rep hq hp).mpr ⟨r, hr.symm⟩
    rw [q.mk_rep, p.mk_rep] at hmk
    exact hmk.symm
  · intro h
    subst h
    have hnorm : ‖(inner ℂ p.rep p.rep : ℂ)‖ = ‖p.rep‖ ^ 2 := by
      rw [@inner_self_eq_norm_sq_to_K ℂ, norm_pow]; simp
    rw [hnorm]; ring

omit [DecidableEq ι] in
/-- **Orthogonality characterisation.** The transition probability is `0`
iff the representatives are orthogonal. Since both representatives are
nonzero, the denominator is nonzero, so the quotient vanishes iff the
numerator does, i.e. iff `‖⟪p.rep, q.rep⟫‖ = 0`. -/
theorem transProb_eq_zero_iff (p q : ℙ ℂ (EuclideanSpace ℂ ι)) :
    transProb p q = 0 ↔ (inner ℂ p.rep q.rep : ℂ) = 0 := by
  unfold transProb transProbVec
  have hp : p.rep ≠ 0 := p.rep_ne_zero
  have hq : q.rep ≠ 0 := q.rep_ne_zero
  have hden : ‖p.rep‖ ^ 2 * ‖q.rep‖ ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  simp only [hden, or_false, pow_eq_zero_iff (n := 2) (by norm_num), norm_eq_zero]

end Projectivization
