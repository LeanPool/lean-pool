/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.GroupTheory.Coset.Basic

/-! # Reducing one coordinate without changing earlier coordinates -/

@[expose] public section
noncomputable section

/-! ## Triangularity for a single lattice correction

We use the filtration by Lie layers on the whole polynomial Lie algebra.
A right correction in layer k affects the logarithm additively in the
quotient by layer k+1, coefficient by coefficient.
-/

section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}

theorem log_mul_remainder (p q : F.PolynomialOrbit w) {k : ℕ}
    (h : ∀ α, coefficients q.log α ∈ F.layer k) (α : σ →₀ ℕ) :
    coefficients (p * q).log α - (coefficients p.log α + coefficients q.log α) ∈
      F.layer (k + 1) := by
  let P : NilpotentLieFiltration (VectorPolynomial σ ℚ M) s := F.polynomialFiltration
  have hp : p.log ∈ P.layer 1 := by rw [P.one_eq_top]; exact Submodule.mem_top
  have hq : q.log ∈ P.layer k := h
  have hr := lieBCH_sub_add_mem P.lowerCentralSeries_eq_bot
    (P.layerIdeal (k + 1)) p.log q.log (by
      change ⁅p.log, q.log⁆ ∈ P.layer (k + 1)
      simpa only [Nat.add_comm 1 k] using P.lie_mem hp hq)
  change (p * q).log - (p.log + q.log) ∈ F.polynomialLayer (k + 1) at hr
  simpa only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] using hr α

/-- A monomial in a single adapted direction gives a valid orbit. -/
def shift (F : NilpotentLieFiltration M s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (v : M) (h : v ∈ F.layer (Finsupp.weight w α)) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial α v)
    ((F.mem_adaptedSubmodule w _).mp (F.monomial_mem_adaptedSubmodule w α h))

@[simp] theorem shift_log (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) :
    (shift F w α v h).log = monomial α v := rfl

theorem eval_shift (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x (shift F w α v h)).coord =
      (α.prod fun i n => x i ^ n) • v := by
  rw [polynomialOrbitEval_coord, shift_log, eval_monomial]
  simp only [Finsupp.prod, ← Int.cast_pow, ← Int.cast_prod, Int.cast_smul_eq_zsmul]

end Chowla.OrbitReduction

end

open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

/-- A sorted basis indexed by layer, with a common step along all axes
contained in the given subgroup. -/
structure Grid (F : NilpotentLieFiltration M s) (b : Basis (Fin d) ℝ M)
    (Γ : Subgroup F.Group) (ω : Fin d → ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  sorted : Monotone ω
  enters : ∀ j (t : ℝ), t • b j ∈ F.layer (ω j)
  zero : ∀ k j, ω j < k → ∀ v ∈ F.layer k, b.repr v j = 0
  step : ∀ (j : Fin d) (n : ℤ), (⟨((n : ℝ) * B) • b j⟩ : F.Group) ∈ Γ

/-- The two polynomial orbits agree modulo the lattice at every integral input. -/
def Same (Γ : Subgroup F.Group) (p q : F.PolynomialOrbit w) : Prop :=
  ∀ x : σ → ℤ, (QuotientGroup.mk (F.polynomialOrbitEval w x p) : F.Group ⧸ Γ) =
    QuotientGroup.mk (F.polynomialOrbitEval w x q)

/-- Basis coordinate of a coefficient of the polynomial logarithm. -/
def coord (b : Basis (Fin d) ℝ M) (p : F.PolynomialOrbit w) (α : σ →₀ ℕ) (j : Fin d) :=
  b.repr (coefficients p.log α) j

omit [Module ℝ M] in
theorem Same.trans {p q r : F.PolynomialOrbit w} (h : Same Γ p q) (h' : Same Γ q r) :
    Same Γ p r := fun x => (h x).trans (h' x)

omit [Module ℝ M] in
theorem Same.refl (Γ : Subgroup F.Group) (p : F.PolynomialOrbit w) :
    Same Γ p p := fun _ => rfl

theorem round_coeff (hB : 0 < B) (t : ℝ) : ∃ z : ℤ, |t + (z : ℝ) * B| ≤ B := by
  refine ⟨-⌊t / B⌋, ?_⟩
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have h := (le_div_iff₀ hB).mp (Int.floor_le (t / B))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [(div_lt_iff₀ hB).mp (Int.lt_floor_add_one (t / B))]

namespace Grid

theorem coord_mul (H : Grid F b Γ ω B) (p q : F.PolynomialOrbit w)
    {j i : Fin d} (h : ∀ α, coefficients q.log α ∈ F.layer (ω j))
    (hi : i ≤ j) (α : σ →₀ ℕ) :
    coord b (p * q) α i = coord b p α i + coord b q α i := by
  have hz := H.zero (ω j + 1) i (Nat.lt_succ_of_le (H.sorted hi))
    _ (log_mul_remainder p q h α)
  rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hz
  exact sub_eq_zero.mp hz

theorem same_shift (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (z : ℤ) (α : σ →₀ ℕ)
    (hv : ((z : ℝ) * B) • b j ∈ F.layer (Finsupp.weight w α)) :
    Same Γ (p * shift F w α (((z : ℝ) * B) • b j) hv) p := by
  intro x
  rw [map_mul]
  apply QuotientGroup.mk_mul_of_mem
  let m := α.prod fun i n => x i ^ n
  have he : F.polynomialOrbitEval w x (shift F w α (((z : ℝ) * B) • b j) hv) =
      (⟨(((m * z : ℤ) : ℝ) * B) • b j⟩ : F.Group) := by
    apply NilpotentLieBCHGroup.ext
    rw [eval_shift]
    change m • (((z : ℝ) * B) • b j) = (((m * z : ℤ) : ℝ) * B) • b j
    rw [← Int.cast_smul_eq_zsmul ℝ m, Int.cast_mul, mul_assoc, mul_smul (m : ℝ)]
  rw [he]
  exact H.step _ _

/-- One correction controls one monomial in a chosen coordinate.
It preserves all earlier coordinates and all other monomials in this one. -/
theorem move (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (α : σ →₀ ℕ) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ |coord b q α j| ≤ B ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ≠ α) → coord b q β i = coord b p β i := by
  classical
  by_cases hw : Finsupp.weight w α ≤ ω j
  · obtain ⟨z, hz⟩ := round_coeff H.pos (coord b p α j)
    let v := ((z : ℝ) * B) • b j
    have hv : v ∈ F.layer (ω j) := H.enters j _
    let r := shift F w α v (F.antitone hw hv)
    have hr : ∀ β, coefficients r.log β ∈ F.layer (ω j) :=
      F.monomial_mem_polynomialLayer _ α hv
    refine ⟨p * r, H.same_shift p j z α _, ?_, ?_⟩
    · rw [H.coord_mul p r hr le_rfl α]
      simpa [coord, r, v] using hz
    · intro β i hi h
      rw [H.coord_mul p r hr hi β]
      suffices hzero : coord b r β i = 0 by rw [hzero, add_zero]
      by_cases hβ : β = α
      · have hij := h.resolve_right (not_not.mpr hβ)
        simp [coord, r, v, hβ, hij]
      · simp [coord, r, hβ]
  · refine ⟨p, Same.refl Γ p, ?_, fun _ _ _ _ => rfl⟩
    have h := (F.adapted_iff_coefficients w p.log).mp p.adapted α
    rw [coord, H.zero _ _ (lt_of_not_ge hw) _ h, abs_zero]
    exact H.pos.le

end Grid
end Chowla.OrbitReduction
