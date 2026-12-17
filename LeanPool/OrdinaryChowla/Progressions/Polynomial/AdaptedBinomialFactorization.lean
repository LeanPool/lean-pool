/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Binomial
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHChartCutoffSmooth
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution

/-! # Polynomial support boxes and adapted monomial factorizations -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

variable {σ R : Type*} [CommRing R]

/-- Submodule of polynomials whose exponents are bounded coordinatewise by `α`. -/
noncomputable def polynomialSupportBox (α : σ →₀ ℕ) : Submodule R (MvPolynomial σ R) where
  carrier := {p | ∀ β ∈ p.support, β ≤ α}
  zero_mem' := by simp
  add_mem' hp hq := by
    classical
    intro β hβ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
    · exact hp β h
    · exact hq β h
  smul_mem' c p hp := by
    intro β hβ
    exact hp β (MvPolynomial.support_smul hβ)

theorem monomial_mem_polynomialSupportBox {α β : σ →₀ ℕ} (hβα : β ≤ α) (c : R) :
    MvPolynomial.monomial β c ∈ polynomialSupportBox α := by
  classical
  intro γ hγ
  have h : γ = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
  simpa only [h] using hβα

theorem polynomialSupportBox_mono {α β : σ →₀ ℕ} (hαβ : α ≤ β) :
    polynomialSupportBox (R := R) α ≤ polynomialSupportBox β :=
  fun _ hp γ hγ => (hp γ hγ).trans hαβ

theorem mul_mem_polynomialSupportBox {α β : σ →₀ ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ polynomialSupportBox α) (hq : q ∈ polynomialSupportBox β) :
    p * q ∈ polynomialSupportBox (α + β) := by
  classical
  intro γ hγ
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hγ)
  exact add_le_add (hp a ha) (hq b hb)

theorem prod_mem_polynomialSupportBox {κ : Type*} (u : Finset κ)
    (α : κ → σ →₀ ℕ) (p : κ → MvPolynomial σ R)
    (hp : ∀ i ∈ u, p i ∈ polynomialSupportBox (α i)) :
    (∏ i ∈ u, p i) ∈ polynomialSupportBox (∑ i ∈ u, α i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    change MvPolynomial.monomial 0 (1 : R) ∈ polynomialSupportBox 0
    exact monomial_mem_polynomialSupportBox le_rfl 1
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_polynomialSupportBox (hp i (Finset.mem_insert_self ..))
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

theorem finsupp_weight_mono (w : σ → ℕ) {α β : σ →₀ ℕ} (h : α ≤ β) :
    Finsupp.weight w α ≤ Finsupp.weight w β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact Nat.le_add_right _ _

theorem weightedDegree_le_of_mem_polynomialSupportBox (w : σ → ℕ)
    {α : σ →₀ ℕ} {p : MvPolynomial σ R} (hp : p ∈ polynomialSupportBox α) :
    p.weightedTotalDegree w ≤ Finsupp.weight w α := by
  classical
  rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  exact fun β hβ => finsupp_weight_mono w (hp β hβ)

theorem polynomial_aeval_X_mem_supportBox (i : σ) (p : Polynomial R) {n : ℕ}
    (hp : p.natDegree ≤ n) :
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) p ∈
      polynomialSupportBox (Finsupp.single i n) := by
  classical
  rw [Polynomial.aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  rw [MvPolynomial.X_pow_eq_monomial]
  apply monomial_mem_polynomialSupportBox
  have hkn : k ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hp
  intro j
  by_cases h : i = j
  · subst j
    simpa using hkn
  · simp [h]

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial Module
open scoped Manifold ContDiff TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} (F : NilpotentLieFiltration L s)

/-- Group homomorphism evaluating polynomial orbits at a tuple of real arguments. -/
noncomputable def polynomialOrbitRealEval (w : σ → ℕ) (x : σ → ℝ) :
    F.PolynomialOrbit w →* F.Group :=
  (NilpotentLieBCHGroup.map (eval₂Lie (R := ℚ) (L := L) x)).comp
    (F.polynomialSubgroup w).subtype

@[simp] theorem polynomialOrbitRealEval_coord (w : σ → ℕ)
    (p : F.PolynomialOrbit w) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval w x p).coord = eval₂ x p.log := rfl

theorem polynomialOrbitRealEval_integer (w : σ → ℕ) (p : F.PolynomialOrbit w)
    (x : σ → ℤ) :
    F.polynomialOrbitRealEval w (fun i => (x i : ℝ)) p = F.polynomialOrbitEval w x p := by
  apply NilpotentLieBCHGroup.ext
  simpa only [polynomialOrbitRealEval_coord, polynomialOrbitEval_coord,
    map_intCast] using
    eval₂_algebraMap (S := ℝ) (fun i => (x i : ℚ)) p.log

theorem polynomialOrbitRealEval_coordinates [Finite ι] (e : Basis ι ℝ L)
    (w : σ → ℕ) (p : F.PolynomialOrbit w) (x : σ → ℝ) :
    e.equivFun (F.polynomialOrbitRealEval w x p).coord =
      fun i => MvPolynomial.eval x (coordinate (e.coord i).toAddMonoidHom p.log) := by
  let _ := Fintype.ofFinite ι
  funext i
  exact coordinate_eval₂ (e.coord i) x p.log

end Erdos3.NilpotentLieFiltration

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial Module
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem real_adapted_iff_quotient_coordinates {κ : ℕ → Type*}
    (e : ∀ i, Basis (κ i) ℝ ((ℝ ⊗[ℚ] L) ⧸ (F.realLayer (i + 1)).toSubmodule))
    (w : σ → ℕ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    F.realification.Adapted w p ↔ ∀ i j,
      (coordinate ((e i).coord j).toAddMonoidHom
        (VectorPolynomial.map ((F.realLayer (i + 1)).toSubmodule.mkQ.restrictScalars ℚ)
          p)).weightedTotalDegree w ≤ i := by
  unfold Adapted
  apply forall_congr'
  intro i
  exact degreeLE_iff_basis_coordinates (e i) w i _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

/-- Monomial with coefficient in the filtration layer of its weighted degree. -/
structure AdaptedMonomial (w : σ → ℕ) where
  /-- Finitely supported tuple of exponents of the adapted monomial. -/
  exponent : σ →₀ ℕ
  /-- Lie algebra coefficient of the monomial in the layer prescribed by its weight. -/
  coefficient : L
  coefficient_mem : coefficient ∈ F.layer (Finsupp.weight w exponent)

namespace AdaptedMonomial

variable {F} {w : σ → ℕ}

/-- The monomial viewed as an element of the Lie algebra of adapted polynomials. -/
noncomputable def logarithm (u : F.AdaptedMonomial w) : F.adaptedLieSubalgebra w :=
  ⟨monomial u.exponent u.coefficient,
    F.monomial_mem_adaptedSubmodule w u.exponent u.coefficient_mem⟩

@[simp] theorem coe_logarithm (u : F.AdaptedMonomial w) :
    (u.logarithm : VectorPolynomial σ ℚ L) = monomial u.exponent u.coefficient := rfl

end AdaptedMonomial

/-- Homomorphism from the BCH group of adapted polynomials to the polynomial orbit group. -/
noncomputable def adaptedBCHToOrbit (w : σ → ℕ) :
    (F.adaptedPolynomialFiltration w).Group →* F.PolynomialOrbit w :=
  (NilpotentLieBCHGroup.map (hnil := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := VectorPolynomial.lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot)
    (F.adaptedLieSubalgebra w).incl).codRestrict _ (fun g => g.coord.property)

namespace AdaptedMonomial

variable {F} {w : σ → ℕ}

/-- Polynomial orbit whose logarithm is the given adapted monomial. -/
noncomputable def orbit (u : F.AdaptedMonomial w) : F.PolynomialOrbit w :=
  F.adaptedBCHToOrbit w ⟨u.logarithm⟩

@[simp] theorem orbit_log (u : F.AdaptedMonomial w) :
    u.orbit.log = monomial u.exponent u.coefficient := rfl

theorem eval_coord (u : F.AdaptedMonomial w) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x u.orbit).coord =
      (u.exponent.prod fun i n => (x i : ℚ) ^ n) • u.coefficient := by
  rw [polynomialOrbitEval_coord, orbit_log, eval_monomial]

end AdaptedMonomial

theorem exists_layerwise_monomial_sum (w : σ → ℕ) (i : ℕ)
    (p : F.adaptedLieSubalgebra w) (hp : p ∈ (F.adaptedPolynomialFiltration w).layer i) :
    ∃ xs : List (F.adaptedLieSubalgebra w),
      (∀ q ∈ xs, q ∈ Set.range (AdaptedMonomial.logarithm (F := F) (w := w)) ∧
        q ∈ (F.adaptedPolynomialFiltration w).layer i) ∧ xs.sum = p := by
  classical
  let m (α : σ →₀ ℕ) : F.AdaptedMonomial w :=
    ⟨α, coefficients (p : VectorPolynomial σ ℚ L) α, p.property α⟩
  let xs := (coefficients (p : VectorPolynomial σ ℚ L)).support.toList.map
    (fun α => (m α).logarithm)
  refine ⟨xs, ?_, ?_⟩
  · intro q hq
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hq
    refine ⟨⟨m α, rfl⟩, ?_⟩
    change monomial α (coefficients (p : VectorPolynomial σ ℚ L) α) ∈ F.polynomialLayer i
    exact F.monomial_mem_polynomialLayer i α (hp α)
  · apply Subtype.val_injective
    change (F.adaptedLieSubalgebra w).incl xs.sum = (p : VectorPolynomial σ ℚ L)
    rw [map_list_sum]
    simp only [xs, List.map_map, Function.comp_def]
    change ((coefficients (p : VectorPolynomial σ ℚ L)).support.toList.map
      (fun α => monomial (R := ℚ) α (coefficients (p : VectorPolynomial σ ℚ L) α))).sum = _
    rw [Finset.sum_map_toList]
    exact sum_monomial_coefficients _

theorem exists_monomial_factorization (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedMonomial w), (xs.map AdaptedMonomial.orbit).prod = p := by
  let a : F.adaptedLieSubalgebra w := ⟨p.log, p.property⟩
  obtain ⟨xs, hxs⟩ := (F.adaptedPolynomialFiltration w).exists_product_of_layerwise_range
    AdaptedMonomial.logarithm (fun i _ q hq => F.exists_layerwise_monomial_sum w i q hq) a
  refine ⟨xs, ?_⟩
  have h := congrArg (F.adaptedBCHToOrbit w) hxs
  rw [map_list_prod] at h
  have ha : F.adaptedBCHToOrbit w ⟨a⟩ = p := by
    apply Subtype.val_injective
    apply NilpotentLieBCHGroup.ext
    rfl
  rw [ha] at h
  change (xs.map (fun u => F.adaptedBCHToOrbit w ⟨u.logarithm⟩)).prod = p
  simpa only [List.map_map, Function.comp_def] using h

theorem exists_monomial_factorization_eval (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedMonomial w), ∀ x : σ → ℤ,
      (xs.map (fun u => F.polynomialOrbitEval w x u.orbit)).prod = F.polynomialOrbitEval w x p := by
  obtain ⟨xs, hxs⟩ := F.exists_monomial_factorization w p
  refine ⟨xs, fun x => ?_⟩
  have h := congrArg (F.polynomialOrbitEval w x) hxs
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

section Real

variable [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]

theorem AdaptedMonomial.evalReal_coord {F : NilpotentLieFiltration L s} {w : σ → ℕ}
    (u : F.AdaptedMonomial w) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval w x u.orbit).coord =
      (u.exponent.prod fun i n => x i ^ n) • u.coefficient := by
  rw [polynomialOrbitRealEval_coord, AdaptedMonomial.orbit_log, eval₂_monomial]

theorem exists_monomial_factorization_evalReal (w : σ → ℕ) (p : F.PolynomialOrbit w) :
    ∃ xs : List (F.AdaptedMonomial w), ∀ x : σ → ℝ,
      (xs.map (fun u => F.polynomialOrbitRealEval w x u.orbit)).prod =
        F.polynomialOrbitRealEval w x p := by
  obtain ⟨xs, hxs⟩ := F.exists_monomial_factorization w p
  refine ⟨xs, fun x => ?_⟩
  have h := congrArg (F.polynomialOrbitRealEval w x) hxs
  simpa only [map_list_prod, List.map_map, Function.comp_def] using h

end Real

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F G : NilpotentLieFiltration L s) (hGF : G = F) (w : σ → ℕ)

/-- Transport a real polynomial orbit across an equality of filtrations. -/
noncomputable def realPolynomialOrbitChangeFiltration
    (orbit : F.realification.PolynomialOrbit w) : G.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog orbit.log (by rw [hGF]; exact orbit.adapted)

@[simp] theorem realPolynomialOrbitChangeFiltration_log
    (orbit : F.realification.PolynomialOrbit w) :
    (F.realPolynomialOrbitChangeFiltration G hGF w orbit).log = orbit.log := rfl

theorem realPolynomialOrbitChangeFiltration_realEval
    (orbit : F.realification.PolynomialOrbit w) (t : σ → ℝ) :
    G.realification.polynomialOrbitRealEval w t
      (F.realPolynomialOrbitChangeFiltration G hGF w orbit) =
        F.realification.polynomialOrbitRealEval w t orbit := by
  apply NilpotentLieBCHGroup.ext
  rfl

theorem realPolynomialOrbitChangeFiltration_eval
    (orbit : F.realification.PolynomialOrbit w) (t : σ → ℤ) :
    G.realification.polynomialOrbitEval w t
      (F.realPolynomialOrbitChangeFiltration G hGF w orbit) =
        F.realification.polynomialOrbitEval w t orbit := by
  apply NilpotentLieBCHGroup.ext
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem tensor_adapted_of_supportBox (w : σ → ℕ) {α : σ →₀ ℕ}
    {q : MvPolynomial σ ℚ} (hq : q ∈ polynomialSupportBox α) {a : L}
    (ha : a ∈ F.layer (Finsupp.weight w α)) : F.Adapted w (q ⊗ₜ[ℚ] a) := by
  apply (F.adapted_iff_coefficients w _).mpr
  intro β
  rw [coefficients_tmul]
  by_cases hc : q.coeff β = 0
  · simp [hc]
  · apply Submodule.smul_mem
    exact F.antitone (finsupp_weight_mono w (hq β (MvPolynomial.mem_support_iff.mpr hc))) ha

theorem tensor_mem_polynomialLayer (i : ℕ) (q : MvPolynomial σ ℚ) {a : L}
    (ha : a ∈ F.layer i) : q ⊗ₜ[ℚ] a ∈ F.polynomialLayer i := by
  intro β
  rw [coefficients_tmul]
  exact (F.layer i).smul_mem _ ha

/-- Multivariate binomial term with coefficient in the layer of its weighted degree. -/
structure AdaptedBinomial (w : σ → ℕ) where
  /-- Orders of the binomial polynomials in the individual variables. -/
  exponent : σ →₀ ℕ
  /-- Lie algebra coefficient in the layer indexed by the weighted sum of binomial orders. -/
  coefficient : L
  coefficient_mem : coefficient ∈ F.layer (Finsupp.weight w exponent)

namespace AdaptedBinomial

variable {F} {w : σ → ℕ}

/-- Multiply the coefficient of an adapted binomial term by a rational scalar. -/
def scale (c : ℚ) (u : F.AdaptedBinomial w) : F.AdaptedBinomial w where
  exponent := u.exponent
  coefficient := c • u.coefficient
  coefficient_mem := (F.layer _).smul_mem c u.coefficient_mem

end AdaptedBinomial
end Erdos3.NilpotentLieFiltration

end

end OAI
