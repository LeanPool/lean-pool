/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.QuotientModel
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealificationModuleTopology
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.IdealInvariantNiltestBudget
public import LeanPool.OrdinaryChowla.Transport.Orbit
public import LeanPool.OrdinaryChowla.Vertical.Combination
public import LeanPool.OrdinaryChowla.Vertical.Dichotomy
public import LeanPool.OrdinaryChowla.Vertical.Statement
public import Mathlib.Algebra.Polynomial.BigOperators
import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform vertical reduction at polynomial logarithmic cost -/

@[expose] public section
noncomputable section

/-! ## Descending all invariant modes to one smaller model -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

open Module LocalLift RationalFilteredNilmanifold

/-- Exponent controlling the complexity of a niltest descending through an ideal. -/
def dropExponent (s : ℕ) : ℕ := Classical.choose (exists_idealInvariant_niltest_budget.{0, 0} s)

theorem dropExponent_two (s : ℕ) : 2 ≤ dropExponent s :=
  (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0, 0} s)).1

/-- Cost of passing the invariant niltest to the quotient. -/
def dropCost (s : ℕ) (p : ℝ) : ℝ :=
  (quotientHeight p + 2) ^ dropExponent s

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem dropCost_ge (s : ℕ) (hp : 0 ≤ p) : quotientHeight p ≤ dropCost s p :=
  le_power_budget (hp.trans (quotientHeight_ge hp))
    (show 1 ≤ dropExponent s by have := dropExponent_two s; omega)

private theorem dim_lt (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v, w⁆ = 0)
    {n : ℕ} (E : RationalFilteredNilmanifold (G.L ⧸ centralIdeal v hz) s n) : n < d := by
  let I := centralIdeal v hz
  have : Module.Finite ℚ G.L := Module.Finite.of_basis G.model.basis
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := central_mem v hz
    rw [he] at hm
    exact hv (by simpa using hm)
  have hq : finrank ℚ (G.L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ G.L :=
    I.toSubmodule.finrank_quotient_add_finrank
  have h₁ : finrank ℚ G.L = d := by rw [finrank_eq_card_basis G.model.basis, Fintype.card_fin]
  have h₂ : finrank ℚ (G.L ⧸ I) = n := by rw [finrank_eq_card_basis E.basis, Fintype.card_fin]
  omega

/-- A single rational kernel line suffices to descend every retained test.
The block cutoffs, multipliers and words are unchanged. -/
theorem many_drop (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v, w⁆ = 0)
    (hp : 0 ≤ p) (hG : G.model.GeometryComplexityLE p)
    (hb : ∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ p)
    (h : D.Many (exp p) (fun u f => ∃ t : Nil G, Native G D.h p u f t ∧ Invariant G v t))
    (hcost : dropCost s p ≤ q) :
    ∃ n < d, ∃ E : Geometry s n,
      E.model.GeometryComplexityLE q ∧ D.Many (exp q) (NativeTest E D.h q) := by
  classical
  let I := centralIdeal v hz
  obtain ⟨n, _, B, hF, hΓ, hB, he⟩ := quotient_model G.model v I rfl hp hG hb
  let : FiniteDimensional ℚ (G.L ⧸ I) := B.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (G.L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (G.L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (G.L ⧸ I)) := realification_moduleTopology_t2 B.basis
  let E : Geometry s n := { L := G.L ⧸ I, model := B }
  have hq := (dropCost_ge s hp).trans hcost
  have hpq := (quotientHeight_ge hp).trans hq
  refine ⟨n, dim_lt (G:=G) v hv hz B, E, GeometryComplexityLE.mono B hB hq, ?_⟩
  apply (h.mono (exp_le_exp.mpr hpq)).map
  rintro u f _ ⟨t, ht, hi⟩
  have hI : G.model.filtration.layer (s + 1) ≤ I.toSubmodule :=
    by rw [G.model.filtration.terminal]; exact bot_le
  obtain ⟨U, _, hu, hU, _, heval, _⟩ := (Classical.choose_spec
    (exists_idealInvariant_niltest_budget.{0, 0}
    s)).2
    G.model I hI B hF hΓ t (quotientHeight p) (hp.trans (quotientHeight_ge hp))
    (ht.complexity.mono (quotientHeight_ge hp)) hB (fun i j => he j i) hi
  obtain ⟨l, r, m, hl, hr, hu', hm, hmb, ψ, hψ, hψ', hf⟩ := ht.data
  refine ⟨U, hU.mono hcost, hu.le.trans ht.norm, l, r, m, hl, hr, hu', hm,
    hmb.trans (exp_le_exp.mpr hpq), ψ, hψ, hψ', fun n => ?_⟩
  change f n = if n ∈ Ico l r then ψ n * U.eval (fun _ => n) else 0
  rw [heval, hf]

end Chowla.Vertical

end

/-! ## Scalar projection of a one-variable vector polynomial -/

section

open Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators
namespace Chowla.Vertical
open Transport

theorem scalar_orbit {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : V →ₗ[ℚ] ℝ) (P : VectorPolynomial Unit ℚ V) {s : ℕ}
    (hd : DegreeLE (fun _ => 1) s P) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧ ∀ n : ℤ,
      L (eval (fun _ => (n : ℚ)) P) = Q.eval (n : ℝ) := by
  classical
  let f (a : Unit →₀ ℕ) := Polynomial.monomial (deg a) (L (coefficients P a))
  refine ⟨∑ a ∈ (coefficients P).support, f a,
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha =>
      (Polynomial.natDegree_monomial_le _).trans ((degreeLE_iff _ _ _).mp hd a ha)), ?_⟩
  intro n
  have ha (a : Unit →₀ ℕ) : (a.prod fun _ i => (n : ℚ) ^ i) = (n : ℚ) ^ deg a := by
    conv_lhs => rw [← monoIndex_deg a]
    simp only [monoIndex, unitMonomial, Finsupp.prod_single_index, pow_zero]
  conv_lhs => rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum, map_sum, eval_monomial, ha, map_smul, Polynomial.eval_finsetSum,
    f, Polynomial.eval_monomial]
  exact sum_congr rfl fun a _ => by simp [Rat.smul_def, mul_comm]

end Chowla.Vertical

end

/-! ## The scalar polynomial in an abelian central mode -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

open Module NilpotentLieBCHGroup

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem abelian_mode (hcomm : ∀ x y : G.L, ⁅x, y⁆ = 0) (k : Fin d → ℤ)
    {t : Nil G} (ht : Mode G G.model.basis k t) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℤ,
      t.eval (fun _ => n) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase
          (P.eval (n : ℝ)) := by
  classical
  let m i := Central.period G.model (G.model.basis i)
  let e := G.model.basis.baseChange ℝ
  let L : (ℝ ⊗[ℚ] G.L) →ₗ[ℝ] ℝ := ∑ i, ((k i : ℝ) / m i) • e.coord i
  have hL (v : ℝ ⊗[ℚ] G.L) : L v = ∑ i, (k i : ℝ) * (e.repr v i / m i) := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hobs (g : G.model.RealGroup) :
      t.observable (QuotientGroup.mk g) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (L g.coord) := by
    let a (i : Fin d) := e.repr g.coord i / m i
    have hcoord : (∑ i, a i • Central.direction G.model (G.model.basis i)) = g.coord := by
      refine (sum_congr rfl (fun i _ => ?_)).trans (e.sum_repr _)
      have hm : (m i : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Central.period_pos G.model (G.model.basis i)).ne'
      rw [Central.direction_eq, smul_smul, show a i = e.repr g.coord i / m i from rfl,
        div_mul_cancel₀ _ hm]
      exact congrArg (fun w => e.repr g.coord i • w) (Basis.baseChange_apply ℝ G.model.basis i).symm
    have hh := ht.sum_character (fun i => hcomm (G.model.basis i)) a univ
      (QuotientGroup.mk (1 : G.model.RealGroup))
    rw [hcoord, show (⟨g.coord⟩ : G.model.RealGroup) = g from rfl,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hh
    rw [hh, hL, mul_comm]
    exact rfl
  obtain ⟨P, hP, he⟩ := scalar_orbit (L.restrictScalars ℚ) t.orbit.log t.orbit.degreeLE
  refine ⟨P, hP, fun n => ?_⟩
  rw [RationalFilteredNilmanifold.Niltest.eval, hobs,
    NilpotentLieFiltration.polynomialOrbitEval_coord, ← he]
  rfl

theorem many_abelian (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ∀ x y : G.L, ⁅x, y⁆ = 0)
    (hq : modeCost p ≤ q) :
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) := by
  have hv (i j : Fin d) : rationalLogHeight (G.model.basis.repr (G.model.basis i) j) ≤ p := by
    rw [Basis.repr_self_apply]
    split <;> simpa [rationalLogHeight] using (zero_le_one.trans hp)
  obtain ⟨k, _, hk⟩ := many_modes hd hy h hp hG le_rfl G.model.basis
    (fun i => hcomm (G.model.basis i)) hv hq
  apply hk.map
  rintro u f _ ⟨t, ht, hm⟩
  obtain ⟨P, hP, he⟩ := abelian_mode hcomm k hm
  obtain ⟨l, r, m, hl, hr, ht', hpos, hb, ψ, hper, hunit, hf⟩ := ht.data
  let z := t.observable (QuotientGroup.mk (1 : G.model.RealGroup))
  have hz : ‖z‖ ≤ 1 := (t.norm_le _).trans (by exact_mod_cast ht.norm)
  refine ⟨P, hP, l, r, m, hl, hr, ht', hpos, hb, fun n => ψ n * z, ?_, ?_, ?_⟩
  · intro n
    exact congrArg (fun w => w * z) (hper n)
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hunit n)
  · intro n
    simp only [hf n, he, Int.cast_natCast, z, mul_assoc]

end Chowla.Vertical

end

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

open RationalFilteredNilmanifold LocalLift

/-- Complexity bound for the kernel constructed after frequency extraction. -/
def kernelCost (p : ℝ) := (frequencyCost ((p + 4) ^ 14) + 4) ^ 4

theorem kernelCost_ge {p : ℝ} (hp : 1 ≤ p) : modeCost ((p + 4) ^ 14) ≤ kernelCost p := by
  let a := (p + 4) ^ 14
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : modeCost a ≤ frequencyCost a := (le_add_of_nonneg_right ha).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hf := ha.trans ((modeCost_ge ha).trans hm)
  exact hm.trans ((show frequencyCost a ≤ frequencyCost a + 4 by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ frequencyCost a + 4) (by decide)))

theorem reduction_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → dropCost s (kernelCost p) ≤ (p + C) ^ C := by
  let a : Polynomial ℕ := (Polynomial.X + 4) ^ 14
  let b := a ^ 2 + 3 * a + 4
  let c := a + 1 + 2 * b * (2 * b + 2) ^ 4 + (2 * b + 2) ^ 4
  let f := c + a + a ^ 2
  let g := (f + 4) ^ 4
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    ((((g + 3) ^ 51 + 2) ^ 9 + 2) ^ dropExponent s)
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [dropCost, quotientHeight, kernelCost, frequencyCost, modeCost, a, b, c, f, g,
    Polynomial.eval₂_pow] using h p hp

/-- The terminal trichotomy. The cost is independent of ambient dimension,
the central basis, the number of blocks and the observable list. -/
theorem reduction (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Reduction s C := by
  obtain ⟨C, hC, hcost⟩ := reduction_bound s
  refine ⟨C, hC, ?_⟩
  intro d G D p hp hd hy hG h
  let a := (p + 4) ^ 14
  have hpa : p ≤ a :=
    (show p ≤ p + 4 by linarith).trans (le_self_pow₀ (by linarith : 1 ≤ p + 4) (by decide))
  have hp₀ := zero_le_one.trans hp
  have hak : a ≤ kernelCost p := (modeCost_ge (hp₀.trans hpa)).trans (kernelCost_ge hp)
  have hpk := hpa.trans hak
  have hk₀ := hp₀.trans hpk
  have hcost' := hcost p hp₀
  have hkq := ((quotientHeight_ge hk₀).trans (dropCost_ge s hk₀)).trans hcost'
  by_cases hcomm : ∀ x y : G.L, ⁅x, y⁆ = 0
  · exact Or.inl (many_abelian hd hy (many_mono h hpa) (hp.trans hpa)
      (GeometryComplexityLE.mono G.model hG hpa) hcomm ((kernelCost_ge hp).trans hkq))
  rcases many_central hd hy h hp hG hcomm (q:=kernelCost p) le_rfl with
    ⟨v, hv, hz, hb, hm⟩ | ⟨hr, hm⟩
  · exact Or.inr (Or.inl (many_drop v hv hz hk₀
      (GeometryComplexityLE.mono G.model hG hpk) hb hm hcost'))
  · refine Or.inr (Or.inr ⟨hcomm, hr, (hm.mono (exp_le_exp.mpr hkq)).map ?_⟩)
    rintro u f _ ⟨t, ht, ht'⟩
    exact ⟨t, ht.mono hkq, ht'⟩

end Chowla.Vertical
