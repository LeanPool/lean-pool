/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.Integral
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Integral
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Symbolic expectations for the Stein interpolation

The interpolation is computed in `MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))`:
polynomials in the Gaussian variable `g` whose coefficients are polynomials in `x` (for `Y`),
themselves with coefficients polynomials in `v`.

* **Coefficient maps** (`SoS.AntiConcentration.Interp.coeffMap`): a linear map `φ` applied to
  the coefficients. It commutes with sums, scalars, `X a * ·`, partial derivatives, Gaussian
  expectations, and moment expectations (`SoS.AntiConcentration.Interp.expect_coeffMap`,
  `SoS.AntiConcentration.Interp.momentExpect_coeffMap`), does not raise the degree, and
  `eval x (coeffMap ψ K) = ψ (K(x))` (`SoS.AntiConcentration.Interp.eval_coeffMap`).
* **Degree in `x`** (`SoS.AntiConcentration.Interp.XDegLE`): every coefficient in `g` has degree
  at most `d` in `x`; stable under sums, products, powers, and substitution into a real polynomial
  (`SoS.AntiConcentration.Interp.XDegLE.aeval`), and then `E_g F` has degree at most `d`
  (`SoS.AntiConcentration.Interp.totalDegree_expect_le`).
* **Gaussian expectations as integrals**
  (`SoS.AntiConcentration.Interp.integrable_integral_evG`): for linear `Λ`,
  `∫ Λ(K(g)) dN(0, 1) = Λ(E_g K)`, so `x ↦ ∫ Λ(F(x, g)) dN(0, 1)` is the real polynomial
  `coeffMap Λ (E_g F)` (`SoS.AntiConcentration.Interp.eval_coeffMap_expect`); `evX`, `evG`, and
  `ev` evaluate `x` and `g`.
* **Expectations as integrals** (`SoS.AntiConcentration.Interp.apply_momentExpect_expect`): for a
  Stein pair of order `m` and `F` of degree at most `2m` in `x`,
  `Λ(E_x E_g F) = ∫ ∫ Λ(F(Y, g)) dN(0, 1) dP`, with `E_x` the moments of `Y`. Polynomials of
  degree at most `2m` in `Y` are integrable, and those of degree at most `m` square integrable.

**Proof sketch.** The Gaussian identity holds for monomials `g^k r`, by the Gaussian moments, and
is additive. A monomial of degree at most `2m` in `Y` is integrable as `E ‖Y‖^{2m} < ∞`, so
`E_x` of the coefficients is the integral against the law of `Y`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration.Interp

open Conditioning

section CoeffMap

variable {σ R R' : Type*} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']

/-- A linear map applied to the coefficients of a polynomial. -/
noncomputable def coeffMap (φ : R →ₗ[ℝ] R') (K : MvPolynomial σ R) : MvPolynomial σ R' :=
  ∑ β ∈ K.support, monomial β (φ (K.coeff β))

variable (φ : R →ₗ[ℝ] R')

@[simp] theorem coeff_coeffMap (K : MvPolynomial σ R) (β : σ →₀ ℕ) :
    (coeffMap φ K).coeff β = φ (K.coeff β) := by
  classical
  rw [coeffMap, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem coeffMap_add (K K' : MvPolynomial σ R) :
    coeffMap φ (K + K') = coeffMap φ K + coeffMap φ K' := by
  ext β; simp

theorem coeffMap_smul (c : ℝ) (K : MvPolynomial σ R) :
    coeffMap φ (c • K) = c • coeffMap φ K := by
  ext β; simp

theorem coeffMap_sum {κ : Type*} (s : Finset κ) (K : κ → MvPolynomial σ R) :
    coeffMap φ (∑ k ∈ s, K k) = ∑ k ∈ s, coeffMap φ (K k) := by
  ext β; simp [map_sum]

theorem support_coeffMap_subset (K : MvPolynomial σ R) : (coeffMap φ K).support ⊆ K.support := by
  intro β hβ
  rw [mem_support_iff] at hβ ⊢
  intro h
  rw [coeff_coeffMap, h, map_zero] at hβ
  exact hβ rfl

theorem totalDegree_coeffMap_le (K : MvPolynomial σ R) :
    (coeffMap φ K).totalDegree ≤ K.totalDegree :=
  Finset.sup_mono (support_coeffMap_subset φ K)

theorem coeffMap_X_mul (a : σ) (K : MvPolynomial σ R) :
    coeffMap φ (X a * K) = X a * coeffMap φ K := by
  classical
  ext β
  rw [coeff_coeffMap, coeff_X_mul', coeff_X_mul']
  split_ifs <;> simp

theorem pderiv_coeffMap (i : σ) (K : MvPolynomial σ R) :
    pderiv i (coeffMap φ K) = coeffMap φ (pderiv i K) := by
  classical
  ext β
  rw [coeff_pderiv, coeff_coeffMap, coeff_coeffMap, coeff_pderiv]
  have h : ∀ (c : R) (n : ℕ), φ (c * ((n : R) + 1)) = φ c * ((n : R') + 1) := by
    intro c n
    rw [show ((n : R) + 1) = algebraMap ℝ R ((n : ℝ) + 1) by simp, mul_comm, ← Algebra.smul_def,
      map_smul, Algebra.smul_def, mul_comm]
    simp
  exact (h _ _).symm

theorem momentExpect_coeffMap (M : (σ →₀ ℕ) → ℝ) (F : MvPolynomial σ R) :
    momentExpect M (coeffMap φ F) = φ (momentExpect M F) := by
  rw [momentExpect, momentExpect, sum_subset (support_coeffMap_subset φ F)
    fun β _ hβ ↦ by rw [notMem_support_iff.1 hβ, smul_zero]]
  simp [map_sum, map_smul]

theorem expect_coeffMap (F : MvPolynomial σ R) :
    Gaussian.expect (coeffMap φ F) = φ (Gaussian.expect F) :=
  momentExpect_coeffMap φ Gaussian.moment F

theorem eval_coeffMap (ψ : R →ₗ[ℝ] ℝ) (x : σ → ℝ) (K : MvPolynomial σ R) :
    eval x (coeffMap ψ K) = ψ (eval (fun i ↦ algebraMap ℝ R (x i)) K) := by
  rw [coeffMap, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [eval_monomial, Finsupp.prod]
  simp only [← map_pow, ← map_prod, mul_comm (K.coeff β), ← Algebra.smul_def, map_smul,
    smul_eq_mul]
  ring

end CoeffMap

section XDeg

variable {ι : Type*} {S : Type*} [CommRing S]

/-- All coefficients of a polynomial in one variable `g` over `MvPolynomial ι S` have degree at
most `d` in the variables `x` of `ι`. -/
def XDegLE (d : ℕ) (F : MvPolynomial (Fin 1) (MvPolynomial ι S)) : Prop :=
  ∀ s, (F.coeff s).totalDegree ≤ d

theorem XDegLE.mono {d d' : ℕ} {F : MvPolynomial (Fin 1) (MvPolynomial ι S)} (h : XDegLE d F)
    (hd : d ≤ d') : XDegLE d' F :=
  fun s ↦ (h s).trans hd

theorem xDegLE_C {d : ℕ} {b : MvPolynomial ι S} (hb : b.totalDegree ≤ d) :
    XDegLE d (C b : MvPolynomial (Fin 1) (MvPolynomial ι S)) := by
  intro s
  rw [coeff_C]
  split_ifs
  · exact hb
  · simp

theorem xDegLE_X : XDegLE 0 (X 0 : MvPolynomial (Fin 1) (MvPolynomial ι S)) := by
  intro s
  rw [coeff_X]
  split_ifs <;> simp

theorem XDegLE.mul {d d' : ℕ} {F F' : MvPolynomial (Fin 1) (MvPolynomial ι S)} (h : XDegLE d F)
    (h' : XDegLE d' F') : XDegLE (d + d') (F * F') := by
  intro s
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun x _ ↦ totalDegree_mul_le_of_le (h _) (h' _)

theorem XDegLE.sum {κ : Type*} (t : Finset κ) {d : ℕ}
    {F : κ → MvPolynomial (Fin 1) (MvPolynomial ι S)} (h : ∀ k ∈ t, XDegLE d (F k)) :
    XDegLE d (∑ k ∈ t, F k) := by
  intro s
  rw [coeff_sum]
  exact totalDegree_finsetSum_le fun k hk ↦ h k hk s

theorem XDegLE.pow {d : ℕ} {F : MvPolynomial (Fin 1) (MvPolynomial ι S)} (h : XDegLE d F)
    (n : ℕ) : XDegLE (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using xDegLE_C (S := S) (b := 1) (by simp)
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul h

variable [Algebra ℝ S]

theorem XDegLE.smul {d : ℕ} {F : MvPolynomial (Fin 1) (MvPolynomial ι S)} (h : XDegLE d F)
    (c : ℝ) : XDegLE d (c • F) := by
  intro s
  rw [AddMonoidAlgebra.coeff_smul_apply]
  exact (totalDegree_smul_le _ _).trans (h s)

theorem XDegLE.aeval {e : ℕ} {W : MvPolynomial (Fin 1) (MvPolynomial ι S)} (hW : XDegLE e W)
    (p : MvPolynomial (Fin 1) ℝ) : XDegLE (p.totalDegree * e) (aeval (fun _ ↦ W) p) := by
  conv => arg 2; rw [p.as_sum]
  rw [map_sum]
  refine XDegLE.sum _ fun s hs ↦ ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_one]
  have h0 : XDegLE 0 (algebraMap ℝ (MvPolynomial (Fin 1) (MvPolynomial ι S)) (p.coeff s)) := by
    rw [MvPolynomial.algebraMap_apply]
    exact xDegLE_C (by simp [MvPolynomial.algebraMap_apply])
  have hs' : s 0 ≤ p.totalDegree := by
    have := le_totalDegree hs
    simpa [Finsupp.degree, Finsupp.sum_fintype] using this
  simpa using (h0.mul (hW.pow (s 0))).mono (by simpa using Nat.mul_le_mul_right e hs')

theorem totalDegree_expect_le {d : ℕ} {F : MvPolynomial (Fin 1) (MvPolynomial ι S)}
    (h : XDegLE d F) : (Gaussian.expect F).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun s _ ↦ (totalDegree_smul_le _ _).trans (h s)

end XDeg

section Eval

variable {ι : Type*}

/-- Evaluation of the variables `x` at a point. -/
noncomputable def evX (x : ι → ℝ) : MvPolynomial ι (MvPolynomial ι ℝ) →ₐ[ℝ] MvPolynomial ι ℝ :=
  (aeval (R := MvPolynomial ι ℝ) fun i ↦ C (x i)).restrictScalars ℝ

/-- Evaluation of the Gaussian variable at a point. -/
noncomputable def evG (g : ℝ) : MvPolynomial (Fin 1) (MvPolynomial ι ℝ) →ₐ[ℝ] MvPolynomial ι ℝ :=
  (aeval (R := MvPolynomial ι ℝ) fun _ ↦ C g).restrictScalars ℝ

/-- Evaluation of the variables `x` and of the Gaussian variable. -/
noncomputable def ev (x : ι → ℝ) (g : ℝ) :
    MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)) →ₐ[ℝ] MvPolynomial ι ℝ :=
  (evG g).comp (mapAlgHom (evX x))

@[simp] theorem evX_C (x : ι → ℝ) (c : MvPolynomial ι ℝ) : evX x (C c) = c := by
  simp [evX]

@[simp] theorem evX_X (x : ι → ℝ) (i : ι) : evX x (X i) = C (x i) := by
  simp [evX]

theorem evX_apply (x : ι → ℝ) (K : MvPolynomial ι (MvPolynomial ι ℝ)) :
    evX x K = eval (fun i ↦ C (x i)) K := by
  simp [evX]

@[simp] theorem ev_C (x : ι → ℝ) (g : ℝ) (b : MvPolynomial ι (MvPolynomial ι ℝ)) :
    ev x g (C b) = evX x b := by
  simp [ev, evG]

@[simp] theorem ev_X (x : ι → ℝ) (g : ℝ) : ev x g (X 0) = C g := by
  simp [ev, evG]

/-- **Gaussian expectations as integrals**: `∫ Λ(K(g)) dN(0, 1) = Λ(E_g K)`, an integrable
function of `g`. -/
theorem integrable_integral_evG (Λ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (K : MvPolynomial (Fin 1) (MvPolynomial ι ℝ)) :
    Integrable (fun g ↦ Λ (evG g K)) (gaussianReal 0 1) ∧
      ∫ g, Λ (evG g K) ∂gaussianReal 0 1 = Λ (Gaussian.expect K) := by
  induction K using MvPolynomial.induction_on' with
  | monomial s r =>
    have h : ∀ g, Λ (evG g (monomial s r)) = g ^ (s 0) * Λ r := by
      intro g
      have hp : (s.prod fun _ k ↦ (C g : MvPolynomial ι ℝ) ^ k) = C (g ^ s 0) := by
        rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_one, map_pow]
      simp only [evG, AlgHom.coe_restrictScalars', aeval_monomial, Algebra.algebraMap_self,
        RingHom.id_apply, hp]
      rw [mul_comm, C_mul', map_smul, smul_eq_mul]
    simp_rw [h]
    refine ⟨(Gaussian.integrable_pow_gaussianReal _).mul_const _, ?_⟩
    rw [integral_mul_const, Gaussian.integral_pow_gaussianReal, Gaussian.expect_monomial,
      map_smul, smul_eq_mul]
    congr 1
    simp [Gaussian.moment, Finsupp.prod_fintype _ _ fun _ ↦ Gaussian.moment1_zero]
  | add K K' hK hK' =>
    simp only [map_add]
    exact ⟨hK.1.add hK'.1, by
      rw [integral_add hK.1 hK'.1, hK.2, hK'.2, Gaussian.expect_add, map_add]⟩

/-- The Gaussian average keeping `x`: `x ↦ ∫ Λ(F(x, g)) dN(0, 1)`, a real polynomial in `x`. -/
theorem eval_coeffMap_expect (Λ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (x : ι → ℝ)
    (F : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    eval x (coeffMap Λ (Gaussian.expect F)) = ∫ g, Λ (ev x g F) ∂gaussianReal 0 1 := by
  rw [eval_coeffMap]
  simp only [MvPolynomial.algebraMap_eq, ← evX_apply]
  rw [← Gaussian.expect_map_algHom, ← (integrable_integral_evG Λ _).2]
  rfl

theorem integrable_ev (Λ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (x : ι → ℝ)
    (F : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    Integrable (fun g ↦ Λ (ev x g F)) (gaussianReal 0 1) :=
  (integrable_integral_evG Λ _).1

end Eval

section Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m : ℕ}

omit [IsProbabilityMeasure P] in
theorem aestronglyMeasurable_eval (hY : SteinPair P Y H r m) (f : MvPolynomial ι ℝ) :
    AEStronglyMeasurable (fun ω ↦ eval (Y ω) f) P :=
  ((MvPolynomial.continuous_eval f).measurable.comp_aemeasurable
    hY.aemeasurable).aestronglyMeasurable

theorem integrable_monomial_map (hY : SteinPair P Y H r m) {β : ι →₀ ℕ} (hβ : β.degree ≤ 2 * m) :
    Integrable (fun x : ι → ℝ ↦ ∏ i, x i ^ β i) (P.map Y) :=
  integrable_monomial_of_integrable
    ((integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hY.aemeasurable).2 hY.integrable_pow) hβ

theorem integrable_eval_of_le (hY : SteinPair P Y H r m) {f : MvPolynomial ι ℝ}
    (hf : f.totalDegree ≤ 2 * m) : Integrable (fun ω ↦ eval (Y ω) f) P := by
  have h : Integrable (fun x ↦ eval x f) (P.map Y) := by
    simp_rw [eval_eq']
    exact integrable_finsetSum _ fun β hβ ↦
      (integrable_monomial_map hY ((le_totalDegree hβ).trans hf)).const_mul _
  exact (integrable_map_measure (MvPolynomial.continuous_eval f).aestronglyMeasurable
    hY.aemeasurable).1 h

theorem memLp_eval_of_le (hY : SteinPair P Y H r m) {f : MvPolynomial ι ℝ}
    (hf : f.totalDegree ≤ m) : MemLp (fun ω ↦ eval (Y ω) f) 2 P := by
  refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_eval hY f)).2 ?_
  have := integrable_eval_of_le hY (f := f ^ 2) ((totalDegree_pow_le_of_le 2 hf).trans le_rfl)
  simpa using this

theorem integral_eval_of_le (hY : SteinPair P Y H r m) {f : MvPolynomial ι ℝ}
    (hf : f.totalDegree ≤ 2 * m) :
    ∫ ω, eval (Y ω) f ∂P = momentExpect (measureMoment (P.map Y)) f := by
  rw [momentExpect_measureMoment f fun β hβ ↦
    integrable_monomial_map hY ((le_totalDegree hβ).trans hf),
    integral_map hY.aemeasurable (MvPolynomial.continuous_eval f).aestronglyMeasurable]

/-- **Expectations as integrals**: `Λ(E_x E_g F) = ∫ ∫ Λ(F(Y, g)) dN(0, 1) dP`. -/
theorem apply_momentExpect_expect (hY : SteinPair P Y H r m) (Λ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    {F : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))} (hF : XDegLE (2 * m) F) :
    Λ (momentExpect (measureMoment (P.map Y)) (Gaussian.expect F)) =
      ∫ ω, ∫ g, Λ (ev (Y ω) g F) ∂gaussianReal 0 1 ∂P := by
  rw [← momentExpect_coeffMap, ← integral_eval_of_le hY
    ((totalDegree_coeffMap_le _ _).trans (totalDegree_expect_le hF))]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ eval_coeffMap_expect Λ (Y ω) F)

end Measure

end AntiConcentration.Interp

end SoS
