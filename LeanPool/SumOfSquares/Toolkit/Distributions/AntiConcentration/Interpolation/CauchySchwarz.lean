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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Derivative

/-!
# Cauchy–Schwarz for `E L`

Let `D, D' : Ω → ℝ[v]` be random polynomials with square-integrable coefficients supported in a
fixed finite set (`SoS.AntiConcentration.Interp.IsL2`), of degree at most `d`, and `L` a
pseudo-expectation of degree at least `2d`.

* **Cauchy–Schwarz** (`SoS.AntiConcentration.Interp.abs_integral_apply_mul_le`):
  `|E L (D D')| ≤ √(E L D²) √(E L D'²)`.
* **Minkowski** (`SoS.AntiConcentration.Interp.sqrt_integral_apply_add_sq_le`):
  `√(E L (D + D')²) ≤ √(E L D²) + √(E L D'²)`.
* **Against the interpolation**
  (`SoS.AntiConcentration.Interp.abs_integral_apply_mul_interp_le`): for a Stein pair of order
  `m` and `deg p ≤ m`, `|E L (D p(W))| ≤ √(E L D²) √(E L p(W)²)`, with `E` also over the
  Gaussian in `W = W_{ρ,μ}(v)`; `E L` is additive over the two parts of the derivative
  (`SoS.AntiConcentration.Interp.integral_apply_add_interp`).

**Proof sketch.** `E L (t D - D')² ≥ 0` for every real `t`, as `L` is nonnegative on squares of
low degree, and a nonnegative quadratic `a t² - 2 b t + c` has `|b| ≤ √a √c`
(`SoS.AntiConcentration.Interp.abs_le_sqrt_mul_sqrt_of_quadratic`). Minkowski follows by
expanding the square. All integrands are integrable: `L (D D')` is a finite combination of
products of coefficients, and against `p(W)` the Gaussian integral is a polynomial in `Y` of
degree at most `2m`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration.Interp

open Conditioning

section L2

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A random polynomial with square-integrable coefficients supported in a fixed finite set. -/
def IsL2 (P : Measure Ω) (D : Ω → MvPolynomial ι ℝ) : Prop :=
  ∃ s : Finset (ι →₀ ℕ), (∀ ω, (D ω).support ⊆ s) ∧ ∀ β, MemLp (fun ω ↦ (D ω).coeff β) 2 P

omit [Fintype ι] in
theorem IsL2.add {D D' : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) (hD' : IsL2 P D') :
    IsL2 P fun ω ↦ D ω + D' ω := by
  classical
  obtain ⟨s, hs, hc⟩ := hD
  obtain ⟨s', hs', hc'⟩ := hD'
  refine ⟨s ∪ s', fun ω ↦ support_add.trans (Finset.union_subset_union (hs ω) (hs' ω)),
    fun β ↦ ?_⟩
  convert (hc β).add (hc' β) using 1
  funext ω
  simp

omit [Fintype ι] in
theorem IsL2.smul {D : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) (c : ℝ) :
    IsL2 P fun ω ↦ c • D ω := by
  obtain ⟨s, hs, hc⟩ := hD
  exact ⟨s, fun ω ↦ support_smul.trans (hs ω), fun β ↦ by simpa using (hc β).const_mul c⟩

omit [Fintype ι] in
theorem IsL2.neg {D : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) : IsL2 P fun ω ↦ -D ω := by
  simpa using hD.smul (-1)

omit [Fintype ι] in
theorem IsL2.sub {D D' : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) (hD' : IsL2 P D') :
    IsL2 P fun ω ↦ D ω - D' ω := by
  simpa [sub_eq_add_neg] using hD.add hD'.neg

omit [Fintype ι] in
theorem IsL2.sum {κ : Type*} (t : Finset κ) {D : κ → Ω → MvPolynomial ι ℝ}
    (hD : ∀ k ∈ t, IsL2 P (D k)) : IsL2 P fun ω ↦ ∑ k ∈ t, D k ω := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, fun ω ↦ by simp, fun β ↦ by simp⟩
  | insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hD k (Finset.mem_insert_self k t)).add (ih fun j hj ↦ hD j (Finset.mem_insert_of_mem hj))

omit [Fintype ι] in
theorem IsL2.congr {D D' : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) (h : ∀ ω, D ω = D' ω) :
    IsL2 P D' := by
  simpa [funext h] using hD

omit [Fintype ι] in
theorem IsL2.C_mul {D : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) (c : ℝ) :
    IsL2 P fun ω ↦ C c * D ω :=
  (hD.smul c).congr fun _ ↦ C_mul'.symm

omit [Fintype ι] in
theorem isL2_C_mul {h : Ω → ℝ} (hh : MemLp h 2 P) (Q : MvPolynomial ι ℝ) :
    IsL2 P fun ω ↦ C (h ω) * Q :=
  ⟨Q.support, fun ω ↦ by
      change (C (h ω) * Q).support ⊆ _
      rw [C_mul']
      exact support_smul,
    fun β ↦ by simpa [coeff_C_mul] using hh.mul_const (Q.coeff β)⟩

omit [Fintype ι] in
theorem isL2_const [IsFiniteMeasure P] (Q : MvPolynomial ι ℝ) : IsL2 P fun _ ↦ Q :=
  ⟨Q.support, fun _ ↦ subset_rfl, fun _ ↦ memLp_const _⟩

omit [Fintype ι] [MeasurableSpace Ω] in
theorem IsL2.eq_sum {D : Ω → MvPolynomial ι ℝ} {s : Finset (ι →₀ ℕ)}
    (hs : ∀ ω, (D ω).support ⊆ s) (ω : Ω) :
    D ω = ∑ β ∈ s, C ((D ω).coeff β) * monomial β 1 := by
  conv_lhs => rw [(D ω).as_sum]
  rw [Finset.sum_subset (hs ω) fun β _ hβ ↦ by rw [notMem_support_iff.1 hβ, monomial_zero]]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [C_mul_monomial, mul_one]

variable {ℓ : ℕ}

omit [Fintype ι] in
/-- `ω ↦ L (D D')` is integrable for square-integrable random polynomials. -/
theorem IsL2.integrable_apply_mul {D D' : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D)
    (hD' : IsL2 P D') (L : PseudoExpectation ι ℓ) :
    Integrable (fun ω ↦ L (D ω * D' ω)) P := by
  obtain ⟨s, hs, hc⟩ := hD
  obtain ⟨s', hs', hc'⟩ := hD'
  have h : ∀ ω, L (D ω * D' ω) = ∑ β ∈ s, ∑ γ ∈ s', (D ω).coeff β * (D' ω).coeff γ *
      L (monomial β 1 * monomial γ 1) := by
    intro ω
    conv_lhs => rw [IsL2.eq_sum hs ω, IsL2.eq_sum hs' ω]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [show C ((D ω).coeff β) * monomial β 1 * (C ((D' ω).coeff γ) * monomial γ 1) =
      C ((D ω).coeff β * (D' ω).coeff γ) * (monomial β 1 * monomial γ 1) by
        rw [map_mul]; ring, PseudoExpectation.map_C_mul]
  simp_rw [h]
  exact integrable_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun γ _ ↦
    ((hc β).integrable_mul (hc' γ)).mul_const _

/-- **Cauchy–Schwarz from a nonnegative quadratic**: `a t² - 2 b t + c ≥ 0` for all `t` gives
`|b| ≤ √a √c`. -/
theorem abs_le_sqrt_mul_sqrt_of_quadratic {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) : |b| ≤ √a * √c := by
  have hd := discrim_le_zero (a := a) (b := -2 * b) (c := c) fun t ↦ by nlinarith [h t]
  rw [discrim] at hd
  have hc : 0 ≤ c := by simpa using h 0
  rw [← Real.sqrt_mul' a hc, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

omit [Fintype ι] in
/-- The expansion `L((t D - D')²) = t² L(D²) - 2t L(D D') + L(D'²)`. -/
theorem apply_sub_sq (L : PseudoExpectation ι ℓ) (t : ℝ) (D D' : MvPolynomial ι ℝ) :
    L ((C t * D - D') ^ 2) = t ^ 2 * L (D ^ 2) - 2 * t * L (D * D') + L (D' ^ 2) := by
  have : (C t * D - D') ^ 2 = C (t ^ 2) * D ^ 2 - C (2 * t) * (D * D') + D' ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [this, map_add, map_sub, PseudoExpectation.map_C_mul, PseudoExpectation.map_C_mul]

omit [Fintype ι] in
theorem IsL2.integrable_apply_sq {D : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D)
    (L : PseudoExpectation ι ℓ) : Integrable (fun ω ↦ L (D ω ^ 2)) P := by
  simpa [sq] using hD.integrable_apply_mul hD L

omit [Fintype ι] in
/-- **Cauchy–Schwarz for `E L`**: `|E L (D D')| ≤ √(E L D²) √(E L D'²)`. -/
theorem abs_integral_apply_mul_le (L : PseudoExpectation ι ℓ) {D D' : Ω → MvPolynomial ι ℝ}
    (hD : IsL2 P D) (hD' : IsL2 P D') {d : ℕ} (hdD : ∀ ω, (D ω).totalDegree ≤ d)
    (hdD' : ∀ ω, (D' ω).totalDegree ≤ d) (hd : 2 * d ≤ ℓ) :
    |∫ ω, L (D ω * D' ω) ∂P| ≤ √(∫ ω, L (D ω ^ 2) ∂P) * √(∫ ω, L (D' ω ^ 2) ∂P) := by
  refine abs_le_sqrt_mul_sqrt_of_quadratic fun t ↦ ?_
  have hnn : 0 ≤ ∫ ω, L ((C t * D ω - D' ω) ^ 2) ∂P := integral_nonneg fun ω ↦ by
    rw [sq]
    refine L.map_mul_self_nonneg (le_trans (Nat.mul_le_mul_left 2 ?_) hd)
    exact (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans (hdD ω)) (hdD' ω)).trans
      (max_self d).le
  simp_rw [apply_sub_sq] at hnn
  rw [integral_add ((((hD.integrable_apply_sq L).const_mul _)).sub'
      ((hD.integrable_apply_mul hD' L).const_mul _)) (hD'.integrable_apply_sq L),
    integral_sub ((hD.integrable_apply_sq L).const_mul _)
      ((hD.integrable_apply_mul hD' L).const_mul _), integral_const_mul,
    integral_const_mul] at hnn
  linarith

omit [Fintype ι] in
/-- **Minkowski for `E L`**: `√(E L (D + D')²) ≤ √(E L D²) + √(E L D'²)`. -/
theorem sqrt_integral_apply_add_sq_le (L : PseudoExpectation ι ℓ) {D D' : Ω → MvPolynomial ι ℝ}
    (hD : IsL2 P D) (hD' : IsL2 P D') {d : ℕ} (hdD : ∀ ω, (D ω).totalDegree ≤ d)
    (hdD' : ∀ ω, (D' ω).totalDegree ≤ d) (hd : 2 * d ≤ ℓ) :
    √(∫ ω, L ((D ω + D' ω) ^ 2) ∂P) ≤ √(∫ ω, L (D ω ^ 2) ∂P) + √(∫ ω, L (D' ω ^ 2) ∂P) := by
  have hcs := abs_integral_apply_mul_le L hD hD' hdD hdD' hd
  have hnn : ∀ {D : Ω → MvPolynomial ι ℝ}, (∀ ω, (D ω).totalDegree ≤ d) →
      0 ≤ ∫ ω, L (D ω ^ 2) ∂P := fun h ↦ integral_nonneg fun ω ↦ by
    rw [sq]; exact L.map_mul_self_nonneg ((Nat.mul_le_mul_left 2 (h ω)).trans hd)
  have h : ∫ ω, L ((D ω + D' ω) ^ 2) ∂P =
      ∫ ω, L (D ω ^ 2) ∂P + 2 * ∫ ω, L (D ω * D' ω) ∂P + ∫ ω, L (D' ω ^ 2) ∂P := by
    have : ∀ ω, L ((D ω + D' ω) ^ 2) = L (D ω ^ 2) + 2 * L (D ω * D' ω) + L (D' ω ^ 2) := by
      intro ω
      rw [show (D ω + D' ω) ^ 2 = D ω ^ 2 + C 2 * (D ω * D' ω) + D' ω ^ 2 by
        rw [map_ofNat]; ring, map_add, map_add, PseudoExpectation.map_C_mul]
    simp_rw [this]
    rw [integral_add ((hD.integrable_apply_sq L).fun_add
      ((hD.integrable_apply_mul hD' L).const_mul _))
      (hD'.integrable_apply_sq L), integral_add (hD.integrable_apply_sq L)
      ((hD.integrable_apply_mul hD' L).const_mul _), integral_const_mul]
  rw [h]
  have ha := hnn hdD
  have hb := hnn hdD'
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := le_abs_self (∫ ω, L (D ω * D' ω) ∂P)
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (∫ ω, L (D ω ^ 2) ∂P),
    Real.sqrt_nonneg (∫ ω, L (D' ω ^ 2) ∂P)]

omit [Fintype ι] in
theorem sqrt_integral_apply_C_mul_sq (L : PseudoExpectation ι ℓ) (c : ℝ)
    (D : Ω → MvPolynomial ι ℝ) :
    √(∫ ω, L ((C c * D ω) ^ 2) ∂P) = |c| * √(∫ ω, L (D ω ^ 2) ∂P) := by
  simp_rw [mul_pow, ← map_pow, PseudoExpectation.map_C_mul]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end L2

section CSg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ}
  {r : Ω → ι → ℝ} {m ℓ : ℕ}

omit [DecidableEq ι] in
theorem totalDegree_interpPoly_le (ρ : ℝ) (μ x : ι → ℝ) (g : ℝ) :
    (interpPoly ρ μ x g).totalDegree ≤ 1 := by
  refine (totalDegree_add_le_of_le (totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_add_le_of_le
      ((totalDegree_C_mul_le _ _).trans (totalDegree_X _).le) (totalDegree_C _).le))
    (totalDegree_C _).le).trans ?_
  simp

omit [DecidableEq ι] in
theorem totalDegree_aeval_interpPoly_le (ρ : ℝ) (μ x : ι → ℝ) (g : ℝ)
    (p : MvPolynomial (Fin 1) ℝ) :
    (aeval (fun _ ↦ interpPoly ρ μ x g) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_aeval_le p fun _ _ ↦ totalDegree_interpPoly_le ρ μ x g

theorem IsL2.integrable_eval_gAvg (hY : SteinPair P Y H r m) (L : PseudoExpectation ι ℓ)
    {D : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D)
    {G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))} (hG : XDegLE m G) :
    Integrable (fun ω ↦ eval (Y ω) (gAvg L (D ω) G)) P := by
  obtain ⟨s, hs, hc⟩ := hD
  have h : ∀ ω, eval (Y ω) (gAvg L (D ω) G) =
      ∑ β ∈ s, (D ω).coeff β * eval (Y ω) (gAvg L (monomial β 1) G) := by
    intro ω
    conv_lhs => rw [IsL2.eq_sum hs ω]
    simp [gAvg_sum, gAvg_C_mul, map_sum, smul_eval]
  simp_rw [h]
  exact integrable_finsetSum _ fun β _ ↦
    integrable_mul_eval_of_memLp hY (hc β) (totalDegree_gAvg_le L _ hG)

/-- **Cauchy–Schwarz for `E L` against the interpolation**:
`|E L (D p(W))| ≤ √(E L D²) √(E L p(W)²)`. -/
theorem abs_integral_apply_mul_interp_le (hY : SteinPair P Y H r m) (L : PseudoExpectation ι ℓ)
    {D : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) {d : ℕ} (hdD : ∀ ω, (D ω).totalDegree ≤ d)
    (hd : 2 * d ≤ ℓ) (μ : ι → ℝ) (ρ : ℝ) {p : MvPolynomial (Fin 1) ℝ} (hpm : p.totalDegree ≤ m)
    (hpl : 2 * p.totalDegree ≤ ℓ) :
    |∫ ω, ∫ g, L (D ω * aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p) ∂gaussianReal 0 1 ∂P| ≤
      √(∫ ω, L (D ω ^ 2) ∂P) *
        √(∫ ω, ∫ g, L (aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p ^ 2) ∂gaussianReal 0 1 ∂P) := by
  set G := aeval (fun _ ↦ path μ ρ) p
  have hG : XDegLE p.totalDegree G := xDegLE_aeval_path μ ρ p
  simp_rw [← ev_aeval_path]
  have hsq : ∀ ω g, L (ev (Y ω) g G ^ 2) = L (1 * ev (Y ω) g (G ^ 2)) := fun ω g ↦ by
    rw [one_mul, map_pow (ev (Y ω) g)]
  have hI₁ : Integrable (fun ω ↦ ∫ g, L (D ω * ev (Y ω) g G) ∂gaussianReal 0 1) P := by
    simp_rw [← eval_gAvg]
    exact hD.integrable_eval_gAvg hY L (hG.mono hpm)
  have hI₂ : Integrable (fun ω ↦ ∫ g, L (ev (Y ω) g G ^ 2) ∂gaussianReal 0 1) P := by
    simp_rw [hsq, ← eval_gAvg]
    exact integrable_eval_of_le hY ((totalDegree_gAvg_le L 1 (hG.pow 2)).trans (by omega))
  refine abs_le_sqrt_mul_sqrt_of_quadratic fun t ↦ ?_
  have hnn : 0 ≤ ∫ ω, ∫ g, L ((C t * D ω - ev (Y ω) g G) ^ 2) ∂gaussianReal 0 1 ∂P :=
    integral_nonneg fun ω ↦ integral_nonneg fun g ↦ by
      rw [sq]
      refine L.map_mul_self_nonneg (le_trans (Nat.mul_le_mul_left 2 ?_)
        (show 2 * max d p.totalDegree ≤ ℓ by omega))
      exact totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans (hdD ω))
        (by rw [ev_aeval_path]; exact totalDegree_aeval_interpPoly_le _ _ _ _ _)
  have hin : ∀ ω, ∫ g, L ((C t * D ω - ev (Y ω) g G) ^ 2) ∂gaussianReal 0 1 =
      t ^ 2 * L (D ω ^ 2) - 2 * t * ∫ g, L (D ω * ev (Y ω) g G) ∂gaussianReal 0 1 +
        ∫ g, L (ev (Y ω) g G ^ 2) ∂gaussianReal 0 1 := by
    intro ω
    have h1 := integrable_gAvg L (D ω) G (Y ω)
    have h2 : Integrable (fun g ↦ L (ev (Y ω) g G ^ 2)) (gaussianReal 0 1) := by
      simp_rw [hsq]; exact integrable_gAvg L 1 (G ^ 2) (Y ω)
    simp_rw [apply_sub_sq]
    rw [integral_add ((integrable_const _).sub' (h1.const_mul _)) h2,
      integral_sub (integrable_const _) (h1.const_mul _), integral_const, integral_const_mul]
    simp
  simp_rw [hin] at hnn
  rw [integral_add ((((hD.integrable_apply_sq L).const_mul _)).sub' (hI₁.const_mul _)) hI₂,
    integral_sub ((hD.integrable_apply_sq L).const_mul _) (hI₁.const_mul _), integral_const_mul,
    integral_const_mul] at hnn
  linarith

/-- Linearity of `E L` over the two parts of the derivative. -/
theorem integral_apply_add_interp (hY : SteinPair P Y H r m) (L : PseudoExpectation ι ℓ)
    {D D' : Ω → MvPolynomial ι ℝ} (hD : IsL2 P D) (hD' : IsL2 P D') (μ : ι → ℝ) (ρ : ℝ)
    {p p' : MvPolynomial (Fin 1) ℝ} (hp : p.totalDegree ≤ m) (hp' : p'.totalDegree ≤ m) :
    ∫ ω, ∫ g, L (D ω * aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p +
        D' ω * aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p') ∂gaussianReal 0 1 ∂P =
      ∫ ω, ∫ g, L (D ω * aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p) ∂gaussianReal 0 1 ∂P +
        ∫ ω, ∫ g, L (D' ω * aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p') ∂gaussianReal 0 1 ∂P := by
  simp_rw [← ev_aeval_path, map_add]
  have h : ∀ ω, ∫ g, (L (D ω * ev (Y ω) g (aeval (fun _ ↦ path μ ρ) p)) +
      L (D' ω * ev (Y ω) g (aeval (fun _ ↦ path μ ρ) p'))) ∂gaussianReal 0 1 =
      ∫ g, L (D ω * ev (Y ω) g (aeval (fun _ ↦ path μ ρ) p)) ∂gaussianReal 0 1 +
        ∫ g, L (D' ω * ev (Y ω) g (aeval (fun _ ↦ path μ ρ) p')) ∂gaussianReal 0 1 :=
    fun ω ↦ integral_add (integrable_gAvg L _ _ _) (integrable_gAvg L _ _ _)
  simp_rw [h]
  refine integral_add ?_ ?_
  · simp_rw [← eval_gAvg]
    exact hD.integrable_eval_gAvg hY L ((xDegLE_aeval_path μ ρ p).mono hp)
  · simp_rw [← eval_gAvg]
    exact hD'.integrable_eval_gAvg hY L ((xDegLE_aeval_path μ ρ p').mono hp')

end CSg

end AntiConcentration.Interp

end SoS
