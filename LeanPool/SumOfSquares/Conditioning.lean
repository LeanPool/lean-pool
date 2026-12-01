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

public import LeanPool.SumOfSquares.Conditioning.Tensor
public import LeanPool.SumOfSquares.Conditioning.Sylvester
public import LeanPool.SumOfSquares.Conditioning.Spectral

/-!
# Conditioning pseudo-expectations on the sphere

Let `L` be a pseudo-expectation of degree `ℓ` on the sphere `‖v‖² = 1` (`SoS.sphereSystem`), and
`H` a random matrix with square-integrable entries on a measure space `(Ω, P)`, with symmetric
part `S = (H + Hᵀ)/2` (`SoS.Conditioning.symmPart`) and `E S² ≤ K² I`
(`SoS.Conditioning.SqMeanLE`).

* **Variance conditioning** (`SoS.PseudoExpectation.exists_mixture_integral_var_le`): for a random
  symmetric `S` with `E S² ≤ K² I`, `k ≥ 1`, and `ℓ ≥ 6k`, `L` is a mixture of degree
  `2 ⌊ℓ/2⌋ - 2k` with `∑ pᵢ E Var_{Lᵢ}(vᵀ S v) ≤ 6 K²/k`.
* **Combined conditioning** (`SoS.PseudoExpectation.exists_mixture_conditioned`): for `k ≥ 1`,
  `ℓ ≥ 6k`, and `ℓ ≥ 8`, `L` is a mixture of degree `2 ⌊ℓ/2⌋ - 4k` with
  `∑ pᵢ E Var_{Lᵢ}(vᵀ H v) ≤ 6 K²/k` and covariances `Σᵢ ≤ ζᵢ I` with `∑ pᵢ ζᵢ ≤ k^{-1/2}`.

**Proof sketch.** Variance conditioning: pull `L` back to `z = v^{⊗k}`
(`SoS.PseudoExpectation.tensorPullback`, degree `⌊ℓ/k⌋ ≥ 6`) and apply the Sylvester bound
(`SoS.PseudoExpectation.exists_sylvWeight_integral_le`) to the averaged operator `B = S^{[k]}`,
which has `E B² ≤ K² I`. Its weights `r(z)` pull back to sums of squares `r(v^{⊗k})` of degree `2k`
summing to `‖v‖^{2k} = 1 + (‖v‖² - 1) ∑_{j<k} ‖v‖^{2j}`, so they partition `L`
(`SoS.PseudoExpectation.exists_mixture_of_partition_of_sphere`). Since `zᵀ B z` pulls back to
`‖v‖^{2(k-1)} vᵀ S v` and `‖v‖²` reduces to `1` within the degree (`ℓ ≥ 6k`), the weighted
variances of `zᵀ B z` are `pᵢ Var_{Lᵢ}(vᵀ S v)`; and `L_z g_B = k⁻¹ L g_S ≤ K²/k`. The variance
`Var_{Lᵢ}(vᵀ S v)` is a quadratic polynomial in the entries of `S`, hence integrable, so sums and
integrals exchange. Combined: variance conditioning, then spectral conditioning
(`SoS.PseudoExpectation.exists_mixture_cov_le`) on each child, composed
(`SoS.PseudoExpectation.Mixture.exists_comp`) into a mixture of degree `2 ⌊ℓ/2⌋ - 4k ≥ 4`.
The `ζ` bound averages over the first level; the variance bound survives the second level by the
total variance inequality (`SoS.PseudoExpectation.Mixture.sum_mul_var_le`) for each `ω`,
integrated, and `vᵀ H v = vᵀ S v`.

## References

* [S. Tiegel, *Dimension-independent anti-concentration certificates for log-concave
  distributions*][Tie26]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory

namespace PseudoExpectation

open Conditioning

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ} (L : PseudoExpectation ι ℓ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Helpers -/

namespace VarCond

omit [DecidableEq ι] in
/-- `L (vᵀ B v · G) = ∑ₐ ∑_b B_{ab} L (vₐ v_b G)`. -/
private theorem apply_quadForm_mul {ℓ' : ℕ} (E : PseudoExpectation ι ℓ') (B : Matrix ι ι ℝ)
    (G : MvPolynomial ι ℝ) : E (quadForm B * G) = ∑ a, ∑ b, B a b * E (X a * X b * G) := by
  simp only [quadForm, sum_mul, map_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [show C (B a b) * X a * X b * G = C (B a b) * (X a * X b * G) by ring, map_C_mul]

omit [DecidableEq ι] in
/-- `ω ↦ L (vᵀ S(ω) v · G)` is square integrable. -/
private theorem memLp_apply_quadForm_mul {ℓ' : ℕ} (E : PseudoExpectation ι ℓ')
    {S : Ω → Matrix ι ι ℝ} (hS : ∀ a b, MemLp (fun ω ↦ S ω a b) 2 P) (G : MvPolynomial ι ℝ) :
    MemLp (fun ω ↦ E (quadForm (S ω) * G)) 2 P := by
  simp only [apply_quadForm_mul]
  exact memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦ (hS a b).mul_const _

omit [DecidableEq ι] in
/-- `ω ↦ Var_L (vᵀ S(ω) v)` is integrable. -/
private theorem integrable_var_quadForm {ℓ' : ℕ} (E : PseudoExpectation ι ℓ')
    {S : Ω → Matrix ι ι ℝ} (hS : ∀ a b, MemLp (fun ω ↦ S ω a b) 2 P) :
    Integrable (fun ω ↦ E.var (quadForm (S ω))) P := by
  have h1 : MemLp (fun ω ↦ E (quadForm (S ω))) 2 P := by
    simpa using memLp_apply_quadForm_mul E hS 1
  have h2 : Integrable (fun ω ↦ E (quadForm (S ω) ^ 2)) P := by
    have e : (fun ω ↦ E (quadForm (S ω) ^ 2)) =
        fun ω ↦ ∑ a, ∑ b, S ω a b * E (quadForm (S ω) * (X a * X b)) := funext fun ω ↦ by
      rw [sq, apply_quadForm_mul]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [mul_comm (X a * X b)]
    rw [e]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hS a b).integrable_mul (memLp_apply_quadForm_mul E hS _)
  exact h2.sub h1.integrable_sq

omit [Fintype ι] [DecidableEq ι] in
variable {L} in
/-- Sums over a composed mixture are iterated sums. -/
private theorem sum_comp_eq {A : System ι} {ℓ' ℓ'' : ℕ} {Q : L.Mixture A ℓ'}
    {R : ∀ i, (Q.child i).Mixture A ℓ''} {T : L.Mixture A ℓ''}
    {e : Fin T.n ≃ (i : Fin Q.n) × Fin (R i).n}
    (hT : ∀ x, T.p x = Q.p (e x).1 * (R (e x).1).p (e x).2)
    (g : (i : Fin Q.n) × Fin (R i).n → ℝ) :
    ∑ x, T.p x * g (e x) = ∑ i, Q.p i * ∑ j, (R i).p j * g ⟨i, j⟩ := by
  rw [sum_congr rfl fun x _ ↦ by rw [hT x, mul_assoc],
    e.sum_comp (fun y ↦ Q.p y.1 * ((R y.1).p y.2 * g y)), Fintype.sum_sigma]
  simp only [mul_sum]

omit [DecidableEq ι] in
/-- The average expected variance over a mixture is at most the expected variance. -/
private theorem sum_mul_integral_var_le {A : System ι} {ℓ' ℓ'' : ℕ}
    {E : PseudoExpectation ι ℓ'} (R : E.Mixture A ℓ'') (hR : 4 ≤ ℓ'') {S : Ω → Matrix ι ι ℝ}
    (hS : ∀ a b, MemLp (fun ω ↦ S ω a b) 2 P) :
    ∑ j, R.p j * ∫ ω, (R.child j).var (quadForm (S ω)) ∂P ≤ ∫ ω, E.var (quadForm (S ω)) ∂P := by
  have hint : ∀ j, Integrable (fun ω ↦ (R.child j).var (quadForm (S ω))) P :=
    fun j ↦ integrable_var_quadForm _ hS
  calc ∑ j, R.p j * ∫ ω, (R.child j).var (quadForm (S ω)) ∂P
      = ∫ ω, ∑ j, R.p j * (R.child j).var (quadForm (S ω)) ∂P := by
        rw [integral_finsetSum univ fun j _ ↦ (hint j).const_mul _]
        simp only [integral_const_mul]
    _ ≤ _ := integral_mono (integrable_finsetSum univ fun j _ ↦ (hint j).const_mul _)
        (integrable_var_quadForm E hS) fun ω ↦ R.sum_mul_var_le
          ((Nat.mul_le_mul_left 2 (totalDegree_quadForm_le (S ω))).trans hR)

variable {L} in
/-- The weighted variance of `zᵀ B^{[k]} z` under the pullback equals that of `vᵀ B v` under the
pulled-back weight, for weights of degree at most `2` and `ℓ ≥ 6k`. -/
private theorem weightedVar_tensorPullback (hL : L.Satisfies (sphereSystem ι)) {k : ℕ}
    (hk : 1 ≤ k) (hℓ : 6 * k ≤ ℓ) {r : MvPolynomial (Fin k → ι) ℝ} (hr : r.totalDegree ≤ 2)
    (B : Matrix ι ι ℝ) :
    (tensorPullback k L).weightedVar r (quadForm (avgOp k B)) =
      L.weightedVar (tensorSubst k r) (quadForm B) := by
  have hρ : (tensorSubst k r).totalDegree ≤ 2 * k :=
    (totalDegree_tensorSubst_le k r).trans (by nlinarith)
  have hq := totalDegree_quadForm_le B
  have h1 := totalDegree_mul (tensorSubst k r) (quadForm B)
  have h2 := totalDegree_mul (tensorSubst k r) (quadForm B ^ 2)
  have h3 : (quadForm B ^ 2).totalDegree ≤ 2 * 2 := totalDegree_pow_le_of_le 2 hq
  simp only [weightedVar, tensorPullback_apply, map_mul, map_pow, tensorSubst_quadForm_avgOp k hk]
  rw [show tensorSubst k r * ((∑ i, X i ^ 2) ^ (k - 1) * quadForm B) ^ 2 =
      (∑ i, X i ^ 2) ^ (2 * (k - 1)) * (tensorSubst k r * quadForm B ^ 2) by ring,
    show tensorSubst k r * ((∑ i, X i ^ 2) ^ (k - 1) * quadForm B) =
      (∑ i, X i ^ 2) ^ (k - 1) * (tensorSubst k r * quadForm B) by ring,
    apply_sum_X_sq_pow_mul hL _ (by omega), apply_sum_X_sq_pow_mul hL _ (by omega)]

end VarCond

/-! ### Variance and combined conditioning -/

omit [DecidableEq ι] in
/-- **Variance conditioning**: for a random symmetric `S` with square-integrable entries and
`E S² ≤ K² I`, `k ≥ 1`, and `ℓ ≥ 6k`, a sphere pseudo-expectation is a mixture of degree
`2 ⌊ℓ/2⌋ - 2k` whose children have average expected variance of `vᵀ S v` at most `6 K²/k`.

Extends, for variance conditioning, [Tie26, Lemma 4.6] (for `H` of operator norm at most `K` almost
surely, from degree at least `10k`, a partition of degree `6k`, by sums of squares, with average
expected variance at most `6K²/k`; its Lemma 4.7 gives the partition of degree `2k`): the hypothesis
`𝔼 S² ≤ K² I` with square-integrable entries (which is what its proof uses), from degree `6k`, with
children of degree `2⌊ℓ/2⌋ - 2k`. -/
theorem exists_mixture_integral_var_le (hL : L.Satisfies (sphereSystem ι))
    {S : Ω → Matrix ι ι ℝ} (hS : IsSqIntegrableSymm S P) {K : ℝ} (hK : SqMeanLE S P K) {k : ℕ}
    (hk : 1 ≤ k) (hℓ : 6 * k ≤ ℓ) :
    ∃ Q : L.Mixture (sphereSystem ι) (2 * (ℓ / 2) - 2 * k),
      ∑ i, Q.p i * ∫ ω, (Q.child i).var (quadForm (S ω)) ∂P ≤ 6 * K ^ 2 / k := by
  classical
  have h6 : 6 ≤ ℓ / k := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  obtain ⟨n, w, u, hw, -, hM, hint⟩ := (tensorPullback k L).exists_sylvWeight_integral_le
    (isSqIntegrableSymm_avgOp k hS) (sqMeanLE_avgOp k hS hK) (satisfies_tensorPullback k hL) h6
  set r := sylvWeight (tensorPullback k L).secondMoment w u
  have hrd : ∀ o, (r o).totalDegree ≤ 2 := totalDegree_sylvWeight_le _ w u
  have hρs : ∑ o, tensorSubst k (r o) =
      1 + (∑ i, X i ^ 2 - 1) * ∑ j ∈ range k, (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ j := by
    rw [← map_sum, sum_sylvWeight hM, tensorSubst_sum_sq, mul_comm, geom_sum_mul]
    ring
  obtain ⟨Q, e, hQ⟩ := L.exists_mixture_of_partition_of_sphere hL
    (fun o ↦ isSumSq_tensorSubst k (isSumSq_sylvWeight _ hw u o))
    (fun o ↦ (totalDegree_tensorSubst_le k (r o)).trans (by nlinarith [hrd o])) hρs
    (by omega : 2 * k + (2 * (ℓ / 2) - 2 * k) ≤ 2 * (ℓ / 2))
  refine ⟨Q, ?_⟩
  have hkey : ∀ x ω, Q.p x * (Q.child x).var (quadForm (S ω)) =
      (tensorPullback k L).weightedVar (r (e x)) (quadForm (avgOp k (S ω))) := fun x ω ↦ by
    rw [(hQ x).1, VarCond.weightedVar_tensorPullback hL hk hℓ (hrd _),
      weightedVar_eq_mul_var L (e x).property (hQ x).2]
  have hg : 6 * (tensorPullback k L) (gPoly (fun ω ↦ avgOp k (S ω)) P) ≤ 6 * K ^ 2 / k := by
    rw [tensorPullback_apply_gPoly_avgOp k hS hL hk (by omega)]
    have := L.apply_gPoly_le hS hK (by omega) hL
    have hk0 : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < k))
    rw [div_eq_mul_inv]
    nlinarith
  calc ∑ x, Q.p x * ∫ ω, (Q.child x).var (quadForm (S ω)) ∂P
      = ∫ ω, ∑ x, Q.p x * (Q.child x).var (quadForm (S ω)) ∂P := by
        rw [integral_finsetSum univ fun x _ ↦
          (VarCond.integrable_var_quadForm (Q.child x) hS.memLp).const_mul (Q.p x)]
        simp only [integral_const_mul]
    _ = ∫ ω, ∑ o ∈ univ.filter (fun o ↦ 0 < tensorPullback k L (r o)),
          (tensorPullback k L).weightedVar (r o) (quadForm (avgOp k (S ω))) ∂P := by
        congr 1
        funext ω
        rw [sum_congr rfl fun x _ ↦ hkey x ω,
          e.sum_comp fun o ↦
            (tensorPullback k L).weightedVar (r o.val) (quadForm (avgOp k (S ω)))]
        refine (Finset.sum_subtype (p := fun o ↦ 0 < L (tensorSubst k (r o))) _ (fun o ↦ ?_)
          (fun o ↦ (tensorPullback k L).weightedVar (r o) (quadForm (avgOp k (S ω))))).symm
        rw [Finset.mem_filter]
        simp
    _ ≤ 6 * K ^ 2 / k := hint.trans hg

/-- **Combined conditioning**: for a random matrix `H` with square-integrable entries whose
symmetric part has `E S² ≤ K² I`, `k ≥ 1`, `ℓ ≥ 6k`, and `ℓ ≥ 8`, a sphere pseudo-expectation is
a mixture of degree `2 ⌊ℓ/2⌋ - 4k` whose children have covariances `Σᵢ ≤ ζᵢ I` with
`∑ pᵢ ζᵢ ≤ k^{-1/2}` and average expected variance of `vᵀ H v` at most `6 K²/k`.

Extends [Tie26, Lemma 4.4] (for `H` of operator norm at most `K` almost surely and sphere
pseudo-expectations of degree at least `10k + 2`, a partition of degree `8k`, which is a mixture,
whose children have average expected variance of `vᵀ H v` at most `6K²/k` and covariances of average
operator norm at most `1/√k`; obtained there from its Lemmas 4.6 and 4.5): the hypothesis `𝔼 S² ≤ K²
I` on the symmetric part `S` of `H`, with square-integrable entries, from degree `max(6k, 8)`, with
children of degree `2⌊ℓ/2⌋ - 4k`. -/
theorem exists_mixture_conditioned (hL : L.Satisfies (sphereSystem ι)) {H : Ω → Matrix ι ι ℝ}
    (hH : ∀ a b, MemLp (fun ω ↦ H ω a b) 2 P) {K : ℝ}
    (hK : SqMeanLE (fun ω ↦ symmPart (H ω)) P K) {k : ℕ} (hk : 1 ≤ k) (hℓ : 6 * k ≤ ℓ)
    (hℓ' : 8 ≤ ℓ) :
    ∃ (Q : L.Mixture (sphereSystem ι) (2 * (ℓ / 2) - 4 * k)) (ζ : Fin Q.n → ℝ), (∀ i, 0 ≤ ζ i) ∧
      (∀ i, (ζ i • (1 : Matrix ι ι ℝ) - (Q.child i).cov).PosSemidef) ∧
      ∑ i, Q.p i * ζ i ≤ 1 / √k ∧
      ∑ i, Q.p i * ∫ ω, (Q.child i).var (quadForm (H ω)) ∂P ≤ 6 * K ^ 2 / k := by
  have hS := isSqIntegrableSymm_symmPart hH
  obtain ⟨Q₁, hQ₁⟩ := L.exists_mixture_integral_var_le hL hS hK hk (by omega)
  choose R ζ hζ0 hζ hζs using fun i ↦
    (Q₁.child i).exists_mixture_cov_le (Q₁.satisfies i) hk (by omega)
  obtain ⟨T, e, hT⟩ := Q₁.exists_comp R (by omega)
  have hHS : ∀ ω, quadForm (H ω) = quadForm (symmPart (H ω)) :=
    fun ω ↦ (quadForm_symmPart _).symm
  refine ⟨T.mono (by omega), fun x ↦ ζ (e x).1 (e x).2, fun x ↦ hζ0 _ _, fun x ↦ ?_, ?_, ?_⟩
  · change (ζ (e x).1 (e x).2 • (1 : Matrix ι ι ℝ) - (T.child x).cov).PosSemidef
    rw [(hT x).2]
    exact hζ _ _
  · change ∑ x, T.p x * ζ (e x).1 (e x).2 ≤ 1 / √k
    calc ∑ x, T.p x * ζ (e x).1 (e x).2 = ∑ i, Q₁.p i * ∑ j, (R i).p j * ζ i j :=
          VarCond.sum_comp_eq (fun x ↦ (hT x).1) (fun y ↦ ζ y.1 y.2)
      _ ≤ ∑ i, Q₁.p i * (1 / √k) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hζs i) (Q₁.p_nonneg i)
      _ = 1 / √k := by rw [← sum_mul, Q₁.sum_p, one_mul]
  · change ∑ x, T.p x * ∫ ω, (T.child x).var (quadForm (H ω)) ∂P ≤ 6 * K ^ 2 / k
    simp only [hHS]
    calc ∑ x, T.p x * ∫ ω, (T.child x).var (quadForm (symmPart (H ω))) ∂P
        = ∑ i, Q₁.p i * ∑ j, (R i).p j *
            ∫ ω, ((R i).child j).var (quadForm (symmPart (H ω))) ∂P := by
          refine (sum_congr rfl fun x _ ↦ ?_).trans (VarCond.sum_comp_eq (fun x ↦ (hT x).1)
            (fun y ↦ ∫ ω, ((R y.1).child y.2).var (quadForm (symmPart (H ω))) ∂P))
          rw [(hT x).2]
      _ ≤ ∑ i, Q₁.p i * ∫ ω, (Q₁.child i).var (quadForm (symmPart (H ω))) ∂P :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (VarCond.sum_mul_integral_var_le (R i) (by omega) hS.memLp) (Q₁.p_nonneg i)
      _ ≤ 6 * K ^ 2 / k := hQ₁

end PseudoExpectation

end SoS
