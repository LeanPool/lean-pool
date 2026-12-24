/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.ModeIntegrable
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PsiBounds
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible

/-!
# The biorthogonal RBM kernel is admissible on `{z ≤ a}` (part of M2b)

PK4 memo §2.1. The kernel of NQR Thm 5.1 has no rank-one envelope on `(−∞, a]` as it stands (its
Volterra part is of polynomial size near the diagonal). Conjugate level `i` by `e^{−c_i z}` with
`c_i = n_i + 1` (the minors do not change). Then, with `x = z_i`, `y = z_j`:

* Volterra block, `n_i < n_j`: `∂^{−(n_j − n_i)}(x, y) ≤ e^{c_i (x − y)}` gives the bound
  `e^{(n_j − n_i) y}`;
* finite-rank block: `∑_k (e^{−c_i x} |Ψ_k(x)|)(e^{c_j y} |Φ_k(y)|)`.

So `|tilde(K)(p, q)| ≤ A(p) B(q)` with `A = 1 + ∑_k e^{−c x}|Ψ_k|` and
`B = ∑_M e^{M y} + ∑_k e^{c y}|Φ_k|`, and `A B` is integrable on `(−∞, a_i]` by
`ModeIntegrable` and `PolyExp`. The host's Hadamard envelope then certifies the series.
The proof uses neither the ordering of the data nor the monotonicity of the rows.
-/

public section

open MeasureTheory Polynomial Set Real
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

open KPZDirectedLandscape KPZIdentification.RBM.Formula

/-- The conjugation weight `c_i = n_i + 1`. -/
private noncomputable def rbmBiW {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : ℝ := (n i : ℝ) + 1

private theorem one_le_rbmBiW {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : 1 ≤ rbmBiW n i := by
  unfold rbmBiW
  linarith [(Nat.cast_nonneg (n i) : (0 : ℝ) ≤ n i)]

private noncomputable def rbmBiConj {m : ℕ} (n : Fin m → ℕ) (p : Fin m × ℝ) : ℝˣ :=
  Units.mk0 (Real.exp (-rbmBiW n p.1 * p.2)) (Real.exp_ne_zero _)

private noncomputable def rbmBiTotal {m : ℕ} (n : Fin m → ℕ) : ℕ := ∑ i, n i

private noncomputable def rbmBiAlpha (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (k : ℕ)
    (p : Fin m × ℝ) : ℝ :=
  Real.exp (-rbmBiW n p.1 * p.2) * |rbmPsiInt X0 t (n p.1) ((n p.1 : ℤ) - k) p.2|

private noncomputable def rbmBiBeta (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (k : ℕ)
    (q : Fin m × ℝ) : ℝ :=
  Real.exp (rbmBiW n q.1 * q.2) * |(rbmPhi X0 t (n q.1) (n q.1 - k)).eval q.2|

private noncomputable def rbmBiA (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (p : Fin m × ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 (rbmBiTotal n), rbmBiAlpha X0 t n k p

private noncomputable def rbmBiE {m : ℕ} (n : Fin m → ℕ) (q : Fin m × ℝ) : ℝ :=
  ∑ M ∈ Finset.Icc 1 (rbmBiTotal n), Real.exp ((M : ℝ) * q.2)

private noncomputable def rbmBiB (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (q : Fin m × ℝ) : ℝ :=
  rbmBiE n q + ∑ k ∈ Finset.Icc 1 (n q.1), rbmBiBeta X0 t n k q

private theorem rbmBiAlpha_nonneg (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (k : ℕ)
    (p : Fin m × ℝ) : 0 ≤ rbmBiAlpha X0 t n k p := by
  unfold rbmBiAlpha
  positivity

private theorem rbmBiBeta_nonneg (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (k : ℕ)
    (q : Fin m × ℝ) : 0 ≤ rbmBiBeta X0 t n k q := by
  unfold rbmBiBeta
  positivity

private theorem rbmBiE_nonneg {m : ℕ} (n : Fin m → ℕ) (q : Fin m × ℝ) : 0 ≤ rbmBiE n q := by
  unfold rbmBiE
  positivity

private theorem rbmBiA_nonneg (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (p : Fin m × ℝ) :
    0 ≤ rbmBiA X0 t n p :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => rbmBiAlpha_nonneg X0 t n k p)

private theorem rbmBiB_nonneg (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (q : Fin m × ℝ) :
    0 ≤ rbmBiB X0 t n q :=
  add_nonneg (rbmBiE_nonneg n q) (Finset.sum_nonneg fun k _ => rbmBiBeta_nonneg X0 t n k q)

private theorem le_rbmBiTotal {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : n i ≤ rbmBiTotal n :=
  Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem rbmBi_conj_apply (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (p q : Fin m × ℝ) :
    Fredholm.conjugate (rbmBiConj n) (rbmBiorthogonalKernel X0 t n) p q =
      Real.exp (-rbmBiW n p.1 * p.2) * rbmBiorthogonalKernel X0 t n p q *
        Real.exp (rbmBiW n q.1 * q.2) := by
  simp only [Fredholm.conjugate, rbmBiConj, Units.val_mk0, ← Real.exp_neg, neg_mul, neg_neg]

/-- The Volterra block after conjugation. -/
private theorem rbmBi_volterra_bound {m : ℕ} (n : Fin m → ℕ) (p q : Fin m × ℝ) :
    Real.exp (-rbmBiW n p.1 * p.2) * |rbmVolterra (n p.1, p.2) (n q.1, q.2)| *
      Real.exp (rbmBiW n q.1 * q.2) ≤ rbmBiE n q := by
  unfold rbmVolterra
  split_ifs with h
  · simp only [abs_neg]
    rw [abs_of_nonneg (rbmInvDeriv_nonneg _ _ _)]
    have hb := rbmInvDeriv_le_exp (one_le_rbmBiW n p.1) (n q.1 - n p.1) p.2 q.2
    have hM : ((n q.1 - n p.1 : ℕ) : ℝ) = rbmBiW n q.1 - rbmBiW n p.1 := by
      unfold rbmBiW
      rw [Nat.cast_sub h.le]
      ring
    have hmem : n q.1 - n p.1 ∈ Finset.Icc 1 (rbmBiTotal n) :=
      Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans (le_rbmBiTotal n q.1)⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun M : ℕ => Real.exp ((M : ℝ) * q.2))
      (fun _ _ => (Real.exp_pos _).le) hmem)
    calc Real.exp (-rbmBiW n p.1 * p.2) * rbmInvDeriv (n q.1 - n p.1) p.2 q.2 *
          Real.exp (rbmBiW n q.1 * q.2)
        ≤ Real.exp (-rbmBiW n p.1 * p.2) * Real.exp (rbmBiW n p.1 * (p.2 - q.2)) *
            Real.exp (rbmBiW n q.1 * q.2) := by gcongr
      _ = Real.exp (((n q.1 - n p.1 : ℕ) : ℝ) * q.2) := by
          rw [← Real.exp_add, ← Real.exp_add, hM]
          ring_nf
  · simp only [neg_zero, abs_zero, mul_zero, zero_mul]
    exact rbmBiE_nonneg n q

private theorem rbmBi_bound (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ) (p q : Fin m × ℝ) :
    ‖Fredholm.conjugate (rbmBiConj n) (rbmBiorthogonalKernel X0 t n) p q‖ ≤
      rbmBiA X0 t n p * rbmBiB X0 t n q := by
  rw [rbmBi_conj_apply, Real.norm_eq_abs]
  set ea := Real.exp (-rbmBiW n p.1 * p.2)
  set eb := Real.exp (rbmBiW n q.1 * q.2)
  set S := Finset.Icc 1 (n q.1)
  have hea : 0 ≤ ea := (Real.exp_pos _).le
  have heb : 0 ≤ eb := (Real.exp_pos _).le
  simp only [rbmBiorthogonalKernel, rbmBiorthogonalKernelAt]
  set V := rbmVolterra (n p.1, p.2) (n q.1, q.2)
  have hV := rbmBi_volterra_bound n p q
  have hF : ea * |∑ k ∈ S, rbmPsiInt X0 t (n p.1) ((n p.1 : ℤ) - k) p.2 *
      (rbmPhi X0 t (n q.1) (n q.1 - k)).eval q.2| * eb ≤
      (∑ k ∈ Finset.Icc 1 (rbmBiTotal n), rbmBiAlpha X0 t n k p) *
        ∑ k ∈ S, rbmBiBeta X0 t n k q := by
    calc ea * |∑ k ∈ S, rbmPsiInt X0 t (n p.1) ((n p.1 : ℤ) - k) p.2 *
          (rbmPhi X0 t (n q.1) (n q.1 - k)).eval q.2| * eb
        ≤ ea * (∑ k ∈ S, |rbmPsiInt X0 t (n p.1) ((n p.1 : ℤ) - k) p.2 *
          (rbmPhi X0 t (n q.1) (n q.1 - k)).eval q.2|) * eb := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ S, rbmBiAlpha X0 t n k p * rbmBiBeta X0 t n k q := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [rbmBiAlpha, rbmBiBeta, abs_mul]
          ring
      _ ≤ ∑ k ∈ S, (∑ k ∈ Finset.Icc 1 (rbmBiTotal n), rbmBiAlpha X0 t n k p) *
          rbmBiBeta X0 t n k q := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_
            (rbmBiBeta_nonneg X0 t n k q)
          refine Finset.single_le_sum (fun j _ => rbmBiAlpha_nonneg X0 t n j p) ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨h1, h2.trans (le_rbmBiTotal n q.1)⟩
      _ = _ := by rw [Finset.mul_sum]
  have hsplit : |ea * (V + ∑ k ∈ S, rbmPsiInt X0 t (n p.1) ((n p.1 : ℤ) - k) p.2 *
      (rbmPhi X0 t (n q.1) (n q.1 - k)).eval q.2) * eb| ≤
      ea * |V| * eb + ea * |∑ k ∈ S, rbmPsiInt X0 t (n p.1) ((n p.1 : ℤ) - k) p.2 *
        (rbmPhi X0 t (n q.1) (n q.1 - k)).eval q.2| * eb := by
    rw [abs_mul, abs_mul, abs_of_nonneg hea, abs_of_nonneg heb, ← add_mul, ← mul_add]
    gcongr
    exact abs_add_le _ _
  refine hsplit.trans ((add_le_add hV hF).trans ?_)
  unfold rbmBiA rbmBiB
  have h0 := Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 1 (rbmBiTotal n)) =>
    rbmBiAlpha_nonneg X0 t n k p
  have h1 := Finset.sum_nonneg fun k (_ : k ∈ S) => rbmBiBeta_nonneg X0 t n k q
  have h2 := rbmBiE_nonneg n q
  nlinarith

private theorem measurable_rbmBiorthogonalKernelAt_rows (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (r r' : ℕ) : Measurable fun z : ℝ × ℝ => rbmBiorthogonalKernelAt X0 t (r, z.1) (r', z.2) := by
  unfold rbmBiorthogonalKernelAt rbmVolterra
  dsimp only
  refine Measurable.add ?_ (Finset.measurable_sum _ fun k _ =>
    ((measurable_rbmPsiInt X0 ht r _).comp measurable_fst).mul
      ((Polynomial.continuous _).measurable.comp measurable_snd))
  refine Measurable.neg ?_
  by_cases h : r < r'
  · simp only [h, ite_true]
    exact measurable_rbmInvDeriv _
  · simp only [h, ite_false]
    exact measurable_const

private theorem stronglyMeasurable_rbmBi_conj (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (n : Fin m → ℕ) :
    StronglyMeasurable (Function.uncurry
      (Fredholm.conjugate (rbmBiConj n) (rbmBiorthogonalKernel X0 t n))) := by
  have hG : Measurable fun w : (Fin m × Fin m) × (ℝ × ℝ) =>
      rbmBiorthogonalKernelAt X0 t (n w.1.1, w.2.1) (n w.1.2, w.2.2) :=
    measurable_from_prod_countable_right fun ij =>
      measurable_rbmBiorthogonalKernelAt_rows X0 ht (n ij.1) (n ij.2)
  have hK : Measurable fun z : (Fin m × ℝ) × (Fin m × ℝ) =>
      rbmBiorthogonalKernel X0 t n z.1 z.2 :=
    hG.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd))
  have hW : Measurable fun i : Fin m => rbmBiW n i := Measurable.of_discrete
  have he : Function.uncurry (Fredholm.conjugate (rbmBiConj n) (rbmBiorthogonalKernel X0 t n)) =
      fun z => Real.exp (-rbmBiW n z.1.1 * z.1.2) * rbmBiorthogonalKernel X0 t n z.1 z.2 *
        Real.exp (rbmBiW n z.2.1 * z.2.2) := by
    funext z
    exact rbmBi_conj_apply X0 t n z.1 z.2
  rw [he]
  refine Measurable.stronglyMeasurable ?_
  refine ((Real.continuous_exp.measurable.comp ((hW.comp measurable_fst.fst).neg.mul
    measurable_fst.snd)).mul hK).mul
    (Real.continuous_exp.measurable.comp ((hW.comp measurable_snd.fst).mul measurable_snd.snd))

private theorem measurable_rbmBiAB (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (n : Fin m → ℕ) : Measurable fun p : Fin m × ℝ => rbmBiA X0 t n p * rbmBiB X0 t n p := by
  refine measurable_from_prod_countable_right fun i => ?_
  have hα (k : ℕ) : Measurable fun x : ℝ => rbmBiAlpha X0 t n k (i, x) := by
    unfold rbmBiAlpha
    dsimp only
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (continuous_abs.measurable.comp (measurable_rbmPsiInt X0 ht _ _))
  have hβ (k : ℕ) : Measurable fun x : ℝ => rbmBiBeta X0 t n k (i, x) := by
    unfold rbmBiBeta
    dsimp only
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (continuous_abs.comp (Polynomial.continuous _)).measurable
  unfold rbmBiA rbmBiB rbmBiE
  dsimp only
  refine (measurable_const.add (Finset.measurable_sum _ fun k _ => hα k)).mul
    ((Finset.measurable_sum _ fun M _ => Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).add (Finset.measurable_sum _ fun k _ => hβ k))

private theorem integrableOn_rbmBiAB_section (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (n : Fin m → ℕ) (i : Fin m) (a : ℝ) :
    IntegrableOn (fun x => rbmBiA X0 t n (i, x) * rbmBiB X0 t n (i, x)) (Iic a) := by
  set T := Finset.Icc 1 (rbmBiTotal n)
  set S := Finset.Icc 1 (n i)
  have hc := one_le_rbmBiW n i
  have hM (M : ℕ) (hM : M ∈ T) : (0 : ℝ) < M := by
    exact_mod_cast (Finset.mem_Icc.mp hM).1
  have hE : IntegrableOn (fun x => rbmBiE n (i, x)) (Iic a) :=
    integrable_finsetSum _ fun M hMT => integrableOn_exp_mul_Iic (hM M hMT) a
  have hU : IntegrableOn (fun x => ∑ l ∈ S, rbmBiBeta X0 t n l (i, x)) (Iic a) := by
    refine integrable_finsetSum _ fun l _ => ?_
    unfold rbmBiBeta
    dsimp only
    exact integrableOn_exp_mul_abs_eval_Iic (by linarith : (0 : ℝ) < rbmBiW n i) _ a
  have hAE : IntegrableOn (fun x => ∑ k ∈ T, ∑ M ∈ T,
      rbmBiAlpha X0 t n k (i, x) * Real.exp ((M : ℝ) * x)) (Iic a) := by
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun M hMT => ?_
    unfold rbmBiAlpha
    dsimp only
    exact integrableOn_rbmPsiInt_mul_exp X0 ht hc _ _ (hM M hMT) a
  have hAU : IntegrableOn (fun x => ∑ k ∈ T, ∑ l ∈ S,
      rbmBiAlpha X0 t n k (i, x) * rbmBiBeta X0 t n l (i, x)) (Iic a) := by
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
    unfold rbmBiAlpha rbmBiBeta
    dsimp only
    exact integrableOn_rbmPsiInt_mul_poly X0 ht hc _ _ _ a
  refine ((hE.add hU).add (hAE.add hAU)).congr_fun (fun x _ => ?_) measurableSet_Iic
  simp only [Pi.add_apply, rbmBiA, rbmBiB, rbmBiE]
  rw [add_mul, one_mul, Finset.sum_mul]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- **M2b, admissibility part**: the biorthogonal RBM kernel of NQR Thm 5.1 is admissible on
`{(i, z) | z ≤ a_i}`, for any data, any rows and any `t > 0`. -/
theorem isAdmissible_rbmBiorthogonalKernel (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (n : Fin m → ℕ) (a : Fin m → ℝ) :
    Fredholm.IsAdmissible (rbmGapMeasure a) (rbmBiorthogonalKernel X0 t n) := by
  refine (Fredholm.isAdmissible_conjugate_iff (rbmBiConj n) _).1 ?_
  exact Fredholm.isAdmissible_of_bound (stronglyMeasurable_rbmBi_conj X0 ht n)
    (rbmBiA_nonneg X0 t n) (rbmBiB_nonneg X0 t n)
    (integrable_rbmGapMeasure_of_sections a (measurable_rbmBiAB X0 ht n)
      fun i => integrableOn_rbmBiAB_section X0 ht n i (a i))
    (rbmBi_bound X0 t n)

/-- The envelope behind `isAdmissible_rbmBiorthogonalKernel`, for reuse (one conjugation and one
rank-one envelope that serve every threshold vector `a`). -/
theorem exists_rbmBiorthogonal_envelope (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (n : Fin m → ℕ) :
    ∃ (d : Fin m × ℝ → ℝˣ) (A B : Fin m × ℝ → ℝ),
      StronglyMeasurable (Function.uncurry (Fredholm.conjugate d (rbmBiorthogonalKernel X0 t n))) ∧
      (∀ p, 0 ≤ A p) ∧ (∀ p, 0 ≤ B p) ∧
      (∀ a : Fin m → ℝ, Integrable (fun p => A p * B p) (rbmGapMeasure a)) ∧
      ∀ p q, ‖Fredholm.conjugate d (rbmBiorthogonalKernel X0 t n) p q‖ ≤ A p * B q :=
  ⟨rbmBiConj n, rbmBiA X0 t n, rbmBiB X0 t n, stronglyMeasurable_rbmBi_conj X0 ht n,
    rbmBiA_nonneg X0 t n, rbmBiB_nonneg X0 t n,
    fun a => integrable_rbmGapMeasure_of_sections a (measurable_rbmBiAB X0 ht n)
      fun i => integrableOn_rbmBiAB_section X0 ht n i (a i),
    rbmBi_bound X0 t n⟩

end KPZIdentification.RBM.TasepLimit

end
