/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.KernelDecomp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PsiBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform envelope and pointwise limit of the rescaled TASEP kernel

For lattice data with `y_i/r → X₀(i + 1)`, the conjugated rescaled kernels have one envelope
`A · B(q)`, with `A` a constant and `B` integrable on every half-line, valid for all large `κ` and
at all pairs of points (`exists_ubKernel_envelope`). They converge at every pair of points to the
conjugated biorthogonal RBM kernel (`tendsto_conjugate_ubKernel`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

private theorem ubWeight_pos {N m : ℕ} (labels : Fin m → Fin N) (i : Fin m) :
    1 ≤ ubWeight labels i := by
  unfold ubWeight
  linarith [(Nat.cast_nonneg (labels i).val : (0 : ℝ) ≤ _)]

/-- The weighted dual modes against a fixed polynomial. -/
private theorem ubPhi_weighted_bound {N : ℕ} (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr1 : ∀ κ, 1 ≤ r κ) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (n j : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ κ in atTop, ∀ (hj : j ≤ n) (z : ℝ),
      |ubPhi t (r κ) (y κ) n j hj (ubSite (r κ) t z)| ≤ C * (3 + z ^ 2) ^ N := by
  by_cases hj : j ≤ n
  · obtain ⟨C, hC, h⟩ := ubPhi_bound X0 ht hr hr1 y hy n j hj
    refine ⟨C, hC, h.mono fun κ hκ _ z => (hκ _).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    have hr0 : 0 < r κ := by linarith [hr1 κ]
    have h1 := ubSite_le hr0 t z
    have h2 := lt_ubSite hr0 t z
    have h3 : 1 / r κ ≤ 1 := by rw [div_le_one hr0]; exact hr1 κ
    have h4 : |((ubSite (r κ) t z : ℝ) - r κ ^ 2 * t) / r κ| ≤ |z| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
    have h5 : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1), abs_nonneg z]
    calc _ ≤ (3 + z ^ 2) ^ (n.val - j.val) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (3 + z ^ 2) ^ N := pow_le_pow_right₀ (by nlinarith [sq_nonneg z]) (by omega)
  · exact ⟨0, le_rfl, Eventually.of_forall fun κ h => absurd h hj⟩

/-- The column envelope. -/
private noncomputable def ubB {N m : ℕ} (labels : Fin m → Fin N) (D : Fin N → Fin N → ℝ)
    (q : Fin m × ℝ) : ℝ :=
  ∑ M ∈ Finset.Icc 1 N, Real.exp ((M : ℝ) * q.2) +
    ∑ j : Fin N, D (labels q.1) j * (Real.exp (ubWeight labels q.1 * q.2) * (3 + q.2 ^ 2) ^ N)

private theorem ub_integrableOn_B {N m : ℕ} (labels : Fin m → Fin N) (D : Fin N → Fin N → ℝ)
    (i : Fin m) (a : ℝ) : IntegrableOn (fun x => ubB labels D (i, x)) (Iic a) := by
  unfold ubB
  dsimp only
  refine (integrable_finsetSum _ fun M hM => integrableOn_exp_mul_Iic
    (by exact_mod_cast (Finset.mem_Icc.mp hM).1) a).add (integrable_finsetSum _ fun j _ =>
      Integrable.const_mul ?_ _)
  have h := integrableOn_exp_mul_abs_eval_Iic
    (lt_of_lt_of_le zero_lt_one (ubWeight_pos labels i))
    ((3 + Polynomial.X ^ 2 : Polynomial ℝ) ^ N) a
  refine h.congr_fun (fun x _ => ?_) measurableSet_Iic
  have he : ((3 + Polynomial.X ^ 2 : Polynomial ℝ) ^ N).eval x = (3 + x ^ 2) ^ N := by simp
  dsimp only
  rw [he, abs_of_nonneg (by positivity)]

private theorem ub_measurable_B {N m : ℕ} (labels : Fin m → Fin N) (D : Fin N → Fin N → ℝ) :
    Measurable (ubB labels D) := by
  refine measurable_from_prod_countable_right fun i => ?_
  unfold ubB
  dsimp only
  fun_prop

/-- **The uniform envelope.** -/
theorem exists_ubKernel_envelope {N m : ℕ} (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr1 : ∀ κ, 1 ≤ r κ) (hr0 : ∀ κ, 0 < r κ)
    (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (labels : Fin m → Fin N) :
    ∃ (A : ℝ) (B : Fin m × ℝ → ℝ), 0 ≤ A ∧ (∀ q, 0 ≤ B q) ∧ Measurable B ∧
      (∀ i a, IntegrableOn (fun x => B (i, x)) (Iic a)) ∧
      ∀ᶠ κ in atTop, ∀ p q : Fin m × ℝ,
        ‖Fredholm.conjugate (ubConj t (hr0 κ) labels) (ubKernel t (r κ) (y κ) labels) p q‖ ≤
          A * B q := by
  choose C hC hCb using fun (i : Fin m) (j : Fin N) =>
    ubPsi_bound X0 ht (lt_of_lt_of_le zero_lt_one (ubWeight_pos labels i)) hr1 y hy (labels i) j
  choose D hD hDb using fun n j : Fin N => ubPhi_weighted_bound X0 ht hr hr1 y hy n j
  set A := 1 + ∑ i : Fin m, ∑ j : Fin N, C i j
  have hsum0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin N, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  have hA1 : 1 ≤ A := by linarith
  have hCA (i : Fin m) (j : Fin N) : C i j ≤ A := by
    have h1 := Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC i j) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, C i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i)
    linarith
  have hE (q : Fin m × ℝ) : 0 ≤ ∑ M ∈ Finset.Icc 1 N, Real.exp ((M : ℝ) * q.2) := by positivity
  have hG (q : Fin m × ℝ) (j : Fin N) :
      0 ≤ D (labels q.1) j * (Real.exp (ubWeight labels q.1 * q.2) * (3 + q.2 ^ 2) ^ N) :=
    mul_nonneg (hD _ _) (by positivity)
  refine ⟨A, ubB labels D, by linarith, fun q => add_nonneg (hE q)
    (Finset.sum_nonneg fun j _ => hG q j), ub_measurable_B labels D, ub_integrableOn_B labels D, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => hCb i j,
    eventually_all.mpr fun n => eventually_all.mpr fun j => hDb n j] with κ h1 h2 p q
  rw [conjugate_ubKernel_eq, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  unfold ubB
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [abs_neg]
    refine le_trans ?_ (le_mul_of_one_le_left (hE q) hA1)
    split_ifs with h
    · have hab : (labels p.1).val < (labels q.1).val := h
      set M := (labels q.1).val - (labels p.1).val
      have hM : (M : ℝ) = ubWeight labels q.1 - ubWeight labels p.1 := by
        simp only [M, ubWeight]
        rw [Nat.cast_sub hab.le]
        ring
      have hmem : M ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨by omega, by have := (labels q.1).isLt; omega⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun M : ℕ => Real.exp ((M : ℝ) * q.2))
        (fun _ _ => (Real.exp_pos _).le) hmem)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      calc _ ≤ Real.exp (-ubWeight labels p.1 * p.2) *
            Real.exp (ubWeight labels p.1 * (p.2 - q.2)) * Real.exp (ubWeight labels q.1 * q.2)
              := by
            gcongr
            exact ubVolt_bound (hr0 κ) (ubWeight_pos labels p.1) (by omega) t p.2 q.2
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add, hM]
            ring_nf
    · rw [abs_zero]
      exact hE q
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (j : Finset.Iic (labels q.1)) :
        |Real.exp (-ubWeight labels p.1 * p.2) * ubPsi t (r κ) (y κ) (labels p.1) j.val
            (ubSite (r κ) t p.2) * (Real.exp (ubWeight labels q.1 * q.2) *
          ubPhi t (r κ) (y κ) (labels q.1) j.val (Finset.mem_Iic.mp j.property)
            (ubSite (r κ) t q.2))| ≤
        A * (D (labels q.1) j.val *
          (Real.exp (ubWeight labels q.1 * q.2) * (3 + q.2 ^ 2) ^ N)) := by
      rw [abs_mul]
      refine mul_le_mul ((h1 p.1 j.val p.2).trans (hCA _ _)) ?_ (abs_nonneg _) (by linarith)
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 _ _ (Finset.mem_Iic.mp j.property) _) (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [Finset.sum_coe_sort (Finset.Iic (labels q.1)) fun j => A * (D (labels q.1) j *
      (Real.exp (ubWeight labels q.1 * q.2) * (3 + q.2 ^ 2) ^ N))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      mul_nonneg (by linarith) (hG q j)

/-- The conjugation of the limit kernel. -/
@[expose] noncomputable def ubLimitConj {N m : ℕ} (labels : Fin m → Fin N) (p : Fin m × ℝ) : ℝˣ :=
  Units.mk0 (Real.exp (-ubWeight labels p.1 * p.2)) (Real.exp_ne_zero _)

private theorem ub_sum_Icc_eq {N : ℕ} (b : Fin N) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (b.val + 1), g k = ∑ j : Finset.Iic b, g (j.val.val + 1) := by
  rw [Finset.sum_coe_sort (Finset.Iic b) fun j => g (j.val + 1)]
  symm
  refine Finset.sum_bij (fun j _ => j.val + 1) (fun j hj => ?_) (fun i _ j _ h => ?_)
    (fun k hk => ?_) fun _ _ => rfl
  · have : j.val ≤ b.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Fin.ext (by omega)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have := b.isLt
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by simp only; omega)), by
      simp only; omega⟩

/-- **Pointwise limit of the kernels**, at every pair of points. -/
theorem tendsto_conjugate_ubKernel {N m : ℕ} (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr1 : ∀ κ, 1 ≤ r κ) (hr0 : ∀ κ, 0 < r κ)
    (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (labels : Fin m → Fin N) (p q : Fin m × ℝ) :
    Tendsto (fun κ => Fredholm.conjugate (ubConj t (hr0 κ) labels)
        (ubKernel t (r κ) (y κ) labels) p q) atTop
      (𝓝 (Fredholm.conjugate (ubLimitConj labels)
        (rbmBiorthogonalKernel X0 t fun i => (labels i).val + 1) p q)) := by
  set e := Real.exp (-ubWeight labels p.1 * p.2)
  set e' := Real.exp (ubWeight labels q.1 * q.2)
  have hlim : Fredholm.conjugate (ubLimitConj labels)
      (rbmBiorthogonalKernel X0 t fun i => (labels i).val + 1) p q =
      -(if labels p.1 < labels q.1 then
          e * rbmInvDeriv ((labels q.1).val - (labels p.1).val) p.2 q.2 * e' else 0) +
        ∑ j : Finset.Iic (labels q.1),
          (e * rbmPsiInt X0 t ((labels p.1).val + 1)
            ((((labels p.1).val + 1 : ℕ) : ℤ) - (j.val.val + 1 : ℕ)) p.2) *
          (e' * (rbmPhi X0 t ((labels q.1).val + 1) ((labels q.1).val - j.val.val)).eval q.2) := by
    have hinv : ((ubLimitConj labels q : ℝˣ) : ℝ)⁻¹ = e' := by
      simp only [ubLimitConj, Units.val_mk0, e', ← Real.exp_neg, neg_mul, neg_neg]
    unfold Fredholm.conjugate
    rw [hinv]
    unfold rbmBiorthogonalKernel rbmBiorthogonalKernelAt rbmVolterra
    dsimp only
    rw [ub_sum_Icc_eq (labels q.1), mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    change e * _ * e' + _ = _
    congr 1
    · by_cases h : labels p.1 < labels q.1
      · have h' : (labels p.1).val + 1 < (labels q.1).val + 1 := Nat.succ_lt_succ h
        rw [ite_eq_left h, ite_eq_left h', Nat.add_sub_add_right]
        ring
      · have h' : ¬ (labels p.1).val + 1 < (labels q.1).val + 1 :=
          fun hc => h (Nat.lt_of_succ_lt_succ hc)
        rw [ite_eq_right h, ite_eq_right h']
        ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right]
      change e * _ * e' = _
      ring
  rw [hlim]
  simp only [conjugate_ubKernel_eq]
  refine Tendsto.add (Tendsto.neg ?_) (tendsto_finsetSum _ fun j _ => ?_)
  · split_ifs with h
    · have hab : (labels p.1).val < (labels q.1).val := h
      exact ((tendsto_ubVolt hr (by omega) t p.2 q.2).const_mul _).mul_const _
    · exact tendsto_const_nhds
  · exact ((tendsto_ubPsi X0 ht hr y hy _ _ p.2).const_mul _).mul
      ((tendsto_ubPhi X0 t hr hr1 y hy _ _ _ (tendsto_ubSite hr t q.2)).const_mul _)

end KPZIdentification.RBM.UniformBound

end
