/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeFiniteLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescingBridgeInteriorLimit

/-! Finite observation limits for coalescing ordered Brownian bridges. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators

namespace PathLaws.DL

/-- The coalescing ordered bridge has the canonical empty observation law,
including in rank zero, by `orderedBrownianBridgeKernel_empty_history`. -/
theorem coalescing_bridge_empty_history {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) :
    (Measure.dirac (Fin.elim0 : Fin 0 → Fin n → ℝ)) Set.univ = 1 ∧
    ∀ (ε : ℝ) (hε : 0 < ε),
      (orderedBrownianBridgeKernel T hT (fun i : Fin n => ε * (i : ℝ))
        ⟨fun i => ε * (i : ℝ), strictMono_spaced_start hε⟩).map
          (fun _ => (Fin.elim0 : Fin 0 → Fin n → ℝ)) =
        Measure.dirac Fin.elim0 := by
  -- Empty product observations are constant and their Dirac law has unit mass.
  refine ⟨by simp, ?_⟩
  intro ε hε
  exact orderedBrownianBridgeKernel_empty_history T hT _
    (strictMono_spaced_start hε) _

/-- The two normalized boundary determinants converge pointwise around any
fixed interior determinant product, using
`PathLaws.tendsto_spaced_gaussian_det_div_vandermonde`,
`PathLaws.gaussian_det_transpose` and
`PathLaws.tendsto_gaussian_coalescing_bridge_normalization`. -/
theorem coalescing_bridge_boundary_product_tendsto {n : ℕ}
    (s r T : ℝ≥0) (hT : 0 < T) (x y : Fin n → ℝ) (K : ℝ) :
    Tendsto (fun ε : ℝ =>
      (((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (x j)).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) * K *
       ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det)) /
      ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2))
      (𝓝[>] 0) (𝓝 (
        (((∏ j : Fin n, gaussianPDFReal 0 s (x j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (x j - x i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) * K *
         ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))) /
        ((gaussianPDFReal 0 T 0) ^ n *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))))) := by
  -- Transposition makes the exit factor an accepted one-endpoint limit.
  have hright := tendsto_spaced_gaussian_det_div_vandermonde y r
  have hright' : Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det)
      (𝓝[>] 0) (𝓝 ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))) := by
    convert hright using 1
    funext ε
    rw [gaussian_det_transpose]
  -- Multiply the boundary limits and divide by the positive endpoint limit.
  exact (((tendsto_spaced_gaussian_det_div_vandermonde x s).mul_const K).mul hright').div
    (tendsto_gaussian_coalescing_bridge_normalization T hT)
    (ne_of_gt (gaussian_coalescing_bridge_normalization_pos hT))

/-- The absolute Gaussian transition determinant is bounded by the sum of
its unsigned permutation products, by `Matrix.det_apply'`. -/
theorem abs_gaussian_transition_det_le_permutation_sum {n : ℕ}
    (t : ℝ≥0) (x y : Fin n → ℝ) :
    |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) t (y j)).det| ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, gaussianPDFReal (x (σ j)) t (y j) := by
  classical
  -- Expand the determinant and apply the triangle inequality to the sum.
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n,
          gaussianPDFReal (x (σ j)) t (y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      -- Each sign has absolute value one and Gaussian entries are nonnegative.
      rw [abs_mul, Finset.abs_prod]
      have hs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [hs, one_mul]
      apply Finset.prod_congr rfl
      intro j _
      exact abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)

/-- A finite product of absolute Gaussian transition determinants is bounded
by the corresponding product of permutation sums, using `Finset.prod_le_prod₀` and
`abs_gaussian_transition_det_le_permutation_sum`. -/
theorem abs_gaussian_transition_product_le {n k : ℕ}
    (t : Fin k → ℝ≥0) (x y : Fin k → Fin n → ℝ) :
    (∏ l : Fin k,
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (x l i) (t l) (y l j)).det|) ≤
    ∏ l : Fin k, ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
      gaussianPDFReal (x l (σ j)) (t l) (y l j) := by
  -- Multiply the nonnegative pointwise permutation bounds.
  apply Finset.prod_le_prod₀
  · intro l _
    exact abs_nonneg _
  · intro l _
    exact abs_gaussian_transition_det_le_permutation_sum (t l) (x l) (y l)


/-- The Gaussian energy in the original coordinates is controlled by the
first vector and the successive permuted increments, using
`Equiv.sum_comp` to preserve the squared norm at each transition. -/
theorem coalescing_bridge_observation_energy_le {n k : ℕ}
    (z : Fin (k + 1) → Fin n → ℝ) (σ : Fin k → Equiv.Perm (Fin n)) :
    (∑ l : Fin (k + 1), ∑ i : Fin n, z l i ^ 2) ≤
      ((k + 1 : ℕ) : ℝ) * 4 ^ k *
        ((∑ i : Fin n, z 0 i ^ 2) +
          ∑ l : Fin k, ∑ i : Fin n, (z l.succ i - z l.castSucc (σ l i)) ^ 2) := by
  let E := (∑ i : Fin n, z 0 i ^ 2) +
    ∑ l : Fin k, ∑ i : Fin n, (z l.succ i - z l.castSucc (σ l i)) ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  -- A single step costs at most twice the preceding energy and twice the increment energy.
  have hstep (l : Fin k) :
      (∑ i : Fin n, z l.succ i ^ 2) ≤
        2 * (∑ i : Fin n, z l.castSucc i ^ 2) + 2 * E := by
    have hinc :
        (∑ i : Fin n, (z l.succ i - z l.castSucc (σ l i)) ^ 2) ≤ E := by
      apply le_add_of_nonneg_of_le (by positivity)
      exact Finset.single_le_sum (f := fun j : Fin k => ∑ i : Fin n, (z j.succ i - z j.castSucc (σ j
        i)) ^ 2) (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
        (Finset.mem_univ l)
    calc
      _ ≤ ∑ i : Fin n, (2 * z l.castSucc (σ l i) ^ 2 +
          2 * (z l.succ i - z l.castSucc (σ l i)) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (z l.succ i - 2 * z l.castSucc (σ l i))]
      _ = 2 * (∑ i : Fin n, z l.castSucc i ^ 2) +
          2 * (∑ i : Fin n, (z l.succ i - z l.castSucc (σ l i)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Equiv.sum_comp (σ l) (fun i => z l.castSucc i ^ 2)]
      _ ≤ _ := by gcongr
  -- Iterate the step bound along the history and sum the uniform bound.
  have hprefix (l : Fin (k + 1)) : (∑ i : Fin n, z l i ^ 2) ≤ 4 ^ l.val * E := by
    induction l using Fin.induction with
    | zero => simpa only [Fin.val_zero, pow_zero, one_mul] using
        (le_add_of_nonneg_right (a := ∑ i : Fin n, z 0 i ^ 2)
          (by positivity : 0 ≤ ∑ l : Fin k, ∑ i : Fin n,
            (z l.succ i - z l.castSucc (σ l i)) ^ 2))
    | succ l ih =>
      have hp : (1 : ℝ) ≤ 4 ^ l.val := one_le_pow₀ (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hp hE
      calc
        _ ≤ 2 * (∑ i : Fin n, z l.castSucc i ^ 2) + 2 * E := hstep l
        _ ≤ 2 * (4 ^ l.val * E) + 2 * E :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
        _ ≤ 4 ^ l.succ.val * E := by
          rw [Fin.val_succ, pow_succ]
          nlinarith only [hmul]
  change _ ≤ _ * _ * E
  calc
    _ ≤ ∑ _l : Fin (k + 1), 4 ^ k * E := by
      apply Finset.sum_le_sum
      intro l _
      exact (hprefix l).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ l.isLt)) hE)
    _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]


/-- The Gaussian of the permuted increment energy is integrable on
observation volume, by `coalescing_bridge_observation_energy_le` and
`integrable_exp_neg_mul_sq`. -/
theorem integrable_gaussian_observation_energy {n k : ℕ} {b : ℝ} (hb : 0 < b)
    (σ : Fin k → Equiv.Perm (Fin n)) :
    Integrable (fun z : Fin (k + 1) → Fin n → ℝ =>
      Real.exp (-b * ((∑ i : Fin n, z 0 i ^ 2) +
        ∑ l : Fin k, ∑ i : Fin n, (z l.succ i - z l.castSucc (σ l i)) ^ 2))) := by
  let C : ℝ := ((k + 1 : ℕ) : ℝ) * 4 ^ k
  have hC : 0 < C := by dsimp [C]; positivity
  -- A smaller precision gives a separable Gaussian in the observation coordinates.
  have hprod : Integrable (fun z : Fin (k + 1) → Fin n → ℝ =>
      ∏ l : Fin (k + 1), ∏ i : Fin n, Real.exp (-(b / C) * z l i ^ 2)) :=
    Integrable.fintype_prod (fun _ => Integrable.fintype_prod
      (fun _ => integrable_exp_neg_mul_sq (div_pos hb hC)))
  apply hprod.mono'
  · exact (show Continuous (fun z : Fin (k + 1) → Fin n → ℝ =>
        Real.exp (-b * ((∑ i : Fin n, z 0 i ^ 2) +
          ∑ l : Fin k, ∑ i : Fin n, (z l.succ i - z l.castSucc (σ l i)) ^ 2))) by
      fun_prop).aestronglyMeasurable
  -- Compare the exponents using the energy bound before taking exponentials.
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp_rw [← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have hscaled := mul_le_mul_of_nonneg_left (coalescing_bridge_observation_energy_le z σ)
    (div_nonneg hb.le hC.le)
  change b / C * _ ≤ b / C * (C * _) at hscaled
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hscaled
  simpa only [neg_mul, neg_le_neg_iff] using hscaled


private theorem gaussian_transition_le_common_precision (x y : ℝ) (t U : ℝ≥0)
    (ht : 0 < t) (htU : t ≤ U) :
    gaussianPDFReal x t y ≤
      (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp (-(1 / (2 * (U : ℝ))) * (y - x) ^ 2) := by
  -- Keep the normalization and decrease only the Gaussian precision.
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hle : (t : ℝ) ≤ U := by exact_mod_cast htU
  have hprec : 1 / (2 * (U : ℝ)) ≤ 1 / (2 * (t : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hle])
  rw [gaussianPDFReal_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_div, div_eq_inv_mul, ← neg_mul, one_div]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by simpa only [one_div] using hprec))
    (sq_nonneg _)

/-- The first centered Gaussian product times any sequence of unsigned
Gaussian transition products is integrable, using
`ProbabilityTheory.gaussianPDFReal_def` and `integrable_gaussian_observation_energy`. -/
theorem integrable_gaussian_observation_permutation_product {n k : ℕ}
    (s : ℝ≥0) (hs : 0 < s) (t : Fin k → ℝ≥0) (ht : ∀ l, 0 < t l)
    (σ : Fin k → Equiv.Perm (Fin n)) :
    Integrable (fun z : Fin (k + 1) → Fin n → ℝ =>
      (∏ i : Fin n, gaussianPDFReal 0 s (z 0 i)) *
        ∏ l : Fin k, ∏ i : Fin n, gaussianPDFReal (z l.castSucc (σ l i)) (t l) (z l.succ i)) := by
  let U := s + ∑ l, t l
  let b : ℝ := 1 / (2 * (U : ℝ))
  let c (v : ℝ≥0) := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let C := (∏ _i : Fin n, c s) * ∏ l : Fin k, ∏ _i : Fin n, c (t l)
  have hsU : s ≤ U := le_add_of_nonneg_right (by positivity)
  have htU (l : Fin k) : t l ≤ U := le_add_of_nonneg_of_le s.coe_nonneg
    (Finset.single_le_sum (f := t) (fun j _ => (t j).coe_nonneg) (Finset.mem_univ l))
  have hU : (0 : ℝ) < U := by exact_mod_cast hs.trans_le hsU
  have hb : 0 < b := by dsimp [b]; positivity
  -- Dominate the permutation product by a constant times the increment Gaussian.
  apply ((integrable_gaussian_observation_energy hb σ).const_mul C).mono'
  · exact (show Continuous (fun z : Fin (k + 1) → Fin n → ℝ =>
        (∏ i : Fin n, gaussianPDFReal 0 s (z 0 i)) *
          ∏ l : Fin k, ∏ i : Fin n,
            gaussianPDFReal (z l.castSucc (σ l i)) (t l) (z l.succ i)) by
      simp only [gaussianPDFReal_def]
      fun_prop).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)
    (Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _))]
  calc
    _ ≤ (∏ i : Fin n, c s * Real.exp (-b * z 0 i ^ 2)) *
          ∏ l : Fin k, ∏ i : Fin n,
            c (t l) * Real.exp (-b * (z l.succ i - z l.castSucc (σ l i)) ^ 2) := by
      apply mul_le_mul
      · apply Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg _ _ _)
        intro i _
        simpa only [sub_zero] using gaussian_transition_le_common_precision 0 (z 0 i) s U hs hsU
      · apply Finset.prod_le_prod₀
          (fun l _ => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)
        intro l _
        exact Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg _ _ _)
          (fun i _ => gaussian_transition_le_common_precision _ _ _ _ (ht l) (htU l))
      · exact Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun i _ =>
          gaussianPDFReal_nonneg _ _ _
      · dsimp [c]
        positivity
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      rw [mul_add, Real.exp_add]
      dsimp [C]
      ring


private theorem spaced_det_le_centered_gaussian_product {n : ℕ} {s : ℝ≥0} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Fin n → ℝ,
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (x j)).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| ≤
      C * ∏ i : Fin n, gaussianPDFReal 0 (2 * s) (x i) := by
  let d : ℝ := ((2 * n : ℕ) : ℝ) / (s : ℝ)
  let K := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))) /
    Real.sqrt (2 * Real.pi * (s : ℝ))) * Real.exp ((d + (4 * n : ℕ)) ^ 2 * (s : ℝ))
  let P : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((s : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hP : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j hj
    have hg : (i : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_Ioi.mp hj
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨P * K ^ n, mul_nonneg hP (pow_nonneg hK _), ?_⟩
  intro ε hε hε1 x
  -- Absorb each polynomial into the linear exponential and complete the square.
  refine (abs_spaced_gaussian_det_div_vandermonde_le hs hε hε1 x).trans ?_
  calc
    _ ≤ P * ∏ i : Fin n, K * gaussianPDFReal 0 (2 * s) (x i) := by
      apply mul_le_mul_of_nonneg_left _ hP
      apply Finset.prod_le_prod₀
      · intro i _
        exact mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
          (by positivity)
      · intro i _
        have hp : (1 + |x i|) ^ (4 * n) ≤ Real.exp (((4 * n : ℕ) : ℝ) * |x i|) := by
          rw [Real.exp_natCast_mul]
          exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |x i|]) _
        calc
          _ ≤ gaussianPDFReal 0 s (x i) *
              Real.exp (d * |x i|) * Real.exp (((4 * n : ℕ) : ℝ) * |x i|) :=
            mul_le_mul_of_nonneg_left hp
              (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
          _ = gaussianPDFReal 0 s (x i) * Real.exp ((d + (4 * n : ℕ)) * |x i|) := by
            rw [add_mul, Real.exp_add, mul_assoc]
          _ ≤ _ := gaussianPDFReal_mul_exp_abs_le hs _ _
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc]

/-- A common integrable envelope for the normalized finite-history numerator,
from `PathLaws.abs_spaced_gaussian_det_div_vandermonde_le` and
`integrable_gaussian_observation_permutation_product`. -/
theorem exists_coalescing_bridge_history_majorant {n k : ℕ} {s r : ℝ≥0}
    (hs : 0 < s) (hr : 0 < r) (t : Fin k → ℝ≥0) (ht : ∀ l, 0 < t l) :
    ∃ M : (Fin (k + 1) → Fin n → ℝ) → ℝ, Integrable M ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z,
      |(((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (z 0 j)).det /
            (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) *
        (∏ l : Fin k, (Matrix.of fun (i j : Fin n) => gaussianPDFReal
          (z l.castSucc i) (t l) (z l.succ j)).det) *
        ((Matrix.of fun (i j : Fin n) =>
          gaussianPDFReal (z (Fin.last k) i) r (ε * (j : ℝ))).det /
            (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det))| ≤ M z := by
  classical
  obtain ⟨C, hC, hleft⟩ := spaced_det_le_centered_gaussian_product (n := n) hs
  obtain ⟨R, B, _hR, _hRpos, hRb, hright⟩ :=
    exists_bounded_spaced_gaussian_det_majorant (n := n) hr
  let G (z : Fin (k + 1) → Fin n → ℝ) := ∏ i : Fin n, gaussianPDFReal 0 (2 * s) (z 0 i)
  let Q (z : Fin (k + 1) → Fin n → ℝ) (l : Fin k) (σ : Equiv.Perm (Fin n)) :=
    ∏ i : Fin n, gaussianPDFReal (z l.castSucc (σ i)) (t l) (z l.succ i)
  -- Expand the product of permutation sums and integrate the finitely many terms.
  have hI : Integrable (fun z => G z * ∏ l : Fin k, ∑ σ : Equiv.Perm (Fin n), Q z l σ) := by
    simp only [Fintype.prod_sum, Finset.mul_sum]
    exact integrable_finsetSum _ fun σ _ =>
      integrable_gaussian_observation_permutation_product (2 * s) (by positivity) t ht σ
  refine ⟨fun z => (C * B) * (G z * ∏ l : Fin k, ∑ σ : Equiv.Perm (Fin n), Q z l σ),
    hI.const_mul _, ?_⟩
  intro ε hε hε1 z
  -- Use the Gaussian bound at the entrance and the uniform bound at the exit.
  rw [abs_mul, abs_mul, Finset.abs_prod,
    gaussian_det_transpose (z (Fin.last k)) (fun i : Fin n => ε * (i : ℝ)) r]
  calc
    _ ≤ (C * G z) * (∏ l : Fin k, ∑ σ : Equiv.Perm (Fin n), Q z l σ) * B := by
      refine mul_le_mul ?_ ((hright ε hε hε1 _).trans (hRb _)) (abs_nonneg _) ?_
      · apply mul_le_mul (hleft ε hε hε1 _)
          (abs_gaussian_transition_product_le t (fun l => z l.castSucc) (fun l => z l.succ))
        · exact Finset.prod_nonneg fun _ _ => abs_nonneg _
        · exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
      · apply mul_nonneg
        · exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
        · exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
    _ = _ := by ring


/-- The normalized Gaussian history density converges in L¹ to the product
of the two entrance factors and intervening Gaussian determinants, divided
by the coalescing normalizer. This uses `coalescing_bridge_normalization_reciprocal`,
`coalescing_bridge_boundary_product_tendsto`, and
`exists_coalescing_bridge_history_majorant`. -/
theorem gaussian_coalescing_bridge_history_l1 {n k : ℕ} {s r T : ℝ≥0}
    (hs : 0 < s) (hr : 0 < r) (hT : 0 < T)
    (t : Fin k → ℝ≥0) (ht : ∀ l, 0 < t l) :
    let K := fun z : Fin (k + 1) → Fin n → ℝ =>
      ∏ l : Fin k, (Matrix.of fun (i j : Fin n) => gaussianPDFReal
        (z l.castSucc i) (t l) (z l.succ j)).det
    let a := fun (ε : ℝ) (i : Fin n) => ε * (i : ℝ)
    let V := fun ε => (Matrix.vandermonde (a ε)).det
    let D := fun ε =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (a ε i) T (a ε j)).det / V ε ^ 2
    let A := fun (v : ℝ≥0) (x : Fin n → ℝ) =>
      (∏ i : Fin n, gaussianPDFReal 0 v (x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((v : ℝ) * ((j : ℝ) - (i : ℝ)))
    let B := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    let F := fun ε z =>
      (((Matrix.of fun (i j : Fin n) => gaussianPDFReal (a ε i) s (z 0 j)).det / V ε) *
        K z * ((Matrix.of fun (i j : Fin n) =>
          gaussianPDFReal (z (Fin.last k) i) r (a ε j)).det / V ε)) / D ε
    let L := fun z => A s (z 0) * K z * A r (z (Fin.last k)) / B
    Integrable L ∧ (∀ᶠ ε in 𝓝[>] 0, Integrable (F ε)) ∧
      (∀ᶠ ε in 𝓝[>] 0, Integrable (fun z => |F ε z - L z|)) ∧
      Tendsto (fun ε => ∫ z, |F ε z - L z|) (𝓝[>] 0) (𝓝 0) := by
  intro K a V D A B F L
  obtain ⟨M, hM, hbound⟩ := exists_coalescing_bridge_history_majorant (n := n) hs hr t ht
  obtain ⟨_hB, _, hD⟩ := coalescing_bridge_normalization_reciprocal (n := n) hT
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))] with ε hε hε1
    exact ⟨hε, hε1.le⟩
  -- Control the normalizing denominator and pass the same bound to the pointwise limit.
  have hdom : ∀ᶠ ε in 𝓝[>] 0, ∀ z, |F ε z| ≤ M z * (2 / B) := by
    filter_upwards [hsmall, hD] with ε hε hd z
    change 0 < D ε ∧ (D ε)⁻¹ ≤ 2 / B at hd
    rw [show F ε z = _ / D ε from rfl, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hd.1)]
    exact mul_le_mul (hbound ε hε.1 hε.2 z) hd.2 (inv_pos.mpr hd.1).le
      ((abs_nonneg _).trans (hbound ε hε.1 hε.2 z))
  have hp (z : Fin (k + 1) → Fin n → ℝ) :
      Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (L z)) :=
    coalescing_bridge_boundary_product_tendsto s r T hT (z 0) (z (Fin.last k)) (K z)
  have hLbound z : |L z| ≤ M z * (2 / B) := by
    apply le_of_tendsto (hp z).abs
    filter_upwards [hdom] with ε hε using hε z
  -- Continuous densities with the common integrable bound are integrable.
  have hMF := hM.mul_const (2 / B)
  have hFc (ε : ℝ) : Continuous (F ε) := by
    dsimp [F, K, gaussianPDFReal_def]
    fun_prop
  have hLc : Continuous L := by
    dsimp [L, A, K, gaussianPDFReal_def]
    fun_prop
  have hLI : Integrable L := hMF.mono' hLc.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hLbound z)
  have hFI : ∀ᶠ ε in 𝓝[>] 0, Integrable (F ε) := by
    filter_upwards [hdom] with ε hε
    exact hMF.mono' (hFc ε).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hε z)
  refine ⟨hLI, hFI, hFI.mono (fun ε hε => (hε.sub hLI).abs), ?_⟩
  -- Dominated convergence applies to the absolute error with twice the bound.
  have hlim : Tendsto (fun ε => ∫ z, |F ε z - L z|)
      (𝓝[>] 0) (𝓝 (∫ _z : Fin (k + 1) → Fin n → ℝ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 2 * (M z * (2 / B)))
    · exact Eventually.of_forall fun ε => ((hFc ε).sub hLc).abs.aestronglyMeasurable
    · filter_upwards [hdom] with ε hε
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hε z) (hLbound z))
    · exact hMF.const_mul 2
    · exact Eventually.of_forall fun z => by
        simpa only [sub_self, abs_zero] using ((hp z).sub (tendsto_const_nhds (x := L z))).abs
  simpa only [integral_zero] using hlim


/-- The literal ordered bridge with both endpoints approaching zero converges
uniformly on measurable finite-observation events to a unit-mass chamber
density. The exact law is `orderedBrownianBridgeKernel_finite_lintegral`
and the density estimate is `gaussian_coalescing_bridge_history_l1`. -/
theorem coalescing_bridge_finite_history_limit {n k : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (u : Fin (k + 1) → ℝ≥0)
    (hu0 : ∀ j, (0 : ℝ) < u j) (hu : StrictMono u) (huT : ∀ j, u j < T) :
    let K := fun z : Fin (k + 1) → Fin n → ℝ =>
      ∏ l : Fin k, (Matrix.of fun (i j : Fin n) => gaussianPDFReal
        (z l.castSucc i) (u l.succ - u l.castSucc) (z l.succ j)).det
    let a := fun (ε : ℝ) (i : Fin n) => ε * (i : ℝ)
    let V := fun ε => (Matrix.vandermonde (a ε)).det
    let D := fun ε =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (a ε i) T (a ε j)).det / V ε ^ 2
    let A := fun (v : ℝ≥0) (x : Fin n → ℝ) =>
      (∏ i : Fin n, gaussianPDFReal 0 v (x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((v : ℝ) * ((j : ℝ) - (i : ℝ)))
    let B := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    let F := fun ε z =>
      (((Matrix.of fun (i j : Fin n) => gaussianPDFReal (a ε i) (u 0) (z 0 j)).det / V ε) *
        K z * ((Matrix.of fun (i j : Fin n) =>
          gaussianPDFReal (z (Fin.last k) i) (T - u (Fin.last k)) (a ε j)).det / V ε)) / D ε
    let G := fun z => A (u 0) (z 0) * K z * A (T - u (Fin.last k)) (z (Fin.last k)) / B
    let L := (volume.restrict {z | ∀ j, StrictMono (z j)}).withDensity
      (fun z => ENNReal.ofReal (G z))
    L Set.univ = 1 ∧
    (∀ᶠ ε in 𝓝[>] 0, Integrable (fun z => |F ε z - G z|)) ∧
    Tendsto (fun ε => ∫ z, |F ε z - G z|) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ (hε : 0 < ε) (E : Set (Fin (k + 1) → Fin n → ℝ)), MeasurableSet E →
      |(((orderedBrownianBridgeKernel T hT (a ε) ⟨a ε, strictMono_spaced_start hε⟩).map
        (fun X => fun j i => X i ⟨u j, (u j).coe_nonneg, (huT j).le⟩)) E).toReal -
        (L E).toReal| ≤ ∫ z, |F ε z - G z| := by
  intro K a V D A B F G L
  let s := u 0
  let r := T - u (Fin.last k)
  let t (l : Fin k) := u l.succ - u l.castSucc
  have hs : 0 < s := by exact_mod_cast hu0 0
  have hr : 0 < r := tsub_pos_of_lt (huT _)
  have hT' : 0 < T := by exact_mod_cast hT
  have ht (l : Fin k) : 0 < t l := tsub_pos_of_lt (hu (Fin.castSucc_lt_succ (i := l)))
  let μ : Measure (Fin (k + 1) → Fin n → ℝ) := volume.restrict {z | ∀ j, StrictMono (z j)}
  have hC : MeasurableSet {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)} :=
    measurableSet_finite_ascending_observations
  let eval (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    fun j i => X i ⟨u j, (u j).coe_nonneg, (huT j).le⟩
  have hm : Measurable eval :=
    .of_eval fun j => .of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Specialize the Gaussian history estimate to the physical observation gaps.
  obtain ⟨hG, hF, heI, hlim⟩ := gaussian_coalescing_bridge_history_l1 (n := n) hs hr hT' t ht
  change Integrable G at hG
  change ∀ᶠ ε in 𝓝[>] 0, Integrable (F ε) at hF
  change ∀ᶠ ε in 𝓝[>] 0, Integrable (fun z => |F ε z - G z|) at heI
  change Tendsto (fun ε => ∫ z, |F ε z - G z|) (𝓝[>] 0) (𝓝 0) at hlim
  -- Unpack the exact finite law into the two boundary factors and the interior product.
  have hLaw (ε : ℝ) (hε : 0 < ε) :
      (orderedBrownianBridgeKernel T hT (a ε) ⟨a ε, strictMono_spaced_start hε⟩).map eval =
        μ.withDensity (fun z => ENNReal.ofReal (F ε z)) := by
    ext E hE
    let J := E.indicator (fun _ : Fin (k + 1) → Fin n → ℝ => (1 : ℝ≥0∞))
    have hJ : Measurable J := measurable_const.indicator hE
    have hh := orderedBrownianBridgeKernel_finite_lintegral T hT (a ε)
      (strictMono_spaced_start hε) ⟨a ε, strictMono_spaced_start hε⟩ u hu0 hu huT J hJ
    change (∫⁻ X, J (eval X) ∂_) = _ at hh
    rw [← lintegral_map hJ hm] at hh
    rw [withDensity_apply _ hE, ← lintegral_indicator hE]
    have htest : E.indicator (fun z => ENNReal.ofReal (F ε z)) =
        fun z => ENNReal.ofReal (F ε z) * J z := by
      funext z
      by_cases hz : z ∈ E <;> simp [J, hz]
    rw [htest]
    have htest' (ν : Measure (Fin (k + 1) → Fin n → ℝ)) : (∫⁻ z, J z ∂ν) = ν E := by
      rw [lintegral_indicator hE, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [htest'] at hh
    rw [hh]
    apply lintegral_congr
    intro z
    congr 2
    -- The two Vandermonde factors cancel the squared factor in the denominator.
    have hv : V ε ≠ 0 := ne_of_gt (spaced_vandermonde_pos hε)
    rw [Fin.prod_univ_succ (n := k + 1)]
    simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.castSucc_zero, Fin.castSucc_succ,
      Fin.cons_zero, Fin.cons_succ, tsub_zero]
    rw [Fin.prod_univ_castSucc (n := k)]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    simp only [hlast, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_apply_zero]
    dsimp [F, D, K]
    field_simp
    rfl
  -- Every positive-time transition has positive determinant on its ordered chamber.
  have hK (z : Fin (k + 1) → Fin n → ℝ) (hz : ∀ j, StrictMono (z j)) : 0 ≤ K z := by
    apply Finset.prod_nonneg
    intro l _
    have htR : (0 : ℝ) < t l := by exact_mod_cast ht l
    exact (brownian_chamber_det_pos (t l) htR _ _ (hz _) (hz _)).le
  have hGpos : 0 ≤ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem (μ := volume) hC] with z hz
    exact div_nonneg (mul_nonneg (mul_nonneg
      (coalescing_gaussian_factor_nonneg hs _ (hz _)) (hK z hz))
      (coalescing_gaussian_factor_nonneg hr _ (hz _)))
      (gaussian_coalescing_bridge_normalization_pos hT' (n := n)).le
  have hFpos (ε : ℝ) (hε : 0 < ε) : 0 ≤ᵐ[μ] F ε := by
    filter_upwards [ae_restrict_mem (μ := volume) hC] with z hz
    have ha : StrictMono (a ε) := strictMono_spaced_start hε
    have hv : 0 < V ε := spaced_vandermonde_pos hε
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    exact div_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (brownian_chamber_det_pos s (hu0 0) _ _ ha (hz _)).le hv.le) (hK z hz))
      (div_nonneg (brownian_chamber_det_pos r hrR _ _ (hz _) ha).le hv.le))
      (div_nonneg (brownian_chamber_det_pos T hT _ _ ha ha).le (sq_nonneg _))
  -- The L¹ error bounds every measurable event after restriction to the chambers.
  have hevent : ∀ᶠ ε in 𝓝[>] 0, ∀ (hε : 0 < ε) (E : Set (Fin (k + 1) → Fin n → ℝ)),
      MeasurableSet E →
      |(((orderedBrownianBridgeKernel T hT (a ε) ⟨a ε, strictMono_spaced_start hε⟩).map
        eval) E).toReal - (L E).toReal| ≤ ∫ z, |F ε z - G z| := by
    filter_upwards [hF, heI] with ε hFI hEI hε E hE
    rw [hLaw ε hε]
    exact (withDensity_event_abs_sub_le μ (F ε) G hFI.integrableOn hG.integrableOn
      (hFpos ε hε) hGpos E hE).trans
        (integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun z => abs_nonneg _) hEI)
  -- The event bound at the whole space transfers the exact probability mass.
  have hmB : ∀ᶠ ε in 𝓝[>] 0, |1 - (L Set.univ).toReal| ≤ ∫ z, |F ε z - G z| := by
    filter_upwards [hevent, self_mem_nhdsWithin] with ε he hε
    have h := he hε Set.univ MeasurableSet.univ
    let := orderedBrownianBridgeKernel_isMarkov T hT (a ε) (strictMono_spaced_start hε)
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      measure_univ, ENNReal.toReal_one] at h
    exact h
  have hz : |1 - (L Set.univ).toReal| = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hmB) (abs_nonneg _)
  have hrL : (L Set.univ).toReal = 1 := by linarith [abs_eq_zero.mp hz]
  have htop : L Set.univ ≠ ⊤ := by
    change (μ.withDensity fun z => ENNReal.ofReal (G z)) Set.univ ≠ ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hG.integrableOn hGpos]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, heI, hlim, hevent⟩
  simpa only [hrL, ENNReal.ofReal_one] using (ENNReal.ofReal_toReal htop).symm

end PathLaws.DL
