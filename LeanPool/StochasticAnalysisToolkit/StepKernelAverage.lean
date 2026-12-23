/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.StepKernel

/-!
# Averages of a kernel over cells

A bounded symmetric kernel `f` is approximated in `L¹` by the means of `f` over the products of the
cells of a finite partition. The means are bounded like `f`: this holds for the supremum, for the
influences `∫ f(x, y)² dy` and, up to a factor caused by the diagonal cells, for the operator norm.

## Main results

* `exists_symm_step_kernel_of_bounds`: symmetric step kernels, zero on the diagonal cells,
  close to `f` in `L¹`, with the same `L²` norm and with bounds for the supremum, the influences and
  the operator norm that are as close as one likes to those of `f`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {n : ℕ}
  {π : X → Fin n}

/-- The indicator of the cell `a`. -/
def cellInd {X : Type*} (π : X → Fin n) (a : Fin n) (x : X) : ℝ := if π x = a then 1 else 0

/-- The integral of `g` over the product of two cells. -/
noncomputable def cellPair (ρ : Measure X) (π : X → Fin n) (g : X × X → ℝ) (a b : Fin n) : ℝ :=
  ∫ p, g p * (cellInd π a p.1 * cellInd π b p.2) ∂(ρ.prod ρ)

/-- The mass of a cell. -/
noncomputable def cellWeight (ρ : Measure X) (π : X → Fin n) (a : Fin n) : ℝ :=
  ∫ x, cellInd π a x ^ 2 ∂ρ

omit [IsFiniteMeasure ρ] in
/-- The mass of a cell is nonnegative. -/
theorem cellWeight_nonneg (a : Fin n) : 0 ≤ cellWeight ρ π a :=
  integral_nonneg fun _ => sq_nonneg _

/-- The indicator of a cell is idempotent. -/
theorem cellInd_sq {X : Type*} (π : X → Fin n) (a : Fin n) (x : X) :
    cellInd π a x ^ 2 = cellInd π a x := by
  unfold cellInd; split_ifs <;> simp

/-- The indicator of a cell is nonnegative. -/
theorem cellInd_nonneg {X : Type*} (π : X → Fin n) (a : Fin n) (x : X) : 0 ≤ cellInd π a x := by
  unfold cellInd; split_ifs <;> simp

/-- The indicator of a cell is at most one. -/
theorem cellInd_le_one {X : Type*} (π : X → Fin n) (a : Fin n) (x : X) : cellInd π a x ≤ 1 := by
  unfold cellInd; split_ifs <;> simp

section Pair

variable (hπ : Measurable π)

include hπ

/-- The indicator of a cell is measurable. -/
theorem measurable_cellInd (a : Fin n) : Measurable (cellInd π a) :=
  Measurable.ite (hπ (measurableSet_singleton a)) measurable_const measurable_const

/-- The integral of a function of the cell. -/
theorem integral_comp_cell (c : Fin n → ℝ) :
    ∫ x, c (π x) ∂ρ = ∑ a, cellWeight ρ π a * c a := by
  have e : ∀ x, c (π x) = ∑ a, cellInd π a x ^ 2 * c a := fun x => by simp [cellInd]
  simp only [e]
  rw [integral_finsetSum _ fun a _ => ?_]
  · exact Finset.sum_congr rfl fun a _ => integral_mul_const _ _
  · refine Integrable.mul_const (.of_bound ((measurable_cellInd hπ a).pow_const 2
      ).aestronglyMeasurable 1 (.of_forall fun x => ?_)) _
    unfold cellInd
    split_ifs <;> simp

omit [IsFiniteMeasure ρ] in
/-- An integrable kernel stays integrable after restriction to a product of cells. -/
theorem integrable_mul_cells {g : X × X → ℝ} (hg : Integrable g (ρ.prod ρ)) (a b : Fin n) :
    Integrable (fun p => g p * (cellInd π a p.1 * cellInd π b p.2)) (ρ.prod ρ) := by
  refine hg.mul_bdd (c := 1) (((measurable_cellInd hπ a).comp measurable_fst).mul
    ((measurable_cellInd hπ b).comp measurable_snd)).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (cellInd_nonneg _ _ _) (cellInd_nonneg _ _ _))]
  exact (mul_le_mul (cellInd_le_one _ _ _) (cellInd_le_one _ _ _) (cellInd_nonneg _ _ _)
    zero_le_one).trans_eq (one_mul 1)

omit [IsFiniteMeasure ρ] in
/-- The integral of a kernel against a step kernel, as a sum over the cells. -/
theorem integral_mul_comp_cells {g : X × X → ℝ} (hg : Integrable g (ρ.prod ρ))
    (c : Fin n → Fin n → ℝ) : ∫ p, g p * c (π p.1) (π p.2) ∂(ρ.prod ρ) =
      ∑ a, ∑ b, cellPair ρ π g a b * c a b := by
  have e : ∀ p : X × X, g p * c (π p.1) (π p.2) =
      ∑ a, ∑ b, g p * (cellInd π a p.1 * cellInd π b p.2) * c a b := fun p => by
    simp [cellInd]
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_mul_cells hπ hg a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (integrable_mul_cells hπ hg a b).mul_const _]
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

omit hπ [IsFiniteMeasure ρ] in
/-- The integral of a constant over a product of cells. -/
theorem cellPair_const (c : ℝ) (a b : Fin n) [SFinite ρ] :
    cellPair ρ π (fun _ => c) a b = c * (cellWeight ρ π a * cellWeight ρ π b) := by
  unfold cellPair cellWeight
  rw [integral_const_mul, integral_prod_mul]
  simp only [cellInd_sq]

/-- The integral of a step kernel. -/
theorem integral_comp_cells (c : Fin n → Fin n → ℝ) :
    ∫ p, c (π p.1) (π p.2) ∂(ρ.prod ρ) =
      ∑ a, ∑ b, cellWeight ρ π a * cellWeight ρ π b * c a b := by
  have h := integral_mul_comp_cells hπ (integrable_const (1 : ℝ) (μ := ρ.prod ρ)) c
  simpa only [one_mul, cellPair_const] using h

omit [IsFiniteMeasure ρ] in
/-- Monotonicity of the integral over a product of cells. -/
theorem cellPair_mono {g h : X × X → ℝ} (hg : Integrable g (ρ.prod ρ))
    (hh : Integrable h (ρ.prod ρ)) (a b : Fin n)
    (hgh : ∀ p : X × X, π p.1 = a → π p.2 = b → g p ≤ h p) :
    cellPair ρ π g a b ≤ cellPair ρ π h a b := by
  refine integral_mono (integrable_mul_cells hπ hg a b) (integrable_mul_cells hπ hh a b)
    fun p => ?_
  simp only [cellInd]
  split_ifs with h1 h2
  · simpa only [mul_one] using hgh p h1 h2
  all_goals simp

omit [IsFiniteMeasure ρ] in
/-- Bound of the integral over a product of cells by that of a dominating kernel. -/
theorem abs_cellPair_le {g h : X × X → ℝ} (hg : Integrable g (ρ.prod ρ))
    (hh : Integrable h (ρ.prod ρ)) (a b : Fin n)
    (hgh : ∀ p : X × X, π p.1 = a → π p.2 = b → |g p| ≤ h p) :
    |cellPair ρ π g a b| ≤ cellPair ρ π h a b := by
  refine abs_le.2 ⟨?_, cellPair_mono hπ hg hh a b fun p h1 h2 => (abs_le.1 (hgh p h1 h2)).2⟩
  have h1 := cellPair_mono hπ hh.neg hg a b fun p h1 h2 => (abs_le.1 (hgh p h1 h2)).1
  have h2 : cellPair ρ π (-h) a b = -cellPair ρ π h a b := by
    simp only [cellPair, Pi.neg_apply, neg_mul, integral_neg]
  rwa [h2] at h1

omit [IsFiniteMeasure ρ] in
/-- The integrals over the products of cells add up to the whole integral. -/
theorem sum_cellPair {g : X × X → ℝ} (hg : Integrable g (ρ.prod ρ)) :
    ∑ a, ∑ b, cellPair ρ π g a b = ∫ p, g p ∂(ρ.prod ρ) := by
  simpa using (integral_mul_comp_cells hπ hg fun _ _ => 1).symm

/-- Step kernels are integrable. -/
theorem integrable_comp_cells (c : Fin n → Fin n → ℝ) :
    Integrable (fun p : X × X => c (π p.1) (π p.2)) (ρ.prod ρ) := by
  have mc : Measurable fun p : X × X => c (π p.1) (π p.2) :=
    IsStepKernel.measurable ⟨n, π, c, hπ, fun _ => rfl⟩
  refine .of_bound mc.aestronglyMeasurable (∑ a, ∑ b, |c a b|) (.of_forall fun p => ?_)
  exact (Finset.single_le_sum (f := fun b => |c (π p.1) b|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (π p.2))).trans (Finset.single_le_sum (f := fun a => ∑ b, |c a b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ (π p.1)))

omit [IsFiniteMeasure ρ] in
/-- The product of an integrable kernel and a step kernel is integrable. -/
theorem integrable_mul_comp_cells {g : X × X → ℝ} (hg : Integrable g (ρ.prod ρ))
    (c : Fin n → Fin n → ℝ) : Integrable (fun p => g p * c (π p.1) (π p.2)) (ρ.prod ρ) := by
  have e : ∀ p : X × X, g p * c (π p.1) (π p.2) =
      ∑ a, ∑ b, g p * (cellInd π a p.1 * cellInd π b p.2) * c a b := fun p => by
    simp [cellInd]
  simp only [e]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_mul_cells hπ hg a b).mul_const _

/-- Functions of the cell are integrable. -/
theorem integrable_comp_cell (c : Fin n → ℝ) : Integrable (fun x => c (π x)) ρ :=
  .of_bound ((Measurable.of_discrete (f := c)).comp hπ).aestronglyMeasurable (∑ a, |c a|)
    (.of_forall fun _ => Finset.single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _))

end Pair

/-- The means of `f` over the products of two different cells. -/
noncomputable def cellMean (ρ : Measure X) (π : X → Fin n) (f : X × X → ℝ) (a b : Fin n) : ℝ :=
  if a = b then 0 else cellPair ρ π f a b / (cellWeight ρ π a * cellWeight ρ π b)

section Mean

variable (hπ : Measurable π) {f : X × X → ℝ} (mf : Measurable f) {M : ℝ} (hM : ∀ p, |f p| ≤ M)

omit [IsFiniteMeasure ρ] in
/-- The means of a symmetric kernel are symmetric. -/
theorem cellMean_symm [SFinite ρ] (hs : ∀ x y, f (x, y) = f (y, x)) (a b : Fin n) :
    cellMean ρ π f a b = cellMean ρ π f b a := by
  have h : cellPair ρ π f a b = cellPair ρ π f b a := by
    unfold cellPair
    rw [← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show f p.swap = f p from hs _ _, mul_comm (cellInd π a p.2)]
  simp only [cellMean, eq_comm (a := a), h, mul_comm (cellWeight ρ π a)]

omit [IsFiniteMeasure ρ] in
/-- The means vanish on the diagonal cells. -/
theorem cellMean_self (a : Fin n) : cellMean ρ π f a a = 0 := by simp [cellMean]

include hπ mf hM

omit hπ in
/-- A bounded measurable kernel is integrable. -/
theorem integrable_kernel : Integrable f (ρ.prod ρ) :=
  .of_bound mf.aestronglyMeasurable M (.of_forall hM)

/-- Bound of the integral of a bounded kernel over a product of cells. -/
theorem abs_cellPair_le_mul (a b : Fin n) :
    |cellPair ρ π f a b| ≤ M * (cellWeight ρ π a * cellWeight ρ π b) := by
  rw [← cellPair_const]
  exact abs_cellPair_le hπ (integrable_kernel mf hM) (integrable_const M) a b fun p _ _ => hM p

/-- A mean times the mass of its cells is the integral, off the diagonal. -/
theorem cellMean_mul (a b : Fin n) : cellMean ρ π f a b * (cellWeight ρ π a * cellWeight ρ π b) =
    if a = b then 0 else cellPair ρ π f a b := by
  unfold cellMean
  split_ifs with h
  · simp
  · by_cases h0 : cellWeight ρ π a * cellWeight ρ π b = 0
    · have := abs_cellPair_le_mul (ρ := ρ) hπ mf hM a b
      rw [h0, mul_zero] at this
      simp [h0, abs_nonpos_iff.1 this]
    · rw [div_mul_cancel₀ _ h0]

/-- The means are bounded like the kernel. -/
theorem abs_cellMean_le (hM0 : 0 ≤ M) (a b : Fin n) : |cellMean ρ π f a b| ≤ M := by
  unfold cellMean
  split_ifs with h
  · simpa using hM0
  · have h0 := mul_nonneg (cellWeight_nonneg (ρ := ρ) (π := π) a)
      (cellWeight_nonneg (ρ := ρ) (π := π) b)
    rw [abs_div, abs_of_nonneg h0]
    exact div_le_of_le_mul₀ h0 hM0 (abs_cellPair_le_mul hπ mf hM a b)

/-- The influences of the means. -/
theorem sum_cellMean_sq_le {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ᵐ x ∂ρ, ∫ y, f (x, y) ^ 2 ∂ρ ≤ r) (a : Fin n) :
    ∑ b, cellMean ρ π f a b ^ 2 * cellWeight ρ π b ≤ r := by
  set S := cellMean ρ π f with hS
  set m := cellWeight ρ π with hm
  rcases (cellWeight_nonneg (ρ := ρ) (π := π) a).eq_or_lt with h0 | h0
  · refine (Finset.sum_nonpos fun b _ => ?_).trans hr0
    simp [hS, cellMean, ← hm, ← h0]
  have i1 := integrable_kernel (ρ := ρ) mf hM
  have i2 : Integrable (fun p => f p ^ 2) (ρ.prod ρ) :=
    .of_bound (mf.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun p => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM p) 2)
  let c : Fin n → Fin n → ℝ := fun a' b => if a' = a then S a' b else 0
  have ic := integrable_comp_cells (ρ := ρ) hπ fun a b => c a b ^ 2
  have iw : Integrable (fun p : X × X => cellInd π a p.1 * f p ^ 2) (ρ.prod ρ) := by
    refine i2.bdd_mul (c := 1) ((measurable_cellInd hπ a).comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (cellInd_nonneg _ _ _)]
    exact cellInd_le_one _ _ _
  have e1 : ∫ p, f p * c (π p.1) (π p.2) ∂(ρ.prod ρ) = m a * ∑ b, S a b ^ 2 * m b := by
    rw [integral_mul_comp_cells hπ i1, Finset.sum_eq_single a
      (fun a' _ h => by simp [c, h]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := cellMean_mul (ρ := ρ) hπ mf hM a b
    by_cases hab : a = b
    · subst hab
      simp [c, hS, cellMean]
    · rw [ite_eq_right hab] at h1
      rw [← h1]
      simp only [c, ite_true, ← hS, ← hm]
      ring
  have e2 : ∫ p, c (π p.1) (π p.2) ^ 2 ∂(ρ.prod ρ) = m a * ∑ b, S a b ^ 2 * m b := by
    rw [integral_comp_cells hπ fun a b => c a b ^ 2, Finset.sum_eq_single a
      (fun a' _ h => by simp [c, h]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [c, ite_true, ← hm]
    ring
  have e3 : ∫ p, cellInd π a p.1 * f p ^ 2 ∂(ρ.prod ρ) ≤ m a * r := by
    rw [integral_prod _ iw]
    simp only [integral_const_mul]
    have e4 : ∫ x, cellInd π a x * r ∂ρ = m a * r := by
      rw [integral_mul_const]
      simp only [hm, cellWeight, cellInd_sq]
    rw [← e4]
    refine integral_mono_ae ?_ (Integrable.mul_const (.of_bound
      (measurable_cellInd hπ a).aestronglyMeasurable 1 (.of_forall fun x => ?_)) r) ?_
    · simpa only [integral_const_mul] using iw.integral_prod_left
    · rw [Real.norm_of_nonneg (cellInd_nonneg _ _ _)]
      exact cellInd_le_one _ _ _
    · filter_upwards [hr] with x hx
      exact mul_le_mul_of_nonneg_left hx (cellInd_nonneg _ _ _)
  have e5 : ∫ p, f p * c (π p.1) (π p.2) ∂(ρ.prod ρ) ≤
      ∫ p, (cellInd π a p.1 * f p ^ 2 + c (π p.1) (π p.2) ^ 2) / 2 ∂(ρ.prod ρ) := by
    refine integral_mono (integrable_mul_comp_cells hπ i1 c) ((iw.add ic).div_const 2) fun p => ?_
    simp only [cellInd]
    by_cases h : π p.1 = a
    · simp only [h, ite_true, one_mul]
      nlinarith [sq_nonneg (f p - c a (π p.2))]
    · simp [c, h]
  rw [integral_div, integral_add iw ic, e1, e2] at e5
  exact le_of_mul_le_mul_left (by linarith) h0

/-- The operator norm of the means, if the diagonal cells carry little mass. -/
theorem sum_cellMean_op_le {η κ : ℝ} (hη : 0 < η) (hκ0 : 0 ≤ κ)
    (hop : ∀ u : X → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
      ∫ x, (∫ y, f (x, y) * u y ∂ρ) ^ 2 ∂ρ ≤ η ^ 2 * ∫ x, u x ^ 2 ∂ρ)
    (hκ : ∀ a, |cellPair ρ π f a a| ≤ κ * cellWeight ρ π a) (ξ : Fin n → ℝ) :
    ∑ a, cellWeight ρ π a * (∑ b, cellMean ρ π f a b * (cellWeight ρ π b * ξ b)) ^ 2 ≤
      (η + κ) ^ 2 * ∑ a, cellWeight ρ π a * ξ a ^ 2 := by
  have hc : 0 < η + κ := by linarith
  set c := η + κ with hc'
  have i1 := integrable_kernel (ρ := ρ) mf hM
  set S := cellMean ρ π f with hS
  set m := cellWeight ρ π with hm
  have hm0 : ∀ a, 0 ≤ m a := cellWeight_nonneg
  set G : Fin n → ℝ := fun a => ∑ b, S a b * (m b * ξ b) with hG
  have ie : ∀ c : Fin n → ℝ, ∫ x, c (π x) ^ 2 ∂ρ = ∑ a, m a * c a ^ 2 := fun c =>
    integral_comp_cell hπ fun a => c a ^ 2
  set h : X → ℝ := fun x => ∫ y, f (x, y) * ξ (π y) ∂ρ with hh
  have mξ : Measurable fun x => ξ (π x) := (Measurable.of_discrete (f := ξ)).comp hπ
  have bξ : ∀ x, |ξ (π x)| ≤ ∑ a, |ξ a| := fun x =>
    Finset.single_le_sum (f := fun a => |ξ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have h1 : ∫ x, h x ^ 2 ∂ρ ≤ η ^ 2 * ∑ a, m a * ξ a ^ 2 :=
    (hop _ mξ ⟨_, bξ⟩).trans_eq (by rw [ie])
  have mh : Measurable h :=
    (mf.mul (mξ.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have bh : ∀ x, |h x| ≤ M * (∑ a, |ξ a|) * ρ.real univ := fun x =>
    norm_integral_le_of_norm_le_const (f := fun y => f (x, y) * ξ (π y)) (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _) (bξ y) (abs_nonneg _) ((abs_nonneg _).trans (hM (x, y))))
  have ih : Integrable (fun x => h x ^ 2) ρ :=
    .of_bound (mh.pow_const 2).aestronglyMeasurable ((M * (∑ a, |ξ a|) * ρ.real univ) ^ 2)
      (.of_forall fun x => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (bh x) 2)
  have e1 : ∫ p, f p * (G (π p.1) * ξ (π p.2)) ∂(ρ.prod ρ) = ∫ x, h x * G (π x) ∂ρ := by
    rw [integral_prod _ (integrable_mul_comp_cells hπ i1 fun a b => G a * ξ b)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hh]
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have ig := integrable_comp_cell (ρ := ρ) hπ fun a => G a ^ 2
  have e2 : ∫ x, h x * G (π x) ∂ρ ≤
      ∫ x, (c / η * h x ^ 2 + η / c * G (π x) ^ 2) / 2 ∂ρ := by
    have i3 : Integrable (fun x => h x * G (π x)) ρ := by
      refine (integrable_comp_cell hπ G).bdd_mul mh.aestronglyMeasurable (.of_forall bh)
    refine integral_mono i3 (((ih.const_mul _).add (ig.const_mul _)).div_const 2) fun x => ?_
    change h x * G (π x) ≤ (c / η * h x ^ 2 + η / c * G (π x) ^ 2) / 2
    have h2 : (c / η * h x ^ 2 + η / c * G (π x) ^ 2) / 2 - h x * G (π x) =
        (c * h x - η * G (π x)) ^ 2 / (2 * η * c) := by field_simp; ring
    have h3 : 0 ≤ (c * h x - η * G (π x)) ^ 2 / (2 * η * c) := by positivity
    linarith
  rw [integral_div, integral_add (ih.const_mul _) (ig.const_mul _), integral_const_mul,
    integral_const_mul, ie, ← e1,
    integral_mul_comp_cells hπ i1 fun a b => G a * ξ b] at e2
  have e3 : ∀ a, ∑ b, cellPair ρ π f a b * (G a * ξ b) =
      m a * G a ^ 2 + cellPair ρ π f a a * (G a * ξ a) := fun a => by
    have e4 : ∀ b, cellPair ρ π f a b * (G a * ξ b) =
        m a * G a * (S a b * (m b * ξ b)) +
          if a = b then cellPair ρ π f a a * (G a * ξ a) else 0 := fun b => by
      have h2 := cellMean_mul (ρ := ρ) hπ mf hM a b
      by_cases hab : a = b
      · subst hab
        simp [hS, cellMean]
      · rw [ite_eq_right hab] at h2
        rw [ite_eq_right hab, ← h2]
        ring
    rw [Finset.sum_congr rfl fun b _ => e4 b, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, hG]
    ring
  simp only [e3] at e2
  rw [Finset.sum_add_distrib] at e2
  have e5 : -∑ a, cellPair ρ π f a a * (G a * ξ a) ≤
      ∑ a, (κ / c * (m a * G a ^ 2) / 2 + κ * c * (m a * ξ a ^ 2) / 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a _ => (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ κ * m a * (|G a| * |ξ a|) := by gcongr; exact hκ a
      _ ≤ κ * m a * ((|G a| ^ 2 / c + c * |ξ a| ^ 2) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ0 (hm0 a))
        have h2 : (|G a| ^ 2 / c + c * |ξ a| ^ 2) / 2 - |G a| * |ξ a| =
            (|G a| - c * |ξ a|) ^ 2 / (2 * c) := by field_simp; ring
        have h3 : 0 ≤ (|G a| - c * |ξ a|) ^ 2 / (2 * c) := by positivity
        linarith
      _ = _ := by rw [sq_abs, sq_abs]; ring
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.mul_sum] at e5
  change ∑ a, m a * G a ^ 2 ≤ _
  set N := ∑ a, m a * ξ a ^ 2
  set g := ∑ a, m a * G a ^ 2
  have e6 : c / η * ∫ x, h x ^ 2 ∂ρ ≤ c / η * (η ^ 2 * N) := by gcongr
  have e7 : c / η * (η ^ 2 * N) = c * η * N := by field_simp
  have e8 : η / c * g + κ / c * g = g := by
    rw [← add_mul, ← add_div, ← hc', div_self hc.ne', one_mul]
  have e9 : c * η * N + κ * c * N = c ^ 2 * N := by rw [hc']; ring
  linarith

/-- The distance to the means, compared with another step kernel. -/
theorem integral_abs_sub_cellMean_le {A : Fin n → Fin n → ℝ} (hA0 : ∀ a, A a a = 0) :
    ∫ p, |f p - cellMean ρ π f (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤
      2 * ∫ p, |f p - A (π p.1) (π p.2)| ∂(ρ.prod ρ) := by
  have i1 := integrable_kernel (ρ := ρ) mf hM
  have iA := integrable_comp_cells (ρ := ρ) hπ A
  have iS := integrable_comp_cells (ρ := ρ) hπ (cellMean ρ π f)
  have j1 : Integrable (fun p => |f p - A (π p.1) (π p.2)|) (ρ.prod ρ) := (i1.sub iA).abs
  have j2 : Integrable (fun p => |A (π p.1) (π p.2) - cellMean ρ π f (π p.1) (π p.2)|)
    (ρ.prod ρ) := (iA.sub iS).abs
  have h1 : ∫ p, |A (π p.1) (π p.2) - cellMean ρ π f (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤
      ∫ p, |f p - A (π p.1) (π p.2)| ∂(ρ.prod ρ) := by
    rw [integral_comp_cells hπ fun a b => |A a b - cellMean ρ π f a b|,
      ← sum_cellPair hπ j1]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h0 := mul_nonneg (cellWeight_nonneg (ρ := ρ) (π := π) a)
      (cellWeight_nonneg (ρ := ρ) (π := π) b)
    have h2 := cellMean_mul (ρ := ρ) hπ mf hM a b
    by_cases hab : a = b
    · subst hab
      rw [hA0, cellMean_self]
      simp only [sub_self, abs_zero, mul_zero]
      refine integral_nonneg fun p => mul_nonneg (abs_nonneg _)
        (mul_nonneg (cellInd_nonneg _ _ _) (cellInd_nonneg _ _ _))
    · rw [ite_eq_right hab] at h2
      have h3 : cellWeight ρ π a * cellWeight ρ π b * |A a b - cellMean ρ π f a b| =
          |cellPair ρ π (fun p => A (π p.1) (π p.2) - f p) a b| := by
        nth_rw 1 [← abs_of_nonneg h0]
        rw [← abs_mul]
        congr 1
        have h4 : cellPair ρ π (fun p => A (π p.1) (π p.2)) a b =
            A a b * (cellWeight ρ π a * cellWeight ρ π b) := by
          rw [← cellPair_const]
          refine integral_congr_ae (.of_forall fun p => ?_)
          simp only [cellInd]
          split_ifs with h1 h2 <;> simp_all
        have h5 : cellPair ρ π (fun p => A (π p.1) (π p.2) - f p) a b =
            cellPair ρ π (fun p => A (π p.1) (π p.2)) a b - cellPair ρ π f a b := by
          simp only [cellPair, sub_mul]
          exact integral_sub (integrable_mul_cells hπ iA a b) (integrable_mul_cells hπ i1 a b)
        rw [h5, h4, ← h2]
        ring
      rw [h3]
      exact abs_cellPair_le hπ (iA.sub i1) (i1.sub iA).abs a b fun p _ _ => (abs_sub_comm _ _).le
  have h2 : ∫ p, |f p - cellMean ρ π f (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤
      ∫ p, (|f p - A (π p.1) (π p.2)| +
        |A (π p.1) (π p.2) - cellMean ρ π f (π p.1) (π p.2)|) ∂(ρ.prod ρ) :=
    integral_mono (i1.sub iS).abs (j1.add j2) fun p => abs_sub_le _ _ _
  rw [integral_add j1 j2] at h2
  linarith

end Mean

/-- **Approximation by step kernels that keeps the bounds.** The bounds for the supremum, the
square roots of the influences and the operator norm hold up to a factor `q > 1` as close to one as
one likes. -/
theorem exists_symm_step_kernel_of_bounds
    (hsmall : ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (κ : X → Fin m), Measurable κ ∧
      ∀ i, ρ.real (κ ⁻¹' {i}) ≤ η)
    {f : X × X → ℝ} (mf : Measurable f) (hs : ∀ x y, f (x, y) = f (y, x)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |f p| ≤ M) {v : ℝ} (hv : 0 < v)
    (h2 : ∫ p, f p ^ 2 ∂(ρ.prod ρ) = v) {r η : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ᵐ x ∂ρ, ∫ y, f (x, y) ^ 2 ∂ρ ≤ r) (hη : 0 < η)
    (hop : ∀ u : X → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
      ∫ x, (∫ y, f (x, y) * u y ∂ρ) ^ 2 ∂ρ ≤ η ^ 2 * ∫ x, u x ^ 2 ∂ρ) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ} (hq : 1 < q) :
    ∃ (n : ℕ) (π : X → Fin n) (A : Fin n → Fin n → ℝ), Measurable π ∧ (∀ a b, A a b = A b a) ∧
      (∀ a, A a a = 0) ∧ (∀ a b, |A a b| ≤ q * M) ∧
      (∀ a, ∑ b, A a b ^ 2 * cellWeight ρ π b ≤ q ^ 2 * r) ∧
      (∀ ξ : Fin n → ℝ, ∑ a, cellWeight ρ π a * (∑ b, A a b * (cellWeight ρ π b * ξ b)) ^ 2 ≤
        q ^ 2 * η ^ 2 * ∑ a, cellWeight ρ π a * ξ a ^ 2) ∧
      ∑ a, cellWeight ρ π a * ∑ b, A a b ^ 2 * cellWeight ρ π b = v ∧
      ∫ p, |f p - A (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤ δ := by
  set R := (ρ.prod ρ).real univ with hR
  have hR0 : 0 ≤ R := measureReal_nonneg
  obtain ⟨x, hx, hx1, hxq⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (1 + x) ^ 2 ≤ q :=
    ⟨min (q - 1) 1 / 3, by have := lt_min (sub_pos.2 hq) one_pos; positivity,
      by linarith [min_le_right (q - 1) 1], by
        have h0 := lt_min (sub_pos.2 hq) one_pos
        nlinarith [min_le_right (q - 1) 1, min_le_left (q - 1) 1]⟩
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ (2 + 8 * M ^ 2 * R / v) * ε ≤ δ ∧
      M * ε ≤ (x * η) ^ 2 ∧ 8 * M / v * ε ≤ x := by
    have key : ∀ {c d e : ℝ}, 0 ≤ c → 0 < d → e ≤ d / (c + 1) → c * e ≤ d :=
      fun {c d e} hc hd he => by
        have h1 := mul_le_mul_of_nonneg_left he hc
        refine h1.trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    refine ⟨min (δ / (2 + 8 * M ^ 2 * R / v + 1))
      (min ((x * η) ^ 2 / (M + 1)) (x / (8 * M / v + 1))),
      by positivity, key (by positivity) hδ (min_le_left _ _),
      key hM0 (by positivity) ((min_le_right _ _).trans (min_le_left _ _)),
      key (by positivity) hx ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨n, π, A₀, hπ, -, hA0, -, -, hd⟩ :=
    exists_symm_step_kernel hsmall mf hs hM0 hM hv h2 hε
  have i1 := integrable_kernel (ρ := ρ) mf hM
  set S := cellMean ρ π f with hS
  have iS := integrable_comp_cells (ρ := ρ) hπ S
  have iS2 := integrable_comp_cells (ρ := ρ) hπ fun a b => S a b ^ 2
  have hSM := abs_cellMean_le (ρ := ρ) hπ mf hM hM0
  have hD : ∫ p, |f p - S (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤ 2 * ε :=
    (integral_abs_sub_cellMean_le hπ mf hM hA0).trans (by linarith)
  have iD : Integrable (fun p => |f p - S (π p.1) (π p.2)|) (ρ.prod ρ) := (i1.sub iS).abs
  -- the diagonal cells
  have hκ : ∀ a, |cellPair ρ π f a a| ≤ √(M * ε) * cellWeight ρ π a := fun a => by
    have k1 := abs_cellPair_le_mul (ρ := ρ) hπ mf hM a a
    have iA : Integrable (fun p => |f p - A₀ (π p.1) (π p.2)|) (ρ.prod ρ) :=
      (i1.sub (integrable_comp_cells hπ A₀)).abs
    have k2 : |cellPair ρ π f a a| ≤ ε := by
      refine (abs_cellPair_le hπ i1 iA a a fun p h1 h3 => ?_).trans ((integral_mono
        (integrable_mul_cells hπ iA a a) iA fun p => ?_).trans hd)
      · rw [h1, h3, hA0, sub_zero]
      · refine mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul (cellInd_le_one _ _ _)
          (cellInd_le_one _ _ _) (cellInd_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1))
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (cellWeight_nonneg a))
    rw [mul_pow, Real.sq_sqrt (by positivity), ← sq_abs, sq]
    calc _ ≤ M * (cellWeight ρ π a * cellWeight ρ π a) * ε :=
          mul_le_mul k1 k2 (abs_nonneg _) ((abs_nonneg _).trans k1)
      _ = _ := by ring
  -- the norm
  set V := ∫ p, S (π p.1) (π p.2) ^ 2 ∂(ρ.prod ρ) with hV
  have i2 : Integrable (fun p => f p ^ 2) (ρ.prod ρ) :=
    .of_bound (mf.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun p => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM p) 2)
  have hVv : |v - V| ≤ 4 * M * ε := by
    rw [← h2, hV, ← integral_sub i2 iS2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (iD.const_mul (2 * M))
      (.of_forall fun p => ?_)).trans ?_
    · rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (by linarith [hM p, hSM (π p.1) (π p.2)])) (abs_nonneg _)
    · rw [integral_const_mul]
      calc _ ≤ 2 * M * (2 * ε) := by gcongr
        _ = _ := by ring
  have hVx : 4 * M * ε ≤ v / 2 * x := by
    calc 4 * M * ε = v / 2 * (8 * M / v * ε) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hV1 : v / 2 ≤ V := by nlinarith [(abs_le.1 hVv).2]
  have hV0 : 0 < V := by linarith
  set s := √(v / V) with hs'
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = v / V := Real.sq_sqrt (by positivity)
  have hs1 : |s - 1| ≤ 8 * M / v * ε := by
    have h3 : |s - 1| ≤ |s ^ 2 - 1| := by
      rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine h3.trans ?_
    rw [hsq, div_sub_one hV0.ne', abs_div, abs_of_pos hV0]
    calc |v - V| / V ≤ 4 * M * ε / (v / 2) := by gcongr
      _ = _ := by field_simp; ring
  have hsx : s ≤ 1 + x := by linarith [(abs_le.1 hs1).2]
  have hs3 : s ≤ q := by nlinarith
  have hs2 : s ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hs0 hs3 2
  have hw : ∀ a, 0 ≤ cellWeight ρ π a := cellWeight_nonneg
  refine ⟨n, π, fun a b => s * S a b, hπ, fun a b => ?_, fun a => ?_, fun a b => ?_, fun a => ?_,
    fun ξ => ?_, ?_, ?_⟩
  · simp only [hS]
    rw [cellMean_symm hs a b]
  · simp only [hS]
    rw [cellMean_self, mul_zero]
  · rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul hs3 (hSM a b) (abs_nonneg _) (by linarith)
  · have k := sum_cellMean_sq_le hπ mf hM hr0 hr a
    calc _ = s ^ 2 * ∑ b, S a b ^ 2 * cellWeight ρ π b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ q ^ 2 * r := mul_le_mul hs2 k (Finset.sum_nonneg fun b _ =>
          mul_nonneg (sq_nonneg _) (hw b)) (sq_nonneg _)
  · have k := sum_cellMean_op_le hπ mf hM hη (Real.sqrt_nonneg _) hop hκ ξ
    have hN : 0 ≤ ∑ a, cellWeight ρ π a * ξ a ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
    have k2 : s * (η + √(M * ε)) ≤ q * η := by
      have k3 : √(M * ε) ≤ x * η := Real.sqrt_le_iff.2 ⟨by positivity, hε2⟩
      calc _ ≤ (1 + x) * (η + x * η) := by gcongr
        _ = (1 + x) ^ 2 * η := by ring
        _ ≤ _ := by gcongr
    calc _ = s ^ 2 * ∑ a, cellWeight ρ π a * (∑ b, S a b * (cellWeight ρ π b * ξ b)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show ∑ b, s * S a b * (cellWeight ρ π b * ξ b) =
            s * ∑ b, S a b * (cellWeight ρ π b * ξ b) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring]
          ring
      _ ≤ s ^ 2 * ((η + √(M * ε)) ^ 2 * ∑ a, cellWeight ρ π a * ξ a ^ 2) := by gcongr
      _ = (s * (η + √(M * ε))) ^ 2 * ∑ a, cellWeight ρ π a * ξ a ^ 2 := by ring
      _ ≤ (q * η) ^ 2 * ∑ a, cellWeight ρ π a * ξ a ^ 2 := by gcongr
      _ = _ := by ring
  · have k := integral_comp_cells (ρ := ρ) hπ fun a b => S a b ^ 2
    calc _ = s ^ 2 * ∑ a, ∑ b, cellWeight ρ π a * cellWeight ρ π b * S a b ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = v := by
          rw [← k, hsq]
          exact div_mul_cancel₀ _ hV0.ne'
  · have i3 : Integrable (fun p => |f p - S (π p.1) (π p.2)| + 8 * M / v * ε * M) (ρ.prod ρ) :=
      iD.add (integrable_const _)
    refine (integral_mono (i1.sub (iS.const_mul s)).abs i3 fun p => ?_).trans ?_
    · change |f p - s * S (π p.1) (π p.2)| ≤ |f p - S (π p.1) (π p.2)| + 8 * M / v * ε * M
      rw [show f p - s * S (π p.1) (π p.2) = (f p - S (π p.1) (π p.2)) -
        (s - 1) * S (π p.1) (π p.2) by ring]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul hs1 (hSM _ _) (abs_nonneg _) (by positivity)
    · rw [integral_add iD (integrable_const _), integral_const, smul_eq_mul, ← hR]
      calc _ ≤ 2 * ε + R * (8 * M / v * ε * M) := by gcongr
        _ = (2 + 8 * M ^ 2 * R / v) * ε := by ring
        _ ≤ δ := hε1

end MeasureTheory
