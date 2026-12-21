/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Overlap
public import Mathlib.Analysis.Real.Sqrt

/-! # Replacing the residue marginal while retaining the conditional word law

The map `b` reads the residue from a message and `d` supplies a default
message over each residue. This makes the replacement a probability law
even over residues of zero conditional probability.
-/

@[expose] public section
noncomputable section

/-! ## Information estimates at the prime-row scale

Here `m` counts the rows, `A` caps the normalized overlap of two distinct
rows, `D` bounds individual message entropies, and `1 + χ` bounds the
density of the initial joint residue law. No lower density bound is needed.
-/

section

open Finset

namespace Chowla.Entropy

/-- The entropy penalty in Appendix A.4. -/
def rowPenalty (m A : ℝ) : ℝ := (Real.sqrt (m * A))⁻¹

/-- The common error parameter in the row estimates. -/
def rowError (m A D χ : ℝ) : ℝ := D * Real.sqrt (A / m) + χ

section Constants

variable {m A D χ C : ℝ}

lemma rowPenalty_pos (hm : 1 ≤ m) (hA : 1 ≤ A) : 0 < rowPenalty m A := by
  unfold rowPenalty
  positivity

lemma sqrt_overlap_eq (hm : 1 ≤ m) (hA : 1 ≤ A) :
    Real.sqrt (m * A) / m = Real.sqrt (A / m) := by
  have hm' : 0 < m := by linarith
  have hA' : 0 < A := by linarith
  rw [Real.sqrt_mul hm'.le, Real.sqrt_div hA'.le, div_eq_div_iff hm'.ne' (by positivity)]
  rw [mul_right_comm, Real.mul_self_sqrt hm'.le, mul_comm]

lemma scaled_rowPenalty_eq (hm : 1 ≤ m) (hA : 1 ≤ A) :
    A * rowPenalty m A = Real.sqrt (A / m) := by
  rw [← sqrt_overlap_eq hm hA, rowPenalty, ← div_eq_mul_inv,
    div_eq_div_iff (by positivity) (by positivity), Real.mul_self_sqrt (by positivity), mul_comm]

lemma scaled_rowPenalty_le (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) :
    A * (rowPenalty m A * D) ≤ rowError m A D χ := by
  rw [← mul_assoc, scaled_rowPenalty_eq hm hA, mul_comm]
  exact le_add_of_nonneg_right hχ

lemma rowPenalty_le (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 0 ≤ D) (hχ : 0 ≤ χ) :
    rowPenalty m A * D ≤ rowError m A D χ :=
  (le_mul_of_one_le_left (mul_nonneg (rowPenalty_pos hm hA).le hD) hA).trans
    (scaled_rowPenalty_le hm hA hχ)

lemma inv_le_rowError (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D) (hχ : 0 ≤ χ) :
    m⁻¹ ≤ rowError m A D χ := by
  have hs : 1 ≤ Real.sqrt (m * A) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm hA)
  calc
    _ ≤ Real.sqrt (m * A) / m := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hs (by linarith)
    _ = Real.sqrt (A / m) := sqrt_overlap_eq hm hA
    _ ≤ D * Real.sqrt (A / m) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hD
    _ ≤ _ := le_add_of_nonneg_right hχ

lemma row_deficit_constant (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C) :
    C / m * (Real.log (1 + χ) + D / rowPenalty m A) ≤ C * rowError m A D χ := by
  have hm' : 0 < m := by linarith
  have hlog : Real.log (1 + χ) ≤ χ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + χ by linarith)]
  have hlog' : Real.log (1 + χ) / m ≤ χ :=
    (div_le_iff₀ hm').mpr (hlog.trans (le_mul_of_one_le_right hχ hm))
  rw [rowPenalty, div_inv_eq_mul, rowError, ← sqrt_overlap_eq hm hA]
  calc
    _ = C * (D * (Real.sqrt (m * A) / m) + Real.log (1 + χ) / m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog') hC

end Constants

section Rows

variable {Ω I R : Type*} [Fintype Ω] [Fintype I] [DecidableEq R]
  {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {p : Ω → ℝ} {G : Ω → R} {Y : ∀ i, Ω → M i} {w : I → ℝ} {m A D χ C : ℝ}

/-- A single partition works for all tests of bounded conditional entropy,
including tests chosen as a function of that partition. -/
lemma IsMinLabel.row_test_bound {S : Type*} [DecidableEq S] [Fintype S]
    (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 0 ≤ D) (hχ : 0 ≤ χ)
    {Z : Ω → S} (hZ : ent p G Z ≤ D) :
    (∑ i, w i * ∑ x, p x * (∑ mz, |prob p G (joint (Y i) Z) x mz -
      productLaw (prob p G (Y i) x) (prob p G Z x) mz|) ^ 2) ≤ 2 * rowError m A D χ :=
  (hG.pinsker_bound hp hw (rowPenalty_pos hm hA).le hZ).trans
    (mul_le_mul_of_nonneg_left (rowPenalty_le hm hA hD hχ) (by norm_num))

/-- The overlap factor multiplies the information cost only once. -/
lemma IsMinLabel.row_overlap_bound
    (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hY : ∀ i, entropy p (Y i) ≤ D)
    {K : ∀ i j, Ω → M i × M j → ℝ}
    (hK : ∀ i j x z, 0 ≤ K i j x z) (hKA : ∀ i j x z, K i j x z ≤ A) :
    (∑ j, w j * ∑ i, w i * pairDiff p G (Y i) (Y j) (K i j)) ^ 2 ≤
      (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) *
        (2 * rowError m A D χ) := by
  refine (hG.overlap_bound hp hw hw1 (rowPenalty_pos hm hA).le hY (by linarith) hK hKA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun j _ => mul_nonneg (hw j)
    (sum_nonneg fun i _ => mul_nonneg (hw i) (pairMass_nonneg hp (hK i j))))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_rowPenalty_le hm hA hχ) (by norm_num)

variable [DecidableEq I] {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {X : ∀ i, Ω → B i}

omit [∀ i, Fintype (M i)] in
lemma IsMinLabel.row_deficit_bound (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    (∑ i, w i * deficit p G (X i)) ≤ C * rowError m A D χ :=
  (hG.deficit_bound hp hp1 hw hw1 hwC (by positivity) (rowPenalty_pos hm hA) hY hc).trans
    (row_deficit_constant hm hA hχ hC)

omit [∀ i, Fintype (M i)] in
lemma IsMinLabel.row_uniform_bound (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    (∑ i, w i * ∑ x, p x * (∑ b, |prob p G (X i) x b - uniformLaw (B i) b|) ^ 2) ≤
      2 * (C * rowError m A D χ) :=
  (hG.uniform_bound hp hp1 hw hw1 hwC (by positivity) (rowPenalty_pos hm hA) hY hc).trans
    (mul_le_mul_of_nonneg_left (row_deficit_constant hm hA hχ hC) (by norm_num))

omit [∀ i, Fintype (M i)] in
/-- The finite entropy part of Appendix A.4, with explicit constants. -/
theorem exists_row_label [∀ i, Finite (M i)]
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    ∃ G : Ω → Label Ω, IsMinLabel p Y w (rowPenalty m A) G ∧
      entropy p G ≤ D / rowPenalty m A ∧
      (∑ i, w i * ∑ x, p x * kl (prob p G (X i) x) (uniformLaw (B i))) ≤ C * rowError m A D χ ∧
      A * (∑ j, w j * ∑ i, w i * cmi p G (Y i) (Y j)) ≤ rowError m A D χ := by
  let _ : ∀ i, Fintype (M i) := fun i => Fintype.ofFinite (M i)
  obtain ⟨G, hG⟩ := exists_minLabel p Y w (rowPenalty m A)
  have hθ := rowPenalty_pos hm hA
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hθ, mul_comm]
    exact hG.entropy_bound hp hw hw1 hY
  · simp_rw [← deficit_eq_sum_kl hp]
    exact hG.row_deficit_bound hp hp1 hw hw1 hwC hm hA hχ hC hY hc
  · exact (mul_le_mul_of_nonneg_left (hG.pair_bound hp hw hw1 hθ.le hY)
      (by linarith : 0 ≤ A)).trans (scaled_rowPenalty_le hm hA hχ)

end Rows
end Chowla.Entropy

end

/-! ## Loss of mass under a change of marginals

For masses `a,b`, the loss is the fraction of `a` removed when retaining
their common part. Its second moment under the initial distribution is
controlled by relative entropy. This allows direct Cauchy–Schwarz against
an overlap bound without a decomposition into good and bad residues.
-/

section

open Finset

namespace Chowla.Entropy

/-- Fractional loss of mass, zero when the initial mass vanishes. -/
def loss (a b : ℝ) : ℝ := max (a - b) 0 / a

section Real

variable {a b c d μ r s t u : ℝ}

lemma loss_nonneg (ha : 0 ≤ a) (b : ℝ) : 0 ≤ loss a b :=
  div_nonneg (le_max_right ..) ha

lemma loss_le_one (ha : 0 ≤ a) (hb : 0 ≤ b) : loss a b ≤ 1 := by
  rcases ha.eq_or_lt with h | h
  · simp [loss, ← h]
  exact (div_le_one h).mpr (max_le (sub_le_self _ hb) ha)

lemma mul_loss (ha : 0 ≤ a) (hb : 0 ≤ b) : a * loss a b = max (a - b) 0 := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, max_eq_right (neg_nonpos.mpr hb)]
  exact mul_div_cancel₀ _ h.ne'

lemma mul_loss_le_abs (ha : 0 ≤ a) (hb : 0 ≤ b) : a * loss a b ≤ |a - b| := by
  rw [mul_loss ha hb]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma retain_le (ha : 0 ≤ a) (hb : 0 ≤ b) : a * (1 - loss a b) ≤ b := by
  rw [mul_sub, mul_one, mul_loss ha hb]
  linarith [le_max_left (a - b) 0]

lemma mul_loss_sq_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    a * loss a b ^ 2 ≤ 2 * klTerm a b := by
  have hk := klTerm_nonneg ha hb hs
  rcases le_or_gt a b with h | h
  · simp [loss, max_eq_right (sub_nonpos.mpr h), hk]
  have ha' : 0 < a := hb.trans_lt h
  have h' : 2 / 3 * (a + 2 * b) ≤ a * 2 := by linarith
  apply le_of_mul_le_mul_left _ ha'
  rw [← mul_assoc, ← sq, ← mul_pow, mul_loss ha hb, max_eq_left (sub_nonneg.mpr h.le),
    ← mul_assoc]
  exact (sq_sub_le_klTerm ha hb hs).trans (mul_le_mul_of_nonneg_right h' hk)

/-- A bound in terms of two one-sided losses of the marginals. -/
lemma product_loss_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : a * (1 - r) ≤ c) (hd : b * (1 - s) ≤ d) :
    a * b - c * d ≤ a * b * (r + s) := by
  have ha' := mul_nonneg ha (sub_nonneg.mpr hr1)
  have hb' := mul_nonneg hb (sub_nonneg.mpr hs1)
  have h := mul_le_mul hc hd hb' (ha'.trans hc)
  linarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hr hs)]

/-- The product of the actual conditional marginals is only an intermediate
law. The final estimate integrates the loss against the actual joint law
and the auxiliary product law. -/
lemma abs_sub_product_le_loss (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hac : a * (1 - r) ≤ c) (hbd : b * (1 - s) ≤ d)
    (hca : c * (1 - t) ≤ a) (hdb : d * (1 - u) ≤ b) :
    |μ - c * d| ≤ |μ - a * b| + μ * (r + s) + c * d * (t + u) := by
  have h := product_loss_le ha hb hr hr1 hs hs1 hac hbd
  have h' := product_loss_le hc hd ht ht1 hu hu1 hca hdb
  have h₁ : |1 - (r + s)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : (μ - a * b) * (1 - (r + s)) ≤ |μ - a * b| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h₁
  apply abs_le.mpr
  constructor
  · linarith [le_abs_self (μ - a * b), neg_le_abs (μ - a * b), mul_nonneg hμ (add_nonneg hr hs)]
  · linarith [mul_nonneg (mul_nonneg hc hd) (add_nonneg ht hu)]

/-- A weighted Pinsker estimate with a first moment for just the initial law. -/
lemma discrepancy_le {δ M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (h : δ ^ 2 ≤ (2 * M + δ) * (2 * ε)) :
    δ ≤ 2 * ε + 2 * Real.sqrt (M * ε) := by
  rcases le_or_gt δ (2 * ε) with hd | hd
  · exact hd.trans (le_add_of_nonneg_right (by positivity))
  have h' : (δ - 2 * ε) ^ 2 ≤ (2 * Real.sqrt (M * ε)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hε)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) hε]
  have h'' := (Real.le_sqrt_of_sq_le h')
  rw [Real.sqrt_sq (by positivity)] at h''
  linarith

end Real

section Laws

variable {I : Type*} [Fintype I] {u v : I → ℝ}

lemma loss_sq_le_kl (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1) (hs : ∀ i, 0 < u i → 0 < v i) :
    (∑ i, u i * loss (u i) (v i) ^ 2) ≤ 2 * kl u v := by
  rw [← sum_klTerm_eq_kl hu1 hv1, mul_sum]
  exact sum_le_sum fun i _ => mul_loss_sq_le (hu i) (hv i) (hs i)

lemma law_mass_le {K : I → ℝ} (hK : ∀ i, 0 ≤ K i) :
    weightedMass K u v ≤ 2 * (∑ i, u i * K i) + weightedDiff K u v := by
  unfold weightedMass weightedDiff
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (neg_le_abs (u i - v i)) (hK i)
  linarith

end Laws

end Chowla.Entropy

end

open Finset

namespace Chowla.Entropy

section Atom

variable {M B : Type*} [Fintype M] [DecidableEq B] {u : M → ℝ} {b : M → B}

lemma atom_nonneg (hu : ∀ i, 0 ≤ u i) (t : B) : 0 ≤ atom u b t :=
  sum_nonneg fun i _ => ite_nonneg (hu i) le_rfl

lemma le_atom (hu : ∀ i, 0 ≤ u i) (i : M) : u i ≤ atom u b (b i) := by
  have h := single_le_sum (f := fun j => if b j = b i then u j else 0)
    (fun j _ => ite_nonneg (hu j) le_rfl) (mem_univ i)
  simpa only [atom, ite_true] using h

lemma sum_atom_mul [Fintype B] (u : M → ℝ) (b : M → B) (f : B → ℝ) :
    (∑ t, atom u b t * f t) = ∑ i, u i * f (b i) := by
  simp only [atom, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

lemma sum_atom [Fintype B] (u : M → ℝ) (b : M → B) : (∑ t, atom u b t) = ∑ i, u i := by
  simpa only [mul_one] using sum_atom_mul u b (fun _ => 1)

lemma atom_prob {Ω R : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq M]
    (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (b : M → B) :
    atom (prob p G Y x) b = prob p G (b ∘ Y) x := by
  funext t
  have h := cond_comp_eq_sum_prob (G := G) (p := p) (A := Y)
    (fun i => if b i = t then 1 else 0) x
  simpa only [atom, prob, Function.comp_def, mul_ite, mul_one, mul_zero] using h.symm

end Atom

section Kernel

variable {M B : Type*} [Fintype M] [DecidableEq B] [DecidableEq M]
  {u : M → ℝ} {b : M → B} {d : B → M} {v : B → ℝ}

/-- The conditional mass of a message given its own residue, using `d` on
a null residue. Summing along any fibre gives one when `b ∘ d = id`. -/
def fiberDensity (u : M → ℝ) (b : M → B) (d : B → M) (i : M) : ℝ :=
  if atom u b (b i) = 0 then (if i = d (b i) then 1 else 0) else u i / atom u b (b i)

/-- Change the residue marginal to `v`, preserving the conditional kernel. -/
def replaceLaw (u : M → ℝ) (b : M → B) (d : B → M) (v : B → ℝ) (i : M) : ℝ :=
  fiberDensity u b d i * v (b i)

lemma fiberDensity_nonneg (hu : ∀ i, 0 ≤ u i) (i : M) : 0 ≤ fiberDensity u b d i := by
  unfold fiberDensity
  split
  · split <;> norm_num
  exact div_nonneg (hu i) (atom_nonneg hu _)

lemma replaceLaw_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    0 ≤ replaceLaw u b d v i := mul_nonneg (fiberDensity_nonneg hu i) (hv _)

lemma atom_fiberDensity (hd : ∀ t, b (d t) = t) (u : M → ℝ) (t : B) :
    atom (fiberDensity u b d) b t = 1 := by
  by_cases ht : atom u b t = 0
  · calc
      _ = ∑ i, if i = d t then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : b i = t
        · simp [fiberDensity, hi, ht]
        have h : i ≠ d t := fun h => hi (h ▸ hd t)
        simp [hi, h]
      _ = 1 := by simp
  · calc
      _ = (∑ i, if b i = t then u i else 0) / atom u b t := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : b i = t <;> simp [hi, fiberDensity, ht, div_eq_mul_inv]
      _ = 1 := div_self ht

lemma atom_replaceLaw (hd : ∀ t, b (d t) = t) (u : M → ℝ) (v : B → ℝ) :
    atom (replaceLaw u b d v) b = v := by
  funext t
  calc
    _ = atom (fiberDensity u b d) b t * v t := by
      unfold atom
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : b i = t <;> simp [hi, replaceLaw]
    _ = _ := by rw [atom_fiberDensity hd, one_mul]

lemma sum_replaceLaw [Fintype B] (hd : ∀ t, b (d t) = t) (u : M → ℝ) (v : B → ℝ) :
    (∑ i, replaceLaw u b d v i) = ∑ t, v t := by
  rw [← sum_atom _ b, atom_replaceLaw hd]

lemma fiberDensity_mul_atom (hu : ∀ i, 0 ≤ u i) (i : M) :
    fiberDensity u b d i * atom u b (b i) = u i := by
  by_cases hi : atom u b (b i) = 0
  · rw [hi, mul_zero]
    exact (hu i).antisymm ((le_atom hu i).trans_eq hi)
  simp only [fiberDensity, ite_eq_right hi, div_mul_cancel₀ _ hi]

lemma retain_replaceLaw (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    u i * (1 - loss (atom u b (b i)) (v (b i))) ≤ replaceLaw u b d v i := by
  have h := mul_le_mul_of_nonneg_left (retain_le (atom_nonneg (b := b) hu (b i)) (hv (b i)))
    (fiberDensity_nonneg (b := b) (d := d) hu i)
  rwa [← mul_assoc, fiberDensity_mul_atom hu] at h

lemma retain_replaceLaw_rev (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    replaceLaw u b d v i * (1 - loss (v (b i)) (atom u b (b i))) ≤ u i := by
  have h := mul_le_mul_of_nonneg_left (retain_le (hv (b i)) (atom_nonneg (b := b) hu (b i)))
    (fiberDensity_nonneg (b := b) (d := d) hu i)
  rwa [← mul_assoc, fiberDensity_mul_atom hu] at h

/-- The total variation cost is precisely that of the change of residues. -/
lemma replaceLaw_cost [Fintype B] (hu : ∀ i, 0 ≤ u i) (hd : ∀ t, b (d t) = t) (v : B → ℝ) :
    (∑ i, |u i - replaceLaw u b d v i|) = ∑ t, |atom u b t - v t| := by
  calc
    _ = ∑ i, fiberDensity u b d i * |atom u b (b i) - v (b i)| := by
      refine sum_congr rfl fun i _ => ?_
      rw [← abs_of_nonneg (fiberDensity_nonneg (b := b) (d := d) hu i), ← abs_mul,
        mul_sub, fiberDensity_mul_atom hu]
      rfl
    _ = ∑ t, atom (fiberDensity u b d) b t * |atom u b t - v t| :=
      (sum_atom_mul _ b (fun t => |atom u b t - v t|)).symm
    _ = _ := by simp [atom_fiberDensity hd]

end Kernel

lemma uniformLaw_nonneg {B : Type*} [Fintype B] (t : B) : 0 ≤ uniformLaw B t := by
  unfold uniformLaw
  positivity

lemma uniformLaw_pos {B : Type*} [Fintype B] (t : B) : 0 < uniformLaw B t := by
  have h : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨t⟩
  exact inv_pos.mpr h

lemma sum_uniformLaw (B : Type*) [Fintype B] [Nonempty B] : (∑ t, uniformLaw B t) = 1 := by
  have h : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [uniformLaw, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

end Chowla.Entropy
