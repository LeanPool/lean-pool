/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.RowModel

/-! # Simultaneous finite row comparisons

The full weighted ℓ¹ error of the off-diagonal pair law is bounded by a
constant times the square root of the row error. The constant depends only
on the bound for the weights. The same partition works for any test word
of bounded conditional entropy.
-/

@[expose] public section
noncomputable section

/-! ## Comparison with an independent test and with the conditional product law -/

section

open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)] {F : Model Ω I M B} {G : Ω → R}

section Test

variable [Fintype S] [DecidableEq S]

/-- Mean ℓ¹ cost of replacing the joint row and test distribution by an
independent uniform-residue row and the conditional test marginal. -/
def testCost (F : Model Ω I M B) (G : Ω → R) (Z : Ω → S) : ℝ :=
  avg F.w fun i => avg F.p fun x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.aux G i x) (prob F.p G Z x) z|

lemma Hyp.test_bound (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ Real.sqrt (2 * F.ε) + Real.sqrt (2 * (F.C * F.ε)) := by
  let f := fun i x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.law G i x) (prob F.p G Z x) z|
  have hf : avg F.w (fun i => avg F.p (f i)) ≤ Real.sqrt (2 * F.ε) := by
    apply Real.le_sqrt_of_sq_le
    exact (avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 f).trans
      (hG.row_test_bound h.hp h.hw h.hm h.hA (zero_le_one.trans h.hD) h.hχ hZ)
  refine le_trans ?_ (add_le_add hf (h.resCost_mean hG))
  rw [← avg_add]
  refine avg_mono h.hw fun i => ?_
  rw [← avg_add]
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  calc
    _ ≤ ∑ z, (|prob F.p G (joint (F.Y i) Z) x z -
            productLaw (F.law G i x) (prob F.p G Z x) z| +
          |productLaw (F.law G i x) (prob F.p G Z x) z -
            productLaw (F.aux G i x) (prob F.p G Z x) z|) :=
      sum_le_sum fun _ _ => abs_sub_le ..
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [productLaw, ← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg h.hp x _),
        ← mul_sum, sum_prob_eq_one h.hp hx, mul_one]
      unfold aux law
      rw [replaceLaw_cost (prob_nonneg h.hp x) (h.hd i), atom_prob]
      rfl

end Test

/-- Bound the first moment term in weighted Pinsker by its actual marginal
and the same discrepancy we seek to bound. -/
lemma Hyp.mass_bound (h : F.Hyp) (G : Ω → R) :
    avg F.w (fun j => avg F.w (fun i =>
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j))) ≤
      2 * Real.sqrt F.H + F.delta G := by
  have hpair (i j : I) :
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) ≤
        2 * avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) +
          pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) := by
    have hactual :
        avg F.p (fun x => avg (F.actual G i j x) (F.K i j)) =
          avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) := by
      unfold actual
      rw [avg_prob (F := fun _ => F.K i j) h.hp (fun _ _ _ => rfl)]
      exact avg_congr fun x => h.hsymm i j _ _
    rw [← hactual, ← mul_avg]
    unfold pairMass pairDiff
    simp only [avg, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (law_mass_le (K := F.K i j) (fun z => h.hL i j _ _)) (h.hp x)
  refine le_trans (avg_mono h.hw fun j => avg_mono h.hw fun i => hpair i j) ?_
  simp only [avg_add, mul_avg, delta]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  refine le_trans (le_of_eq ?_) h.first
  exact avg_congr fun j => avg_swap F.w F.p (fun i x => F.L j i (F.X j x) (F.X i x))

/-- Total variation with the full overlap weight, without excluding any residues. -/
lemma Hyp.delta_bound (h : F.Hyp) (hG : F.Min G) :
    F.delta G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) := by
  refine discrepancy_le (Real.sqrt_nonneg _) h.ε_nonneg ?_
  have hb := hG.row_overlap_bound (K := fun i j _ => F.K i j) h.hp h.hw h.hw1
    h.hm h.hA h.hχ h.hY (fun i j _ _ => h.hL i j _ _) (fun i j _ _ => h.hLA i j _ _)
  exact hb.trans (mul_le_mul_of_nonneg_right (h.mass_bound G)
    (mul_nonneg (by norm_num) h.ε_nonneg))

end Chowla.Entropy.Row.Model

end

/-! ## Comparing a pair of rows under residue resampling -/

section

open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

/-- Fraction of an actual message's mass removed on switching its residue law. -/
def outLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (F.residue G i x (F.b i y)) (uniformLaw (B i) (F.b i y))

/-- Fraction of an auxiliary message's mass newly added in the switch. -/
def inLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (uniformLaw (B i) (F.b i y)) (F.residue G i x (F.b i y))

/-- Contribution to the loss in row `i` from its overlap with row `j`. -/
def incidentLoss (F : Model Ω I M B) (G : Ω → R) (i j : I) : ℝ :=
  avg F.p fun x => F.L i j (F.X i x) (F.X j x) * F.removed G i x

namespace Hyp

lemma retain_aux (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.law G i x y * (1 - F.outLoss G i x y) ≤ F.aux G i x y := by
  have ht := retain_replaceLaw (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma retain_law (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.aux G i x y * (1 - F.inLoss G i x y) ≤ F.law G i x y := by
  have ht := retain_replaceLaw_rev (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma aux_nonneg (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    0 ≤ F.aux G i x y := replaceLaw_nonneg (prob_nonneg h.hp x) uniformLaw_nonneg y

lemma aux_sum (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) : (∑ y, F.aux G i x y) = 1 := by
  let := h.nonempty i
  rw [aux, sum_replaceLaw (h.hd i), sum_uniformLaw]

lemma pair_point (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (z : M i × M j) :
    |F.actual G i j x z - F.independent G i j x z| ≤
      |F.actual G i j x z - productLaw (F.law G i x) (F.law G j x) z| +
      F.actual G i j x z * (F.outLoss G i x z.1 + F.outLoss G j x z.2) +
      F.independent G i j x z * (F.inLoss G i x z.1 + F.inLoss G j x z.2) := by
  have hv (k : I) (y : M k) : 0 ≤ F.residue G k x (F.b k y) := prob_nonneg h.hp x _
  exact abs_sub_product_le_loss (prob_nonneg h.hp x z) (prob_nonneg h.hp x z.1)
    (prob_nonneg h.hp x z.2) (h.aux_nonneg G i x z.1) (h.aux_nonneg G j x z.2)
    (loss_nonneg (hv i z.1) _) (loss_le_one (hv i z.1) (uniformLaw_nonneg _))
    (loss_nonneg (hv j z.2) _) (loss_le_one (hv j z.2) (uniformLaw_nonneg _))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv i z.1))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv j z.2))
    (h.retain_aux G i x z.1) (h.retain_aux G j x z.2)
    (h.retain_law G i x z.1) (h.retain_law G j x z.2)

lemma pair_weighted (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x) ≤
      weightedDiff (F.K i j) (F.actual G i j x) (productLaw (F.law G i x) (F.law G j x)) +
      (avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1) +
       avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) +
      (avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) +
       avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2)) := by
  simp only [weightedDiff, avg, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hk : 0 ≤ F.K i j z := h.hL i j _ _
  linarith only [mul_le_mul_of_nonneg_left (h.pair_point G i j x z) hk]

lemma aux_mean (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (y : M i) :
    avg (F.aux G j x) (fun z => F.K i j (y, z)) ≤ 3 := by
  unfold K aux
  rw [avg_replaceLaw (h.hd j) _ _ (F.L i j (F.b i y))]
  exact h.hmean i j _

lemma inLoss_mean (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    avg (F.aux G i x) (F.inLoss G i x) ≤ F.resCost G i x := by
  unfold aux inLoss
  rw [avg_replaceLaw (h.hd i) _ _
    (fun t => loss (uniformLaw (B i) t) (F.residue G i x t))]
  refine sum_le_sum fun t _ => ?_
  rw [abs_sub_comm]
  exact mul_loss_le_abs (uniformLaw_nonneg _) (prob_nonneg h.hp x _)

lemma aux_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) ≤
      3 * F.resCost G i x := by
  unfold independent
  rw [avg_productLaw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.inLoss_mean G i x) (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_avg]
  refine avg_mono (h.aux_nonneg G i x) fun y => ?_
  rw [avg_mul _ (fun z => F.K i j (y, z)) (F.inLoss G i x y)]
  exact mul_le_mul_of_nonneg_right (h.aux_mean G i j x y) (loss_nonneg (uniformLaw_nonneg _) _)

lemma aux_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2) ≤
      3 * F.resCost G j x := by
  refine le_trans (le_of_eq ?_) (h.aux_loss_first G j i x)
  unfold independent
  rw [avg_productLaw, avg_productLaw, avg_swap]
  exact avg_congr fun y => avg_congr fun z =>
    congrArg (· * F.inLoss G j x y) (h.hsymm i j _ _)

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (M i)] [∀ i, Fintype (M i)] in
lemma outLoss_eq (G : Ω → R) (i : I) {x y : Ω} (hxy : G x = G y) :
    F.outLoss G i x = F.outLoss G i y := by
  unfold outLoss residue
  rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]

lemma actual_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1)) =
      F.incidentLoss G i j := by
  unfold actual
  rw [avg_prob h.hp]
  · rfl
  intro x y hxy
  rw [outLoss_eq G i hxy]

lemma actual_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) =
      F.incidentLoss G j i := by
  unfold actual
  rw [avg_prob h.hp]
  · exact avg_congr fun x => congrArg (· * F.removed G j x) (h.hsymm i j _ _)
  intro x y hxy
  rw [outLoss_eq G j hxy]

/-- Cost of one pair under the two marginal changes. -/
lemma pair_bound (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)) ≤
      pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) +
      (F.incidentLoss G i j + F.incidentLoss G j i) +
      (3 * avg F.p (F.resCost G i) + 3 * avg F.p (F.resCost G j)) := by
  refine (avg_mono h.hp (h.pair_weighted G i j)).trans ?_
  simp only [avg_add, h.actual_loss_first, h.actual_loss_second]
  refine add_le_add le_rfl ?_
  rw [← mul_avg, ← mul_avg]
  exact add_le_add (avg_mono h.hp (h.aux_loss_first G i j)) (avg_mono h.hp
    (h.aux_loss_second G i j))

end Hyp
end Chowla.Entropy.Row.Model

end

open Finset

namespace Chowla.Entropy.Row

/-- Constant for the comparison with one test. -/
def testFactor (C : ℝ) : ℝ := Real.sqrt 2 + Real.sqrt (2 * C)

/-- Constant for the comparison of pairs, where the second moment bound
for the total overlap of a row is `2 * (9 + C * 3)`. -/
def pairFactor (C : ℝ) : ℝ :=
  2 + 2 * Real.sqrt (Real.sqrt (2 * (9 + C * 3))) +
  2 * Real.sqrt (2 * (9 + C * 3) * (2 * C)) + 6 * Real.sqrt (2 * C)

namespace Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

omit [DecidableEq I] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
lemma incidentLoss_sum (F : Model Ω I M B) (G : Ω → R) :
    avg F.w (fun i => avg F.w (F.incidentLoss G i)) =
      avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) := by
  exact avg_congr fun i => avg_swap_weight F.w F.p (F.removed G i)
    (fun j x => F.L i j (F.X i x) (F.X j x))

namespace Hyp

lemma testCost_le {S : Type*} [Fintype S] [DecidableEq S]
    (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  refine (h.test_bound hG hZ).trans_eq ?_
  rw [testFactor, add_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.hC), mul_assoc]

lemma pairCost_raw (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) +
      2 * Real.sqrt (F.H * (2 * (F.C * F.ε))) + 6 * Real.sqrt (2 * (F.C * F.ε)) := by
  have hb := avg_mono h.hw fun j => avg_mono h.hw fun i => h.pair_bound G i j
  have h₁ := h.incident_removed hG
  rw [← incidentLoss_sum] at h₁
  have h₂ := h₁
  rw [avg_swap] at h₂
  refine hb.trans ?_
  simp only [avg_add, mul_avg, avg_const h.hw1]
  have hδ := h.delta_bound hG
  unfold delta at hδ
  linarith only [hδ, h₁, h₂, h.resCost_mean hG]

lemma pairCost_le (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hc : 0 ≤ 2 * F.C := mul_nonneg (by norm_num) h.hC
  have hv : Real.sqrt (2 * (F.C * F.ε)) = Real.sqrt (2 * F.C) * Real.sqrt F.ε :=
    by rw [← mul_assoc, Real.sqrt_mul hc]
  have hu : Real.sqrt (F.H * (2 * (F.C * F.ε))) =
      Real.sqrt (F.H * (2 * F.C)) * Real.sqrt F.ε := by
    rw [← mul_assoc 2, ← mul_assoc, Real.sqrt_mul (mul_nonneg h.H_nonneg hc)]
  refine (h.pairCost_raw hG).trans ?_
  rw [hv, hu, Real.sqrt_mul (Real.sqrt_nonneg _)]
  change _ ≤ (2 + 2 * Real.sqrt (Real.sqrt F.H) + 2 * Real.sqrt (F.H * (2 * F.C)) +
    6 * Real.sqrt (2 * F.C)) * Real.sqrt F.ε
  linarith only [hε]

/-- The same deterministic finite partition controls both replacements,
uniformly in any finite test alphabet chosen afterwards. -/
theorem exists_comparison (h : F.Hyp) :
    ∃ G : Ω → Label Ω, F.Min G ∧
      F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε ∧
      ∀ {S : Type*} [Fintype S] [DecidableEq S] (Z : Ω → S), ent F.p G Z ≤ F.D →
        F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  obtain ⟨G, hG⟩ := exists_minLabel F.p F.Y F.w (rowPenalty F.m F.A)
  exact ⟨G, hG, h.pairCost_le hG, fun _ => h.testCost_le hG⟩

end Hyp
end Model
end Chowla.Entropy.Row
