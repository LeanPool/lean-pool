/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.LabelledDensity
public import LeanPool.ErdosNesetril.Stability.PathMoments

/-! Lemma 3.4(i)–(ii). Partition extensions by the actual adjacency signature
of the additional image. This counts labelled extensions with multiplicity. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

section Degree

variable {V : Type*} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
  {n : ℕ}

/-- Append an active position, keeping each existing mark on its original positions. -/
def extendMark (p : Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) :=
  (p.1.castSucc, p.2.castSucc)

/-- Insert one inactive leaf at the chosen active position. -/
def addLeaf (leaves : Fin n → ℕ) (i : Fin n) (j : Fin n) : ℕ :=
  leaves j + if j = i then 1 else 0

omit [DecidableEq V] in
theorem mapWeight_addLeaf (p q : Fin n × Fin n) (leaves : Fin n → ℕ)
    (i : Fin n) (π : Fin n → V) :
    mapWeight H w D p q (addLeaf leaves i) π =
      mapWeight H w D p q leaves π * deficit H D (π i) := by
  simp only [mapWeight, addLeaf, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero]
  simp [mul_assoc]

omit [DecidableEq V] in
private theorem numerator_extend (adj : Fin n → Fin n → Bool)
    (p q : Fin n × Fin n) (leaves : Fin n → ℕ) (sig : Fin n → Bool) :
    numerator H w D (extendAdj adj sig) (extendMark p) (extendMark q) (Fin.snoc leaves 0) =
      ∑ π : Fin n → V, ∑ z : V,
        if RespectsAdjacency H adj π ∧ activeSignature H π z = sig then
          mapWeight H w D p q leaves π else 0 := by
  unfold numerator
  rw [sum_snoc]
  simp [mapWeight, markWeight, extendMark, respectsAdjacency_extendAdj, Fin.prod_univ_castSucc]

omit [DecidableEq V] in
private theorem sum_numerator_extend (adj : Fin n → Fin n → Bool)
    (p q : Fin n × Fin n) (leaves : Fin n → ℕ) (i : Fin n) :
    (∑ sig : Fin n → Bool with sig i = true,
        numerator H w D (extendAdj adj sig) (extendMark p) (extendMark q) (Fin.snoc leaves 0)) =
      ∑ π : Fin n → V, if RespectsAdjacency H adj π then
        mapWeight H w D p q leaves π * (H.degree (π i) : ℝ) else 0 := by
  simp only [numerator_extend]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  rw [Finset.sum_comm]
  by_cases hf : RespectsAdjacency H adj π
  · simp only [hf, true_and, ite_true]
    have heval (z : V) :
        (∑ sig : Fin n → Bool with sig i = true,
          if activeSignature H π z = sig then mapWeight H w D p q leaves π else 0) =
        if H.Adj (π i) z then mapWeight H w D p q leaves π else 0 := by
      simp [Finset.sum_ite_eq, activeSignature]
    simp_rw [heval, ← Finset.sum_filter]
    have hfilter :
        (Finset.univ.filter fun z => H.Adj (π i) z) = H.neighborFinset (π i) := by
      ext z
      simp
    rw [hfilter]
    simp [mul_comm]
  · simp [hf]

omit [DecidableEq V] in
/-- The degree identity at an active position, with arbitrary two marks and
arbitrary pre-existing leaf counts. The sum is over labelled active extensions. -/
theorem density_degree (adj : Fin n → Fin n → Bool) (p q : Fin n × Fin n)
    (leaves : Fin n → ℕ) (i : Fin n) (hn : 2 ≤ n) (hD : 0 < D) :
    density H w D adj p q leaves =
      (∑ sig : Fin n → Bool with sig i = true,
        density H w D (extendAdj adj sig) (extendMark p) (extendMark q) (Fin.snoc leaves 0)) +
      density H w D adj p q (addLeaf leaves i) := by
  simp_rw [density, Fintype.card_fin, ← Finset.sum_div]
  rw [sum_numerator_extend]
  have hpow : n + 1 - 2 = n - 2 + 1 := by omega
  rw [hpow, pow_succ]
  have hnorm : 2 * ((D : ℝ) ^ (n - 2) * D) * W₂ H w =
      (D : ℝ) * (2 * (D : ℝ) ^ (n - 2) * W₂ H w) := by ring
  rw [hnorm]
  conv_rhs =>
    congr
    · rw [div_mul_eq_div_div, Finset.sum_div]
    · skip
  unfold numerator
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : RespectsAdjacency H adj π
  · simp only [h, ite_true, mapWeight_addLeaf, deficit]
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
    field_simp
    ring
  · simp [h]

omit [DecidableEq V] in
/-- The one-edge pattern, with the mark repeated, has density one. -/
theorem density_singleEdge (hw : w ≠ 0) :
    density H w D Stability.edgeAdj (0, 1) (0, 1) (fun _ => 0) = 1 := by
  simp only [density, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (ne_of_gt (W₂_pos hw))), one_mul]
  unfold numerator
  rw [Stability.sum_markedMaps_over_darts]
  simp only [mapWeight, markWeight, pow_zero, Finset.prod_const_one, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Stability.weightAt_dart]
  simpa only [W₂, pow_two] using Stability.sum_dartWeight H (fun e => w e * w e)

end Degree

end EN.Certificate
