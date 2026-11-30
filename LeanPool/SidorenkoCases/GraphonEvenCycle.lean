/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.WeightedEdges
public import LeanPool.SidorenkoCases.EvenCycle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Positivity

/-!
# Sidorenko's inequality for even cycles in graphons

We prove the weighted finite matrix inequality for `C_{2k}` (`k ≥ 1`):
for `k = 1` both sides coincide, and for `k ≥ 2` the largest eigenvalue of the
real symmetric weight matrix bounds the mean weight and contributes to the
`2k`-th trace moment, which equals the weighted `C_{2k}` homomorphism sum.
-/

@[expose] public section

open Finset SimpleGraph Matrix SidorenkoCases

namespace EvenCycleGraphon

private lemma cycleGraph_two_edgeFinset :
    (cycleGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, cycleGraph_two_eq_top, top_adj, mem_singleton, Sym2.eq_iff]
    fin_cases u <;> fin_cases v <;> simp

private def pathVec {α : Type*} {t : ℕ} (a b : α) (ψ : Fin t → α) (i : Fin (t + 2)) : α :=
  if h0 : i.val = 0 then a
  else if h1 : i.val ≤ t then ψ ⟨i.val - 1, by omega⟩
  else b

private lemma matrix_pow_apply_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ∀ (t : ℕ) (a b : Fin N),
      (M ^ (t + 1)) a b =
        ∑ ψ : Fin t → Fin N,
          ∏ r : Fin (t + 1), M (pathVec a b ψ r.castSucc) (pathVec a b ψ r.succ)
  | 0, a, b => by
    rw [Fintype.sum_unique, pow_one, Fin.prod_univ_one]
    simp [pathVec]
  | t + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum M t a, sum_mul]
    let e : (Fin t → Fin N) × Fin N ≃ (Fin (t + 1) → Fin N) :=
      { toFun := fun p i => if h : i.val < t then p.1 ⟨i.val, h⟩ else p.2
        invFun := fun ψ => (fun i => ψ i.castSucc, ψ (Fin.last t))
        left_inv := fun ⟨ψ, c⟩ => Prod.ext
          (by ext i; simp [i.isLt])
          (by simp)
        right_inv := fun ψ => by
          ext i
          by_cases h : i.val < t
          · simp [h]
          · have hi : i = Fin.last t := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hi] }
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨ψ, c⟩ _ => ?_
    symm
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      · unfold pathVec
        by_cases hr0 : r.val = 0
        · simp [hr0]
        · have hrlt : r.val - 1 < t := by omega
          have hrle1 : r.val ≤ t := by omega
          have hrle2 : r.val ≤ t + 1 := by omega
          simp [e, hr0, hrle1, hrle2, hrlt]
      · unfold pathVec
        by_cases hrt : r.val < t
        · have hle1 : r.val + 1 ≤ t := by omega
          have hle2 : r.val + 1 ≤ t + 1 := by omega
          simp [e, hrt, hle1, hle2]
        · have hr_eq : r.val = t := by omega
          simp [e, hr_eq]
    · congr 1
      · unfold pathVec
        simp [e]
      · unfold pathVec
        have h2 : ¬ t + 2 ≤ t + 1 := by omega
        simp [h2]

private lemma trace_eq_cycle_weighted_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (n : ℕ) :
    (M ^ (n + 3)).trace =
      ∑ φ : Fin (n + 3) → Fin N,
        ∏ e ∈ (cycleGraph (n + 3)).edgeFinset, evalEdgeM M hMsym φ e := by
  have htrace : (M ^ (n + 3)).trace =
      ∑ φ : Fin (n + 3) → Fin N, ∏ r : Fin (n + 3), M (φ r) (φ (r + 1)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [matrix_pow_apply_eq_sum M (n + 2)]
    let e : Fin N × (Fin (n + 2) → Fin N) ≃ (Fin (n + 3) → Fin N) :=
      { toFun := fun p i => if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
        invFun := fun φ => (φ 0, fun i => φ i.succ)
        left_inv := fun ⟨a, ψ⟩ => Prod.ext (by simp) (by ext i; simp)
        right_inv := fun φ => by
          ext i
          by_cases h : i.val = 0
          · have hi : i = 0 := Fin.ext h
            simp [hi]
          · simp only [h, ↓reduceDIte]
            congr 1
            ext
            simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] }
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨a, ψ⟩ _ => ?_
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    · unfold pathVec
      by_cases hr0 : r.val = 0
      · have hr0' : r = 0 := Fin.ext hr0
        simp [e, hr0']
      · have hr0' : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
        have hle : r.val ≤ n + 2 := by omega
        simp [e, hr0, hr0', hle]
    · unfold pathVec
      by_cases hlt : r.val + 1 < n + 3
      · have hle : r.val + 1 ≤ n + 2 := by omega
        have hadd : (r + 1).val = r.val + 1 := Fin.val_add_one_of_lt' hlt
        have hne : r + 1 ≠ 0 := fun h => by
          have := congrArg Fin.val h
          rw [hadd, Fin.val_zero] at this
          omega
        simp [e, hle, hadd, hne]
      · have hr_eq : r.val + 1 = n + 3 := by omega
        have hnotle : ¬ r.val + 1 ≤ n + 2 := by omega
        have hadd : r + 1 = 0 := Fin.ext (by
          rw [Fin.val_add, Fin.val_one, hr_eq, Nat.mod_self]
          rfl)
        simp [e, hnotle, hadd]
  rw [htrace]
  refine Finset.sum_congr rfl fun φ _ => ?_
  refine Finset.prod_bij (fun (r : Fin (n + 3)) _ => s(r, r + 1)) ?_ ?_ ?_ ?_
  · intro r _
    rw [mem_edgeFinset, mem_edgeSet, cycleGraph_adj]
    right
    simp
  · intro r _ s _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hs : s + ((1 : Fin (n + 3)) + 1) = s + 0 := by
        rw [← add_assoc, ← h1, h2, add_zero]
      have h11 : (1 : Fin (n + 3)) + 1 = 0 := add_left_cancel hs
      have h1m : 1 % (n + 3) = 1 := Nat.mod_eq_of_lt (by omega)
      have hval : ((1 : Fin (n + 3)) + 1).val = 2 := by
        rw [Fin.val_add, Fin.val_one', h1m, Nat.mod_eq_of_lt (by omega)]
      rw [h11, Fin.val_zero] at hval
      omega
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, cycleGraph_adj] at he
      rcases he with h | h
      · rw [sub_eq_iff_eq_add'] at h
        refine ⟨v, mem_univ _, ?_⟩
        rw [h, Sym2.eq_swap]
      · rw [sub_eq_iff_eq_add'] at h
        refine ⟨u, mem_univ _, ?_⟩
        rw [h]
  · intro r _
    rfl

private lemma weighted_mean_pow_le_trace {N : ℕ} (hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) ℝ) (hM0 : ∀ i j, 0 ≤ M i j)
    (hMsym : ∀ i j, M i j = M j i) (k : ℕ) :
    ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ)) ^ (2 * k) ≤ (M ^ (2 * k)).trace := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by ext i j; exact hMsym j i)
  let d := hM.eigenvalues
  let U := hM.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ) U
  have hspec : M = C (diagonal d) := hM.spectral_theorem
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ d univ_nonempty
  have hdiag : (d j • (1 : Matrix (Fin N) (Fin N) ℝ) - diagonal d).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => by simpa [d] using sub_nonneg.mpr (hj i (mem_univ i))
  have hpsd : (d j • (1 : Matrix (Fin N) (Fin N) ℝ) - M).PosSemidef := by
    have he : C (d j • (1 : Matrix (Fin N) (Fin N) ℝ) - diagonal d) =
        d j • (1 : Matrix (Fin N) (Fin N) ℝ) - M := by rw [map_sub, map_smul, map_one, ← hspec]
    rw [← he]
    exact hdiag.mul_mul_conjTranspose_same (U : Matrix (Fin N) (Fin N) ℝ)
  have hbound := hpsd.dotProduct_mulVec_nonneg (1 : Fin N → ℝ)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have havg : (∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ≤ d j := by
    rw [div_le_iff₀ hNpos]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, star_one, one_mul, mul_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
    linarith
  have hsum_nonneg : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM0 i j) hNpos.le
  calc ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ)) ^ (2 * k)
      ≤ d j ^ (2 * k) := pow_le_pow_left₀ hsum_nonneg havg _
    _ ≤ ∑ i : Fin N, d i ^ (2 * k) := Finset.single_le_sum
        (f := fun i => d i ^ (2 * k)) (fun i _ => (even_two_mul k).pow_nonneg _) (mem_univ j)
    _ = (M ^ (2 * k)).trace := by
        rw [hspec, ← map_pow, diagonal_pow]
        simp [C, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]

theorem weighted_cycle_bound (k : ℕ) (hk : 1 ≤ k)
    (N : ℕ) (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (_ : ∀ i j, M i j ≤ 1) (hMsym : ∀ i j, M i j = M j i) :
    ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ^ 2) ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      (∑ φ : Fin (2 * k) → Fin N,
        ∏ e ∈ (cycleGraph (2 * k)).edgeFinset, evalEdgeM M hMsym φ e) /
        (N : ℝ) ^ Fintype.card (Fin (2 * k)) := by
  by_cases hk1 : k = 1
  · subst hk1
    have h2 : (2 : ℕ) * 1 = 2 := rfl
    rw [show (cycleGraph (2 * 1)).edgeFinset.card = 1 by
      rw [h2, cycleGraph_two_edgeFinset, card_singleton]]
    rw [pow_one, Fintype.card_fin]
    have hsum : (∑ φ : Fin (2 * 1) → Fin N,
        ∏ e ∈ (cycleGraph (2 * 1)).edgeFinset, evalEdgeM M hMsym φ e) =
        ∑ i : Fin N, ∑ j : Fin N, M i j := by
      have hcard : ∀ φ : Fin 2 → Fin N,
          ∏ e ∈ (cycleGraph 2).edgeFinset, evalEdgeM M hMsym φ e = M (φ 0) (φ 1) := by
        intro φ
        rw [cycleGraph_two_edgeFinset, prod_singleton]
        rfl
      change (∑ φ : Fin 2 → Fin N, ∏ e ∈ (cycleGraph 2).edgeFinset, evalEdgeM M hMsym φ e) = _
      simp_rw [hcard]
      let e2 : (Fin 2 → Fin N) ≃ Fin N × Fin N :=
        { toFun := fun φ => (φ 0, φ 1)
          invFun := fun p i => if i = 0 then p.1 else p.2
          left_inv := fun φ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨a, b⟩ => rfl }
      calc ∑ φ : Fin 2 → Fin N, M (φ 0) (φ 1)
          = ∑ φ : Fin 2 → Fin N, (fun p : Fin N × Fin N => M p.1 p.2) (e2 φ) := rfl
        _ = ∑ p : Fin N × Fin N, M p.1 p.2 := e2.sum_comp (fun p : Fin N × Fin N => M p.1 p.2)
        _ = ∑ i : Fin N, ∑ j : Fin N, M i j := Fintype.sum_prod_type _
    rw [hsum]
  · have hm3 : 3 ≤ 2 * k := by omega
    have htr_gen : ∀ (m : ℕ), 3 ≤ m →
        (cycleGraph m).edgeFinset.card = m ∧
        (M ^ m).trace =
          ∑ φ : Fin m → Fin N,
            ∏ e ∈ (cycleGraph m).edgeFinset, evalEdgeM M hMsym φ e := by
      intro m hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
      exact ⟨SidorenkoCases.EC.cycle_edge_count n, trace_eq_cycle_weighted_sum M hMsym n⟩
    obtain ⟨he, htr⟩ := htr_gen (2 * k) hm3
    rw [he, ← htr, Fintype.card_fin]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sq, ← div_div, div_pow, div_le_div_iff_of_pos_right (pow_pos hNpos _)]
    exact weighted_mean_pow_le_trace hN M hM0 hMsym k

end EvenCycleGraphon
