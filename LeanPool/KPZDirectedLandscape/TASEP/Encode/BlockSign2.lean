/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Subsets2
public import LeanPool.KPZDirectedLandscape.TASEP.Array.Triangle2
import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers2
import LeanPool.KPZDirectedLandscape.TASEP.Array.Link
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.ConditionalProbability

/-! Factoring a balanced minor into its adjacent-row links and terminal determinant. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private def colBlock {N : ℕ} : RectangleArrayIndex N → Fin (N + 1)
  | .inl _ => Fin.last N
  | .inr p => p.fst.castSucc

open Classical in
private def rowBlock {N : ℕ} : RectangleArrayIndex N → Fin (N + 1)
  | .inl n => n.castSucc
  | .inr p => p.fst.succ

open Classical in
private theorem colBlock_rotate {N : ℕ} (i : RectangleArrayIndex N) :
    colBlock (rectangleArrayRotate N i) = rowBlock i := by
  rcases i with n | ⟨n, i⟩
  · rw [rectangle_array_rotate_source]
    rfl
  · by_cases h : n.val + 1 < N
    · rw [rectangle_array_rotate_next n h i]
      rfl
    · have hlast : n.val + 1 = N := by have := n.isLt; omega
      rw [rectangle_array_rotate_terminal n hlast i]
      exact Fin.ext hlast.symm

open Classical in
private theorem array_matrix_zero_of_block_ne {N : ℕ} (g : ℤ → Fin N → ℝ)
    (A : ParticleArray N) (i j : RectangleArrayIndex N) (h : rowBlock i ≠ colBlock j) :
    rectangleArrayMatrix g A i j = 0 := by
  rcases i with i | ⟨n, i⟩ <;> rcases j with j | ⟨m, j⟩
  · rfl
  · have hm : i ≠ m := fun e => h (congrArg Fin.castSucc e)
    simp [rectangleArrayMatrix, hm]
  · have hN : n.val + 1 ≠ N := fun e => h (Fin.ext e)
    simp [rectangleArrayMatrix, hN]
  · have hnm : n.val + 1 ≠ m.val := fun e => h (Fin.ext e)
    simp [rectangleArrayMatrix, hnm]

open Classical in
private noncomputable def linkMatrix {N : ℕ} (g : ℤ → Fin N → ℝ) (A : ParticleArray N) :
    Matrix (RectangleArrayIndex N) (RectangleArrayIndex N) ℝ :=
  let σ := rectangleArrayRotate N
  Matrix.diagonal (rectangleArraySign ∘ σ.symm) * (rectangleArrayMatrix g A).submatrix σ.symm id

open Classical in
private theorem link_matrix_at_rotate {N : ℕ} (g : ℤ → Fin N → ℝ)
    (A : ParticleArray N) (i j : RectangleArrayIndex N) :
    linkMatrix g A (rectangleArrayRotate N i) j =
      rectangleArraySign i * rectangleArrayMatrix g A i j := by
  simp [linkMatrix, Matrix.diagonal_mul]

open Classical in
private theorem link_matrix_block_triangular {N : ℕ} (g : ℤ → Fin N → ℝ)
    (A : ParticleArray N) : (linkMatrix g A).BlockTriangular colBlock := by
  intro i j h
  obtain ⟨k, rfl⟩ := (rectangleArrayRotate N).surjective i
  rw [link_matrix_at_rotate]
  rw [colBlock_rotate] at h
  rw [array_matrix_zero_of_block_ne g A k j (ne_of_gt h), mul_zero]

open Classical in
private noncomputable def linkColEquiv {N : ℕ} (n : Fin N) :
    Fin (n.val + 1) ≃ {i : RectangleArrayIndex N // colBlock i = n.castSucc} :=
  Equiv.ofBijective (fun i => ⟨.inr ⟨n, i⟩, rfl⟩) (by
    constructor
    · intro i j e
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val e))).2
    · rintro ⟨i | ⟨k, i⟩, h⟩
      · have hb := congrArg Fin.val h
        change N = n.val at hb
        exact (n.isLt.ne hb.symm).elim
      · have hk : k = n := Fin.castSucc_inj.mp h
        subst k
        exact ⟨i, rfl⟩)

open Classical in
private noncomputable def terminalColEquiv (N : ℕ) :
    Fin N ≃ {i : RectangleArrayIndex N // colBlock i = Fin.last N} :=
  Equiv.ofBijective (fun i => ⟨.inl i, rfl⟩) (by
    constructor
    · intro i j e
      exact Sum.inl.inj (congrArg Subtype.val e)
    · rintro ⟨i | ⟨n, i⟩, h⟩
      · exact ⟨i, rfl⟩
      · have hb := congrArg Fin.val h
        change n.val = N at hb
        exact (n.isLt.ne hb).elim)

open Classical in
/-- The real parents of a level are indexed by the level number. -/
private def parents {N : ℕ} (A : ParticleArray N) (n : Fin N) (i : Fin n.val) : ℤ :=
  have hi := i.isLt
  have hn := n.isLt
  A ⟨n.val - 1, by omega⟩ ⟨i.val, by change i.val < n.val - 1 + 1; omega⟩

open Classical in
private theorem link_matrix_link_det {N : ℕ} (g : ℤ → Fin N → ℝ) (A : ParticleArray N)
    (n : Fin N) :
    ((linkMatrix g A).toSquareBlock colBlock n.castSucc).det =
      (arrayLink (parents A n) (A n)).det := by
  rw [← Matrix.det_submatrix_equiv_self (linkColEquiv n)]
  refine congrArg Matrix.det ?_
  ext i j
  change linkMatrix g A (.inr ⟨n, i⟩) (.inr ⟨n, j⟩) = _
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [← rectangle_array_rotate_source n, link_matrix_at_rotate, rectangle_array_sign_source,
      one_mul, arrayLink_apply_last]
    simp [rectangleArrayMatrix]
  · let m : Fin N := ⟨n.val - 1, by have := n.isLt; omega⟩
    have hm : m.val + 1 = n.val := by
      have := k.isLt
      dsimp [m]
      omega
    let l : Fin (m.val + 1) := Fin.cast hm.symm k
    have hnext : m.val + 1 < N := hm ▸ n.isLt
    have he : rectangleArrayRotate N (.inr ⟨m, l⟩) = .inr ⟨n, k.castSucc⟩ := by
      rw [rectangle_array_rotate_next m hnext l]
      have hmn : (⟨m.val + 1, hnext⟩ : Fin N) = n := Fin.ext hm
      exact congrArg Sum.inr (Sigma.ext hmn
        ((Fin.heq_ext_iff (congrArg (fun x : Fin N => x.val + 1) hmn)).mpr rfl))
    rw [← he, link_matrix_at_rotate, rectangle_array_sign_real, arrayLink_apply_castSucc]
    have hp : A m l = parents A n k := rfl
    by_cases hlt : A n j < parents A n k <;> simp [rectangleArrayMatrix, hm, hp, n.isLt.ne, hlt]

open Classical in
private theorem link_matrix_terminal_det {N : ℕ} (g : ℤ → Fin N → ℝ) (A : ParticleArray N) :
    ((linkMatrix g A).toSquareBlock colBlock (Fin.last N)).det = arrayTerminalWeight g A := by
  rw [arrayTerminalWeight, ← Matrix.det_submatrix_equiv_self (terminalColEquiv N)]
  refine congrArg Matrix.det ?_
  ext i j
  change linkMatrix g A (.inl i) (.inl j) = g (arrayTop A i) j
  let n : Fin N := ⟨N - 1, by have := i.isLt; omega⟩
  have hn : n.val + 1 = N := by have := i.isLt; dsimp [n]; omega
  let k : Fin (n.val + 1) := Fin.cast hn.symm i
  have he : rectangleArrayRotate N (.inr ⟨n, k⟩) = .inl i := by
    rw [rectangle_array_rotate_terminal n hn k]
    exact congrArg Sum.inl (Fin.ext rfl)
  rw [← he, link_matrix_at_rotate, rectangle_array_sign_real, ite_eq_left hn, one_mul]
  change (if n.val + 1 = N then g (A n k) j else 0) = g (arrayTop A i) j
  rw [ite_eq_left hn]
  rfl

open Classical in
private theorem all_links_iff_interlaces {N : ℕ} (A : ParticleArray N) :
    (∀ n (i : Fin n.val), A n i.castSucc < parents A n i ∧ parents A n i ≤ A n i.succ) ↔
      arrayInterlaces A := by
  constructor
  · intro h
    exact ⟨fun n hn i => (h ⟨n.val + 1, hn⟩ i).2, fun n hn i => (h ⟨n.val + 1, hn⟩ i).1⟩
  · intro h n i
    rcases n with ⟨_ | k, hk⟩
    · exact Fin.elim0 i
    · exact ⟨h.2 ⟨k, by omega⟩ hk i, h.1 ⟨k, by omega⟩ hk i⟩

open Classical in
private theorem rectangle_link_product {N : ℕ} (A : ParticleArray N)
    (hA : ∀ n, StrictMono (A n)) :
    (∏ n : Fin N, (arrayLink (parents A n) (A n)).det) = if arrayInterlaces A then 1 else 0 := by
  classical
  have hparent (n : Fin N) : StrictMono (parents A n) := by
    intro i j hij
    exact hA ⟨n.val - 1, by have := n.isLt; omega⟩ hij
  simp_rw [arrayLink_det _ _ (hparent _) (hA _)]
  by_cases hinter : arrayInterlaces A
  · rw [ite_eq_left hinter]
    have h := (all_links_iff_interlaces A).mpr hinter
    simp only [ite_eq_left (h _), Finset.prod_const_one]
  · rw [ite_eq_right hinter]
    obtain ⟨n, hn⟩ := not_forall.mp (mt (all_links_iff_interlaces A).mp hinter)
    exact Finset.prod_eq_zero (Finset.mem_univ n) (ite_eq_right hn)

open Classical in
/-- The signed forced minor of an increasing array is its terminal weight times the
interlacing indicator and the common sign. -/
theorem rectangle_forcedMinor_sorted {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (A : RectangleSortedArray N L U) :
    forcedMinor (rectangleL g) (rectangleSortedArrayEquiv N L U A).val =
      (-1 : ℝ) ^ N * (if arrayInterlaces A.val then arrayTerminalWeight g A.val else 0) := by
  classical
  rw [← rectangle_array_matrix_det, rectangle_det_mul_signed_perm
    (rectangleArrayMatrix g A.val) (rectangleArrayRotate N) rectangleArraySign
    (fun i => rectangle_chain_sign_mul_self ((rectangleArrayChainEquiv N i).snd)),
    rectangle_array_rotate_det]
  change (-1 : ℝ) ^ N * (linkMatrix g A.val).det = _
  congr 1
  rw [(link_matrix_block_triangular g A.val).det_fintype, Fin.prod_univ_castSucc,
    link_matrix_terminal_det]
  simp_rw [link_matrix_link_det]
  rw [rectangle_link_product A.val A.property.2]
  split <;> simp

end KPZDirectedLandscape.TASEP
