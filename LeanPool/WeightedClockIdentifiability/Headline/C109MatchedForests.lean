/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedIncidence
import Mathlib.LinearAlgebra.Matrix.Block

/-! Determinant factors of the four matched forests in C109 v0.4 Equation (16).
The Green matrix is arbitrary on the retained vertices, so an exterior may
affect it without changing the controlled row and column factors. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109MatchedForests

open C109CycleReduction C109IsolatedIncidence

/-- First spoke followed by the full complementary path. -/
def forestA (n : ℕ) : Vertex n → Control n := Fin.cons a path

/-- Full complementary path followed by the second spoke. A common permutation
of row and column ordering does not change the principal minor. -/
def forestB (n : ℕ) : Vertex n → Control n := Fin.snoc path b

/-- Matrix product readback for a principal minor with all retained vertices
between its selected rate rows and incidence columns. -/
theorem full_path_minor_factor {n : ℕ} (D : Matrix (Control n) (Vertex n) ℝ)
    (T : Matrix (Vertex n) (Vertex n) ℝ) (e : Vertex n → Control n) :
    ((D * T * incidence n).submatrix e e).det =
      (D.submatrix e id).det * T.det * ((incidence n).submatrix id e).det := by
  have hh : (D * T * incidence n).submatrix e e =
      D.submatrix e id * T * (incidence n).submatrix id e := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hh, Matrix.det_mul, Matrix.det_mul]

private theorem hidden_zero_ne_last (n : ℕ) : (0 : Vertex n) ≠ Fin.last (n + 2) := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_last] at hval
  omega

private theorem incidenceA_det (n : ℕ) : ((incidence n).submatrix id (forestA n)).det = 1 := by
  have hu : ((incidence n).submatrix id (forestA n)).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    cases j using Fin.cases with
    | zero =>
      have hne : (0 : Vertex n) ≠ i := ne_of_lt hij
      simp [Matrix.submatrix_apply, forestA, incidence, δ, hne]
    | succ j =>
      have hh : j.succ ≠ i := ne_of_lt hij
      have ht : j.castSucc ≠ i := ne_of_lt (lt_trans Fin.castSucc_lt_succ hij)
      simp [Matrix.submatrix_apply, forestA, incidence, δ, hh, ht]
  rw [Matrix.det_of_isUpperTriangular hu]
  have hdiag : ∀ i : Vertex n, (incidence n).submatrix id (forestA n) i i = 1 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [Matrix.submatrix_apply, forestA, incidence, δ]
    | succ i =>
      simp [Matrix.submatrix_apply, forestA, incidence, δ,
        show i.castSucc ≠ i.succ from ne_of_lt Fin.castSucc_lt_succ]
  calc
    _ = ∏ _ : Vertex n, (1 : ℝ) := Finset.prod_congr rfl (fun i _ ↦ hdiag i)
    _ = 1 := by simp

private theorem incidenceB_det (n : ℕ) :
    ((incidence n).submatrix id (forestB n)).det = ∏ _ : Path n, (-1 : ℝ) := by
  have hl : ((incidence n).submatrix id (forestB n)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    cases j using Fin.lastCases with
    | last =>
      have hh : Fin.last (n + 2) ≠ i := ne_of_gt hij
      simp [Matrix.submatrix_apply, forestB, incidence, δ, hh]
    | cast j =>
      have ht : j.castSucc ≠ i := ne_of_gt hij
      have hh : j.succ ≠ i := ne_of_gt (lt_trans hij Fin.castSucc_lt_succ)
      simp [Matrix.submatrix_apply, forestB, incidence, δ, ht, hh]
  rw [Matrix.det_of_isLowerTriangular _ hl, Fin.prod_univ_castSucc]
  have ht (i : Path n) : (incidence n).submatrix id (forestB n) i.castSucc i.castSucc = -1 := by
    simp [Matrix.submatrix_apply, forestB, incidence, δ,
      show i.succ ≠ i.castSucc from ne_of_gt Fin.castSucc_lt_succ]
  simp only [ht]
  simp [Matrix.submatrix_apply, forestB, incidence, δ]

private theorem ratesA_det {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ) :
    ((controlledRows sA sB fC rC f r).submatrix (forestA n) id).det = sA * ∏ i, r i := by
  have hl : ((controlledRows sA sB fC rC f r).submatrix (forestA n) id).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    cases i using Fin.cases with
    | zero =>
      have hn : (0 : Vertex n) ≠ j := ne_of_lt hij
      simp [Matrix.submatrix_apply, forestA, controlledRows, δ, hn]
    | succ i =>
      have hh : i.succ ≠ j := ne_of_lt hij
      have ht : i.castSucc ≠ j := ne_of_lt (lt_trans Fin.castSucc_lt_succ hij)
      simp [Matrix.submatrix_apply, forestA, controlledRows, δ, hh, ht]
  rw [Matrix.det_of_isLowerTriangular _ hl, Fin.prod_univ_succ]
  have ht (i : Path n) :
      (controlledRows sA sB fC rC f r).submatrix (forestA n) id i.succ i.succ = r i := by
    simp [Matrix.submatrix_apply, forestA, controlledRows, δ,
      show i.castSucc ≠ i.succ from ne_of_lt Fin.castSucc_lt_succ]
  simp only [ht]
  simp [Matrix.submatrix_apply, forestA, controlledRows, δ]

private theorem ratesB_det {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ) :
    ((controlledRows sA sB fC rC f r).submatrix (forestB n) id).det =
      (∏ i, -f i) * sB := by
  have hu : ((controlledRows sA sB fC rC f r).submatrix (forestB n) id).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    cases i using Fin.lastCases with
    | last =>
      have hn : Fin.last (n + 2) ≠ j := ne_of_gt hij
      simp [Matrix.submatrix_apply, forestB, controlledRows, δ, hn]
    | cast i =>
      have ht : i.castSucc ≠ j := ne_of_gt hij
      have hh : i.succ ≠ j := ne_of_gt (lt_trans hij Fin.castSucc_lt_succ)
      simp [Matrix.submatrix_apply, forestB, controlledRows, δ, ht, hh]
  rw [Matrix.det_of_isUpperTriangular hu, Fin.prod_univ_castSucc]
  have ht (i : Path n) :
      (controlledRows sA sB fC rC f r).submatrix (forestB n) id i.castSucc i.castSucc =
      -f i := by
    simp [Matrix.submatrix_apply, forestB, controlledRows, δ,
      show i.succ ≠ i.castSucc from ne_of_gt Fin.castSucc_lt_succ]
  simp only [ht]
  simp [Matrix.submatrix_apply, forestB, controlledRows, δ]

/-- The full-path forest with spoke `a` selects the reverse path rates in the
printed cycle orientation. This identity allows any retained Green matrix. -/
theorem beta_path_a {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ)
    (T : Matrix (Vertex n) (Vertex n) ℝ) :
    (((controlledRows sA sB fC rC f r) * T * incidence n).submatrix
      (forestA n) (forestA n)).det = sA * (∏ i, r i) * T.det := by
  rw [full_path_minor_factor, ratesA_det, incidenceA_det, mul_one]

/-- The full-path forest with spoke `b` selects the forward path rates. -/
theorem beta_path_b {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ)
    (T : Matrix (Vertex n) (Vertex n) ℝ) :
    (((controlledRows sA sB fC rC f r) * T * incidence n).submatrix
      (forestB n) (forestB n)).det = sB * (∏ i, f i) * T.det := by
  rw [full_path_minor_factor, ratesB_det, incidenceB_det]
  have hs : (∏ i, -f i) * (∏ _ : Path n, (-1 : ℝ)) = ∏ i, f i := by
    rw [← Finset.prod_mul_distrib]
    simp
  calc
    _ = ((∏ i, -f i) * (∏ _ : Path n, (-1 : ℝ))) * sB * T.det := by ring
    _ = _ := by rw [hs]; ring

/-- The two-vertex Green submatrix shared by the anchor pair forests. -/
def greenPorts {n : ℕ} (T : Matrix (Vertex n) (Vertex n) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T.submatrix ![0, Fin.last (n + 2)] ![0, Fin.last (n + 2)]

/-- The three selected two-edge principal minors factor through the same
two-port Green determinant. -/
theorem anchor_pairs {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ)
    (T : Matrix (Vertex n) (Vertex n) ℝ) :
    let B := controlledRows sA sB fC rC f r * T * incidence n
    (B.submatrix ![a, b] ![a, b]).det = sA * sB * (greenPorts T).det ∧
    (B.submatrix ![a, c] ![a, c]).det = sA * rC * (greenPorts T).det ∧
    (B.submatrix ![b, c] ![b, c]).det = sB * fC * (greenPorts T).det := by
  let K := T * incidence n
  let l := Fin.last (n + 2)
  let D := controlledRows sA sB fC rC f r
  have ha (i : Vertex n) : K i a = T i 0 := by
    simp [K, Matrix.mul_apply, incidence, δ, mul_ite]
  have hb (i : Vertex n) : K i b = T i l := by
    simp [K, l, Matrix.mul_apply, incidence, δ, mul_ite]
  have hc (i : Vertex n) : K i c = T i l - T i 0 := by
    simp [K, l, Matrix.mul_apply, incidence, δ, mul_sub, mul_ite, Finset.sum_sub_distrib]
  have hDa (e : Control n) : (D * K) a e = sA * K 0 e := by
    simp [D, Matrix.mul_apply, controlledRows, δ, ite_mul]
  have hDb (e : Control n) : (D * K) b e = sB * K l e := by
    simp [D, l, Matrix.mul_apply, controlledRows, δ, ite_mul]
  have hDc (e : Control n) : (D * K) c e = -fC * K 0 e + rC * K l e := by
    simp [D, l, Matrix.mul_apply, controlledRows, δ, add_mul, ite_mul,
      Finset.sum_add_distrib]
  change ((D * T * incidence n).submatrix ![a, b] ![a, b]).det = _ ∧
    ((D * T * incidence n).submatrix ![a, c] ![a, c]).det = _ ∧
    ((D * T * incidence n).submatrix ![b, c] ![b, c]).det = _
  rw [Matrix.mul_assoc]
  change ((D * K).submatrix ![a, b] ![a, b]).det = _ ∧
    ((D * K).submatrix ![a, c] ![a, c]).det = _ ∧
    ((D * K).submatrix ![b, c] ![b, c]).det = _
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, greenPorts, hDa, hDb, hDc, ha, hb, hc, l] <;> ring

/-- Equation (16) determines the original directed product of rate ratios.
The same proof permits any nonzero port and full Green determinants, including
those from an exterior of a different dimension. -/
theorem matched_forest_original_ratio {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ)
    (T : Matrix (Vertex n) (Vertex n) ℝ)
    (hA : sA ≠ 0) (hB : sB ≠ 0) (hC : rC ≠ 0) (hf : ∀ i, f i ≠ 0)
    (hP : (greenPorts T).det ≠ 0) (hT : T.det ≠ 0) :
    let B := controlledRows sA sB fC rC f r * T * incidence n
    ((B.submatrix ![b, c] ![b, c]).det * (B.submatrix (forestA n) (forestA n)).det) /
      ((B.submatrix ![a, c] ![a, c]).det * (B.submatrix (forestB n) (forestB n)).det) =
        fC * (∏ i, r i) / (rC * ∏ i, f i) := by
  have hmul : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hf i)
  have hp := anchor_pairs sA sB fC rC f r T
  dsimp only at hp ⊢
  rw [hp.2.2, hp.2.1, beta_path_a, beta_path_b]
  field_simp [hA, hB, hC, hP, hT, hmul]

end C109MatchedForests

end
