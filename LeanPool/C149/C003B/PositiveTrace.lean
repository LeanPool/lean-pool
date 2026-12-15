/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Tactic

/-!
# Variational bounds for the positive part of a matrix
-/

@[expose] public section

noncomputable section
open scoped MatrixOrder ComplexOrder
open Matrix

namespace C003B.PositiveTrace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real part of the complex matrix trace. -/
def rTr (A : Matrix n n ℂ) : ℝ := (Matrix.trace A).re
/-- Positive trace is the trace of the genuine CFC positive part. Statements below
    explicitly require Hermiticity whenever the positive part is used variationally. -/
def posTr (A : Matrix n n ℂ) : ℝ := rTr A⁺
/-- Loewner effect, using PSD order rather than entrywise order. -/
def IsEffect (P : Matrix n n ℂ) : Prop := 0 ≤ P ∧ P ≤ 1

omit [DecidableEq n] in
lemma rTr_add (A B : Matrix n n ℂ) : rTr (A+B) = rTr A + rTr B := by
  simp [rTr, Matrix.trace_add]
omit [DecidableEq n] in
lemma rTr_sub (A B : Matrix n n ℂ) : rTr (A-B) = rTr A - rTr B := by
  simp [rTr, Matrix.trace_sub]
omit [DecidableEq n] in
lemma rTr_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ rTr A := by
  exact (Complex.nonneg_iff.mp hA.trace_nonneg).1

omit [DecidableEq n] in
lemma trace_mul_nonneg {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ rTr (A*B) := by
  classical
  let S := CFC.sqrt B
  have hS : S.IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hsq : S*S = B := by simpa [S, pow_two] using CFC.sq_sqrt B
  have hpos := hA.mul_mul_conjTranspose_same S
  have ht : Matrix.trace (S*A*Sᴴ) = Matrix.trace (A*B) := by
    rw [hS.eq, Matrix.trace_mul_cycle, hsq, Matrix.trace_mul_comm]
  simpa only [rTr, ht] using rTr_nonneg hpos

lemma effect_trace_nonneg {P A : Matrix n n ℂ}
    (hP : IsEffect P) (hA : A.PosSemidef) : 0 ≤ rTr (P*A) :=
  trace_mul_nonneg hP.1.posSemidef hA

lemma effect_trace_le_trace {P A : Matrix n n ℂ}
    (hP : IsEffect P) (hA : A.PosSemidef) : rTr (P*A) ≤ rTr A := by
  have h := trace_mul_nonneg hP.2 hA
  rw [sub_mul, one_mul, rTr_sub] at h
  linarith

lemma effect_trace_le_posTr {P H : Matrix n n ℂ}
    (hP : IsEffect P) (hH : H.IsHermitian) : rTr (P*H) ≤ posTr H := by
  have hp := effect_trace_le_trace hP (CFC.posPart_nonneg H).posSemidef
  have hn := effect_trace_nonneg hP (CFC.negPart_nonneg H).posSemidef
  have hid := CFC.posPart_sub_negPart H hH
  nth_rw 1 [← hid]
  rw [mul_sub, rTr_sub]
  exact sub_le_iff_le_add.mpr (by simpa [posTr] using le_add_of_le_of_nonneg hp hn)

end C003B.PositiveTrace

namespace C003B.PositiveTrace
variable {n : Type*} [Fintype n] [DecidableEq n]
open Unitary

/-- The positive spectral projector in the actual matrix spectral basis. -/
def spectralEffect {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (diagonal fun i => if 0 < hH.eigenvalues i then 1 else 0)

lemma spectralEffect_isEffect {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsEffect (spectralEffect hH) := by
  have hd : (diagonal fun i => if 0 < hH.eigenvalues i then (1:ℂ) else 0).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ if 0 < hH.eigenvalues i then 1 else 0
    split_ifs <;> simp
  have hdc : (1 - (diagonal fun i => if 0 < hH.eigenvalues i then (1:ℂ) else 0)).PosSemidef := by
    rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ 1 - (if 0 < hH.eigenvalues i then 1 else 0)
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · apply PosSemidef.nonneg
    simpa only [spectralEffect, conjStarAlgAut_apply, star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix n n ℂ)
  · change (1 - spectralEffect hH).PosSemidef
    have hmap : 1 - spectralEffect hH = conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (1 - diagonal fun i => if 0 < hH.eigenvalues i then (1:ℂ) else 0) := by
      rw [map_sub, map_one]
      rfl
    rw [hmap]
    simpa only [conjStarAlgAut_apply, star_eq_conjTranspose] using
      hdc.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma spectralEffect_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    spectralEffect hH * H = H⁺ := by
  rw [spectralEffect, CFC.posPart_def, cfcₙ_eq_cfc, hH.cfc_eq]
  conv_lhs => arg 2; rw [hH.spectral_theorem]
  rw [IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  simp only [Function.comp_apply]
  by_cases hi : 0 < hH.eigenvalues i
  · simp [hi, _root_.posPart_def, max_eq_left hi.le]
  · simp [hi, _root_.posPart_def, max_eq_right (le_of_not_gt hi)]

/-- The effect supremum is attained by a genuine orthogonal spectral projector. -/
theorem posTr_variational {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (∀ P : Matrix n n ℂ, IsEffect P → rTr (P*H) ≤ posTr H) ∧
    ∃ P : Matrix n n ℂ, IsEffect P ∧ rTr (P*H) = posTr H := by
  refine ⟨fun P hP => effect_trace_le_posTr hP hH,
    spectralEffect hH, spectralEffect_isEffect hH, ?_⟩
  rw [spectralEffect_mul hH]
  rfl

end C003B.PositiveTrace

namespace C003B.PositiveTrace
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma rTr_real_smul (a : ℝ) (A : Matrix n n ℂ) : rTr (a • A) = a * rTr A := by
  simp [rTr, Matrix.trace_smul, Complex.real_smul]

lemma posTr_nonneg (H : Matrix n n ℂ) : 0 ≤ posTr H :=
  rTr_nonneg (CFC.posPart_nonneg H).posSemidef

lemma posTr_eq_trace_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    posTr A = rTr A := by
  unfold posTr
  rw [(CFC.posPart_eq_self A).mpr hA.nonneg]

lemma posTr_subadditive {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    posTr (H+K) ≤ posTr H + posTr K := by
  obtain ⟨P, hP, he⟩ := (posTr_variational (hH.add hK)).2
  have h1 := effect_trace_le_posTr hP hH
  have h2 := effect_trace_le_posTr hP hK
  rw [← he, mul_add, rTr_add]
  linarith

lemma posTr_mono {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hle : H ≤ K) : posTr H ≤ posTr K := by
  obtain ⟨P, hP, he⟩ := (posTr_variational hH).2
  have hp := effect_trace_nonneg hP hle
  rw [mul_sub, rTr_sub] at hp
  have hk := effect_trace_le_posTr hP hK
  rw [← he]
  linarith

lemma posTr_homogeneous (a : ℝ) (ha : 0 ≤ a) (H : Matrix n n ℂ) :
    posTr (a • H) = a * posTr H := by
  simp only [posTr, CFC.posPart_smul_of_nonneg ha, rTr_real_smul]

lemma posTr_psd_difference_le {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : posTr (A-B) ≤ rTr A := by
  obtain ⟨P, hP, he⟩ := (posTr_variational (hA.isHermitian.sub hB.isHermitian)).2
  have h1 := effect_trace_le_trace hP hA
  have h2 := effect_trace_nonneg hP hB
  rw [← he, mul_sub, rTr_sub]
  linarith

/-- Quantitative singular-safe identity regularization, without any pseudoinverse
continuity assumption. This is the exact path needed for B ↦ B+εI. -/
theorem identity_regularization_bounds {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ε : ℝ) (hε : 0 ≤ ε) :
    posTr H - (Fintype.card n : ℝ) * ε ≤ posTr (H-ε•(1 : Matrix n n ℂ)) ∧
    posTr (H-ε•(1 : Matrix n n ℂ)) ≤ posTr H := by
  have hεI : (ε • (1 : Matrix n n ℂ)).PosSemidef := PosSemidef.one.smul hε
  have hshift : (H-ε•(1 : Matrix n n ℂ)).IsHermitian := hH.sub hεI.isHermitian
  have hle : H-ε•(1 : Matrix n n ℂ) ≤ H := by
    change (H-(H-ε•(1 : Matrix n n ℂ))).PosSemidef
    simpa only [sub_sub_cancel] using hεI
  have upper := posTr_mono hshift hH hle
  have subadd := posTr_subadditive hshift hεI.isHermitian
  have heq : H-ε•(1 : Matrix n n ℂ)+ε•(1 : Matrix n n ℂ)=H := by abel
  rw [heq, posTr_eq_trace_of_posSemidef hεI, rTr_real_smul] at subadd
  have htr : rTr (1 : Matrix n n ℂ) = Fintype.card n := by simp [rTr]
  rw [htr] at subadd
  constructor <;> linarith

end C003B.PositiveTrace

namespace C003B.PositiveTrace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Singular closure is obtained from proved quantitative regularization; the
    premise quantifies over every strictly positive regularizer. -/
theorem regularized_upper_iff {H : Matrix n n ℂ} (hH : H.IsHermitian) (U : ℝ) :
    (∀ ε : ℝ, 0 < ε → posTr (H-ε•(1 : Matrix n n ℂ)) ≤ U) ↔ posTr H ≤ U := by
  constructor
  · intro h
    by_contra hnot
    have hdelta : 0 < posTr H-U := sub_pos.mpr (lt_of_not_ge hnot)
    have hn : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
    let ε : ℝ := (posTr H-U)/(2*((Fintype.card n : ℝ)+1))
    have hden : 0 < 2*((Fintype.card n : ℝ)+1) := by positivity
    have he : 0 < ε := div_pos hdelta hden
    have heq : 2*((Fintype.card n : ℝ)+1)*ε = posTr H-U := by
      dsimp [ε]
      field_simp
    have hb := (identity_regularization_bounds hH ε he.le).1
    have hu := h ε he
    nlinarith
  · intro h ε hε
    exact (identity_regularization_bounds hH ε hε.le).2.trans h

open Filter Topology in
/-- The identity-regularization path converges for any nonnegative vanishing
    family, including singular and noncommuting H. -/
theorem identity_regularization_tendsto {α : Type*} {l : Filter α}
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (ε : α → ℝ)
    (hε : ∀ a, 0 ≤ ε a) (ht : Tendsto ε l (𝓝 0)) :
    Tendsto (fun a => posTr (H-ε a•(1 : Matrix n n ℂ))) l (𝓝 (posTr H)) := by
  have hl : Tendsto (fun a => posTr H-(Fintype.card n : ℝ)*ε a) l (𝓝 (posTr H)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun a => (identity_regularization_bounds hH (ε a) (hε a)).1)
    (fun a => (identity_regularization_bounds hH (ε a) (hε a)).2)

end C003B.PositiveTrace

/- Every saved theorem is axiom-audited in the cold release. -/
