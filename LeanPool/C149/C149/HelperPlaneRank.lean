/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.HelperPlaneWhitening
public import LeanPool.C149.C149.ProjectionPlaneNormalForm
public import LeanPool.C149.RankCountEnvelope

/-!
# Ranks of the helper planes

The paired normal form determines the ranks, trace counts, and normalized
helper mass of its two-dimensional invariant planes.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.HelperPlaneRank
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.HelperPlaneWhitening C003B.BlockGap

variable {N : ℕ} {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}

/-- The block unitary formed by the high- and low-band rotations. -/
def pairedUnitary (d : PairedNormalForm P) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks (d.high : Matrix (Fin N) (Fin N) ℂ) 0 0 d.low

theorem pairedUnitary_mem (d : PairedNormalForm P) :
    pairedUnitary d ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ :=
  C149.ProjectionPlaneNormalForm.block_unitary d.high d.low

theorem pairedUnitary_mul_star (d : PairedNormalForm P) :
    pairedUnitary d * (pairedUnitary d)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (pairedUnitary_mem d)

theorem pairedUnitary_star_mul (d : PairedNormalForm P) :
    (pairedUnitary d)ᴴ * pairedUnitary d = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (pairedUnitary_mem d)

/-- Natural plane P-rank, derived from the actual paired normal form. -/
def degree (d : PairedNormalForm P) (i : Fin N) : ℕ :=
  if d.h i + d.l i = 0 then 0 else if d.h i + d.l i = 2 then 2 else 1

theorem degree_le_two (d : PairedNormalForm P) (i : Fin N) : degree d i ≤ 2 := by
  unfold degree
  split_ifs <;> omega

theorem degree_trace (d : PairedNormalForm P) (i : Fin N) :
    d.h i + d.l i = (degree d i : ℝ) := by
  rcases d.paired_or_singleton i with ha | ⟨hr, hh, hl⟩
  · have hs : d.h i + d.l i = 1 := by linarith [ha.2.2]
    simp [degree, hs]
  · rcases hh with hh | hh <;> rcases hl with hl | hl <;> norm_num [degree, hh, hl]

/-- The number of invariant planes with rank label `j`. -/
def count (d : PairedNormalForm P) (j : ℕ) : ℕ :=
  ∑ i : Fin N, if degree d i = j then 1 else 0

theorem actual_plane_count (d : PairedNormalForm P) :
    count d 0 + count d 1 + count d 2 = N := by
  unfold count
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have he : ∀ i : Fin N,
      (if degree d i = 0 then 1 else 0) + (if degree d i = 1 then 1 else 0) +
        (if degree d i = 2 then 1 else 0) = 1 := by
    intro i
    have h := degree_le_two d i
    interval_cases hd : degree d i <;> norm_num
  simp_rw [he]
  simp

theorem degree_sum_count (d : PairedNormalForm P) :
    (∑ i : Fin N, degree d i) = count d 1 + 2 * count d 2 := by
  unfold count
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := degree_le_two d i
  interval_cases hd : degree d i <;> norm_num

theorem normal_trace (d : PairedNormalForm P) :
    rTr P = ∑ i : Fin N, (degree d i : ℝ) := by
  have hnorm := d.conjugation
  change (pairedUnitary d)ᴴ * P * pairedUnitary d = _ at hnorm
  have htr : rTr ((pairedUnitary d)ᴴ * P * pairedUnitary d) = rTr P := by
    calc
      _ = rTr (pairedUnitary d * ((pairedUnitary d)ᴴ * P)) :=
          rTr_mul_comm _ _
      _ = rTr P := by rw [← Matrix.mul_assoc, pairedUnitary_mul_star d, Matrix.one_mul]
  rw [← htr, hnorm]
  rw [rTr_fromBlocks]
  simp only [rTr, Matrix.trace_diagonal]
  change Complex.reCLM (∑ i, (d.h i : ℂ)) + Complex.reCLM (∑ i, (d.l i : ℂ)) = _
  rw [map_sum, map_sum]
  simp only [Complex.reCLM_apply, Complex.ofReal_re]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact degree_trace d i

/-- Counts and matrix rank are consequences of the normal form. -/
theorem actual_rank_count (d : PairedNormalForm P) (hP : P * P = P) :
    count d 1 + 2 * count d 2 = P.rank := by
  have ht := normal_trace d
  rw [idempotent_trace_rank P hP] at ht
  have hn : P.rank = ∑ i : Fin N, degree d i := by exact_mod_cast ht
  rw [hn, degree_sum_count]

theorem actual_frame_rank_count {J : Type*} [Fintype J] [DecidableEq J]
    (N : ℕ) (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W)) :
    count d 0 + count d 1 + count d 2 = N ∧ count d 1 + 2 * count d 2 = W.rank := by
  refine ⟨actual_plane_count d, ?_⟩
  have ht := normal_trace d
  rw [whitenedProjection_trace_rank _ W (repeatedHelper_posDef N hN p q hp hq) hW] at ht
  have hn : W.rank = ∑ i : Fin N, degree d i := by exact_mod_cast ht
  rw [hn, degree_sum_count]

/-- The literal high + low coordinate plane before the within-band rotations. -/
def coordinatePlane (i : Fin N) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks (diagonal (fun j => if j = i then 1 else 0)) 0 0
    (diagonal (fun j => if j = i then 1 else 0))

/-- The actual N invariant planes in the physical eigenbasis. -/
def planeProjection (d : PairedNormalForm P) (i : Fin N) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  pairedUnitary d * coordinatePlane i * (pairedUnitary d)ᴴ

theorem coordinatePlane_diagonal (i : Fin N) :
    coordinatePlane i = diagonal (Sum.elim (fun j => if j = i then (1 : ℂ) else 0)
      (fun j => if j = i then (1 : ℂ) else 0)) := by
  ext j k
  cases j <;> cases k <;> simp [coordinatePlane, Matrix.diagonal_apply]

theorem coordinatePlane_hermitian (i : Fin N) : (coordinatePlane i).IsHermitian := by
  rw [coordinatePlane_diagonal]
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro j
  cases j <;> dsimp <;> split_ifs <;> simp

theorem coordinatePlane_idempotent (i : Fin N) :
    coordinatePlane i * coordinatePlane i = coordinatePlane i := by
  simp only [coordinatePlane_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  cases j <;> simp

theorem coordinatePlane_sum : (∑ i : Fin N, coordinatePlane i) = 1 := by
  ext j k
  cases j <;> cases k <;> simp [coordinatePlane, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.sum_apply]

theorem coordinatePlane_orthogonal (i j : Fin N) (hij : i ≠ j) :
    coordinatePlane i * coordinatePlane j = 0 := by
  simp only [coordinatePlane_diagonal, Matrix.diagonal_mul_diagonal]
  ext a b
  cases a <;> cases b <;> simp [Matrix.diagonal_apply] <;> aesop

theorem planeProjection_hermitian (d : PairedNormalForm P) (i : Fin N) :
    (planeProjection d i).IsHermitian := by
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (coordinatePlane_hermitian i)

theorem planeProjection_idempotent (d : PairedNormalForm P) (i : Fin N) :
    planeProjection d i * planeProjection d i = planeProjection d i := by
  have hU := pairedUnitary_star_mul d
  unfold planeProjection
  calc
    _ = pairedUnitary d * (coordinatePlane i * ((pairedUnitary d)ᴴ * pairedUnitary d)*
        coordinatePlane i) * (pairedUnitary d)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, coordinatePlane_idempotent]

theorem planeProjection_sum (d : PairedNormalForm P) :
    (∑ i : Fin N, planeProjection d i) = 1 := by
  simp only [planeProjection, ← Matrix.sum_mul, ← Matrix.mul_sum,
    coordinatePlane_sum, Matrix.mul_one, pairedUnitary_mul_star]

theorem planeProjection_orthogonal (d : PairedNormalForm P) (i j : Fin N) (hij : i ≠ j) :
    planeProjection d i * planeProjection d j = 0 := by
  unfold planeProjection
  calc
    _ = pairedUnitary d * (coordinatePlane i * ((pairedUnitary d)ᴴ * pairedUnitary d)*
        coordinatePlane j) * (pairedUnitary d)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [pairedUnitary_star_mul, Matrix.mul_one,
        coordinatePlane_orthogonal i j hij, Matrix.mul_zero, Matrix.zero_mul]

theorem normal_commutes_coordinatePlane (d : PairedNormalForm P) (i : Fin N) :
    ((pairedUnitary d)ᴴ * P * pairedUnitary d) * coordinatePlane i=
      coordinatePlane i * ((pairedUnitary d)ᴴ * P * pairedUnitary d) := by
  rw [show (pairedUnitary d)ᴴ * P * pairedUnitary d = _ from d.conjugation]
  simp only [coordinatePlane, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  congr 1 <;> congr 1 <;> funext j <;> ring

theorem P_commutes_planeProjection (d : PairedNormalForm P) (i : Fin N) :
    P * planeProjection d i = planeProjection d i * P := by
  have h := normal_commutes_coordinatePlane d i
  have hh := congrArg (fun A => pairedUnitary d * A * (pairedUnitary d)ᴴ) h
  simp only [← Matrix.mul_assoc, pairedUnitary_mul_star, Matrix.one_mul] at hh
  simpa only [planeProjection, Matrix.mul_assoc, pairedUnitary_mul_star, Matrix.mul_one] using hh

/-- The constructed planes really have dimension two. -/
theorem planeProjection_trace (d : PairedNormalForm P) (i : Fin N) :
    rTr (planeProjection d i) = 2 := by
  calc
    _ = rTr ((pairedUnitary d)ᴴ * (pairedUnitary d * coordinatePlane i)) :=
          rTr_mul_comm _ _
    _ = rTr (coordinatePlane i) := by
      rw [← Matrix.mul_assoc, pairedUnitary_star_mul, Matrix.one_mul]
    _ = 2 := by norm_num [coordinatePlane, rTr_fromBlocks, rTr, Matrix.trace_diagonal]

theorem planeProjection_rank (d : PairedNormalForm P) (i : Fin N) :
    (planeProjection d i).rank = 2 := by
  have h := planeProjection_trace d i
  rw [idempotent_trace_rank _ (planeProjection_idempotent d i)] at h
  exact_mod_cast h

theorem plane_P_trace (d : PairedNormalForm P) (i : Fin N) :
    rTr (P * planeProjection d i) = (degree d i : ℝ) := by
  calc
    _ = rTr (((pairedUnitary d)ᴴ * P * pairedUnitary d) * coordinatePlane i) := by
      calc
        _ = rTr ((P * pairedUnitary d * coordinatePlane i) * (pairedUnitary d)ᴴ) := by
          simp only [planeProjection, Matrix.mul_assoc]
        _ = rTr ((pairedUnitary d)ᴴ * (P * pairedUnitary d * coordinatePlane i)) :=
          rTr_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = d.h i + d.l i := by
      rw [show (pairedUnitary d)ᴴ * P * pairedUnitary d = _ from d.conjugation]
      simp only [coordinatePlane, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        add_zero, zero_add, Matrix.diagonal_mul_diagonal, rTr_fromBlocks]
      simp [rTr, Matrix.trace_diagonal]
    _ = _ := degree_trace d i

/-- The labels 0 / 1 / 2 are the actual ranks on the actual constructed planes. -/
theorem actual_plane_P_rank (d : PairedNormalForm P) (hP : P * P = P) (i : Fin N) :
    (P * planeProjection d i).rank = degree d i := by
  have hproj : (P * planeProjection d i) * (P * planeProjection d i) = P * planeProjection d i := by
    calc
      _ = P * (planeProjection d i * P) * planeProjection d i := by simp only [Matrix.mul_assoc]
      _ = P * (P * planeProjection d i) * planeProjection d i := by rw [P_commutes_planeProjection]
      _ = (P * P) * (planeProjection d i * planeProjection d i) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, planeProjection_idempotent]
  have h := plane_P_trace d i
  rw [idempotent_trace_rank _ hproj] at h
  exact_mod_cast h

theorem helper_blocks (N : ℕ) (p q : ℝ) :
    repeatedHelper N p q = fromBlocks ((p / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) 0 0
      ((q / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [repeatedHelper, Matrix.diagonal_apply, Matrix.one_apply]

theorem helper_conjugation (d : PairedNormalForm P) (p q : ℝ) :
    (pairedUnitary d)ᴴ * repeatedHelper N p q * pairedUnitary d = repeatedHelper N p q := by
  simp only [pairedUnitary, helper_blocks, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Unitary.coe_star_mul_self]
  simp

theorem coordinatePlane_mass (N : ℕ) (p q : ℝ) (i : Fin N) :
    rTr (repeatedHelper N p q * coordinatePlane i) = p / (N : ℝ) + q / (N : ℝ) := by
  rw [helper_blocks]
  simp [coordinatePlane, Matrix.trace, rTr, Fintype.sum_sum_type, Complex.real_smul]

/-- Each constructed plane has the physical tau-mass exactly 1 / N. The
normalization p + q = 1 is a real premise, separate from the quadratic identity. -/
theorem actual_plane_mass (d : PairedNormalForm P) (p q : ℝ)
    (hpq : p + q = 1) (i : Fin N) :
    rTr (repeatedHelper N p q * planeProjection d i) = 1 / (N : ℝ) := by
  calc
    _ = rTr ((pairedUnitary d)ᴴ * repeatedHelper N p q * pairedUnitary d *
          coordinatePlane i) := by
      calc
        _ = rTr ((repeatedHelper N p q * pairedUnitary d * coordinatePlane i) *
              (pairedUnitary d)ᴴ) := by
          simp only [planeProjection, Matrix.mul_assoc]
        _ = rTr ((pairedUnitary d)ᴴ *
              (repeatedHelper N p q * pairedUnitary d * coordinatePlane i)) :=
          rTr_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = p / (N : ℝ) + q / (N : ℝ) := by rw [helper_conjugation, coordinatePlane_mass]
    _ = 1 / (N : ℝ) := by rw [← add_div, hpq]

/-- Existence of actual physical planes, with the true rank counts and
normalized tau mass. No count / rank premise is assumed. -/
theorem repeatedHelper_plane_rank_decomposition {J : Type*} [Fintype J] [DecidableEq J]
    (N : ℕ) (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1) :
    ∃ d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W),
      count d 0 + count d 1 + count d 2 = N ∧ count d 1 + 2 * count d 2 = W.rank ∧
      ∀ i, rTr (repeatedHelper N p q * planeProjection d i) = 1 / (N : ℝ) := by
  have ht := repeatedHelper_posDef N hN p q hp hq
  obtain ⟨d⟩ := C149.ProjectionPlaneNormalForm.actual_two_projection_decomposition N
    (whitenedProjection (repeatedHelper N p q) W)
    (whitenedProjection_orthogonal _ W ht hW).1 (whitenedProjection_orthogonal _ W ht hW).2
  obtain ⟨hc,hr⟩ := actual_frame_rank_count N hN p q hp hq W hW d
  exact ⟨d,hc,hr,actual_plane_mass d p q hpq⟩

end C149.HelperPlaneRank
