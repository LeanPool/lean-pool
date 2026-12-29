/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# CXS61-06n LEAN1: K4 known-cycle-kernel branch completeness

Edges are `(01,02,03,12,13,23)`. The first three columns of `U4` are
the identity, and each chord column is `star_j - star_i`.
All matrices and all quadratic roots are over the reals. No positivity,
projection assumption, or rational-root restriction is used.
-/

@[expose] public section

namespace CXS6106n.K4BranchCompleteness

noncomputable section

/-- The six edges of the controlled cell, with the three star edges first. -/
abbrev Edge := Fin 6
/-- The three edges incident to the sensor in the controlled cell. -/
abbrev Star := Fin 3
/-- The three edges between hidden vertices in the controlled cell. -/
abbrev Chord := Fin 3
/-- The six row factors in star-column coordinates. -/
abbrev Rows := Matrix Edge Star ℝ
/-- A square matrix indexed by the six edges of the controlled cell. -/
abbrev EdgeMatrix := Matrix Edge Edge ℝ
/-- The star-by-star block used in branch reconstruction. -/
abbrev Header := Matrix Star Star ℝ

/-- View a star edge as one of the six cell edges. -/
def star (i : Star) : Edge :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3)))⟩
/-- The first star coordinate of a chord in the displayed incidence orientation. -/
def left : Chord → Star := ![0, 0, 1]
/-- The second star coordinate of a chord in the displayed incidence orientation. -/
def right : Chord → Star := ![1, 2, 2]
/-- View a chord as one of the six cell edges. -/
def chord : Chord → Edge := ![3, 4, 5]

/-- The hidden incidence matrix with identity columns on the star edges. -/
def U4 : Matrix Star Edge ℝ :=
  !![1, 0, 0, -1, -1, 0;
     0, 1, 0, 1, 0, -1;
     0, 0, 1, 0, 1, 1]

/-- Explicit form of `C U4`, retaining all six rows of `C`. -/
def kernelMatrix (C : Rows) : EdgeMatrix := fun e =>
  ![C e 0, C e 1, C e 2, C e 1 - C e 0, C e 2 - C e 0, C e 2 - C e 1]

/-- Extract the star rows of the row factor. -/
def header (C : Rows) : Header := fun i j => C (star i) j

theorem kernelMatrix_eq_mul (C : Rows) : kernelMatrix C = C * U4 := by
  ext e f
  fin_cases f <;> simp [kernelMatrix, U4, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem kernel_star (C : Rows) (e : Edge) (i : Star) :
    kernelMatrix C e (star i) = C e i := by
  fin_cases i <;> simp [kernelMatrix, star]

theorem kernel_chord (C : Rows) (e : Edge) (q : Chord) :
    kernelMatrix C e (chord q) = C e (right q) - C e (left q) := by
  fin_cases q <;> simp [kernelMatrix, chord, left, right]

theorem star_injective : Function.Injective star := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun e : Edge => e.val) hij

theorem star_chord_ne (i : Star) (q : Chord) : star i ≠ chord q := by
  fin_cases i <;> fin_cases q <;> decide

theorem left_ne_right (q : Chord) : left q ≠ right q := by
  fin_cases q <;> decide

/-- The diagonal entries and opposite-entry products used in reconstruction. -/
structure Invariants where
  /-- The diagonal entry for each edge. -/
  diagonal : Edge → ℝ
  /-- The product of the two directed entries between a pair of edges. -/
  product : Edge → Edge → ℝ

/-- Exact equality to the supplied diagonal and all off-diagonal products. -/
structure Matches (D : Invariants) (X : EdgeMatrix) : Prop where
  diagonal : ∀ e, X e e = D.diagonal e
  product : ∀ e f, e ≠ f → X e f * X f e = D.product e f

/-- The only nonzero products needed for the reconstruction divisions. -/
structure NonzeroProducts (D : Invariants) : Prop where
  starstar : ∀ i j, i ≠ j → D.product (star i) (star j) ≠ 0
  starchord : ∀ i q, D.product (star i) (chord q) ≠ 0

/-- The quadratic coefficient in the scalar chord equation. -/
def quadA (_di dj de _p _pi pj : ℝ) : ℝ := pj - de * dj
/-- The linear coefficient in the scalar chord equation. -/
def quadB (di dj de p pi pj : ℝ) : ℝ :=
  -pj * di - pi * dj + de * (di * dj + p)
/-- The constant coefficient in the scalar chord equation. -/
def quadC (di _dj de p pi _pj : ℝ) : ℝ := pi * p - de * p * di
/-- The scalar chord equation evaluated at a candidate root. -/
def quad (di dj de p pi pj x : ℝ) : ℝ :=
  quadA di dj de p pi pj * x ^ 2 + quadB di dj de p pi pj * x + quadC di dj de p pi pj

/-- DRE8 (8.5) follows directly from the five exact coefficient identities.
No division or nonzero hypothesis is required to derive the polynomial. -/
theorem scalar_quadratic (di dj de p pi pj x y u v : ℝ)
    (hp : p = x * y) (hpi : pi = (x - di) * u)
    (hpj : pj = (dj - y) * v) (hde : de = v - u) :
    quad di dj de p pi pj x = 0 := by
  unfold quad quadA quadB quadC
  rw [hp, hpi, hpj, hde]
  ring

/-- The chord reconstruction polynomial built from the observed invariants. -/
def quadratic (D : Invariants) (q : Chord) (x : ℝ) : ℝ :=
  quad (D.diagonal (star (left q))) (D.diagonal (star (right q)))
    (D.diagonal (chord q)) (D.product (star (left q)) (star (right q)))
    (D.product (star (left q)) (chord q)) (D.product (star (right q)) (chord q)) x

/-- The leading coefficient of a chord reconstruction polynomial. -/
def leading (D : Invariants) (q : Chord) : ℝ :=
  quadA (D.diagonal (star (left q))) (D.diagonal (star (right q)))
    (D.diagonal (chord q)) (D.product (star (left q)) (star (right q)))
    (D.product (star (left q)) (chord q)) (D.product (star (right q)) (chord q))

/-- Every finite real competitor with the known column relations satisfies
the actual displayed quadratic; this is not a branch-membership assumption. -/
theorem compatible_quadratic (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (q : Chord) :
    quadratic D q (header C (left q) (right q)) = 0 := by
  have hdi : D.diagonal (star (left q)) = header C (left q) (left q) := by
    simpa [kernel_star, header] using (hm.diagonal (star (left q))).symm
  have hdj : D.diagonal (star (right q)) = header C (right q) (right q) := by
    simpa [kernel_star, header] using (hm.diagonal (star (right q))).symm
  have hp : D.product (star (left q)) (star (right q)) =
      header C (left q) (right q) * header C (right q) (left q) := by
    simpa [kernel_star, header] using
      (hm.product (star (left q)) (star (right q))
        (fun h => left_ne_right q (star_injective h))).symm
  have hpi : D.product (star (left q)) (chord q) =
      (header C (left q) (right q) - D.diagonal (star (left q))) *
        C (chord q) (left q) := by
    rw [hdi]
    simpa [kernel_star, kernel_chord, header] using
      (hm.product (star (left q)) (chord q) (star_chord_ne (left q) q)).symm
  have hpj : D.product (star (right q)) (chord q) =
      (D.diagonal (star (right q)) - header C (right q) (left q)) *
        C (chord q) (right q) := by
    rw [hdj]
    simpa [kernel_star, kernel_chord, header] using
      (hm.product (star (right q)) (chord q) (star_chord_ne (right q) q)).symm
  have hde : D.diagonal (chord q) = C (chord q) (right q) - C (chord q) (left q) := by
    simpa [kernel_chord] using (hm.diagonal (chord q)).symm
  exact scalar_quadratic _ _ _ _ _ _ _ _ _ _ hp hpi hpj hde

/-- Nonzero star/star products force both corresponding header entries nonzero
in every compatible competitor. -/
theorem star_entries_nonzero (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (i j : Star) (hij : i ≠ j) : header C i j ≠ 0 := by
  have hp : header C i j * header C j i = D.product (star i) (star j) := by
    simpa [kernel_star, header] using
      hm.product (star i) (star j) (fun h => hij (star_injective h))
  exact (mul_ne_zero_iff.mp (hp ▸ hn.starstar i j hij)).1

/-- Every star/chord reconstruction denominator is nonzero in every
competitor: a zero difference would force the observed product to vanish. -/
theorem chord_divisions_nonzero (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (i : Star) (q : Chord) :
    header C i (right q) - header C i (left q) ≠ 0 := by
  have hp : (header C i (right q) - header C i (left q)) * C (chord q) i =
      D.product (star i) (chord q) := by
    simpa [kernel_star, kernel_chord, header] using
      hm.product (star i) (chord q) (star_chord_ne i q)
  exact (mul_ne_zero_iff.mp (hp ▸ hn.starchord i q)).1

/-- DRE8 (8.6) is forced by the actual invariant equation. -/
theorem chord_row_recovery (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (i : Star) (q : Chord) :
    C (chord q) i = D.product (star i) (chord q) /
      (header C i (right q) - header C i (left q)) := by
  apply (eq_div_iff (chord_divisions_nonzero D C hm hn i q)).2
  simpa [kernel_star, kernel_chord, header, mul_comm] using
    hm.product (star i) (chord q) (star_chord_ne i q)

/-- Reverse star entry recovery, with its denominator forced nonzero by data. -/
theorem reverse_star_recovery (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (i j : Star) (hij : i ≠ j) :
    header C j i = D.product (star i) (star j) / header C i j := by
  apply (eq_div_iff (star_entries_nonzero D C hm hn i j hij)).2
  simpa [kernel_star, header, mul_comm] using
    hm.product (star i) (star j) (fun h => hij (star_injective h))

/-- A genuine quadratic with two supplied distinct real roots has no other
real root. No square-root formula or representability assumption is used. -/
theorem quadratic_root_exhaustion (a b c u v x : ℝ) (ha : a ≠ 0)
    (huv : u ≠ v) (hu : a * u ^ 2 + b * u + c = 0)
    (hv : a * v ^ 2 + b * v + c = 0)
    (hx : a * x ^ 2 + b * x + c = 0) : x = u ∨ x = v := by
  have hfactor : (u - v) * (a * (u + v) + b) = 0 := by
    calc
      _ = (a * u ^ 2 + b * u + c) - (a * v ^ 2 + b * v + c) := by ring
      _ = 0 := by rw [hu, hv]; ring
  have hsum : a * (u + v) + b = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr huv)
  have hb : b = -a * (u + v) := by linarith
  have hc : c = a * u * v := by rw [hb] at hu; nlinarith [hu]
  have hz : a * ((x - u) * (x - v)) = 0 := by
    calc
      _ = a * x ^ 2 + b * x + c := by rw [hb, hc]; ring
      _ = 0 := hx
  have hprod : (x - u) * (x - v) = 0 := (mul_eq_zero.mp hz).resolve_left ha
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Exactly three binary real-root choices, hence at most eight branches. -/
abbrev Branch := Chord → Bool

theorem branch_count : Fintype.card Branch = 8 := by
  simp [Branch]

/-- Two supplied distinct real roots of each actual data-dependent quadratic. -/
structure RootCertificate (D : Invariants) (roots : Chord → Bool → ℝ) : Prop where
  leading_nonzero : ∀ q, leading D q ≠ 0
  roots_distinct : ∀ q, roots q false ≠ roots q true
  roots_zero : ∀ q b, quadratic D q (roots q b) = 0

/-- The star header reconstructed using the roots selected by a branch. -/
def branchHeader (D : Invariants) (roots : Chord → Bool → ℝ) (bits : Branch) : Header :=
  !![D.diagonal 0, roots 0 (bits 0), roots 1 (bits 1);
     D.product 0 1 / roots 0 (bits 0), D.diagonal 1, roots 2 (bits 2);
     D.product 0 2 / roots 1 (bits 1), D.product 1 2 / roots 2 (bits 2), D.diagonal 2]

/-- Chord rows reconstructed by (8.6); the star rows are the supplied header. -/
def rowsFromHeader (D : Invariants) (H : Header) : Rows :=
  ![H 0, H 1, H 2,
    (fun i => D.product (star i) 3 / (H i 1 - H i 0)),
    (fun i => D.product (star i) 4 / (H i 2 - H i 0)),
    (fun i => D.product (star i) 5 / (H i 2 - H i 1))]

/-- The six rows reconstructed from a branch header and observed products. -/
def branchRows (D : Invariants) (roots : Chord → Bool → ℝ) (bits : Branch) : Rows :=
  rowsFromHeader D (branchHeader D roots bits)

/-- The extension of the reconstructed branch rows to all six columns. -/
def branchMatrix (D : Invariants) (roots : Chord → Bool → ℝ) (bits : Branch) : EdgeMatrix :=
  kernelMatrix (branchRows D roots bits)

/-- Explicit validity of every division used in a reconstructed branch. -/
structure BranchDefined (D : Invariants) (roots : Chord → Bool → ℝ)
    (bits : Branch) : Prop where
  roots_nonzero : ∀ q, roots q (bits q) ≠ 0
  chord_denominators : ∀ i q,
    branchHeader D roots bits i (right q) - branchHeader D roots bits i (left q) ≠ 0

theorem rows_reconstruct (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D) :
    C = rowsFromHeader D (header C) := by
  ext e i
  fin_cases e
  · simp [rowsFromHeader, header, star]
  · simp [rowsFromHeader, header, star]
  · simp [rowsFromHeader, header, star]
  · simpa [rowsFromHeader, chord, left, right] using chord_row_recovery D C hm hn i 0
  · simpa [rowsFromHeader, chord, left, right] using chord_row_recovery D C hm hn i 1
  · simpa [rowsFromHeader, chord, left, right] using chord_row_recovery D C hm hn i 2

theorem header_root_choices (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (roots : Chord → Bool → ℝ)
    (hr : RootCertificate D roots) (q : Chord) :
    header C (left q) (right q) = roots q false ∨
    header C (left q) (right q) = roots q true := by
  apply quadratic_root_exhaustion
    (leading D q)
    (quadB (D.diagonal (star (left q))) (D.diagonal (star (right q)))
      (D.diagonal (chord q)) (D.product (star (left q)) (star (right q)))
      (D.product (star (left q)) (chord q)) (D.product (star (right q)) (chord q)))
    (quadC (D.diagonal (star (left q))) (D.diagonal (star (right q)))
      (D.diagonal (chord q)) (D.product (star (left q)) (star (right q)))
      (D.product (star (left q)) (chord q)) (D.product (star (right q)) (chord q)))
  · exact hr.leading_nonzero q
  · exact hr.roots_distinct q
  · exact hr.roots_zero q false
  · exact hr.roots_zero q true
  · exact compatible_quadratic D C hm q

theorem header_reconstruct (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (roots : Chord → Bool → ℝ) (bits : Branch)
    (hbits : ∀ q, header C (left q) (right q) = roots q (bits q)) :
    header C = branchHeader D roots bits := by
  have hd0 : header C 0 0 = D.diagonal 0 := by
    simpa [kernelMatrix, header, star] using hm.diagonal 0
  have hd1 : header C 1 1 = D.diagonal 1 := by
    simpa [kernelMatrix, header, star] using hm.diagonal 1
  have hd2 : header C 2 2 = D.diagonal 2 := by
    simpa [kernelMatrix, header, star] using hm.diagonal 2
  have h01 : header C 0 1 = roots 0 (bits 0) := by simpa [left, right] using hbits 0
  have h02 : header C 0 2 = roots 1 (bits 1) := by simpa [left, right] using hbits 1
  have h12 : header C 1 2 = roots 2 (bits 2) := by simpa [left, right] using hbits 2
  have h10 : header C 1 0 = D.product 0 1 / roots 0 (bits 0) := by
    have h := reverse_star_recovery D C hm hn 0 1 (by decide)
    simpa [star, h01] using h
  have h20 : header C 2 0 = D.product 0 2 / roots 1 (bits 1) := by
    have h := reverse_star_recovery D C hm hn 0 2 (by decide)
    simpa [star, h02] using h
  have h21 : header C 2 1 = D.product 1 2 / roots 2 (bits 2) := by
    have h := reverse_star_recovery D C hm hn 1 2 (by decide)
    simpa [star, h12] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [branchHeader, hd0, hd1, hd2, h01, h02, h12, h10, h20, h21]

/-- Every compatible real matrix is in one of the eight explicitly constructed
branches, and every division on its branch is nonzero. Branch membership is
proved from invariants, the known column relations, and the quadratic roots.
-/
theorem branch_completeness (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (roots : Chord → Bool → ℝ) (hr : RootCertificate D roots) :
    ∃ bits : Branch, BranchDefined D roots bits ∧ C = branchRows D roots bits := by
  have hchoices : ∀ q : Chord, ∃ b : Bool,
      header C (left q) (right q) = roots q b := by
    intro q
    rcases header_root_choices D C hm roots hr q with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose bits hbits using hchoices
  have hh := header_reconstruct D C hm hn roots bits hbits
  refine ⟨bits, ⟨?_, ?_⟩, ?_⟩
  · intro q
    rw [← hbits q]
    exact star_entries_nonzero D C hm hn (left q) (right q) (left_ne_right q)
  · intro i q
    rw [← hh]
    exact chord_divisions_nonzero D C hm hn i q
  · unfold branchRows
    rw [← hh]
    exact rows_reconstruct D C hm hn

/-- All compatible matrices belong to a set containing at most eight matrices. -/
theorem compatible_matrix_mem_branches (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (roots : Chord → Bool → ℝ) (hr : RootCertificate D roots) :
    kernelMatrix C ∈ (Finset.univ.image (branchMatrix D roots)) := by
  classical
  obtain ⟨bits, _, hC⟩ := branch_completeness D C hm hn roots hr
  apply Finset.mem_image.mpr
  exact ⟨bits, Finset.mem_univ _, by rw [branchMatrix, ← hC]⟩

theorem branch_matrix_count (D : Invariants) (roots : Chord → Bool → ℝ) :
    (Finset.univ.image (branchMatrix D roots)).card ≤ 8 := by
  classical
  calc
    _ ≤ (Finset.univ : Finset Branch).card := Finset.card_image_le
    _ = 8 := by simp

/-- A concrete rejected-branch certificate records one actual failed division
or invariant. All four alternatives match the conventional branch checker.
Nonzero observed products ensure a true competitor cannot use a failed
division, as proved by `branch_completeness`.
-/
def BranchRejected (D : Invariants) (roots : Chord → Bool → ℝ) (bits : Branch) : Prop :=
  (∃ q, roots q (bits q) = 0) ∨
  (∃ i q, branchHeader D roots bits i (right q) - branchHeader D roots bits i (left q) = 0) ∨
  (∃ e, branchMatrix D roots bits e e ≠ D.diagonal e) ∨
  (∃ e f, e ≠ f ∧
    branchMatrix D roots bits e f * branchMatrix D roots bits f e ≠ D.product e f)

/-- Every branch other than `retained` has an explicit rejecting residual or
division witness. This condition concerns the constructed branches only; it
does not assume arbitrary competitors belong to those branches.
-/
structure RejectionCertificate (D : Invariants) (roots : Chord → Bool → ℝ)
    (retained : Branch) : Prop where
  rejected : ∀ bits, bits ≠ retained → BranchRejected D roots bits

theorem defined_matching_branch_not_rejected (D : Invariants)
    (roots : Chord → Bool → ℝ) (bits : Branch)
    (hd : BranchDefined D roots bits) (hm : Matches D (branchMatrix D roots bits)) :
    ¬ BranchRejected D roots bits := by
  intro hj
  rcases hj with h | h | h | h
  · obtain ⟨q, hq⟩ := h
    exact hd.roots_nonzero q hq
  · obtain ⟨i, q, hiq⟩ := h
    exact hd.chord_denominators i q hiq
  · obtain ⟨e, he⟩ := h
    exact he (hm.diagonal e)
  · obtain ⟨e, f, hef, hp⟩ := h
    exact hp (hm.product e f hef)

/-- A branch-residual certificate recovers every compatible real `C`.
The existence and definedness of its branch are proved by completeness.
Acceptance/existence of a physical model is not inferred from the certificate.
-/
theorem certificate_recovers_rows (D : Invariants) (C : Rows)
    (hm : Matches D (kernelMatrix C)) (hn : NonzeroProducts D)
    (roots : Chord → Bool → ℝ) (hr : RootCertificate D roots)
    (retained : Branch) (hc : RejectionCertificate D roots retained) :
    C = branchRows D roots retained := by
  obtain ⟨bits, hd, hC⟩ := branch_completeness D C hm hn roots hr
  have hbmatch : Matches D (branchMatrix D roots bits) := by
    unfold branchMatrix
    rw [← hC]
    exact hm
  have hb : bits = retained := by
    by_contra hne
    exact defined_matching_branch_not_rejected D roots bits hd hbmatch (hc.rejected bits hne)
  simpa [hb] using hC

/-- Uniqueness against arbitrary real rows satisfying the known cycle-kernel
factorization and the same invariants, conditional on the explicit finite
branch-residual certificate. No desired entry equality is assumed.
-/
theorem certificate_unique_rows (D : Invariants) (C C' : Rows)
    (hm : Matches D (kernelMatrix C)) (hm' : Matches D (kernelMatrix C'))
    (hn : NonzeroProducts D) (roots : Chord → Bool → ℝ)
    (hr : RootCertificate D roots) (retained : Branch)
    (hc : RejectionCertificate D roots retained) : C' = C := by
  exact (certificate_recovers_rows D C' hm' hn roots hr retained hc).trans
    (certificate_recovers_rows D C hm hn roots hr retained hc).symm

/-- Matrix-level formulation for arbitrary real competitors `X=C U4`.
The factorizing rows are existentially given, with no chart or branch
membership assumption on either matrix.
-/
theorem certificate_unique_matrices (D : Invariants) (X X' : EdgeMatrix)
    (hm : Matches D X) (hm' : Matches D X')
    (hfactor : ∃ C : Rows, X = C * U4)
    (hfactor' : ∃ C' : Rows, X' = C' * U4)
    (hn : NonzeroProducts D) (roots : Chord → Bool → ℝ)
    (hr : RootCertificate D roots) (retained : Branch)
    (hc : RejectionCertificate D roots retained) : X' = X := by
  obtain ⟨C, hC⟩ := hfactor
  obtain ⟨C', hC'⟩ := hfactor'
  have hk : X = kernelMatrix C := by rw [kernelMatrix_eq_mul]; exact hC
  have hk' : X' = kernelMatrix C' := by rw [kernelMatrix_eq_mul]; exact hC'
  have hmC : Matches D (kernelMatrix C) := hk ▸ hm
  have hmC' : Matches D (kernelMatrix C') := hk' ▸ hm'
  have heq := certificate_unique_rows D C C' hmC hmC' hn roots hr retained hc
  rw [hk, hk', heq]


end

end CXS6106n.K4BranchCompleteness
