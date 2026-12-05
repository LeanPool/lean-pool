/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CellObservationUniqueness
public import LeanPool.WeightedClockIdentifiability.K4SeedUniqueness

/-! Reference-model rational K4 chart recipe. The first root is an actual
star/star matrix entry and the companion is minus the linear coefficient
divided by the leading coefficient minus that entry. No square root, supplied
root certificate, or independent real-root-existence premise is used by the
general recipe. Actual finite nonzero/separation/residual guards remain explicit.
This is not an observation algorithm when the reference matrix is unknown. -/

@[expose] public section

open Matrix

namespace CXS6106n.CanonicalRationalChart

open K4BranchCompleteness CellObservationUniqueness

noncomputable section

/-- The linear coefficient of the chord quadratic from its observed invariants. -/
def linearCoefficient (D : Invariants) (q : Chord) : ℝ :=
  quadB (D.diagonal (star (left q))) (D.diagonal (star (right q)))
    (D.diagonal (chord q)) (D.product (star (left q)) (star (right q)))
    (D.product (star (left q)) (chord q)) (D.product (star (right q)) (chord q))

/-- The constant coefficient of the chord quadratic from its observed invariants. -/
def constantCoefficient (D : Invariants) (q : Chord) : ℝ :=
  quadC (D.diagonal (star (left q))) (D.diagonal (star (right q)))
    (D.diagonal (chord q)) (D.product (star (left q)) (star (right q)))
    (D.product (star (left q)) (chord q)) (D.product (star (right q)) (chord q))

lemma quadratic_coefficients (D : Invariants) (q : Chord) (x : ℝ) :
    quadratic D q x = leading D q * x ^ 2 + linearCoefficient D q * x +
      constantCoefficient D q := rfl

/-- The chord root read from the actual star header. -/
def actualRoot (X : EdgeMatrix) (q : Chord) : ℝ :=
  X (star (left q)) (star (right q))

/-- The other chord root obtained from the sum of the roots. -/
def companionRoot (X : EdgeMatrix) (q : Chord) : ℝ :=
  -linearCoefficient (invariants X) q / leading (invariants X) q - actualRoot X q

/-- Index the actual and companion roots by false and true, respectively. -/
def canonicalRoots (X : EdgeMatrix) (q : Chord) (b : Bool) : ℝ :=
  if b then companionRoot X q else actualRoot X q

/-- The branch that selects the actual root at all three chords. -/
def retained : Branch := fun _ => false

/-- The one pair residual used for all seven alternative branches. It is a
rational expression in actual X entries, with no arbitrary competitor premise. -/
def residual34 (X : EdgeMatrix) (bits : Branch) : ℝ :=
  branchMatrix (invariants X) (canonicalRoots X) bits 3 4 *
    branchMatrix (invariants X) (canonicalRoots X) bits 4 3 - (invariants X).product 3 4

/-- Explicit finite reference guards. These fields contain only displayed
rational functions of the actual matrix and finite Boolean branch choices. -/
structure RationalGuards (X : EdgeMatrix) : Prop where
  products_nonzero : NonzeroProducts (invariants X)
  leading_nonzero : ∀ q, leading (invariants X) q ≠ 0
  roots_separated : ∀ q, actualRoot X q ≠ companionRoot X q
  alternatives_rejected : ∀ bits, bits ≠ retained → residual34 X bits ≠ 0

lemma scalar_companion_root (a b c x : ℝ) (ha : a ≠ 0)
    (hx : a * x ^ 2 + b * x + c = 0) :
    a * (-b / a - x) ^ 2 + b * (-b / a - x) + c = 0 := by
  calc
    _ = a * x ^ 2 + b * x + c := by field_simp; ring
    _ = 0 := hx

lemma actual_root_from_factor (X : EdgeMatrix) (hfactor : ∃ C : Rows, X = C * U4)
    (q : Chord) : quadratic (invariants X) q (actualRoot X q) = 0 := by
  obtain ⟨C, hC⟩ := hfactor
  have hX : X = kernelMatrix C := by rw [kernelMatrix_eq_mul]; exact hC
  have hm : Matches (invariants X) (kernelMatrix C) := by
    rw [← hX]
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  have hentry : actualRoot X q = header C (left q) (right q) := by
    rw [actualRoot, hX, kernel_star]
    rfl
  rw [hentry]
  exact compatible_quadratic (invariants X) C hm q

/-- Both real quadratic roots are derived from the actual matrix factorization.
Only nonzero leading coefficients and the displayed separation guard remain. -/
theorem canonical_root_certificate (X : EdgeMatrix)
    (hfactor : ∃ C : Rows, X = C * U4)
    (hleading : ∀ q, leading (invariants X) q ≠ 0)
    (hseparate : ∀ q, actualRoot X q ≠ companionRoot X q) :
    RootCertificate (invariants X) (canonicalRoots X) := by
  refine ⟨hleading, ?_, ?_⟩
  · intro q
    exact hseparate q
  · intro q b
    cases b with
    | false => exact actual_root_from_factor X hfactor q
    | true =>
      have hx := actual_root_from_factor X hfactor q
      rw [quadratic_coefficients] at hx
      change quadratic (invariants X) q (companionRoot X q) = 0
      rw [quadratic_coefficients]
      exact scalar_companion_root _ _ _ _ (hleading q) hx

theorem canonical_rejection_certificate (X : EdgeMatrix)
    (hresidual : ∀ bits, bits ≠ retained → residual34 X bits ≠ 0) :
    RejectionCertificate (invariants X) (canonicalRoots X) retained := by
  constructor
  intro bits hbits
  exact Or.inr (Or.inr (Or.inr
    ⟨3, 4, by decide, sub_ne_zero.mp (hresidual bits hbits)⟩))

/-- Canonical chart construction from actual factorization and explicit rational
guards. It retains the all-false branch, without a supplied root/chart object. -/
def canonicalChart (X : EdgeMatrix) (hfactor : ∃ C : Rows, X = C * U4)
    (guards : RationalGuards X) : Chart X where
  roots := canonicalRoots X
  retained := retained
  nonzero := guards.products_nonzero
  rootCertificate := canonical_root_certificate X hfactor guards.leading_nonzero
    guards.roots_separated
  rejection := canonical_rejection_certificate X guards.alternatives_rejected

/-- The retained rational reconstruction is the actual reference matrix.
Only product guards are needed for its divisions; no residual or root certificate
is assumed to establish this reference equality. -/
theorem canonical_retained_reconstruct (X : EdgeMatrix)
    (hfactor : ∃ C : Rows, X = C * U4) (hn : NonzeroProducts (invariants X)) :
    branchMatrix (invariants X) (canonicalRoots X) retained = X := by
  obtain ⟨C, hC⟩ := hfactor
  have hX : X = kernelMatrix C := by rw [kernelMatrix_eq_mul]; exact hC
  have hm : Matches (invariants X) (kernelMatrix C) := by
    rw [← hX]
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  have hbits : ∀ q, header C (left q) (right q) = canonicalRoots X q (retained q) := by
    intro q
    change header C (left q) (right q) = actualRoot X q
    rw [actualRoot, hX, kernel_star]
    rfl
  have hh := header_reconstruct (invariants X) C hm hn (canonicalRoots X) retained hbits
  have hrows : C = branchRows (invariants X) (canonicalRoots X) retained := by
    rw [branchRows, ← hh]
    exact rows_reconstruct (invariants X) C hm hn
  rw [branchMatrix, ← hrows, ← hX]

/-- A reference rational-guard recipe implies uniqueness against every real
factorizing competitor with the same invariants. No competitor chart is needed. -/
theorem canonical_chart_unique (X X' : EdgeMatrix)
    (hfactor : ∃ C : Rows, X = C * U4) (guards : RationalGuards X)
    (hfactor' : ∃ C : Rows, X' = C * U4)
    (hd : ∀ e, X' e e = X e e)
    (hp : ∀ e f, e ≠ f → X' e f * X' f e = X e f * X f e) : X' = X := by
  exact chart_unique X X' (canonicalChart X hfactor guards) hfactor hfactor' hd hp

/-! The exact seeds already have sorted roots. A Boolean xor relabeling makes
their actual retained roots the canonical false roots, reusing their checked
residuals without repeating the large exact branch arithmetic. -/

lemma scalar_other_root (a b c u v : ℝ) (ha : a ≠ 0) (huv : u ≠ v)
    (hu : a * u ^ 2 + b * u + c = 0) (hv : a * v ^ 2 + b * v + c = 0) :
    -b / a - u = v := by
  have hfactor : (u - v) * (a * (u + v) + b) = 0 := by
    calc
      _ = (a * u ^ 2 + b * u + c) - (a * v ^ 2 + b * v + c) := by ring
      _ = 0 := by rw [hu, hv]; ring
  have hsum : a * (u + v) + b = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr huv)
  apply (sub_eq_iff_eq_add).mpr
  apply (div_eq_iff ha).mpr
  nlinarith

/-- Index each root pair so that false selects the root chosen by the base branch. -/
def relabelRoots (roots : Chord → Bool → ℝ) (base : Branch) : Chord → Bool → ℝ :=
  fun q b => roots q (Bool.xor (base q) b)

/-- Express branch choices relative to the selected base branch. -/
def relabelBranch (base bits : Branch) : Branch := fun q => Bool.xor (base q) (bits q)

lemma relabel_branch_ne_base (base bits : Branch) (hbits : bits ≠ retained) :
    relabelBranch base bits ≠ base := by
  intro heq
  apply hbits
  funext q
  have hq := congrFun heq q
  change Bool.xor (base q) (bits q) = base q at hq
  change bits q = false
  cases hb : base q <;> cases hi : bits q <;> simp_all

lemma branchMatrix_relabel (D : Invariants) (roots : Chord → Bool → ℝ)
    (base bits : Branch) :
    branchMatrix D (relabelRoots roots base) bits =
      branchMatrix D roots (relabelBranch base bits) := rfl

/-- Seed-certificate relabeling only: supplied old roots are used here to
identify the independently defined rational recipe with the already checked
sorted roots. The general chart recipe above needs no such supplied roots. -/
theorem canonicalRoots_eq_relabel (X : EdgeMatrix) (roots : Chord → Bool → ℝ)
    (hr : RootCertificate (invariants X) roots) (base : Branch)
    (hactual : ∀ q, actualRoot X q = roots q (base q)) :
    canonicalRoots X = relabelRoots roots base := by
  have hcomp : ∀ q, companionRoot X q = roots q (!(base q)) := by
    intro q
    unfold companionRoot
    rw [hactual q]
    apply scalar_other_root _ _ (constantCoefficient (invariants X) q)
      _ _ (hr.leading_nonzero q)
    · cases hb : base q
      · simpa [hb] using hr.roots_distinct q
      · simpa [hb] using (hr.roots_distinct q).symm
    · simpa only [quadratic_coefficients] using hr.roots_zero q (base q)
    · simpa only [quadratic_coefficients] using hr.roots_zero q (!(base q))
  funext q b
  cases hb : base q <;> cases b <;>
    simp [canonicalRoots, relabelRoots, hactual q, hcomp q, hb]

theorem rational_guards_of_relabelled_seed (X : EdgeMatrix)
    (hn : NonzeroProducts (invariants X)) (roots : Chord → Bool → ℝ)
    (hr : RootCertificate (invariants X) roots) (base : Branch)
    (hactual : ∀ q, actualRoot X q = roots q (base q))
    (hresidual : ∀ bits, bits ≠ base →
      branchMatrix (invariants X) roots bits 3 4 *
        branchMatrix (invariants X) roots bits 4 3 - (invariants X).product 3 4 ≠ 0) :
    RationalGuards X := by
  have hroots := canonicalRoots_eq_relabel X roots hr base hactual
  refine ⟨hn, hr.leading_nonzero, ?_, ?_⟩
  · intro q
    change canonicalRoots X q false ≠ canonicalRoots X q true
    rw [hroots]
    cases hb : base q
    · simpa [relabelRoots, hb] using hr.roots_distinct q
    · simpa [relabelRoots, hb] using (hr.roots_distinct q).symm
  · intro bits hbits
    have hm : branchMatrix (invariants X) (canonicalRoots X) bits =
        branchMatrix (invariants X) roots (relabelBranch base bits) := by
      rw [hroots, branchMatrix_relabel]
    unfold residual34
    rw [hm]
    exact hresidual _ (relabel_branch_ne_base base bits hbits)

open K4SeedUniqueness

lemma seedA_actual_roots (q : Chord) : actualRoot seedA q = rootsA q (retainedA q) := by
  fin_cases q <;> norm_num [actualRoot, seedA, Matrix.map, K4Witness.A,
    K4BranchCompleteness.star, left, right, rootsA, qRootsA, retainedA]

lemma seedB_actual_roots (q : Chord) : actualRoot seedB q = rootsB q (retainedB q) := by
  fin_cases q <;> norm_num [actualRoot, seedB, Matrix.map, K4Witness.B,
    K4BranchCompleteness.star, left, right, rootsB, qRootsB, retainedB]

theorem seedA_canonical_roots : canonicalRoots seedA = rootsA := by
  rw [canonicalRoots_eq_relabel seedA rootsA seedA_roots retainedA seedA_actual_roots]
  funext q b
  fin_cases q <;> cases b <;> simp [relabelRoots, retainedA]

theorem seedB_canonical_roots :
    canonicalRoots seedB = (fun q b => rootsB q (if q = 1 then !b else b)) := by
  rw [canonicalRoots_eq_relabel seedB rootsB seedB_roots retainedB seedB_actual_roots]
  funext q b
  fin_cases q <;> cases b <;> simp [relabelRoots, retainedB]

/-- The general rational guards hold for the exact physical seed A. -/
theorem seedA_rational_guards : RationalGuards seedA := by
  apply rational_guards_of_relabelled_seed seedA seedA_nonzero rootsA seedA_roots
    retainedA seedA_actual_roots
  intro bits hbits
  change branchMatrix dataA rootsA bits 3 4 * branchMatrix dataA rootsA bits 4 3 -
    dataA.product 3 4 ≠ 0
  rw [exact_residualA]
  exact_mod_cast source_residualA_nonzero bits hbits

/-- Seed B's second sorted-root bit is flipped by the rational recipe; its
canonical retained branch is still all-false, rather than sorted-root 010. -/
theorem seedB_rational_guards : RationalGuards seedB := by
  apply rational_guards_of_relabelled_seed seedB seedB_nonzero rootsB seedB_roots
    retainedB seedB_actual_roots
  intro bits hbits
  change branchMatrix dataB rootsB bits 3 4 * branchMatrix dataB rootsB bits 4 3 -
    dataB.product 3 4 ≠ 0
  rw [exact_residualB]
  exact_mod_cast source_residualB_nonzero bits hbits

/-- The canonical rational chart for the pinned transfer matrix A. -/
def seedACanonicalChart : Chart seedA :=
  canonicalChart seedA ⟨seedRows seedA, seedA_factor⟩ seedA_rational_guards

/-- The canonical rational chart for the pinned transfer matrix B. -/
def seedBCanonicalChart : Chart seedB :=
  canonicalChart seedB ⟨seedRows seedB, seedB_factor⟩ seedB_rational_guards

end

end CXS6106n.CanonicalRationalChart
