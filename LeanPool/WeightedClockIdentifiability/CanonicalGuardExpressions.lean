/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CanonicalSeedDivisions
public import LeanPool.WeightedClockIdentifiability.RationalCertificateClearing

/-! Concrete rational-expression encoding of the canonical K4 reference chart.
All formulas mirror the frozen arithmetic recipe. Expression evaluation is
identified with actual matrix arithmetic; recursive safety is derived from
valid entry leaves, leading guards and candidate division certificates. No
polynomial expansion or supplied root/chart object is used. -/

@[expose] public section

namespace CXS6106n.CanonicalGuardExpressions

open Matrix K4BranchCompleteness CellObservationUniqueness CanonicalRationalChart
open CanonicalSeedDivisions RationalCertificateClearing

noncomputable section

/-- An edge-by-edge transfer matrix of rational expressions. -/
abbrev ExpressionMatrix (σ : Type*) := Matrix Edge Edge (RationalExpression σ)
/-- A star-by-star header of rational expressions. -/
abbrev ExpressionHeader (σ : Type*) := Matrix Star Star (RationalExpression σ)
/-- The expression-valued row factors indexed by edges and star columns. -/
abbrev ExpressionRows (σ : Type*) := Matrix Edge Star (RationalExpression σ)

variable {σ : Type*}

/-- Evaluate every transfer-matrix entry at the same real point. -/
def evaluatedMatrix (X : ExpressionMatrix σ) (x : σ → ℝ) : EdgeMatrix :=
  fun e f => (X e f).evaluate x

/-- The product of the two entries on opposite sides of the diagonal. -/
def productExpression (X : ExpressionMatrix σ) (e f : Edge) : RationalExpression σ :=
  .mul (X e f) (X f e)

/-- The leading term coefficient of a chord reconstruction quadratic. -/
def leadingExpression (X : ExpressionMatrix σ) (q : Chord) : RationalExpression σ :=
  .sub (productExpression X (star (right q)) (chord q))
    (.mul (X (chord q) (chord q)) (X (star (right q)) (star (right q))))

/-- The linear coefficient of a chord reconstruction quadratic. -/
def linearExpression (X : ExpressionMatrix σ) (q : Chord) : RationalExpression σ :=
  let di := X (star (left q)) (star (left q))
  let dj := X (star (right q)) (star (right q))
  let de := X (chord q) (chord q)
  let p := productExpression X (star (left q)) (star (right q))
  let pi := productExpression X (star (left q)) (chord q)
  let pj := productExpression X (star (right q)) (chord q)
  .add (.sub (.mul (.neg pj) di) (.mul pi dj)) (.mul de (.add (.mul di dj) p))

/-- The chord quadratic root read from the actual star header. -/
def actualRootExpression (X : ExpressionMatrix σ) (q : Chord) : RationalExpression σ :=
  X (star (left q)) (star (right q))

/-- The other chord root, expressed using the sum of the two roots. -/
def companionExpression (X : ExpressionMatrix σ) (q : Chord) : RationalExpression σ :=
  .sub (.div (.neg (linearExpression X q)) (leadingExpression X q))
    (actualRootExpression X q)

/-- Select the actual or companion root using one branch bit. -/
def rootsExpression (X : ExpressionMatrix σ) (q : Chord) (b : Bool) : RationalExpression σ :=
  if b then companionExpression X q else actualRootExpression X q

/-- The reconstructed star header for the selected chord roots. -/
def headerExpression (X : ExpressionMatrix σ) (bits : Branch) : ExpressionHeader σ :=
  !![X 0 0, rootsExpression X 0 (bits 0), rootsExpression X 1 (bits 1);
     .div (productExpression X 0 1) (rootsExpression X 0 (bits 0)), X 1 1,
       rootsExpression X 2 (bits 2);
     .div (productExpression X 0 2) (rootsExpression X 1 (bits 1)),
       .div (productExpression X 1 2) (rootsExpression X 2 (bits 2)), X 2 2]

/-- The star-header difference used as a chord-row denominator. -/
def chordDivisionExpression (X : ExpressionMatrix σ) (bits : Branch) (i : Star) (q : Chord) :
    RationalExpression σ :=
  .sub (headerExpression X bits i (right q)) (headerExpression X bits i (left q))

/-- The edge rows reconstructed from the selected star header. -/
def rowsExpression (X : ExpressionMatrix σ) (bits : Branch) : ExpressionRows σ :=
  ![headerExpression X bits 0, headerExpression X bits 1, headerExpression X bits 2,
    (fun i => .div (productExpression X (star i) 3) (chordDivisionExpression X bits i 0)),
    (fun i => .div (productExpression X (star i) 4) (chordDivisionExpression X bits i 1)),
    (fun i => .div (productExpression X (star i) 5) (chordDivisionExpression X bits i 2))]

/-- Extend the star columns by the three chord column differences. -/
def kernelExpression (C : ExpressionRows σ) : ExpressionMatrix σ := fun e =>
  ![C e 0, C e 1, C e 2, .sub (C e 1) (C e 0), .sub (C e 2) (C e 0),
    .sub (C e 2) (C e 1)]

/-- The full transfer matrix reconstructed for one branch. -/
def branchExpression (X : ExpressionMatrix σ) (bits : Branch) : ExpressionMatrix σ :=
  kernelExpression (rowsExpression X bits)

/-- The error in the reconstructed opposite-entry product at edges 3 and 4. -/
def residualExpression (X : ExpressionMatrix σ) (bits : Branch) : RationalExpression σ :=
  .sub (.mul (branchExpression X bits 3 4) (branchExpression X bits 4 3))
    (productExpression X 3 4)

/-- The difference between the actual and companion chord roots. -/
def separationExpression (X : ExpressionMatrix σ) (q : Chord) : RationalExpression σ :=
  .sub (actualRootExpression X q) (companionExpression X q)

@[simp] lemma evaluate_sub (a b : RationalExpression σ) (x : σ → ℝ) :
    (a.sub b).evaluate x = a.evaluate x - b.evaluate x := rfl

@[simp] lemma evaluate_div (a b : RationalExpression σ) (x : σ → ℝ) :
    (a.div b).evaluate x = a.evaluate x / b.evaluate x := rfl

@[simp] lemma evaluate_product (X : ExpressionMatrix σ) (x : σ → ℝ) (e f : Edge) :
    (productExpression X e f).evaluate x = (invariants (evaluatedMatrix X x)).product e f := rfl

@[simp] lemma evaluate_leading (X : ExpressionMatrix σ) (x : σ → ℝ) (q : Chord) :
    (leadingExpression X q).evaluate x = leading (invariants (evaluatedMatrix X x)) q := rfl

@[simp] lemma evaluate_linear (X : ExpressionMatrix σ) (x : σ → ℝ) (q : Chord) :
    (linearExpression X q).evaluate x =
      linearCoefficient (invariants (evaluatedMatrix X x)) q := rfl

@[simp] lemma evaluate_actual_root (X : ExpressionMatrix σ) (x : σ → ℝ) (q : Chord) :
    (actualRootExpression X q).evaluate x = actualRoot (evaluatedMatrix X x) q := rfl

@[simp] lemma evaluate_companion (X : ExpressionMatrix σ) (x : σ → ℝ) (q : Chord) :
    (companionExpression X q).evaluate x = companionRoot (evaluatedMatrix X x) q := rfl

@[simp] lemma evaluate_roots (X : ExpressionMatrix σ) (x : σ → ℝ) (q : Chord) (b : Bool) :
    (rootsExpression X q b).evaluate x = canonicalRoots (evaluatedMatrix X x) q b := by
  cases b <;> rfl

@[simp] lemma evaluate_header (X : ExpressionMatrix σ) (x : σ → ℝ)
    (bits : Branch) (i j : Star) :
    (headerExpression X bits i j).evaluate x =
      branchHeader (invariants (evaluatedMatrix X x))
        (canonicalRoots (evaluatedMatrix X x)) bits i j := by
  fin_cases i <;> fin_cases j <;> simp [headerExpression, branchHeader, invariants, evaluatedMatrix]

@[simp] lemma evaluate_chord_division (X : ExpressionMatrix σ) (x : σ → ℝ)
    (bits : Branch) (i : Star) (q : Chord) :
    (chordDivisionExpression X bits i q).evaluate x =
      branchHeader (invariants (evaluatedMatrix X x)) (canonicalRoots (evaluatedMatrix X x))
        bits i (right q) -
      branchHeader (invariants (evaluatedMatrix X x)) (canonicalRoots (evaluatedMatrix X x))
        bits i (left q) := by
  simp [chordDivisionExpression]

@[simp] lemma evaluate_rows (X : ExpressionMatrix σ) (x : σ → ℝ)
    (bits : Branch) (e : Edge) (i : Star) :
    (rowsExpression X bits e i).evaluate x =
      branchRows (invariants (evaluatedMatrix X x))
        (canonicalRoots (evaluatedMatrix X x)) bits e i := by
  fin_cases e <;> simp [rowsExpression, branchRows, rowsFromHeader, left, right]

@[simp] lemma evaluate_branch (X : ExpressionMatrix σ) (x : σ → ℝ)
    (bits : Branch) (e f : Edge) :
    (branchExpression X bits e f).evaluate x =
      branchMatrix (invariants (evaluatedMatrix X x))
        (canonicalRoots (evaluatedMatrix X x)) bits e f := by
  fin_cases f <;> simp [branchExpression, kernelExpression, branchMatrix, kernelMatrix]

@[simp] lemma evaluate_residual (X : ExpressionMatrix σ) (x : σ → ℝ) (bits : Branch) :
    (residualExpression X bits).evaluate x = residual34 (evaluatedMatrix X x) bits := by
  simp [residualExpression, RationalExpression.evaluate, residual34]

@[simp] lemma evaluate_separation (X : ExpressionMatrix σ) (x : σ → ℝ) (q : Chord) :
    (separationExpression X q).evaluate x =
      actualRoot (evaluatedMatrix X x) q - companionRoot (evaluatedMatrix X x) q := rfl

@[simp] lemma valid_sub (a b : RationalExpression σ) (x : σ → ℝ) :
    (a.sub b).ValidAt x ↔ a.ValidAt x ∧ b.ValidAt x := Iff.rfl

@[simp] lemma valid_div (a b : RationalExpression σ) (x : σ → ℝ) :
    (a.div b).ValidAt x ↔ a.ValidAt x ∧ b.ValidAt x ∧ b.evaluate x ≠ 0 := Iff.rfl

lemma product_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x) (e f : Edge) :
    (productExpression X e f).ValidAt x := ⟨hv e f, hv f e⟩

lemma leading_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x) (q : Chord) :
    (leadingExpression X q).ValidAt x := by
  simp [leadingExpression, productExpression, RationalExpression.ValidAt, hv]

lemma linear_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x) (q : Chord) :
    (linearExpression X q).ValidAt x := by
  simp [linearExpression, productExpression, RationalExpression.sub, RationalExpression.ValidAt, hv]

lemma companion_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (q : Chord) :
    (companionExpression X q).ValidAt x := by
  exact ⟨⟨linear_valid X x hv q,
    ⟨leading_valid X x hv q, by simpa using hlead q⟩⟩,
    hv (star (left q)) (star (right q))⟩

lemma roots_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (q : Chord) (b : Bool) :
    (rootsExpression X q b).ValidAt x := by
  cases b with
  | false => exact hv _ _
  | true => exact companion_valid X x hv hlead q

lemma header_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (bits : Branch)
    (hd : BranchDefined (invariants (evaluatedMatrix X x))
      (canonicalRoots (evaluatedMatrix X x)) bits) (i j : Star) :
    (headerExpression X bits i j).ValidAt x := by
  have hvp := product_valid X x hv
  have hvr := roots_valid X x hv hlead
  fin_cases i <;> fin_cases j <;>
    simp [headerExpression, hv, hvp, hvr, hd.roots_nonzero]

lemma chord_division_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (bits : Branch)
    (hd : BranchDefined (invariants (evaluatedMatrix X x))
      (canonicalRoots (evaluatedMatrix X x)) bits) (i : Star) (q : Chord) :
    (chordDivisionExpression X bits i q).ValidAt x :=
  ⟨header_valid X x hv hlead bits hd i (right q),
    header_valid X x hv hlead bits hd i (left q)⟩

lemma rows_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (bits : Branch)
    (hd : BranchDefined (invariants (evaluatedMatrix X x))
      (canonicalRoots (evaluatedMatrix X x)) bits) (e : Edge) (i : Star) :
    (rowsExpression X bits e i).ValidAt x := by
  have hvh := header_valid X x hv hlead bits hd
  have hvp := product_valid X x hv
  have hvd := chord_division_valid X x hv hlead bits hd
  fin_cases e <;> simp [rowsExpression, hvh, hvp, hvd, hd.chord_denominators]

lemma branch_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (bits : Branch)
    (hd : BranchDefined (invariants (evaluatedMatrix X x))
      (canonicalRoots (evaluatedMatrix X x)) bits) (e f : Edge) :
    (branchExpression X bits e f).ValidAt x := by
  have hvr := rows_valid X x hv hlead bits hd
  fin_cases f <;> simp [branchExpression, kernelExpression, hvr]

lemma residual_valid (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x)
    (hlead : ∀ q, leading (invariants (evaluatedMatrix X x)) q ≠ 0) (bits : Branch)
    (hd : BranchDefined (invariants (evaluatedMatrix X x))
      (canonicalRoots (evaluatedMatrix X x)) bits) :
    (residualExpression X bits).ValidAt x :=
  ⟨⟨branch_valid X x hv hlead bits hd 3 4, branch_valid X x hv hlead bits hd 4 3⟩,
    product_valid X x hv 3 4⟩

/-- An ordered pair of distinct star edges. -/
abbrev DistinctStarPair := {p : Star × Star // p.1 ≠ p.2}
/-- A branch with at least one companion root selected. -/
abbrev AlternativeBranch := {bits : Branch // bits ≠ retained}

/-- The complete finite recipe family: actual chart guards plus every candidate
root and chord-row division operand, including rejected candidates. -/
inductive GuardIndex where
  | starstar : DistinctStarPair → GuardIndex
  | starchord : Star → Chord → GuardIndex
  | leading : Chord → GuardIndex
  | separated : Chord → GuardIndex
  | residual : AlternativeBranch → GuardIndex
  | rootDivision : Branch → Chord → GuardIndex
  | chordDivision : Branch → Star → Chord → GuardIndex
  deriving Fintype

/-- The nonvanishing expressions indexed by the finite reconstruction guard family. -/
def guardExpressions (X : ExpressionMatrix σ) : GuardIndex → RationalExpression σ
  | .starstar p => productExpression X (star p.val.1) (star p.val.2)
  | .starchord i q => productExpression X (star i) (chord q)
  | .leading q => leadingExpression X q
  | .separated q => separationExpression X q
  | .residual bits => residualExpression X bits.val
  | .rootDivision bits q => rootsExpression X q (bits q)
  | .chordDivision bits i q => chordDivisionExpression X bits i q

/-- Semantic witnesses for the entire finite family follow from valid leaves,
the actual rational guards, and safety of all candidate divisions. -/
theorem guard_family_valid_nonzero (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x) (hg : RationalGuards (evaluatedMatrix X x))
    (hd : ∀ bits, BranchDefined (invariants (evaluatedMatrix X x))
      (canonicalRoots (evaluatedMatrix X x)) bits) :
    ∀ g, (guardExpressions X g).ValidAt x ∧ (guardExpressions X g).evaluate x ≠ 0 := by
  intro g
  cases g with
  | starstar p =>
    exact ⟨product_valid X x hv _ _, by simpa [guardExpressions] using
      (hg.products_nonzero.starstar p.val.1 p.val.2 p.property)⟩
  | starchord i q =>
    exact ⟨product_valid X x hv _ _, by simpa [guardExpressions] using
      (hg.products_nonzero.starchord i q)⟩
  | leading q =>
    exact ⟨leading_valid X x hv q, by simpa [guardExpressions] using (hg.leading_nonzero q)⟩
  | separated q =>
    exact ⟨⟨hv _ _, companion_valid X x hv hg.leading_nonzero q⟩,
      by simpa [guardExpressions] using (sub_ne_zero.mpr (hg.roots_separated q))⟩
  | residual bits =>
    exact ⟨residual_valid X x hv hg.leading_nonzero bits.val (hd bits.val),
      by simpa [guardExpressions] using (hg.alternatives_rejected bits.val bits.property)⟩
  | rootDivision bits q =>
    exact ⟨roots_valid X x hv hg.leading_nonzero q (bits q),
      by simpa [guardExpressions] using ((hd bits).roots_nonzero q)⟩
  | chordDivision bits i q =>
    exact ⟨chord_division_valid X x hv hg.leading_nonzero bits (hd bits) i q,
      by simpa [guardExpressions] using ((hd bits).chord_denominators i q)⟩

/-- Nonzero actual expression values imply every chart guard and all candidate
division guards, independently of supplied roots, charts or competitor branches. -/
theorem reference_guards_from_expression_values (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hn : ∀ g, (guardExpressions X g).evaluate x ≠ 0) :
    RationalGuards (evaluatedMatrix X x) ∧
      ∀ bits, BranchDefined (invariants (evaluatedMatrix X x))
        (canonicalRoots (evaluatedMatrix X x)) bits := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    simpa [guardExpressions] using hn (.starstar ⟨⟨i,j⟩,hij⟩)
  · intro i q
    simpa [guardExpressions] using hn (.starchord i q)
  · intro q
    simpa [guardExpressions] using hn (.leading q)
  · intro q
    exact sub_ne_zero.mp (by simpa [guardExpressions] using hn (.separated q))
  · intro bits hbits
    simpa [guardExpressions] using hn (.residual ⟨bits,hbits⟩)
  · intro bits
    refine ⟨?_, ?_⟩
    · intro q
      simpa [guardExpressions] using hn (.rootDivision bits q)
    · intro i q
      simpa [guardExpressions] using hn (.chordDivision bits i q)

/-- Build the chart using nonzero evaluations of the finite guard family. -/
def chartFromExpressionValues (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hf : ∃ C : Rows, evaluatedMatrix X x = C * U4)
    (hn : ∀ g, (guardExpressions X g).evaluate x ≠ 0) : Chart (evaluatedMatrix X x) :=
  canonicalChart _ hf (reference_guards_from_expression_values X x hn).1

/-- Expression guards identify every real compatible factorizing competitor.
No supplied root certificate or chart is a premise. -/
theorem expression_guards_unique (X : ExpressionMatrix σ) (x : σ → ℝ) (Y : EdgeMatrix)
    (hf : ∃ C : Rows, evaluatedMatrix X x = C * U4)
    (hn : ∀ g, (guardExpressions X g).evaluate x ≠ 0)
    (hfY : ∃ C : Rows, Y = C * U4)
    (hdiag : ∀ e, Y e e = evaluatedMatrix X x e e)
    (hprod : ∀ e f, e ≠ f → Y e f * Y f e = evaluatedMatrix X x e f * evaluatedMatrix X x f e) :
    Y = evaluatedMatrix X x :=
  chart_unique _ _ (chartFromExpressionValues X x hf hn) hf hfY hdiag hprod

/-- The positive parameter locus on which the expression guards are defined and nonzero. -/
def guardLocus (X : ExpressionMatrix σ) : Set (σ → ℝ) := positiveLocus (guardExpressions X)

theorem guard_locus_reference_guards (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hx : x ∈ guardLocus X) :
    RationalGuards (evaluatedMatrix X x) ∧
      ∀ bits, BranchDefined (invariants (evaluatedMatrix X x))
        (canonicalRoots (evaluatedMatrix X x)) bits :=
  reference_guards_from_expression_values X x (fun g => (hx.2 g).2)

/-- Separate valid witnesses, possibly at boundary assignments, give a
simultaneous nonempty open locus of positive assignments with actual recipe
guards and every candidate expression safe. No simultaneous seed is assumed. -/
theorem nonempty_open_guard_locus [Finite σ] (X : ExpressionMatrix σ)
    (hw : ∀ g, ∃ x : σ → ℝ,
      (guardExpressions X g).ValidAt x ∧ (guardExpressions X g).evaluate x ≠ 0) :
    IsOpen (guardLocus X) ∧ (guardLocus X).Nonempty :=
  nonempty_open_positive_locus_of_valid _ hw

open K4SeedUniqueness

/-- The leaf evaluation/validity bridge alone is enough to reuse exact seed A
as a simultaneous valid/nonzero witness for every encoded guard. -/
theorem seedA_guard_family_witness (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x) (he : evaluatedMatrix X x = seedA) :
    ∀ g, (guardExpressions X g).ValidAt x ∧ (guardExpressions X g).evaluate x ≠ 0 := by
  apply guard_family_valid_nonzero X x hv
  · rw [he]
    exact seedA_rational_guards
  · rw [he]
    exact seedA_all_canonical_branches_defined

/-- Exact seed B also supplies every guard witness, including candidate safety
after the canonical second-root relabeling. -/
theorem seedB_guard_family_witness (X : ExpressionMatrix σ) (x : σ → ℝ)
    (hv : ∀ e f, (X e f).ValidAt x) (he : evaluatedMatrix X x = seedB) :
    ∀ g, (guardExpressions X g).ValidAt x ∧ (guardExpressions X g).evaluate x ≠ 0 := by
  apply guard_family_valid_nonzero X x hv
  · rw [he]
    exact seedB_rational_guards
  · rw [he]
    exact seedB_all_canonical_branches_defined

end
end CXS6106n.CanonicalGuardExpressions
