/-
Copyright (c) 2026 Dean Cureton and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dean Cureton, The Moving Sofa contributors, OpenAI
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateInputs
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega -- shake: keep

/-!
# Area certificate replay

A nonnegative squared angle determines which two endpoint products are needed
in each Taylor step. Combining the two outward divisions gives the same
integer interval endpoints as the original recurrence.
-/

@[expose] public section

namespace MovingSofa.GerverAreaCert.AreaReplay

open SI

/-- Fast product on the area grid for a nonnegative right interval. -/
def multiply (left right : SI) : SI :=
  let lo := left.lo * (if 0 ≤ left.lo then right.lo else right.hi)
  let hi := left.hi * (if 0 ≤ left.hi then right.hi else right.lo)
  ⟨lo / M, -((-hi) / M)⟩

private theorem imin_eq (a b : ℤ) : imin a b = min a b := by
  unfold imin
  split
  next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (le_of_not_ge h)).symm

private theorem imax_eq (a b : ℤ) : imax a b = max a b := by
  unfold imax
  split
  next h => exact (max_eq_right h).symm
  next h => exact (max_eq_left (le_of_not_ge h)).symm

private theorem lower_eq (value lo hi : ℤ) (ordered : lo ≤ hi) :
    min (value * lo) (value * hi) = value * (if 0 ≤ value then lo else hi) := by
  split
  next nonnegative => exact min_eq_left (mul_le_mul_of_nonneg_left ordered nonnegative)
  next negative => exact min_eq_right (mul_le_mul_of_nonpos_left ordered (le_of_not_ge negative))

private theorem upper_eq (value lo hi : ℤ) (ordered : lo ≤ hi) :
    max (value * lo) (value * hi) = value * (if 0 ≤ value then hi else lo) := by
  split
  next nonnegative => exact max_eq_right (mul_le_mul_of_nonneg_left ordered nonnegative)
  next negative => exact max_eq_left (mul_le_mul_of_nonpos_left ordered (le_of_not_ge negative))

private theorem multiply_eq (left right : SI) (orderedLeft : left.lo ≤ left.hi)
    (orderedRight : right.lo ≤ right.hi) (nonnegative : 0 ≤ right.lo) :
    multiply left right = SI.mul left right := by
  have low := mul_le_mul_of_nonneg_right orderedLeft nonnegative
  have high := mul_le_mul_of_nonneg_right orderedLeft (nonnegative.trans orderedRight)
  simp only [multiply, SI.mul, imin_eq, imax_eq]
  rw [min_eq_left (min_le_min low high), max_eq_right (max_le_max low high),
    lower_eq _ _ _ orderedRight, upper_eq _ _ _ orderedRight]

private theorem round_ordered (low high denominator : ℤ) (ordered : low ≤ high)
    (positive : 0 < denominator) : low / denominator ≤ -((-high) / denominator) := by
  apply (Int.ediv_le_ediv positive ordered).trans
  have h₁ := Int.ediv_mul_le high positive.ne'
  have h₂ := Int.ediv_mul_le (-high) positive.ne'
  have h := add_le_add h₁ h₂
  rw [← add_mul, add_neg_cancel] at h
  have sumNonpositive := nonpos_of_mul_nonpos_left h positive
  omega

private theorem multiply_ordered (left right : SI) (orderedLeft : left.lo ≤ left.hi)
    (orderedRight : right.lo ≤ right.hi) (nonnegative : 0 ≤ right.lo) :
    (multiply left right).lo ≤ (multiply left right).hi := by
  have low := mul_le_mul_of_nonneg_right orderedLeft nonnegative
  have high := mul_le_mul_of_nonneg_right orderedLeft (nonnegative.trans orderedRight)
  apply round_ordered _ _ _ _ (by decide)
  rw [← lower_eq _ _ _ orderedRight, ← upper_eq _ _ _ orderedRight]
  exact (min_le_left _ _).trans (low.trans (le_max_left _ _))

private theorem square_nonnegative (input : SI) (nonnegative : 0 ≤ input.lo) :
    0 ≤ (multiply input input).lo := by
  simp only [multiply, ite_eq_left nonnegative]
  exact Int.ediv_nonneg (mul_self_nonneg _) (by decide)

/-- Negate and divide an interval product, combining the two outward divisions. -/
def multiplyDivideNeg (term square : SI) (divisor : ℤ) : SI :=
  let lo := term.lo * (if 0 ≤ term.lo then square.lo else square.hi)
  let hi := term.hi * (if 0 ≤ term.hi then square.hi else square.lo)
  let combined := M * divisor
  ⟨(-hi) / combined, -(lo / combined)⟩

private theorem multiplyDivideNeg_eq (term square : SI) (divisor : ℤ) :
    multiplyDivideNeg term square divisor = neg (divn (multiply term square) divisor) := by
  simp only [multiplyDivideNeg, multiply, SI.neg, SI.divn, neg_neg,
    Int.ediv_ediv_of_nonneg (by decide : 0 ≤ M)]

private theorem step_ordered (term square : SI) (denominator : ℤ) (positive : 0 < denominator)
    (termOrdered : term.lo ≤ term.hi) (squareOrdered : square.lo ≤ square.hi)
    (squareNonnegative : 0 ≤ square.lo) :
    (multiplyDivideNeg term square denominator).lo ≤
      (multiplyDivideNeg term square denominator).hi := by
  rw [multiplyDivideNeg_eq]
  simp only [SI.neg, SI.divn, neg_le_neg_iff]
  exact round_ordered _ _ _ (multiply_ordered term square termOrdered
    squareOrdered squareNonnegative) positive

/-- Taylor iteration on the area grid using the nonnegative square. -/
def iterate (square input : SI) : ℕ → SI × SI × SI × SI
  | 0 => (input, one, input, one)
  | n + 1 =>
    let state := iterate square input n
    let sine := multiplyDivideNeg state.1 square (((2 * n + 2) * (2 * n + 3) : ℕ) : ℤ)
    let cosine := multiplyDivideNeg state.2.1 square (((2 * n + 1) * (2 * n + 2) : ℕ) : ℤ)
    (sine, cosine, add state.2.2.1 sine, add state.2.2.2 cosine)

private theorem iterate_eq (square input : SI) (squareOrdered : square.lo ≤ square.hi)
    (squareNonnegative : 0 ≤ square.lo) (inputOrdered : input.lo ≤ input.hi) (n : ℕ) :
    iterate square input n = trigIter square input n ∧
      (iterate square input n).1.lo ≤ (iterate square input n).1.hi ∧
      (iterate square input n).2.1.lo ≤ (iterate square input n).2.1.hi := by
  induction n with
  | zero =>
    exact ⟨rfl, inputOrdered, le_rfl⟩
  | succ n ih =>
    have first : 0 < 2 * n + 1 := by omega
    have second : 0 < 2 * n + 2 := by omega
    have third : 0 < 2 * n + 3 := by omega
    have sineDenominator : 0 < (((2 * n + 2) * (2 * n + 3) : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.mul_pos second third)
    have cosineDenominator : 0 < (((2 * n + 1) * (2 * n + 2) : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.mul_pos first second)
    refine ⟨?_, step_ordered _ _ _ sineDenominator ih.2.1 squareOrdered squareNonnegative,
      step_ordered _ _ _ cosineDenominator ih.2.2 squareOrdered squareNonnegative⟩
    simp only [iterate, trigIter, multiplyDivideNeg_eq]
    rw [multiply_eq _ _ ih.2.1 squareOrdered squareNonnegative,
      multiply_eq _ _ ih.2.2 squareOrdered squareNonnegative, ih.1]

/-- Compute the same area-grid trigonometric intervals using two endpoint products. -/
def trig (input : SI) : SI × SI :=
  if 0 ≤ input.lo ∧ input.lo ≤ input.hi then
    let state := iterate (multiply input input) input 20
    (⟨state.2.2.1.lo - 1, state.2.2.1.hi + 1⟩, ⟨state.2.2.2.lo - 1, state.2.2.2.hi + 1⟩)
  else trigZ input

/-- The specialized iteration computes the original area-grid interval endpoints. -/
theorem trig_eq (input : SI) : trig input = trigZ input := by
  unfold trig
  split
  next hi =>
    have h := (iterate_eq _ _ (multiply_ordered input input hi.2 hi.2 hi.1)
      (square_nonnegative input hi.1) hi.2 20).1
    rw [h, multiply_eq _ _ hi.2 hi.2 hi.1]
    rfl
  next => rfl

/-- Evaluate the phase and contact formulas using supplied trigonometric intervals. -/
def evalFromTrig (stage : ℕ) (t : SI) (kind : ℕ) (sc : SI × SI) : SI × SI :=
  let s := sc.1
  let c := sc.2
  let data : SI × SI × SI × SI × SI × SI :=
    if stage = 1 then
      (add (add (mul a1Z c) (mul a2Z s)) (ratI (-1) 1),
        add (add (mul (neg a2Z) c) (mul a1Z s)) (ratI (-1) 2),
        add (add (mul (imul (-2) a1Z) s) (mul (imul 2 a2Z) c)) (ratI 1 2),
        add (add (mul (imul 2 a1Z) c) (mul (imul 2 a2Z) s)) (ratI (-1) 1),
        k11Z, k12Z)
    else if stage = 2 then
      let f := add (add (divn (neg (mul t t)) 4) (mul b1Z t)) b2Z
      (f, add (add (divn t 2) (neg b1Z)) (ratI (-1) 1),
        add (add (ratI 1 1) (imul 2 b1Z)) (neg t),
        add f (ratI 1 2), k21Z, k22Z)
    else if stage = 3 then
      let f := sub c1Z t
      let g := add c2Z t
      (f, g, add (ratI (-1) 1) (neg g), add (ratI 1 1) f, k31Z, k32Z)
    else if stage = 4 then
      let g := add (add (divn (neg (mul t t)) 4) (mul d1Z t)) d2Z
      (add (add (neg (divn t 2)) d1Z) (ratI (-1) 1), g,
        add (neg g) (ratI (-1) 2),
        add (add (imul 2 d1Z) (ratI (-1) 1)) (neg t), k41Z, k42Z)
    else
      (add (add (mul e1Z c) (mul e2Z s)) (ratI (-1) 2),
        add (add (mul (neg e2Z) c) (mul e1Z s)) (ratI (-1) 1),
        add (add (ratI 1 1) (mul (imul (-2) e1Z) s)) (mul (imul 2 e2Z) c),
        add (add (mul (imul 2 e1Z) c) (mul (imul 2 e2Z) s)) (ratI (-1) 2),
        k51Z, k52Z)
  let f := data.1
  let g := data.2.1
  let al := data.2.2.1
  let be := data.2.2.2.1
  let kx := data.2.2.2.2.1
  let ky := data.2.2.2.2.2
  let x0 := add (sub (mul c f) (mul s g)) kx
  let y0 := add (add (mul s f) (mul c g)) ky
  let x1 := if kind = 1 ∨ kind = 2 then sub x0 (mul al s) else x0
  let y1 := if kind = 1 ∨ kind = 2 then add y0 (mul al c) else y0
  let x2 := if kind = 1 then add x1 c else x1
  let y2 := if kind = 1 then add y1 s else y1
  let x3 := if kind = 3 ∨ kind = 4 then sub x2 (mul be c) else x2
  let y3 := if kind = 3 ∨ kind = 4 then sub y2 (mul be s) else y2
  (if kind = 3 then sub x3 s else x3, if kind = 3 then add y3 c else y3)

private theorem evalFromTrig_eq (stage : ℕ) (t : SI) (kind : ℕ) :
    evalFromTrig stage t kind (trigZ t) = evalZ stage t kind := rfl

/-- Evaluate the original contact formulas using the specialized area-grid iteration. -/
def eval (stage : ℕ) (t : SI) (kind : ℕ) : SI × SI :=
  evalFromTrig stage t kind (trig t)

private theorem eval_eq (stage : ℕ) (t : SI) (kind : ℕ) :
    eval stage t kind = evalZ stage t kind := by
  rw [eval, trig_eq, evalFromTrig_eq]

/-- An area-grid contact at a sampled stage time. -/
def contact (index kind : ℕ) : SI × SI := eval (stageOf index) (ttZ index) kind

private theorem contact_eq (index kind : ℕ) : contact index kind = contactZ index kind :=
  eval_eq _ _ _

/-- Contact at the requested fan position. -/
def fan (index : ℕ) : SI × SI := contact (fanIdx index) (fanKind index)

/-- The fan anchor contact. -/
def anchor : SI × SI := contact (5 * NN) 3

/-- Compute the original fan determinant with the specialized contact evaluations. -/
def cross (index : ℕ) : SI :=
  sub (mul (sub (fan index).1 anchor.1) (sub (fan (index + 1)).2 anchor.2))
    (mul (sub (fan index).2 anchor.2) (sub (fan (index + 1)).1 anchor.1))

/-- The specialized fan determinant has the same endpoints as the original. -/
theorem cross_eq (index : ℕ) : cross index = crossZ index := by
  simp only [cross, fan, anchor, contact_eq, crossZ, fanZ, anchorZ]

/-- Compute the original covering rectangle area using the specialized evaluations. -/
def rectangle (row column : ℕ) : ℤ :=
  let left := rowBase row column
  let right := left + 1
  let kind := rowKind row
  let leftContact := contact left kind
  let rightContact := contact right kind
  let lo := if rowFwd row then leftContact.1.lo else rightContact.1.lo
  let hi := if rowFwd row then rightContact.1.hi else leftContact.1.hi
  let height := imax (eval (stageOf right) ⟨(ttZ left).lo, (ttZ right).hi⟩ kind).2.hi
    leftContact.2.hi
  imax 0 (hi - lo) * imax 0 height

/-- The specialized computation recovers the same signed integer rectangle area. -/
theorem rectangle_eq (row column : ℕ) : rectangle row column = rectAreaZ row column := by
  simp only [rectangle, contact_eq, eval_eq, rectAreaZ, rectLoZ, rectHiZ, rectHZ]

/-- Match the sign constructor before passing an integer to the next calculation. -/
def withInt (x : ℤ) (use : ℤ → α) : α :=
  Int.casesOn x (fun n => use (Int.ofNat n)) (fun n => use (Int.negSucc n))

private theorem withInt_eq (x : ℤ) (use : ℤ → α) : withInt x use = use x := by
  cases x <;> rfl

/-- Pass the four evaluated endpoints to the next step of an area sum. -/
def withContact (contact : SI × SI) (use : (SI × SI) → α) : α :=
  withInt contact.1.lo fun xLo =>
  withInt contact.1.hi fun xHi =>
  withInt contact.2.lo fun yLo =>
  withInt contact.2.hi fun yHi =>
    use (⟨xLo, xHi⟩, ⟨yLo, yHi⟩)

private theorem withContact_eq (contact : SI × SI) (use : (SI × SI) → α) :
    withContact contact use = use contact := by
  rcases contact with ⟨⟨xLo, xHi⟩, ⟨yLo, yHi⟩⟩
  simp only [withContact, withInt_eq]

/-- Traverse adjacent pairs, reusing the right contact as the next left contact. -/
def sumAdjacent (sample : ℕ → SI × SI) (area : ℕ → (SI × SI) → (SI × SI) → ℤ) :
    (start : ℕ) → (left : SI × SI) → (length : ℕ) → ℤ
  | _, _, 0 => 0
  | start, left, length + 1 =>
    withContact (sample (start + 1)) fun right =>
      area start left right + sumAdjacent sample area (start + 1) right length

/-- The traversal adds the same terms as the independent evaluations. -/
theorem sumAdjacent_eq (sample : ℕ → SI × SI)
    (area : ℕ → (SI × SI) → (SI × SI) → ℤ) (start length : ℕ) :
    sumAdjacent sample area start (sample start) length =
      ((List.range' start length).map fun i => area i (sample i) (sample (i + 1))).sum := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih =>
    simp only [sumAdjacent, withContact_eq, ih, List.range'_succ, List.map_cons, List.sum_cons]

/-- Compute a fan determinant using the contact points supplied by the traversal. -/
def crossFromContacts (center left right : SI × SI) : SI :=
  sub (mul (sub left.1 center.1) (sub right.2 center.2))
    (mul (sub left.2 center.2) (sub right.1 center.1))

/-- Sum the lower endpoints of a block of fan determinants. -/
def capBlock (start length : ℕ) : ℤ :=
  withContact anchor fun center =>
  withContact (fan start) fun left =>
    sumAdjacent fan (fun _ left right => (crossFromContacts center left right).lo)
      start left length

/-- The block sums the original lower endpoints. -/
theorem capBlock_eq (start length : ℕ) :
    capBlock start length = ((List.range' start length).map fun i => (crossZ i).lo).sum := by
  simp only [capBlock, withContact_eq, sumAdjacent_eq]
  have terms : (fun i => (crossFromContacts anchor (fan i) (fan (i + 1))).lo) =
      (fun i => (crossZ i).lo) := by
    funext i
    rw [← cross_eq]
    rfl
  rw [terms]

/-- Compute the area of a niche rectangle using its two supplied contacts. -/
def rectangleFromContacts (row index : ℕ) (left right : SI × SI) : ℤ :=
  let lo := if rowFwd row then left.1.lo else right.1.lo
  let hi := if rowFwd row then right.1.hi else left.1.hi
  let height := imax (eval (stageOf (index + 1)) ⟨(ttZ index).lo, (ttZ (index + 1)).hi⟩
    (rowKind row)).2.hi left.2.hi
  imax 0 (hi - lo) * imax 0 height

/-- Sum an adjacent block of niche rectangles. -/
def nicheBlock (row start length : ℕ) : ℤ :=
  let sample := fun column => contact (rowBase row column) (rowKind row)
  withContact (sample start) fun left =>
    sumAdjacent sample (fun column => rectangleFromContacts row (rowBase row column))
      start left length

/-- The block sums the original covering rectangles. -/
theorem nicheBlock_eq (row start length : ℕ) :
    nicheBlock row start length = ((List.range' start length).map (rectAreaZ row)).sum := by
  simp only [nicheBlock, withContact_eq, sumAdjacent_eq]
  have terms : (fun i => rectangleFromContacts row (rowBase row i)
      (contact (rowBase row i) (rowKind row)) (contact (rowBase row (i + 1)) (rowKind row))) =
      rectAreaZ row := by
    funext i
    rw [← rectangle_eq]
    have next : rowBase row (i + 1) = rowBase row i + 1 := by
      unfold rowBase
      rw [Nat.add_assoc]
    rw [next]
    rfl
  rw [terms]

/-- The successive Taylor terms alternate signs, so their magnitudes use one recurrence. -/
def magnitudeStep (square magnitude : SI) (divisor : ℤ) : SI :=
  let combined := M * divisor
  ⟨(magnitude.lo * square.lo) / combined, -((-(magnitude.hi * square.hi)) / combined)⟩

/-- Restore the sign of a Taylor term from its magnitude interval. -/
def orientTerm (positive : Bool) (magnitude : SI) : SI :=
  bif positive then magnitude else SI.neg magnitude

private theorem mul_choose_of_nonpos (value left right : ℤ) (nonpositive : value ≤ 0) :
    value * (if 0 ≤ value then left else right) = value * right := by
  split
  next nonnegative =>
    have zero : value = 0 := le_antisymm nonpositive nonnegative
    simp only [zero, zero_mul]
  next => rfl

private theorem orient_magnitudeStep (square magnitude : SI) (divisor : ℤ) (positive : Bool)
    (lo : 0 ≤ magnitude.lo) (hi : 0 ≤ magnitude.hi) :
    multiplyDivideNeg (orientTerm positive magnitude) square divisor =
      orientTerm (!positive) (magnitudeStep square magnitude divisor) := by
  cases positive
  · change multiplyDivideNeg (SI.neg magnitude) square divisor = _
    have first := mul_choose_of_nonpos (SI.neg magnitude).hi square.hi square.lo
      (show (SI.neg magnitude).hi ≤ 0 from neg_nonpos.mpr lo)
    have second := mul_choose_of_nonpos (SI.neg magnitude).lo square.lo square.hi
      (show (SI.neg magnitude).lo ≤ 0 from neg_nonpos.mpr hi)
    unfold multiplyDivideNeg
    rw [first, second]
    simp only [SI.neg, magnitudeStep, orientTerm, Bool.not_false, Bool.cond_true, neg_mul, neg_neg]
  · change multiplyDivideNeg magnitude square divisor = _
    unfold multiplyDivideNeg
    rw [ite_eq_left lo, ite_eq_left hi]
    simp only [SI.neg, magnitudeStep, orientTerm, Bool.not_true, Bool.cond_false, neg_neg]

private theorem magnitudeStep_nonnegative (square magnitude : SI) (divisor : ℤ)
    (positive : 0 < divisor) (squareLo : 0 ≤ square.lo) (squareHi : 0 ≤ square.hi)
    (lo : 0 ≤ magnitude.lo) (hi : 0 ≤ magnitude.hi) :
    0 ≤ (magnitudeStep square magnitude divisor).lo ∧
      0 ≤ (magnitudeStep square magnitude divisor).hi := by
  have denominator : 0 < M * divisor := mul_pos (by decide) positive
  refine ⟨Int.ediv_nonneg (mul_nonneg lo squareLo) denominator.le, ?_⟩
  change 0 ≤ -((-(magnitude.hi * square.hi)) / (M * divisor))
  apply neg_nonneg.mpr
  simpa only [Int.zero_ediv] using
    Int.ediv_le_ediv denominator (neg_nonpos.mpr (mul_nonneg hi squareHi))

/-- Upward rounding of a nonnegative integer quotient. -/
def ceilNatQuotient (numerator denominator : ℕ) : ℕ :=
  match numerator with
  | 0 => 0
  | smaller + 1 => smaller / denominator + 1

private theorem ceilNatQuotient_eq (numerator denominator : ℕ) (positive : 0 < denominator) :
    (ceilNatQuotient numerator denominator : ℤ) =
      -((-(numerator : ℤ)) / (denominator : ℤ)) := by
  cases denominator
  · exact (Nat.not_lt_zero _ positive).elim
  · cases numerator
    · simp only [ceilNatQuotient, Nat.cast_zero, neg_zero, Int.zero_ediv]
    · rfl

/-- Use natural-number arithmetic while the Taylor term magnitudes are nonnegative. -/
def magnitudeStepNat (square magnitude : SI) (divisor : ℕ) : SI :=
  let denominator := M.toNat * divisor
  ⟨(magnitude.lo.toNat * square.lo.toNat / denominator : ℕ),
    ceilNatQuotient (magnitude.hi.toNat * square.hi.toNat) denominator⟩

private theorem magnitudeStepNat_eq (square magnitude : SI) (divisor : ℕ) (positive : 0 < divisor)
    (squareLo : 0 ≤ square.lo) (squareHi : 0 ≤ square.hi)
    (termLo : 0 ≤ magnitude.lo) (termHi : 0 ≤ magnitude.hi) :
    magnitudeStepNat square magnitude divisor = magnitudeStep square magnitude (divisor : ℤ) := by
  have scale : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg (by decide)
  have denominator : 0 < M.toNat * divisor := Nat.mul_pos (by decide) positive
  simp only [magnitudeStepNat, magnitudeStep, Int.natCast_ediv, ceilNatQuotient_eq _ _ denominator,
    Nat.cast_mul, scale, Int.toNat_of_nonneg squareLo, Int.toNat_of_nonneg squareHi,
    Int.toNat_of_nonneg termLo, Int.toNat_of_nonneg termHi]

/-- Magnitudes of the current Taylor terms, their common sign, and both running sums. -/
structure MagnitudeIteration where
  /-- True for a nonnegative term and false for a nonpositive term. -/
  positive : Bool
  /-- Magnitude of the sine term. -/
  sine : SI
  /-- Magnitude of the cosine term. -/
  cosine : SI
  /-- Sum of all sine terms so far. -/
  sineSum : SI
  /-- Sum of all cosine terms so far. -/
  cosineSum : SI

/-- Iterate without testing the sign of each separately computed term endpoint. -/
def iterateMagnitudes (square input : SI) : ℕ → MagnitudeIteration
  | 0 => ⟨true, input, one, input, one⟩
  | n + 1 =>
    let previous := iterateMagnitudes square input n
    let positive := !previous.positive
    let sine := magnitudeStepNat square previous.sine ((2 * n + 2) * (2 * n + 3))
    let cosine := magnitudeStepNat square previous.cosine ((2 * n + 1) * (2 * n + 2))
    ⟨positive, sine, cosine, add previous.sineSum (orientTerm positive sine),
      add previous.cosineSum (orientTerm positive cosine)⟩

/-- Interpret an iteration state as the two signed terms and two sums. -/
def MagnitudeIteration.signed (state : MagnitudeIteration) : SI × SI × SI × SI :=
  (orientTerm state.positive state.sine, orientTerm state.positive state.cosine,
    state.sineSum, state.cosineSum)

private theorem iterateMagnitudes_eq (square input : SI)
    (squareLo : 0 ≤ square.lo) (squareHi : 0 ≤ square.hi)
    (inputLo : 0 ≤ input.lo) (inputHi : 0 ≤ input.hi) (n : ℕ) :
    let state := iterateMagnitudes square input n
    state.signed = iterate square input n ∧
      (0 ≤ state.sine.lo ∧ 0 ≤ state.sine.hi) ∧
      (0 ≤ state.cosine.lo ∧ 0 ≤ state.cosine.hi) := by
  induction n with
  | zero => exact ⟨rfl, ⟨inputLo, inputHi⟩, by
      change 0 ≤ one.lo ∧ 0 ≤ one.hi
      decide⟩
  | succ n ih =>
    let state := iterateMagnitudes square input n
    rcases ih with ⟨same, sineNonnegative, cosineNonnegative⟩
    have positive2 : (0 : ℕ) < 2 * n + 2 := by omega
    have positive3 : (0 : ℕ) < 2 * n + 3 := by omega
    have positive1 : (0 : ℕ) < 2 * n + 1 := by omega
    have sineDenominator : 0 < (((2 * n + 2) * (2 * n + 3) : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.mul_pos positive2 positive3)
    have cosineDenominator : 0 < (((2 * n + 1) * (2 * n + 2) : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.mul_pos positive1 positive2)
    have sameSine := magnitudeStepNat_eq square state.sine _ (Nat.mul_pos positive2 positive3)
      squareLo squareHi sineNonnegative.1 sineNonnegative.2
    have sameCosine := magnitudeStepNat_eq square state.cosine _ (Nat.mul_pos positive1 positive2)
      squareLo squareHi cosineNonnegative.1 cosineNonnegative.2
    simp only [iterateMagnitudes]
    change _ ∧ (0 ≤ (magnitudeStepNat square state.sine _).lo ∧
      0 ≤ (magnitudeStepNat square state.sine _).hi) ∧
      (0 ≤ (magnitudeStepNat square state.cosine _).lo ∧
      0 ≤ (magnitudeStepNat square state.cosine _).hi)
    rw [sameSine, sameCosine]
    refine ⟨?_, magnitudeStep_nonnegative _ _ _ sineDenominator squareLo squareHi
      sineNonnegative.1 sineNonnegative.2, magnitudeStep_nonnegative _ _ _
      cosineDenominator squareLo squareHi cosineNonnegative.1 cosineNonnegative.2⟩
    change state.signed = _ at same
    simp only [iterate]
    rw [← same]
    simp only [MagnitudeIteration.signed]
    rw [orient_magnitudeStep _ _ _ _ sineNonnegative.1 sineNonnegative.2,
      orient_magnitudeStep _ _ _ _ cosineNonnegative.1 cosineNonnegative.2]

/-- Compute the original trigonometric intervals by alternating the sign of each magnitude step. -/
def trigMagnitudes (input : SI) : SI × SI :=
  if 0 ≤ input.lo ∧ input.lo ≤ input.hi then
    let state := iterateMagnitudes (multiply input input) input 20
    (⟨state.sineSum.lo - 1, state.sineSum.hi + 1⟩,
      ⟨state.cosineSum.lo - 1, state.cosineSum.hi + 1⟩)
  else trigZ input

private theorem trigMagnitudes_eq (input : SI) : trigMagnitudes input = trig input := by
  unfold trigMagnitudes trig
  split_ifs with ordered
  · have squareLo := square_nonnegative input ordered.1
    have squareHi := squareLo.trans (multiply_ordered _ _ ordered.2 ordered.2 ordered.1)
    have same := (iterateMagnitudes_eq _ _ squareLo squareHi ordered.1
      (ordered.1.trans ordered.2) 20).1
    exact congrArg (fun (value : SI × SI × SI × SI) =>
      ((⟨value.2.2.1.lo - 1, value.2.2.1.hi + 1⟩ : SI),
        (⟨value.2.2.2.lo - 1, value.2.2.2.hi + 1⟩ : SI)))
      same
  · rfl

/-- Evaluate a contact using the common magnitude recurrence for sine and cosine. -/
def evalMagnitudes (stage : ℕ) (time : SI) (kind : ℕ) : SI × SI :=
  evalFromTrig stage time kind (trigMagnitudes time)

private theorem evalMagnitudes_eq (stage : ℕ) (time : SI) (kind : ℕ) :
    evalMagnitudes stage time kind = eval stage time kind := by
  simp only [evalMagnitudes, eval, trigMagnitudes_eq]

/-- A sample contact using the common magnitude recurrence. -/
def contactMagnitudes (index kind : ℕ) : SI × SI :=
  evalMagnitudes (stageOf index) (ttZ index) kind

private theorem contactMagnitudes_eq (index kind : ℕ) :
    contactMagnitudes index kind = contact index kind :=
  evalMagnitudes_eq _ _ _

/-- Check the lower area sum using magnitude-only Taylor steps. -/
def capBlockMagnitudes (start length : ℕ) : ℤ :=
  let sample := fun index => contactMagnitudes (fanIdx index) (fanKind index)
  withContact (contactMagnitudes (5 * NN) 3) fun center =>
  withContact (sample start) fun left =>
    sumAdjacent sample (fun _ left right => (crossFromContacts center left right).lo)
      start left length

/-- The same cap sum is obtained with magnitude-only Taylor steps. -/
theorem capBlockMagnitudes_eq (start length : ℕ) :
    capBlockMagnitudes start length = capBlock start length := by
  simp only [capBlockMagnitudes, capBlock, contactMagnitudes_eq]
  rfl

/-- Check a niche rectangle using magnitude-only Taylor steps at its spanning interval. -/
def rectangleMagnitudes (row index : ℕ) (left right : SI × SI) : ℤ :=
  let lo := if rowFwd row then left.1.lo else right.1.lo
  let hi := if rowFwd row then right.1.hi else left.1.hi
  let height := imax (evalMagnitudes (stageOf (index + 1))
    ⟨(ttZ index).lo, (ttZ (index + 1)).hi⟩ (rowKind row)).2.hi left.2.hi
  imax 0 (hi - lo) * imax 0 height

private theorem rectangleMagnitudes_eq (row index : ℕ) (left right : SI × SI) :
    rectangleMagnitudes row index left right = rectangleFromContacts row index left right := by
  simp only [rectangleMagnitudes, rectangleFromContacts, evalMagnitudes_eq]

/-- Check a niche block using the common magnitude recurrence. -/
def nicheBlockMagnitudes (row start length : ℕ) : ℤ :=
  let sample := fun column => contactMagnitudes (rowBase row column) (rowKind row)
  withContact (sample start) fun left =>
    sumAdjacent sample (fun column => rectangleMagnitudes row (rowBase row column))
      start left length

/-- The same niche sum is obtained with magnitude-only Taylor steps. -/
theorem nicheBlockMagnitudes_eq (row start length : ℕ) :
    nicheBlockMagnitudes row start length = nicheBlock row start length := by
  have same : (fun column ↦ rectangleMagnitudes row (rowBase row column)) =
      (fun column ↦ rectangleFromContacts row (rowBase row column)) :=
    funext fun column ↦ funext (fun left ↦ funext fun right ↦
      rectangleMagnitudes_eq row (rowBase row column) left right)
  simp only [nicheBlockMagnitudes, nicheBlock, contactMagnitudes_eq, same]

end MovingSofa.GerverAreaCert.AreaReplay
