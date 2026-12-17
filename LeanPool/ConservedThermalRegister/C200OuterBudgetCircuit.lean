/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200OuterDepthBound

/-! # One fixed nonnegative-coefficient polynomial in physical depth
The constructor syntax is deliberately independent of Mathlib polynomial imports. Its numeric
interpretation reduces definitionally to the complete published v37 upper cost expression.
The evaluator can be transferred through any interpretation preserving these five polynomial
operations. -/
@[expose] public section
namespace C200.Protected.ArrayCore.FormalBudget
/-- A univariate nonnegative polynomial written as an arithmetic circuit. Exponents are
constants. -/
inductive Form where
  | x | lit (n : Nat) | plus (f g : Form) | times (f g : Form) | power (f : Form) (n : Nat)
instance {n : Nat} : OfNat Form n := ⟨.lit n⟩
instance : Add Form := ⟨.plus⟩
instance : Mul Form := ⟨.times⟩
instance : HPow Form Nat Form := ⟨.power⟩

/-- Evaluate this arithmetic circuit in a supplied algebra. -/
def interpret {A : Type u} (x : A) (lit : Nat → A) (plus times : A → A → A)
    (power : A → Nat → A) : Form → A
  | .x => x
  | .lit n => lit n
  | .plus f g => plus (interpret x lit plus times power f) (interpret x lit plus times power g)
  | .times f g => times (interpret x lit plus times power f) (interpret x lit plus times power g)
  | .power f n => power (interpret x lit plus times power f) n

/-- Unary polynomial function of physical depth. -/
def atDepth (d : Nat) : Form → Nat := interpret d id (· + ·) (· * ·) (· ^ ·)

/-- Ring-polynomial evaluation, or any interpretation preserving the displayed operations,
commutes with this circuit; no property of the underlying decoder is assumed. -/
theorem evaluation_commutes {A : Type u} (x : A) (lit : Nat → A)
    (plus times : A → A → A) (power : A → Nat → A)
    (ev : A → Nat) (d : Nat) (hx : ev x = d) (hc : ∀ n, ev (lit n) = n)
    (ha : ∀ a b, ev (plus a b) = ev a + ev b)
    (hm : ∀ a b, ev (times a b) = ev a * ev b)
    (hp : ∀ a n, ev (power a n) = (ev a) ^ n) (p : Form) :
    ev (interpret x lit plus times power p) = atDepth d p := by
  induction p with
  | x => exact hx
  | lit n => exact hc n
  | plus _ _ i j => exact by rw [interpret, ha, i, j]; rfl
  | times _ _ i j => exact by rw [interpret, hm, i, j]; rfl
  | power _ n i => exact (hp ..).trans (congrArg (· ^ n) i)

namespace Circuit
/-- The complete outer cost polynomial at geometry exponent M, fixed before D is chosen. -/
def depthCap (M : Nat) : Form :=
  let preadCap (w n : Form) : Form :=
    (2 * n + 2) * (w + 3)

  let prowWidth (w n : Form) : Form :=
    (n + 1) * (w + 2)

  let pdotCap (w n : Form) : Form :=
    n * (2 * preadCap w n + w + 2) + 1 + n * (w + 2) + n * (n + 1) + 2 * prowWidth w n

  let pcopyCap (w target source : Form) : Form :=
    target * (preadCap w source + w + 2) + 1 + target * (w + 2) + target * (target + 1)

  let prowReductionCap (w n : Form) : Form :=
    let c := preadCap w (n + 1)
    n * (2 * c + w + 2) + 1 + n * (w + 2) + n * (n + 1) + 2 * c + 4 * (w + 2)

  let ppivotCap (w n rows : Form) : Form :=
    rows * (preadCap w (n + 1) + prowWidth w (n + 1) + 1) + 1

  let psweepCap (w n rows : Form) : Form :=
    rows * (prowReductionCap w n + prowWidth w n + 2) + 1

  let pbackCap (w n : Form) : Form :=
    pcopyCap w n (n + 1) + pdotCap w n + preadCap w (n + 1) + 4 * (w + 2)

  let pstageCap (w n rows : Form) : Form :=
    ppivotCap w n rows + psweepCap w n rows + pbackCap w n + pcopyCap w (n + 1) n

  let ppowerStage (w n : Form) : Form :=
    pcopyCap w (n + 1) n + 3 * (w + 2)

  let pmakeCap (w b t : Form) : Form :=
    b * ppowerStage w b + t * ppowerStage w t +
    (b + t) * (preadCap w b + preadCap w t + 3 * (w + 2) + w + 2) + 1 +
    (b + t) * (w + 2) + (b + t) * (b + t + 1) + 3 * (w + 2)

  let pmatrixCap (w k t n : Form) : Form :=
    n * (pmakeCap w (k + t) t + preadCap w n + preadCap w n + prowWidth w ((k + t) + t) + 2) + 1 +
      n * (n + 1)

  let plowerCap (w k t : Form) : Form :=
    let n := k + t
    n * (preadCap w (n + 1) + preadCap w t + 2 * (n + 1) + w + 2) + 1 + n * (w + 2) + n * (n + 1)

  let pquotStageCap (w k t : Form) : Form :=
    preadCap w ((k + 1) + t) + plowerCap w k t + pcopyCap w (k + 1) k

  let pouterCap (w k t n : Form) : Form :=
    let dim := (k + t) + t
    pmatrixCap w k t n + dim * pstageCap w dim n + pcopyCap w t dim +
      pcopyCap w (k + t) dim + k * pquotStageCap w k t + 2 * prowWidth w n

  let pscalarStage (rows n : Form) : Form :=
    rows * (2 * (n + 1) + 2) + 2 * (n + 1)

  let pmatrixScalars (k t n : Form) : Form :=
    n * (k + 4 * t + 1)

  let pmonicScalars (k t : Form) : Form :=
    2 * k * t

  let pscalarCap (k t n : Form) : Form :=
    pmatrixScalars k t n + ((k + t) + t) * pscalarStage n ((k + t) + t) + pmonicScalars k t

  let pinverseCapAt (q w : Form) : Form :=
    q * (10 * w * w + w + 1)

  let pprimitiveCapAt (q w : Form) : Form :=
    w + 1 + pinverseCapAt q w + 10 * w * w + w + 1

  let psetupCapAt (q w : Form) : Form :=
    q * (q * (w + 1 + pinverseCapAt q w + 1) + 1 + 1)
  let D := Form.x
  let q := (2 * (D + 1)) ^ M
  pouterCap q D D D + psetupCapAt q q + pscalarCap D D D * pprimitiveCapAt q q

end Circuit
/-- Exact all-depth identification with the v37 budget, not a growth-rate estimate. -/
theorem depthCap_exact (M D : Nat) : atDepth D (Circuit.depthCap M) = originalDepthOuterCap M D :=
  rfl
/-- Evaluate a concrete list of nonnegative coefficients in ascending degree. -/
def horner (d : Nat) : List Nat → Nat
  | [] => 0
  | a :: p => a + d * horner d p

/-- Coefficient-wise addition, padding the shorter list with trailing zeroes. -/
def addCoeffs : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addCoeffs p q

private theorem evAdd (d : Nat) (p q : List Nat) :
    horner d (addCoeffs p q) = horner d p + horner d q := by
  induction p generalizing q with
  | nil => simp [horner, addCoeffs]
  | cons a p ih =>
    cases q with
    | nil => simp [horner, addCoeffs]
    | cons b q => simp [horner, addCoeffs, ih, Nat.mul_add]; omega

/-- Ordinary convolution of nonnegative coefficients in ascending powers. -/
def multCoeffs : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => addCoeffs (q.map (a * ·)) (0 :: multCoeffs p q)

private theorem evScale (d a : Nat) (p : List Nat) :
    horner d (p.map (a * ·)) = a * horner d p := by
  induction p with
  | nil => simp [horner]
  | cons b p ih => simp only [List.map_cons, horner, ih, Nat.mul_add]; ac_rfl

private theorem evMul (d : Nat) (p q : List Nat) :
    horner d (multCoeffs p q) = horner d p * horner d q := by
  induction p with
  | nil => simp [horner, multCoeffs]
  | cons a p ih =>
    simp only [multCoeffs, evAdd, evScale, horner, Nat.zero_add, ih, Nat.add_mul]; ac_rfl

/-- Raise a coefficient list to a fixed natural power. -/
def powCoeffs (p : List Nat) : Nat → List Nat
  | 0 => [1]
  | n + 1 => multCoeffs (powCoeffs p n) p

private theorem evPow (d : Nat) (p : List Nat) (n : Nat) :
    horner d (powCoeffs p n) = (horner d p) ^ n := by
  induction n with
  | zero => simp [horner, powCoeffs]
  | succ n ih => simp [powCoeffs, evMul, ih, Nat.pow_succ]

/-- At fixed M the coefficient vector is constructed before physical depth D or any report is
known. -/
def originalDepthCoeffs (M : Nat) : List Nat :=
  interpret [0, 1] (fun c => [c]) addCoeffs multCoeffs powCoeffs (Circuit.depthCap M)

/-- Concrete all-depth certification: the v37 cap is exactly this Horner polynomial in D. -/
theorem coeffs_exact (M D : Nat) : horner D (originalDepthCoeffs M) = originalDepthOuterCap M D
  := by
  exact (evaluation_commutes [0, 1] (fun c => [c]) addCoeffs multCoeffs powCoeffs (horner D) D
    (by simp [horner]) (by simp [horner]) (evAdd D) (evMul D) (evPow D) (Circuit.depthCap M)).trans
    (depthCap_exact M D)
end C200.Protected.ArrayCore.FormalBudget
end
