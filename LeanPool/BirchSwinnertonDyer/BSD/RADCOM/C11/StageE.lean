/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Admissibility
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Probe
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.FrameSet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Borel

/-! # Probes, events and validity for stage E -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open C12 C11EC CategoryTheory Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

variable {C : Sheet} [C.Tensor] [C.Length] [C.Ranked]

/-- Frame data with successful and failed selection events. -/
structure StageE (W : C.Ob) (a : ℕ) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  /-- The set of frames indexed by `I`. -/
  S : FrameSet a I
  /-- The label on word endomorphisms recording a boolean and a frame. -/
  U : Label (W.word I).End (Bool × S.Val)
  /-- The label on endomorphisms of the doubled word object with values in relative rotations. -/
  R : Label (W.word I * W.word I).End (Rot a)

namespace StageE

variable {W : C.Ob} {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

section Mark

/-- The marking morphism given by the first axis of column `i`. -/
def marks (i : I) : mp (I × Fin 2) ⟶ M := axis (i,0)

/-- The integer combination `∑ i, x i • marks i` of markings. -/
def mark (x : I → ℤ) : mp (I × Fin 2) ⟶ M :=
  ∑ i, x i • marks i

/-- The coordinate morphism selecting the left summand of the doubled index set `I ⊕ I`. -/
def left : mp ((I ⊕ I) × Fin 2) ⟶ mp (I × Fin 2) :=
  C11EC.rename (Word.splitCoord (.refl (I ⊕ I)) (Fin 2) ∘ Sum.inl)

/-- The coordinate morphism selecting the right summand of the doubled index set `I ⊕ I`. -/
def right : mp ((I ⊕ I) × Fin 2) ⟶ mp (I × Fin 2) :=
  C11EC.rename (Word.splitCoord (.refl (I ⊕ I)) (Fin 2) ∘ Sum.inr)

/-- The theta line pulled back along `mark x`. -/
def unaryLine (x : I → ℤ) : AG.Line (mp (I × Fin 2)) :=
  theta.pull (mark x)

/-- The theta line pulled back along the sum of `mark x` on the left copy and `mark y` on the right
copy. -/
def pairLine (x y : I → ℤ) : AG.Line (mp ((I ⊕ I) × Fin 2)) :=
  theta.pull ((left ≫ mark x) + (right ≫ mark y))

end Mark

/-- The plane probe with the unit phase of `z` and coordinates `fstDir` scaled by `‖z‖`. -/
def probe (z : ℍ) : PProbe := ⟨polarQ z, fun j => fstDir j * ‖z‖⟩

@[simp] theorem probe_zero : probe 0 = 0 := by
  apply PProbe.ext
  · exact polarQ_zero
  · funext j; simp [probe]

theorem probe_quat (z : ℍ) (j) :
    (probe z).x j • ((probe z).q : ℍ) = (fstDir j : ℝ) • z := by
  simp only [probe, mul_smul, norm_smul_polarQ]

/-- The family using `probe z` in every column. -/
def unaryProbe (z : ℍ) : I → PProbe := fun _ => probe z

/-- The family on `I ⊕ I` using `probe z` on the left copy and `probe z'` on the right. -/
def pairProbe (z z' : ℍ) : I ⊕ I → PProbe :=
  Sum.elim (unaryProbe z) (unaryProbe z')

variable (e : StageE W a I)

/-- The value space for pairs: two flagged values of `e.S` together with a rotation. -/
abbrev PairVal := ((Bool × e.S.Val) × (Bool × e.S.Val)) × Rot a

/-- Joint frame and rotation label on pair tensor. -/
def joint : Label (W.word I * W.word I).End e.PairVal :=
  (e.U.tensor e.U).pair e.R

/-- Joint label on pair word. -/
def pair : Label (W.word (I ⊕ I)).End e.PairVal :=
  e.joint.push _ (W.wordSplit (.refl (I ⊕ I))).inv

/-- The set of flagged values whose boolean flag is true. -/
def good : Set (Bool × e.S.Val) := {b | b.1 = true}

/-- The cut of the success event in `e.U`. -/
def success : C.Cut := e.U.cut e.good

/-- Area of successful unary event. -/
def liftEvent (H : Set e.S.Val) : Set (Bool × e.S.Val) :=
  e.good ∩ Prod.snd ⁻¹' H

/-- Area of successful pair event within the joint pair label. -/
def liftPair (H : Set e.S.PairVal) : Set e.PairVal :=
  ((Prod.fst ∘ Prod.fst) ⁻¹' e.good) ∩ ((Prod.snd ∘ Prod.fst) ⁻¹' e.good) ∩
    ((fun p => ((p.1.1.2,p.1.2.2),p.2)) ⁻¹' H)

/-- The set of values whose vector evaluated at `x` has squared norm greater than `t`. -/
def high (x : I → ℤ) (t : ℝ) : Set e.S.Val :=
  {y | t < ‖y.val.vec (fun i => x i)‖ ^ 2}

theorem measurableSet_good : MeasurableSet e.good :=
  (measurableSet_singleton true).preimage measurable_fst

theorem measurableSet_liftEvent {H} (h : MeasurableSet H) :
    MeasurableSet (e.liftEvent H) :=
  e.measurableSet_good.inter (h.preimage measurable_snd)

theorem measurableSet_liftPair {H} (h : MeasurableSet H) :
    MeasurableSet (e.liftPair H) := by
  exact ((e.measurableSet_good.preimage (measurable_fst.comp measurable_fst)).inter
    (e.measurableSet_good.preimage (measurable_snd.comp measurable_fst))).inter
      (h.preimage (by fun_prop))

theorem measurableSet_high (x) (t) : MeasurableSet (e.high x t) := by
  apply (isOpen_lt continuous_const _).measurableSet
  simp only [QMat.vec_def]
  fun_prop

variable [C.Ab]

/-- The subobject of the word object cut out by the success cut. -/
def carrier : C.Ob := (W.word I).sub e.success

/-- The inclusion arrow of the success subobject into the word object. -/
def incl : C.Arr := (W.word I).incl e.success

/-- Induced unitary label on the successful summand tensor square. -/
def rel : Label (e.carrier * e.carrier).End (Rot a) :=
  e.R.pull _ (e.incl * e.incl)

variable [C.Linear KB] (w : Words W PProbe) (P : WordOps W)

/-- Validity conditions for the data: admissible labels, positive success length, commutation,
intertwining, cocycle and optimality. -/
structure Valid : Prop where
  unary_adm : P.Adm w e.U
  pos : 0 < len e.success
  comm : e.R.Commutes (e.U.tensor e.U)
  pair_adm : P.Adm w e.pair
  intertwines : e.rel.Intertwines e.R (e.incl * e.incl)
  cocycle : e.rel.IsCocycle
  high_opt (x : I → ℤ) (t : ℝ) :
    let D := P.evalD w (unaryProbe 1) (unaryLine x)
    let H := e.U.cut (e.liftEvent (e.high x t))
    D.Reg H ∧ ∀ V, V ≤ e.success → D.Reg V → D.score t V ≤ D.score t H
  pair_bound (x y : I → ℤ) (z z' : ℍ)
      (H : Set e.S.PairVal) (hH : MeasurableSet H) (bnd : ℝ)
      (h : ∀ p ∈ H, ‖e.S.pairRead z z' p (fun i => x i) (fun i => y i)‖^2 ≤ bnd) :
    let D := P.evalD w (pairProbe z z') (pairLine x y)
    let V := e.pair.cut (e.liftPair H)
    D.deg V ≤ len V * bnd

end StageE
end OAI.NumberTheory.BSD.RADCOM.C11
