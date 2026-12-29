/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Mobile.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Finite-dimensional state transitions and memory coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

/-- Bundle the data constant through the proof. -/
structure Layout extends Config where
  /-- The index type `B` of `Layout`. -/
  B : Type
  /-- The index type `J` of `Layout`. -/
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ

namespace Layout

attribute [instance] finB finJ decB decJ nonemptyJ

variable (e : Layout)

instance : Nonempty e.B := Fintype.card_pos_iff.mp e.valid.b_pos

instance : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩

instance : Coe Layout Config := ⟨Layout.toConfig⟩

/-- The `Layout` value assembled from `ZMod e.n`. -/
abbrev Z := ZMod e.n
/-- The `Layout` value assembled from `Sample e.B e`. -/
abbrev SampleIdx := Sample e.B e
/-- The `Layout` value assembled from `e.B ⊕ e.B`. -/
abbrev Memory := e.B ⊕ e.B
/-- The `Layout` value assembled from `e.B ⊕ e.Memory`. -/
abbrev JointIdx := e.B ⊕ e.Memory
/-- The `Layout` value assembled from `e.D e.B`. -/
abbrev deg := e.D e.B
/-- The `Layout` value assembled from `Mon e.JointIdx e.deg`. -/
abbrev MonIdx := Mon e.JointIdx e.deg

/-- Range for one carry guess. -/
def carryRadius : ℤ := ⌈exp (5 * e.s : ℝ)⌉

/-- The `Layout` value assembled from `↥(Finset.Icc (-e.carryRadius) e.carryRadius)`. -/
abbrev Carry := ↥(Finset.Icc (-e.carryRadius) e.carryRadius)

/-- The `Layout` value assembled from `Matrix e.B e.B e.Z`. -/
abbrev Clock := Matrix e.B e.B e.Z

/-- The `Slot` construction for `Layout`. -/
@[ext]
structure Slot where
  /-- The `Slot` parameter `tag`, with type `e.SampleIdx`. -/
  tag : e.SampleIdx
  /-- The map `u` in the `Slot` data, with type `e.B → e.Z`. -/
  u : e.B → e.Z
  /-- The state index type of `Slot`, with type `e.Clock`. -/
  S : e.Clock
  /-- The map `guess` in the `Slot` data, with type `Bool → e.B → e.Carry`. -/
  guess : Bool → e.B → e.Carry
deriving DecidableEq

/-- The `Layout` value assembled from `Bool → e.B → e.Carry`. -/
abbrev Guess := Bool → e.B → e.Carry

/--
The `Layout` value assembled from `(s.tag, s.u, s.S, s.guess) invFun p := ⟨p.1, p.2.1, p.2.2.1,
p.2.2.2⟩`.
-/
def slotEquiv :
    e.Slot ≃ e.SampleIdx × (e.B → e.Z) × e.Clock × e.Guess where
  toFun s := (s.tag, s.u, s.S, s.guess)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

instance : Fintype e.Slot := Fintype.ofEquiv _ e.slotEquiv.symm

/-- The `Layout` value assembled from `e.Slot × e.J`. -/
abbrev Sector := e.Slot × e.J
/-- The `Layout` value assembled from `e.Sector × e.MonIdx`. -/
abbrev Full := e.Sector × e.MonIdx

/-- Parameters controlling our exact instructions. -/
structure Control (R : Type) where
  /-- coefficients for reads -/
  speed : Bool → e.B → e.Memory → R
  /-- writer matrix -/
  pen : Matrix e.B e.B R

/-- Input to the compilation. `move` is indexed by source vertex and path choice. -/
structure Machine (R : Type) where
  /-- The map `tagLabel` in the `Machine` data, with type `e.SampleIdx → e.B → e.Z`. -/
  tagLabel : e.SampleIdx → e.B → e.Z
  /-- The map `handle` in the `Machine` data, with type `Bool → e.J → GL e.B e.Z`. -/
  handle : Bool → e.J → GL e.B e.Z
  /-- The `Machine` parameter `r`, with type `e.B`. -/
  r : e.B
  /-- The map `η` in the `Machine` data, with type `e.SampleIdx → e.B → R`. -/
  η : e.SampleIdx → e.B → R
  /--
  The map `move` in the `Machine` data, with type `Bool → e.B → Matrix (e.J × e.MonIdx) (e.J ×
  e.MonIdx) R`.
  -/
  move : Bool → e.B → Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
  /-- The `Machine` parameter `ctl`, with type `e.Control R`. -/
  ctl : e.Control R

/-- Elementary instruction. -/
inductive Inst
  | step (src : Bool) (a : e.B)
  | scan (phase : Bool) (a : e.B)
  | pulse (reverse : Bool)
  | write

variable {e} {R : Type}

/-- The `src` construction for `Inst`. -/
@[simp]
def Inst.src : e.Inst → Bool
  | .step v _ => v
  | .scan .. => true
  | .pulse .. => false
  | .write => false

/-- The `dst` construction for `Inst`. -/
@[simp]
def Inst.dst : e.Inst → Bool
  | .step v _ => !v
  | .scan .. => true
  | .pulse .. => false
  | .write => false

/-- Instruction lists are stored in product order (reversed execution order). -/
def scanList (phase : Bool) (a : e.B) : List e.Inst :=
  [.step true a, .scan phase a, .step false a]

variable (e)

/-- Each sweep is a composition of `scanList`s in an arbitrarily chosen order. -/
def sweepList (phase : Bool) : List e.Inst :=
  (Finset.univ : Finset e.B).toList.flatMap (scanList phase)

/-- Full program. -/
def recipe : List e.Inst :=
  [.write, .pulse true] ++ e.sweepList true ++
  [.pulse false] ++ e.sweepList false ++ [.write]

variable {e}

/-- The `Layout` value assembled from `if b then -x else x`. -/
def signed {X : Type*} [Neg X] (b : Bool) (x : X) : X :=
  if b then -x else x

namespace Machine

variable (m : e.Machine R)

/-- The `Machine` value assembled from `(m.handle v i.2).val *ᵥ i.1.u`. -/
def position (v : Bool) (i : e.Sector) : e.B → e.Z :=
  (m.handle v i.2).val *ᵥ i.1.u

/--
The `Machine` value assembled from `let g := (m.handle false i.2)⁻¹.val let x := m.tagLabel i.1.tag
({ i.1 with u := i.1.u + signed b (g *ᵥ …`.
-/
def pulseFn (b : Bool) (i : e.Sector) : e.Sector :=
  let g := (m.handle false i.2)⁻¹.val
  let x := m.tagLabel i.1.tag
  ({ i.1 with
     u := i.1.u + signed b (g *ᵥ x)
     S := i.1.S + signed b g }, i.2)

/--
The `Machine` value assembled from `m.pulseFn b invFun := m.pulseFn (!b) left_inv i := by cases b
<;> simp [pulseFn, signed] right_inv i := …`.
-/
def pulsePerm (b : Bool) : Equiv.Perm e.Sector where
  toFun := m.pulseFn b
  invFun := m.pulseFn (!b)
  left_inv i := by cases b <;> simp [pulseFn, signed]
  right_inv i := by cases b <;> simp [pulseFn, signed]

end Machine

/-- Place a matrix on each sector, rerouted along a permutation. -/
def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0

/-- Replicate a matrix on the right pair of coordinates. -/
def copied {S I V U : Type} [DecidableEq S] [Zero R]
    (A : Matrix (I × V) (I × U) R) : Matrix ((S × I) × V) ((S × I) × U) R :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then A (i.1.2, i.2) (j.1.2, j.2) else 0

variable [CommRing R]

/-- Joint monomial matrix of a register shift. -/
def shiftMat (b : e.B → R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg 1 (Sum.elim b 0)

/-- Joint monomial matrix of a memory translation linear in z plus constant. -/
def readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 0 M 1) (Sum.elim 0 b)

/-- Joint monomial matrix adding to z a linear function of y. -/
def writeMat (P : Matrix e.B e.B R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 (Matrix.fromCols 0 P) 0 1) 0

namespace Machine

variable (m : e.Machine R)

/-- Coefficient matrix for a read. -/
def scanM (b : Bool) (a : e.B) : Matrix e.Memory e.B R :=
  Matrix.of fun i j => if j = m.r then m.ctl.speed b a i * e.n else 0

/-- Constant scalar for a read: lift minus n times guess. -/
def scanCarry (b : Bool) (a : e.B) (s : e.Sector) : R :=
  (m.position true s m.r).val - (e.n : R) * (s.1.guess b a).val

/--
The `Machine` value assembled from `readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)`.
-/
def scanMat (b : Bool) (a : e.B) (s : e.Sector) : Matrix e.MonIdx e.MonIdx R :=
  readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)

/-- Matrix implementing one instruction. -/
def op : e.Inst → Matrix e.Full e.Full R
  | .step v a => copied (m.move v a)
  | .scan b a => routed 1 (m.scanMat b a)
  | .pulse b => routed (m.pulsePerm b) fun s => shiftMat (signed b (m.η s.1.tag))
  | .write => routed 1 fun _ => writeMat m.ctl.pen

/-- Composite instruction. -/
def run (li : List e.Inst) : Matrix e.Full e.Full R :=
  (li.map m.op).prod

/-- Entire gate (joint indices). -/
def full : Matrix e.Full e.Full R := m.run e.recipe

end Machine

/-! ### Instantiation and polynomial presentation -/

variable (e)

/-- The `Layout` value assembled from `World e.B e e.J`. -/
abbrev WorldData := World e.B e e.J
/-- The `Layout` value assembled from `Samples e.B e`. -/
abbrev SampleData := Samples e.B e

variable {e}

/-- Load a machine with a specialization of arithmetic world and samples. -/
def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl

section

variable (w : e.WorldData) (z : e.SampleData)

/-- The cases of `Param`: `move`, `sample`, `speed`, `pen`. -/
inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)

/-- The polynomial version is obtained by taking `σ = C`, `t = X`. -/
def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩

/-- The `Layout` value assembled from `family w z MvPolynomial.C MvPolynomial.X`. -/
def polyMachine : e.Machine (MvPolynomial (Param w z) qbar) :=
  family w z MvPolynomial.C MvPolynomial.X

end

/-! ### Some basic API -/

@[simp] lemma signed_false {X : Type*} [Neg X] (x : X) : signed false x = x := rfl
@[simp] lemma signed_true {X : Type*} [Neg X] (x : X) : signed true x = -x := rfl

lemma signed_add {X : Type*} [AddCommGroup X] (b) (x y : X) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [add_comm]

lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

@[simp] lemma pulsePerm_tag : (m.pulsePerm b i).1.tag = i.1.tag := rfl
@[simp] lemma pulsePerm_guess : (m.pulsePerm b i).1.guess = i.1.guess := rfl
@[simp] lemma pulsePerm_j : (m.pulsePerm b i).2 = i.2 := rfl
lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl

@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]

lemma pulsePerm_symm : (m.pulsePerm b).symm = m.pulsePerm (!b) := by
  ext j : 1
  rfl

lemma pulsePerm_cancel : m.pulsePerm true (m.pulsePerm false i) = i :=
  (m.pulsePerm false).symm_apply_apply i

end

variable (m : e.Machine R)

@[simp] lemma run_nil : m.run [] = 1 := rfl

lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl

lemma run_append (l l' : List e.Inst) : m.run (l ++ l') = m.run l * m.run l' := by
  simp [run]

end Machine

/-- The cases of `Walk`: `nil`, `cons`, `nil`, `cons`. -/
inductive Walk : Bool → Bool → List e.Inst → Prop
  | nil (v : Bool) : Walk v v []
  | cons {v : Bool} {l : List e.Inst} (a : e.Inst) (h : Walk v a.src l) :
      Walk v a.dst (a :: l)

lemma Walk.append {v w z : Bool} {l l' : List e.Inst}
    (h : Walk w z l) (h' : Walk v w l') : Walk v z (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact Walk.cons a ih

lemma walk_scanList (b : Bool) (i : e.B) : Walk false false (scanList b i) :=
  Walk.cons (.step true i) (Walk.cons (.scan b i) (Walk.cons (.step false i) (Walk.nil false)))

lemma walk_sweepList (b : Bool) : Walk false false (e.sweepList b) := by
  suffices ∀ l : List e.B, Walk false false (l.flatMap (scanList b)) from this _
  intro l
  induction l with
  | nil => exact Walk.nil _
  | cons i _ ih => exact (walk_scanList b i).append ih

lemma walk_recipe : Walk false false e.recipe := by
  unfold recipe
  refine Walk.append ?_ (Walk.cons .write (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList false)
  refine Walk.append ?_ (Walk.cons (.pulse false) (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList true)
  exact Walk.cons .write (Walk.cons (.pulse true) (Walk.nil false))

lemma sweepList_length (b : Bool) :
    (e.sweepList b).length = Fintype.card e.B * 3 := by
  have h (l : List e.B) : (l.flatMap (scanList b)).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [scanList, Nat.add_mul, Nat.add_comm]
  simp only [sweepList, h, Finset.length_toList, Finset.card_univ]

lemma recipe_length : e.recipe.length = 6 * Fintype.card e.B + 4 := by
  simp only [recipe, List.length_append, List.length_cons, List.length_nil, sweepList_length]
  omega

end Layout
end OAI.NumberTheory.Transcendence.Mobile
