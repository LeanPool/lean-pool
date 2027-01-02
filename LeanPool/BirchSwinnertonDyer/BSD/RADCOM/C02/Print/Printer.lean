/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Moment.Match
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.RowsFrame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Mark
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Card

/-!
# Printers

Sites near zero, rows augmented by the letters of a layout, and the computation rules for decks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print

open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.T
open Filter Layout Stamp Mark Moment

variable {I : Type 1} {τ K : Type}

open scoped Classical in
/-- All ordinary sites near zero. -/
def Near (u : Ultrafilter I) {A : I → Type} (x : ∀ i, Gen K (A i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ∀ p ∈ (x i).supp, ‖p‖ ≤ ε

open scoped Classical in
/-- The rows `A` augmented by the letters of the layout `L`. -/
abbrev _root_.OAI.NumberTheory.BSD.RADCOM.Stamp.Decor.rows (D : Decor τ) (A : Rows I) (L :
    Layout τ) : Rows I :=
  A.prod (.const _ (D.Let L))

open scoped Classical in
/-- The product of the copy rows of `P` with `A`. -/
abbrev copies (P : Slots) (A : Rows I) : Rows I := (Rows.copy I P).prod A

/-! ## Raw operations -/

variable [Field K] {R : Type}

open scoped Classical in
/-- The block diagonal generator on `P × R` stacking the generators `x p`. -/
@[instance_reducible] def stackGen (P : Slots) (x : P → Gen K R) : Gen K (P × R) :=
  { Gen.concat ∅ x with mat := Matrix.of fun a b =>
      if a.1 = b.1 then (x b.1).mat a.2 b.2 else 0 }

open scoped Classical in
/-- The stacked generator for families with an extra factor `E`, reassociating the rows. -/
@[instance_reducible] def stackGenY (P : Slots) {E : Type} (y : P → Gen K (R × E)) :
    Gen K ((P × R) × E) :=
  (stackGen P y).rows (Equiv.prodAssoc ..)

open scoped Classical in
/-- The matrix entry `(i, j)` of the mixing element `g`. -/
def entry (P : Slots) (g : P.GLQ) (i j : P) : ℚ := g (Pi.single j 1) i

open scoped Classical in
/-- The generator whose matrix is that of `x` mixed by `g` in the `P` index. -/
@[instance_reducible] def mixGen (P : Slots) (g : P.GLQ) (x : Gen K (P × R)) :
    Gen K (P × R) :=
  { x with mat := Matrix.of fun a b => ∑ j, (entry P g a.1 j : K) * x.mat (j, a.2) b }

open scoped Classical in
/-- Mixing by `g` in the `P` index of a generator with an extra factor `E`. -/
@[instance_reducible] def mixGenY (P : Slots) (g : P.GLQ) {E : Type} (y : Gen K ((P × R) × E)) :
    Gen K ((P × R) × E) :=
  { y with mat := Matrix.of fun a b =>
      ∑ j, (entry P g a.1.1 j : K) * y.mat ((j, a.1.2), a.2) b }

variable [CharZero K] [Nonempty I]

open scoped Classical in
/-- The frame obtained by marking the row frame of `I` with layouts over `τ`. -/
abbrev book (I : Type 1) [Nonempty I] (τ : Type) := Mark.frame (Rows.frame I) τ
open scoped Classical in
/-- The object of `book` given by rows `A` and layout `L`. -/
abbrev shelf (A : Rows I) (L : Layout τ) : book I τ := (A, L)

open scoped Classical in
/-- The gate merging a product of two layout-augmented row sets into augmented product rows with
concatenated layout. -/
def zip (D : Decor τ) (A B : Rows I) (L M : Layout τ) :
    ((D.rows A L).prod (D.rows B M)).Gate (D.rows (A.prod B) (L ++ₗ M)) :=
  fun _ => (Equiv.prodProdProdComm ..).trans (.prodCongr (.refl _) (Layout.pack ..))

open scoped Classical in
/-- The reassociation gate moving the copy factor inside the layout augmentation. -/
abbrev shuffle (D : Decor τ) (P : Slots) (A : Rows I) (L : Layout τ) :
    (copies P (D.rows A L)).Gate (D.rows (copies P A) L) :=
  fun _ => (Equiv.prodAssoc ..).symm

/-! ## Data -/

open scoped Classical in
/-- A printer: plates of decks with deck, permutation, product, stacking and mixing operations and
desks pairing them in each layout. -/
structure Printer (S : Setup K I) (D : Decor τ) where
  /-- Plate whose elements are decks. -/
  X : Rows I → Plate
  /-- The plate whose elements are the decks on rows `A`. -/
  deck (A : Rows I) : (∀ i, Gen K (A i)) → X A
  /-- The deck determined by a family of generators, one for each setup index. -/
  perm {A B : Rows I} : A.Gate B → X A → X B
  /-- The transport of decks along a gate. -/
  prod {A B : Rows I} : X A → X B → X (A.prod B)
  /-- The product of two decks. -/
  stk (P : Slots) {A : Rows I} : (P → X A) → X (copies P A)
  /-- The stack of a `P`-indexed family of decks. -/
  mix (P : Slots) {A : Rows I} : P.GLQ → X (copies P A) → X (copies P A)
  /-- Desk in layout L (extra legs only on right). -/
  desk (A : Rows I) (L : Layout τ) : Desk (X A) (X (D.rows A L))
  /-- The mixing of a stacked deck by an element of `P.GLQ`. -/
  W : Web (book I τ)
  [lat : Lat W]
  [loose : Loose W]
  [tight : AllTight W]
  [pure : TrivialCenter W]
  /-- Point in the metric web (right). -/
  pt (A : Rows I) (L : Layout τ) : X (D.rows A L) → W (shelf A L)

open scoped Classical in
attribute [instance] Printer.lat Printer.loose Printer.tight Printer.pure

namespace Printer

variable {S : Setup K I} {D : Decor τ} (F : Printer S D)
section
variable {A B : Rows I} {L M : Layout τ}

open scoped Classical in
/-- The right decks on rows `A` in layout `L`: decks on the layout-augmented rows. -/
abbrev Y (A : Rows I) (L : Layout τ) := F.X (D.rows A L)

open scoped Classical in
/-- The right deck `y` is generic for the reversed desk in layout `L`. -/
abbrev Hot (y : F.Y A L) := (F.desk A L).rev.Gen y

open scoped Classical in
/-- The transport of a right deck along a gate and a layout morphism. -/
def permY (g : A.Gate B) (h : Hom L M) : F.Y A L → F.Y B M :=
  F.perm (fun i => (g i).prodCongr (h.relabel _))

open scoped Classical in
/-- The product of two right decks, with concatenated layout. -/
def prodY (y : F.Y A L) (z : F.Y B M) : F.Y (A.prod B) (L ++ₗ M) :=
  F.perm (zip D A B L M) (F.prod y z)

open scoped Classical in
/-- The stack of a `P`-indexed family of right decks. -/
def stkY (P : Slots) (y : P → F.Y A L) : F.Y (copies P A) L :=
  F.perm (shuffle D P A L) (F.stk P y)

open scoped Classical in
/-- The mixing by `g` of a stacked right deck. -/
def mixY (P : Slots) (g : P.GLQ) (y : F.Y (copies P A) L) : F.Y (copies P A) L :=
  F.perm (shuffle D P A L) (F.mix P g (F.perm (shuffle D P A L).symm y))

open scoped Classical in
/-- The right deck obtained as the product of `x` with the origin of the layout plate. -/
def pad (L : Layout τ) (x : F.X A) : F.Y A L :=
  F.prod x (F.X _).o

open scoped Classical in
/-- Point in layoutless right web. -/
def point {A : Rows I} (x : F.X A) : Mark.base F.W A :=
  F.pt A empty (F.pad empty x)

open scoped Classical in
/-- Layoutless pairing on arrays. Useful to work with raw inputs which do
not have layout letters yet. -/
def bare (A : Rows I) : Desk (F.X A) (F.X A) :=
  ⟨fun x y => (F.desk A empty).Q x (F.pad empty y)⟩

end

/-! ## Deck computation rules -/

open scoped Classical in
/-- Get `x` out of `y` cheaply (without layouts). -/
def Before (S : Setup K I) {A : Rows I} (x y : ∀ i, Gen K (A i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in S.u,
    ∃ s, (∀ p ∈ s, ‖p‖ ≤ ε) ∧ Gen.Gets (S.C i) 1 s ε (x i) (y i)

open scoped Classical in
/-- Deck algebra for raw arrays (`deck` is only controlled on near arrays). -/
class Ink (F : Printer S D) : Prop where
  repr {A} (x : F.X A) : ∃ y, Near S.u y ∧ F.deck A y = x
  deck_le_iff {A} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    F.deck A x ≤ F.deck A y ↔ Before (A := A) S x y
  deck_wire (A) : F.deck A (fun _ => Gen.wire K _ 0) = (F.X A).o
  deck_shift {A} {x} (hx : Near S.u x) (r) :
    F.deck A (fun i => (x i).shift r) = (F.X A).lift (F.deck A x) r
  deck_concat {A : Rows I} (x : Bool → ∀ i, Gen K (A i)) (hx : ∀ b, Near S.u (x b)) :
    F.deck A (fun i => Gen.concat ∅ (fun b => x b i)) =
      F.deck A (x false) ⊔ F.deck A (x true)
  deck_perm {A B : Rows I} (g : A.Gate B) {x} (hx : Near S.u x) :
    F.deck B (fun i => (x i).rows (g i).symm) = F.perm g (F.deck A x)
  deck_prod {A B} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    F.deck (Rows.prod A B) (fun i => (x i).prod (y i)) = F.prod (F.deck A x) (F.deck B y)
  deck_stack (P : Slots) {A : Rows I} (x : P → ∀ i, Gen K (A i)) (hx : ∀ j, Near S.u (x j)) :
    F.deck (copies P A) (fun i => stackGen P fun j => x j i) =
      F.stk P (fun j => F.deck A (x j))
  deck_mix (P : Slots) {A} (g : P.GLQ) {x} (hx : Near S.u x) :
    F.deck (copies P A) (fun i => mixGen P g (x i)) = F.mix P g (F.deck _ x)

/-! ## Price/geometry -/

open scoped Classical in
/-- The core printer axioms: desk laws, compatibility with padding, moment matching, a cube limit
and further length identities. -/
class Core (F : Printer S D) : Prop where
  deskLaws (A L) : (F.desk A L).Laws
  Q_pad {A} (x y : F.X A) (L) (J) :
    (F.desk A L).Q x (F.pad L y) J = (F.bare A).Q x y J
  moments (A L) : (F.desk A L).rev.Match (F.pt A L)
  cubeLimit : CubeLimit (F := book I τ)
    (X := fun a => F.Y a.1 a.2) (Y := fun a => F.X a.1)
    (fun _ => (F.desk _ _).rev) (fun _ => F.prodY) (fun _ => F.pt _ _)
  len_pt {A L} {y : F.Y A L} (hy : F.Hot y) : len (F.pt A L y) = (F.desk A L).rev.v y
  call_pt {A L} {y z : F.Y A L} (hy : F.Hot y) (hz : F.Hot z) (r) :
    OAI.NumberTheory.HeckeWeil.AR.call (F.pt A L y) (F.pt A L z) r ≤ (F.desk A L).rev.rawCall y z r
  pt_mono {A L} {y z : F.Y A L} (hy : F.Hot y) (hz : F.Hot z) (h : y ≤ z) :
    F.pt A L y ≤ F.pt A L z
  pt_o (A L) : F.pt A L (F.Y A L).o = 0
  pt_shift {A L} {y : F.Y A L} (hy : F.Hot y) (r) :
    F.pt A L ((F.Y A L).lift y r) = OAI.NumberTheory.HeckeWeil.AR.shift (F.pt A L y) r
  pt_perm {A B : Rows I} {L M} (g : A.Gate B) (h : Hom L M) {y : F.Y A L} (hy : F.Hot y) :
    F.pt B M (F.permY g h y) = F.W.act (A := (A, L)) (B := (B, M)) (g, h) (F.pt A L y)
  pt_prod {A B L M} {y : F.Y A L} {z : F.Y B M} (hy : F.Hot y) (hz : F.Hot z) :
    F.pt _ _ (F.prodY y z) = F.pt A L y ⊗ᵍ F.pt B M z
  pt_stk (P : Slots) {A L} (y : P → F.Y A L) (hy : ∀ j, F.Hot (y j)) :
    F.pt _ _ (F.stkY P y) = lstk P fun j => F.pt A L (y j)
  pt_mix (P : Slots) (g : P.GLQ) {A L} {y : F.Y (copies P A) L} (hy : F.Hot y) :
    F.pt _ _ (F.mixY P g y) = lmix P (A := shelf A L) g (F.pt _ _ y)

  hot_perm {A B : Rows I} {L M} (g : A.Gate B) (h : Hom L M) {y : F.Y A L} (hy : F.Hot y) :
    F.Hot (F.permY g h y)
  hot_prod {A B L M} {y : F.Y A L} {z : F.Y B M} (hy : F.Hot y) (hz : F.Hot z) :
    F.Hot (F.prodY y z)
  hot_stk (P : Slots) {A L} (y : P → F.Y A L) (hy : ∀ j, F.Hot (y j)) :
    F.Hot (F.stkY P y)
  hot_mix (P : Slots) (g : P.GLQ) {A L} {y : F.Y (copies P A) L} (hy : F.Hot y) :
    F.Hot (F.mixY P g y)

  align_perm {A B : Rows I} {L M} (g : A.Gate B) (h : Hom L M)
      {x y} (p : (F.desk A L).Align x y) :
    (F.desk B M).Align (F.perm g x) (F.permY g h y)
  align_prod {A B L M} {x y a b} (p : (F.desk A L).Align x y) (p' : (F.desk B M).Align a b) :
    (F.desk _ _).Align (F.prod x a) (F.prodY y b)
  align_stk (P : Slots) {A L} (x : P → F.X A) (y : P → F.Y A L)
      (p : ∀ j, (F.desk A L).Align (x j) (y j)) :
    (F.desk _ L).Align (F.stk P x) (F.stkY P y)

open scoped Classical in
attribute [instance] Core.deskLaws

open scoped Classical in
/-- Calibration for centered comparisons (derived from the speed estimate). -/
class Warm (F : Printer S D) : Prop where
  hot {A L b} {y} : SeqClose S y (fun _ => Gen.wire K _ 0) b →
    F.Hot (F.deck (D.rows A L) y)

end Printer
end OAI.NumberTheory.BSD.RADCOM.Print
