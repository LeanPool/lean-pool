/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Reef.Route
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Kayak.Focus

/-! # Geometries of wired blocks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- A geometry: an embedding `K × A ↪ B`, a finite set `c` of `K`, and an equivalence `R × K ≃ I`.
-/
structure Geo (A K B R I : Type) where
  /-- The embedding of `K × A` into `B`. -/
  s : K × A ↪ B
  /-- The chosen finite set of elements of `K`. -/
  c : Finset K
  /-- The equivalence identifying `R × K` with `I`. -/
  e : R × K ≃ I

/-- Bundles: inject K × A into raw columns B. Using bundle positions
in `on` for blocks; view positions also as extra rows in new data. -/
@[internal] def Grid (A K B R I : NSA.Obj.{0}) : NSA.Obj.{0} := ★(Geo A K B R I)

namespace Grid
variable {A K B R I : NSA.Obj.{0}} (w : Grid A K B R I)

open scoped Classical in
/-- The internal site `w.s (k, i)` of the pair `(k, i)` in `B`. -/
@[internal] def site (k : K) (i : A) : B := ★(w.s (k,i))
open scoped Classical in
/-- The internal finite set `w.c` of active blocks. -/
@[internal] def on : HFinset K := ★(w.c)
open scoped Classical in
/-- The internal row index `w.e (r, k)`. -/
@[internal] def row (r : R) (k : K) : I := ★(w.e (r,k))

open scoped Classical in
/-- The internal image of `w.c ×ˢ S` under the site embedding, the block of `S`. -/
@[internal] def block (S : HFinset A) : HFinset B := ★((w.c ×ˢ S).map w.s)
open scoped Classical in
/-- The internal permutation of packets on `B` pushing `g` into every active block. -/
@[internal] def push (g : HPerm (Packet A)) : HPerm (Packet B) := ★(Wire.push w.s w.c g)
open scoped Classical in
/-- The internal permutation of `B` moving points as `p` moves `A` within each block. -/
@[internal] def move (p : HPerm A) : HPerm B := ★(Wire.move w.s p)
open scoped Classical in
/-- The internal map reading a tape on `B` as a tape on `A` indexed by `I`. -/
@[internal] def read : Tape B R ⟶ᵢ Tape A I := ★(Wire.read w.s w.e)
open scoped Classical in
/-- The internal tape on `B` writing the tape `x` into the sites, with `false` elsewhere. -/
@[internal] def write (x : Tape A I) : Tape B R := ★(Wire.write w.s w.e x (fun _ _ => false))

open scoped Classical in
theorem balanced : Balanced (read w) := by standardize; exact Wire.balanced ..

open scoped Classical in
theorem card (S) : HFinset.card (block w S) = HFinset.card S * HFinset.card (on w) := by
  standardize; simp [mul_comm]

open scoped Classical in
@[simp] theorem empty : block w ∅ = ∅ := by standardize; simp

open scoped Classical in
theorem mem (S) (j) : j ∈ block w S ↔ ∃ k ∈ on w, ∃ i ∈ S, site w k i = j := by
  standardize; simp; grind

open scoped Classical in
@[simp] theorem mem_site (S k i) : site w k i ∈ block w S ↔ k ∈ on w ∧ i ∈ S := by
  standardize; simp

open scoped Classical in
theorem rect {a b c d} (h : Rect a b c d) : Rect (block w a) (block w b) (block w c) (block w d) :=
    by
  intro j; by_cases g : ∃ k i, site w k i = j
  · obtain ⟨k,i,rfl⟩ := g; simp; specialize h i; tauto
  push Not at g; simp [mem,g]

open scoped Classical in
@[simp] theorem read_site (x r k i) : read w x (row w r k) i = x r (site w k i) := by
  standardize; simp [Wire.read,Wire.packet]

open scoped Classical in
@[simp] theorem write_site (x r k i) : write w x r (site w k i) = x (row w r k) i := by
  standardize; simp [Wire.write]

open scoped Classical in
theorem move_block (p S) : himage (move w p) (block w S) = block w (himage p S) := by
  standardize; apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro j m; obtain ⟨y,v,rfl⟩ := Finset.mem_map.mp m
  obtain ⟨⟨k,i⟩,a,rfl⟩ := Finset.mem_map.mp v
  simpa using a

open scoped Classical in
theorem move_local {S} (h : ∀ k i, site w k i ∈ S) (p) : Local (move w p) S := by
  unfold Local; standardize with h
  intro j m; apply Wire.move_off
  rintro ⟨⟨_,_⟩,rfl⟩; exact m (h ..)

open scoped Classical in
theorem route_move (p x) :
    read w (align (sew (move w p)) x) = align (sew p) (read w x) := by
  standardize; funext r i
  simp only [Wire.read, Wire.packet, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    CompTriple.comp_eq, Function.comp_apply, id_eq]
  rw [show (Wire.move w.s p).symm (w.s (_,i)) = w.s ((w.e.symm r).2,p.symm i) by
    rw [Equiv.symm_apply_eq]; simp]

open scoped Classical in
theorem route_gate (g x r k i) (h : k ∈ on w) :
    align (push w g) x r (site w k i) = align g (read w x) (row w r k) i := by
  standardize with h
  simp [Equiv.arrowCongr_apply,Wire.push, Wire.run,h, Wire.read]

open scoped Classical in
theorem push_focus {g S} (h : Focus g S) : Focus (push w g) (block w S) := by
  unfold Focus Preserves at *
  standardize with h
  let z := (w.c ×ˢ S).map w.s
  have eq (x y : B → Bool) :
      (∀ j ∈ z, x j = y j) ↔
      (∀ k ∈ w.c, ∀ i ∈ S, Wire.packet w.s k x i = Wire.packet w.s k y i) := by
    constructor
    · exact fun a k m i n => a (w.s (k,i)) (by simp [z,m,n])
    intro a j m; obtain ⟨⟨k,i⟩,b,rfl⟩ := Finset.mem_map.mp m
    exact a k (Finset.mem_product.mp b).1 i (Finset.mem_product.mp b).2
  refine ⟨fun x y => ?_,fun x j m => ?_⟩
  · rw [eq,eq]
    simp +contextual [Wire.push,h.1]
  · change Wire.run w.s w.c g x j = _
    by_cases v : j ∈ Set.range w.s
    · obtain ⟨⟨k,i⟩,rfl⟩ := v
      simp only [Wire.run,Wire.load_site]
      simp only [Finset.mem_map', Finset.mem_product, not_and] at m
      split
      · exact h.2 _ _ (m ‹_›)
      · rfl
    exact Wire.load_off _ v _ _

end Grid
end OAI.NumberTheory.RankCircuits.XTR.Reef
