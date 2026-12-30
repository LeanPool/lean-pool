/-
Copyright (c) 2026 the original authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
/- Modified by Lean Pool contributors for this port. -/
module

public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Processor.Labels
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Diagonal.Replay
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Diagonal.TemplateSize
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Processor.Guard
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Diagonal.Broadcast

/-!
# A fixed template for one copy of the original stations

The label bits select which of the possible labels belong to a worker.
The remaining bits are one pair of blocks per packet, and the exterior
bits of the copies. This format exposes no table values to the controls.
-/

@[expose] public section

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout

open Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h : ℕ} (L : Layout G n r h)

open Classical in
/-- Indexes the tape by the coordinates of `Label n r ⊕ (Position n r L.d h × Bool) ⊕ slots a ⊕
slots b`. -/
abbrev Tape := Label n r ⊕ (Position n r L.d h × Bool) ⊕ slots a ⊕ slots b
open Classical in
/-- Indexes the gate by the coordinates of `G.normalized.V ⊕ Position n r L.d h`. -/
abbrev Gate := G.normalized.V ⊕ Position n r L.d h

open Classical in
/-- In the case `.inl z`, this construction gives `z`. -/
def which : L.Tape → Label n r
  | .inl z => z
  | .inr (.inl (p, s)) => Expansion.endpoint p s
  | .inr (.inr (.inl i)) => L.color (.inr (.inl i))
  | .inr (.inr (.inr j)) => L.color (.inr (.inr (.inl j)))

open Classical in
/-- In the case `.inl v`, this construction gives `L.color v`. -/
def whereAt : L.Gate → Label n r
  | .inl v => L.color v
  | .inr p => Expansion.endpoint p false

open Classical in
/-- In the case `.inl v`, this construction gives `G.normalized.table v`. -/
def op : L.Gate → Table F
  | .inl v => G.normalized.table v
  | .inr p => ⟨.bit, .unit, fun x _ => if x = false ∨ ∃ e, L.assign e = p then 1 else 0⟩

open Classical in
/-- The value specified by `.inr (.inl (L.assign e, s))`. -/
def fromPort (s : Bool) (e : G.End) : L.Tape := .inr (.inl (L.assign e, s))

open Classical in
/-- In the case `.inl (.inl v), i`, this construction gives `L.fromPort false (G.portEquiv ⟨v,
i⟩)`. -/
def arg : (g : L.Gate) → PortsOf (L.op g) → L.Tape
  | .inl (.inl v), i => L.fromPort false (G.portEquiv ⟨v, i⟩)
  | .inl (.inr (.inl i)), .inl _ => .inr (.inr (.inl i))
  | .inl (.inr (.inl i)), .inr _ => L.fromPort true (.inl (.inl i))
  | .inl (.inr (.inr (.inl j))), .inl _ => L.fromPort true (.inr (.inl j))
  | .inl (.inr (.inr (.inl j))), .inr _ => .inr (.inr (.inr j))
  | .inl (.inr (.inr (.inr e))), .inl _ => L.fromPort true (.inr (.inr e))
  | .inl (.inr (.inr (.inr e))), .inr _ => L.fromPort true (.inl (.inr e))
  | .inr p, _ => .inr (.inl (p, false))

open Classical in
private theorem which_station (e : G.End) :
    L.which (L.fromPort false e) = L.color (.inl (G.station e)) :=
  congrArg Prod.fst (L.follows e)

open Classical in
private theorem which_joint (e : G.End) :
    L.which (L.fromPort true e) = L.color (.inr (G.junction e)) :=
  congrArg Prod.snd (L.follows e)

open Classical in
theorem arg_local (v : L.Gate) (i : PortsOf (L.op v)) : L.which (L.arg v i) = L.whereAt v := by
  rcases v with (v | p | q | e) | p
  · exact (L.which_station _).trans (congrArg (fun j => L.color (.inl j)) (G.station_port _))
  · cases i
    · rfl
    · exact L.which_joint _
  · cases i
    · exact L.which_joint _
    · rfl
  · cases i <;> exact L.which_joint _
  · rfl

open Classical in
/-- The subtype of `p : L.Tape` satisfying `L.which p i = g`. -/
abbrev LocalTape (i : Fin n) (g : Fin r) := {p : L.Tape // L.which p i = g}
open Classical in
/-- The subtype of `p : L.Gate` satisfying `L.whereAt p i = g`. -/
abbrev LocalGate (i : Fin n) (g : Fin r) := {p : L.Gate // L.whereAt p i = g}

open Classical in
/-- In the case `.inl _`, this construction gives `⟨.inl (L.whereAt v.1), v.2⟩`. -/
def route (i : Fin n) (g : Fin r) (v : L.LocalGate i g) :
    Unit ⊕ PortsOf (L.op v.val) → L.LocalTape i g
  | .inl _ => ⟨.inl (L.whereAt v.val), v.property⟩
  | .inr p => ⟨L.arg v.val p, by rw [L.arg_local]; exact v.property⟩

open Classical in
/-- Returns `weight T (x ∘ Sum.inr)` when `x (.inl ())` holds, and `1` otherwise. -/
def enabled (T : Table F) (x : Unit ⊕ PortsOf T → Bool) :=
  if x (.inl ()) then weight T (x ∘ Sum.inr) else 1

open Classical in
/-- The product of `enabled (L.op v.1) (x ∘ L.route i g v)` indexed by `v : L.LocalGate i g`. -/
def kernel (i : Fin n) (g : Fin r) (x : L.LocalTape i g → Bool) : F :=
  ∏ v : L.LocalGate i g, enabled (L.op v.val) (x ∘ L.route i g v)

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

section
/-
# Input and gate bounds for a worker template

Count all candidate gates in one label coordinate, before the
report specifies which ones to enable. The original stations are
charged by incident ends. Junctions are binary and padding pins unary.
-/

namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
open Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r d h M : ℕ} (L : Layout G n r h)

private theorem sum_at {X : Type} [Fintype X] (f : X → Fin r) (g : Fin r) (k : X → ℕ) :
    (∑ p : {v // f v = g}, k p.val) = ∑ v, if f v = g then k v else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

private theorem sum_count {X : Type} [Fintype X] (f : X → Fin r) (g : Fin r) (k : ℕ) :
    (∑ v, if f v = g then k else 0) = multiplicity f g * k := by
  rw [← sum_at f g (fun _ => k)]
  simp [multiplicity]

private theorem both_endpoints (i : Fin n) (g : Fin r) :
    multiplicity (fun x : Position n r d h × Bool => Expansion.endpoint x.1 x.2 i) g * r =
      2 * Fintype.card (Position n r d h) := by
  let f (x : Position n r d h × Bool) := Expansion.endpoint x.1 x.2 i
  have he := sum_count f g 1
  rw [mul_one, Fintype.sum_prod_type, sum_comm] at he
  change multiplicity f g * r = _
  rw [← he, sum_mul]
  have e (s : Bool) : (∑ p, if f (p, s) = g then 1 else 0) * r =
      Fintype.card (Position n r d h) := by
    rw [sum_count (fun p => f (p, s)), mul_one]
    exact endpoint_uniform s i g
  simp only [e, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_id]

variable (hv : ∀ z, multiplicity L.color z * r ^ n ≤ 16 * M)
  (hp : Fintype.card (Position n r L.d h) ≤ 13 * M)

include hv hp in
theorem tape_bound (hl : r ^ n ≤ M) (i : Fin n) (g : Fin r) :
    Fintype.card (L.LocalTape i g) * r ≤ 100 * M := by
  let f := fun v => L.color v i
  let ext : slots a ⊕ slots b → G.normalized.V := Sum.elim
    (fun p => .inr (.inl p)) (fun p => .inr (.inr (.inl p)))
  have hi : Function.Injective ext := by rintro (x|x) (y|y) <;> simp [ext]
  have hE : multiplicity (f ∘ ext) g ≤ multiplicity f g := by
    let lift : {v // (f ∘ ext) v = g} → {v // f v = g} := fun v => ⟨ext v.val, v.property⟩
    exact Fintype.card_le_of_injective lift (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
  have hE' := (Nat.mul_le_mul_right r hE).trans (L.vertex_bound hv i g)
  have he : (fun p : slots a ⊕ slots b => L.which (.inr (.inr p)) i) = f ∘ ext := by
    funext p; cases p <;> rfl
  change multiplicity (fun v => L.which v i) g * r ≤ _
  rw [multiplicity_sum, multiplicity_sum]
  change (multiplicity (fun z : Label n r => z i) g +
    (multiplicity (fun x : Position n r L.d h × Bool => Expansion.endpoint x.1 x.2 i) g +
     multiplicity (fun p : slots a ⊕ slots b => L.which (.inr (.inr p)) i) g)) * r ≤ _
  rw [add_mul, add_mul, he, label_uniform, both_endpoints]
  omega

omit [Field F] in
private theorem station_cost (f : G.V → Fin r) (g : Fin r) :
    (∑ v, if f v = g then 1 + G.arity v else 0) =
      multiplicity f g + multiplicity (f ∘ G.station) g := by
  have count {X : Type} [Fintype X] (k : X → Fin r) :
      multiplicity k g = ∑ v, if k v = g then 1 else 0 := by
    rw [sum_count, mul_one]
  rw [count f, count (f ∘ G.station), ← G.portEquiv.sum_comp, Fintype.sum_sigma,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [Function.comp_apply, G.station_port]
  by_cases he : f v = g <;> simp [he, Diagram.Port, Diagram.arity]

include hv hp in
theorem gate_bound (i : Fin n) (g : Fin r) :
    (∑ v : L.LocalGate i g, (1 + Processor.arity (L.op v.val))) * r ≤ 100 * M := by
  let f := fun v => L.color v i
  let fs := f ∘ Sum.inl
  let fj := f ∘ Sum.inr
  let fp := fun p : Position n r L.d h => Expansion.endpoint p false i
  have h₁ : (multiplicity fs g + multiplicity fj g) * r ≤ 16 * M := by
    rw [← multiplicity_sum f]
    exact L.vertex_bound hv i g
  have h₂ : multiplicity (fs ∘ G.station) g * r ≤ 26 * M :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (L.end_bound hp i g)
  have h₃ : multiplicity fp g * r ≤ 13 * M := (endpoint_uniform false i g).le.trans hp
  rw [sum_at (fun v => L.whereAt v i) g (fun v => 1 + Processor.arity (L.op v)),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  change ((∑ v, if fs v = g then 1 + G.arity v else 0) +
    (∑ v, if fj v = g then 3 else 0) + (∑ v, if fp v = g then 2 else 0)) * r ≤ 100 * M
  rw [station_cost fs g, sum_count fj, sum_count fp]
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (multiplicity fs g * r)]

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

/- # Feeding a station template from one batch of physical assignments -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout

open Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

open Classical in
/-- Reindexes `Fin B × Position n r L.d h` and `Position n r (B * L.d) h where toFun t` by an
equivalence. -/
def batches (B : ℕ) : Fin B × Position n r L.d h ≃ Position n r (B * L.d) h where
  toFun t := ((t.2.1.1, finProdFinEquiv (t.1, t.2.1.2)), t.2.2)
  invFun t := ((finProdFinEquiv.symm t.1.2).1, (t.1.1, (finProdFinEquiv.symm t.1.2).2), t.2)
  left_inv _ := by simp only [Equiv.symm_apply_apply]
  right_inv _ := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

open Classical in
theorem pos_batches (t : Fin B) (e : G.End) : L.pos t e = L.batches B (t, L.assign e) := rfl

open Classical in
/-- In the case `.inl z`, this construction gives `mask z`. -/
def values (mask : Label n r → Bool) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : Bool → L.Slots B) (j : Fin B) : L.Tape → Bool
  | .inl z => mask z
  | .inr (.inl (p, u)) => (s u) (L.batches B (j, p)).1 (L.batches B (j, p)).2
  | .inr (.inr (.inl i)) => bits a (x j) i
  | .inr (.inr (.inr i)) => bits b (y j) i

variable (mask : Label n r → Bool) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : Bool → L.Slots B) (j : Fin B)

open Classical in
theorem weight_vertex (v : G.normalized.V) :
    weight (L.op (.inl v)) (L.values mask x y s j ∘ L.arg (.inl v)) =
      G.normalized.vertex (x j) (y j) (L.read (s v.isRight) j) v := by
  rcases v with v | i | p | e <;> rfl

open Classical in
theorem weight_pin (p : Position n r L.d h) :
    weight (L.op (.inr p)) (L.values mask x y s j ∘ L.arg (.inr p)) =
      L.pin (s false) (L.batches B (j, p)) := by
  have he : (∃ (k : Fin B) (e : G.End), L.pos k e = L.batches B (j, p)) ↔ ∃ e, L.assign e = p := by
    simp only [pos_batches, (L.batches B).injective.eq_iff, Prod.mk.injEq]
    simp
  unfold pin
  simp only [he]
  rfl

open Classical in
/-- Restrict to the potentially active gates before taking their product. -/
theorem kernel_values (i : Fin n) (g : Fin r) (hm : ∀ z, mask z = true → z i = g) :
    L.kernel i g (fun t => L.values mask x y s j t.val) =
      ∏ v : L.Gate, if mask (L.whereAt v) then
        weight (L.op v) (L.values mask x y s j ∘ L.arg v) else 1 := by
  let f (v : L.Gate) := if mask (L.whereAt v) then
    weight (L.op v) (L.values mask x y s j ∘ L.arg v) else 1
  change (∏ v : L.LocalGate i g, f v.val) = ∏ v, f v
  rw [← Finset.prod_subtype (Finset.univ.filter (fun v => L.whereAt v i = g))
    (p := fun v => L.whereAt v i = g) (by simp) f]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro v _ hv
  exact ite_eq_right (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm _ h⟩))

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

/- # Cost of one worker's station template -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout

open Processor Install
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h : ℕ} (L : Layout G n r h) {K q D : ℕ}

omit [Field F] in
open Classical in
private theorem card_ports (T : Table F) : Fintype.card (PortsOf T) = arity T := by
  simp [PortsOf, arity]

open Classical in
private theorem enabled_net (hG : G.Admits D (Cheap F K q)) (v : L.Gate) :
    Weight F (enabled (L.op v))
      ((1 + arity (L.op v)) * (1000 * (rate K q (D + 2) + 1))) := by
  have hd : arity (L.op v) ≤ D + 2 ∧ (arity (L.op v) ≤ 3 ∨ L.op v ∈ Cheap F K q) := by
    rcases v with (v|v)|v
    · exact ⟨(hG v).1.trans (Nat.le_add_right _ _), (hG v).2⟩
    · change 2 ≤ D + 2 ∧ (2 ≤ 3 ∨ _)
      exact ⟨by omega, .inl (by decide)⟩
    · change 1 ≤ D + 2 ∧ (1 ≤ 3 ∨ _)
      exact ⟨by omega, .inl (by decide)⟩
  apply (weight_cheap hd.1 hd.2).branch.mono
  rw [card_ports]
  exact le_of_eq (by ring)

open Classical in
/-- The sum of `(1 + arity (L.op v.val))` indexed by `v : L.LocalGate i g`. -/
def instructions (i : Fin n) (g : Fin r) :=
  ∑ v : L.LocalGate i g, (1 + arity (L.op v.val))

open Classical in
/-- The quantity computed by `Fintype.card (L.LocalTape i g) + L.instructions i g * (1002 + 1000
* rate K q (D + 2))`. -/
def bill (i : Fin n) (g : Fin r) (K q D : ℕ) :=
  Fintype.card (L.LocalTape i g) + L.instructions i g * (1002 + 1000 * rate K q (D + 2))

open Classical in
theorem kernel_net (hG : G.Admits D (Cheap F K q)) (i : Fin n) (g : Fin r) :
    Weight F (L.kernel i g) (L.bill i g K q D) := by
  let I (v : L.LocalGate i g) := Unit ⊕ PortsOf (L.op v.val)
  have hp := Weight.sigma_prod (I := I) (fun v => enabled (L.op v.val))
    (fun v => L.enabled_net hG v.val)
  have hp' := hp.pull (fun p : Σ v, I v => L.route i g p.1 p.2)
  refine hp'.mono ?_
  have hsize : Fintype.card (Σ v, I v) = L.instructions i g := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    change Fintype.card (Unit ⊕ PortsOf (L.op v.val)) = _
    rw [Fintype.card_sum, Fintype.card_unit, card_ports]
  rw [hsize, ← Finset.sum_mul]
  change Fintype.card (L.LocalTape i g) + 2 * L.instructions i g +
    L.instructions i g * (1000 * (rate K q (D + 2) + 1)) ≤ L.bill i g K q D
  unfold bill
  exact le_of_eq (by ring)

open Classical in
/-- The same binary script works on arbitrary input data for every
repetition, including arbitrary label activation flags. -/
theorem kernel_script [Fintype F] (hG : G.Admits D (Cheap F K q)) (i : Fin n) (g : Fin r)
    {w : ℕ} (hw : 2 * L.bill i g K q D ≤ 2 ^ w) (idx : L.LocalTape i g → Fin (2 ^ w)) :
    ∃ code, ∀ x, template F w (Sum.elim x code) = L.kernel i g (x ∘ idx) :=
  weight_program (L.kernel_net hG i g) hw idx

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

/-
# A fixed bank of programmable network templates

Rows can have different template sizes and repetition counts. A single
script is supplied for each row and is reused on all its inputs.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor
open Install

open Classical in
/-- The data for the bank construction, including `width`, `repetitions`. -/
structure Bank (I : Type) where
  /-- The width parameter carried by `Bank`, with type `I → ℕ`. -/
  width : I → ℕ
  /-- The repeat count of type `I → ℕ`. -/
  repetitions : I → ℕ

namespace Bank
variable {I : Type} [Fintype I] (b : Bank I) (F : Type) [Field F] [Fintype F]

open Classical in
/-- Indexes the data by the coordinates of `Σ i, Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width
i)`. -/
abbrev Data := Σ i, Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width i)
open Classical in
/-- Indexes the bits by the coordinates of `Σ i, Script F (b.width i + 1)`. -/
abbrev Bits := Σ i, Script F (b.width i + 1)

open Classical in
/-- The indexed operation `∏ i, repeated F (b.width i) (b.repetitions i) (Sum.elim (fun p => s
(.inl ⟨i, p⟩)) (fun j => s (.inr ⟨i, j⟩)))`. -/
def result (s : b.Data ⊕ b.Bits F → Bool) : F :=
  ∏ i, repeated F (b.width i) (b.repetitions i)
    (Sum.elim (fun p => s (.inl ⟨i, p⟩)) (fun j => s (.inr ⟨i, j⟩)))

open Classical in
/-- The quantity computed by `∑ i, templateCost F * 2 ^ (b.repetitions i) * 2 ^ (b.width i) *
(b.width i + 2) ^ 3`. -/
def budget : ℕ := ∑ i, templateCost F * 2 ^ (b.repetitions i) * 2 ^ (b.width i) * (b.width i
    + 2) ^ 3

open Classical in
theorem net : Weight F (b.result F) (b.budget F) := by
  have t := Weight.sigma_prod (fun i => repeated F (b.width i) (b.repetitions i))
    (fun i => repeated_net F (b.width i) (b.repetitions i))
  let e := Equiv.sigmaSumDistrib (fun i => Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width i))
    (fun i => Script F (b.width i + 1))
  unfold budget
  convert t.rename e using 1
  funext s
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (repeated F _ _)
  funext j
  cases j <;> rfl

open Classical in
/-- The choice of the functions and their wiring affects only the scripts. -/
theorem programs {X : I → Type} [∀ i, Finite (X i)] (f : (i : I) → (X i → Bool) → F)
    (m : I → ℕ) (hf : ∀ i, Weight F (f i) (m i)) (hm : ∀ i, 2 * m i ≤ 2 ^ b.width i)
    (src : ∀ i, X i → Fin (2 ^ b.width i)) :
    ∃ c : b.Bits F → Bool, ∀ s : b.Data → Bool, b.result F (Sum.elim s c) =
      ∏ i, ∏ j : Fin (2 ^ b.repetitions i), f i (fun k => s ⟨i, j, src i k⟩) := by
  choose code hcode using fun i => weight_program (hf i) (hm i) (src i)
  refine ⟨fun z => code z.1 z.2, fun s => ?_⟩
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  exact hcode i (fun k => s ⟨i, j, k⟩)

end Bank
end MatrixMultiplicationAllFields.MatrixExponent.Processor
end

/-
# Literal bits for a bank of templates

The zero string marks padding. A program starts with a set bit, then
one bit per worker identifying the active worker, then the script.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor.Bank

variable {n : ℕ} (b : Bank (Fin n)) (F : Type) [Fintype F] (l r : ℕ)
  (hl : 1 + 3 * r + Fintype.card (b.Bits F) ≤ l)

/-- Indexes the literal slot by the coordinates of `Unit ⊕ Fin (3 * r) ⊕ b.Bits F`. -/
abbrev LiteralSlot := Unit ⊕ Fin (3 * r) ⊕ b.Bits F

/-- Embeds `b.LiteralSlot F r` into `Fin l`. -/
def literalPort : b.LiteralSlot F r ↪ Fin l := by
  let row := ((Equiv.refl (Fin (3 * r))).sumCongr (Fintype.equivFin (b.Bits F))).trans
    finSumFinEquiv
  let head := ((Equiv.ofUnique Unit (Fin 1)).sumCongr row).trans finSumFinEquiv
  exact head.toEmbedding.trans (Fin.castLEEmb (by omega))

@[simp] theorem literalPort_zero : (b.literalPort F l r hl (.inl ())).val = 0 := rfl

/-- Indexes the literal by the coordinates of `Option (Fin (3 * r) × (b.Bits F → Bool))`. -/
abbrev Literal := Option (Fin (3 * r) × (b.Bits F → Bool))

/-- In the case `none, _`, this construction gives `false`. -/
def fields : b.Literal F r → b.LiteralSlot F r → Bool
  | none, _ => false
  | some _, .inl _ => true
  | some p, .inr (.inl j) => decide (p.1 = j)
  | some p, .inr (.inr j) => p.2 j

omit [Fintype F] in
theorem fields_inj : Function.Injective (b.fields F r) := by
  rintro (_|p) (_|q) he
  · rfl
  · exact (Bool.false_ne_true (congrFun he (.inl ()))).elim
  · exact (Bool.false_ne_true (congrFun he (.inl ())).symm).elim
  · apply congrArg some
    apply Prod.ext
    · simpa [fields] using congrFun he (.inr (.inl q.1))
    · exact funext fun j => congrFun he (.inr (.inr j))

/-- Embeds `b.Literal F r` into `(Fin l → Bool)`. -/
def literalCode : b.Literal F r ↪ (Fin l → Bool) := by
  let e := b.literalPort F l r hl
  refine ⟨fun p => Function.extend e (b.fields F r p) (fun _ => false), ?_⟩
  intro p q he
  apply b.fields_inj F r
  funext i
  exact ((e.injective.extend_apply _ _ i).symm.trans (congrFun he (e i))).trans
    (e.injective.extend_apply _ _ i)

private theorem literalCode_at (p : b.Literal F r) (i : b.LiteralSlot F r) :
    b.literalCode F l r hl p (b.literalPort F l r hl i) = b.fields F r p i :=
  (b.literalPort F l r hl).injective.extend_apply (b.fields F r p) (fun _ => false) i

theorem literalCode_pad (p : b.Literal F r) (i : Fin l)
    (hi : i ∉ Set.range (b.literalPort F l r hl)) :
    b.literalCode F l r hl p i = false :=
  Function.extend_apply' (b.fields F r p) (fun _ => false) i hi

@[simp] theorem literalCode_none (i : Fin l) : b.literalCode F l r hl none i = false := by
  by_cases hi : i ∈ Set.range (b.literalPort F l r hl)
  · obtain ⟨j, rfl⟩ := hi
    exact b.literalCode_at F l r hl none j
  · exact b.literalCode_pad F l r hl none i hi

variable (p : Fin (3 * r) × (b.Bits F → Bool))

@[simp] theorem literalCode_flag :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inl ())) = true :=
  b.literalCode_at F l r hl (some p) (.inl ())

@[simp] theorem literalCode_worker (j : Fin (3 * r)) :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inr (.inl j))) = decide (p.1 = j) :=
  b.literalCode_at F l r hl (some p) (.inr (.inl j))

@[simp] theorem literalCode_script (j : b.Bits F) :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inr (.inr j))) = p.2 j :=
  b.literalCode_at F l r hl (some p) (.inr (.inr j))

end MatrixMultiplicationAllFields.MatrixExponent.Processor.Bank
end

/- # Reusing one station script in all copies at a site -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout

open Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h) (A : Expansion F n h)
  {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

open Classical in
/-- Tests whether `A.owner hn N R z = u` holds. -/
def siteMask (u : Worker r) (z : Label n r) : Bool := decide (A.owner hn N R z = u)

open Classical in
theorem base_kernel (u : Worker r) (i : Fin n) (g : Fin r)
    (ho : ∀ z, A.owner hn N R z = u → z i = g)
    (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) :
    L.base A x y s u = ∏ j, L.kernel i g
      (fun t => L.values (siteMask L A (hn := hn) (N := N) (R := R) u) x y (A.rows s) j t.val) := by
  let f := siteMask L A (hn := hn) (N := N) (R := R) u
  have hf : ∀ z, f z = true → z i = g := fun z h => ho _ (of_decide_eq_true h)
  let v (j : Fin B) (q : G.normalized.V) :=
    if A.owner hn N R (L.color q) = u then
      G.normalized.vertex (x j) (y j) (L.read (A.rows s q.isRight) j) q else 1
  let p (t : Position n r (B * L.d) h) :=
    if A.owner hn N R (Expansion.endpoint t false) = u then L.pin (A.rows s false) t else 1
  have hw (j : Fin B) : L.kernel i g (fun t => L.values f x y (A.rows s) j t.val) =
      (∏ q, v j q) * (∏ t, p (L.batches B (j, t))) := by
    rw [kernel_values _ _ _ _ _ _ _ _ hf, Fintype.prod_sum_type]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro q _
      rw [L.weight_vertex f x y (A.rows s) j q]
      simp only [f, siteMask, decide_eq_true_eq, whereAt, v]
    · apply Finset.prod_congr rfl
      intro t _
      rw [L.weight_pin f x y (A.rows s) j t]
      simp only [f, siteMask, decide_eq_true_eq, whereAt]
      rfl
  change L.base A x y s u = ∏ j, L.kernel i g (fun t => L.values f x y (A.rows s) j t.val)
  simp_rw [hw]
  rw [Finset.prod_mul_distrib, base, Fintype.prod_sum_type, Fintype.prod_prod_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    rintro (q|q) _ <;> rfl
  · change (∏ t, p t) = _
    rw [← (L.batches B).prod_comp p, Fintype.prod_prod_type]

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

/- # Selecting a worker's active labels and batch copies -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout

open Processor Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

open Classical in
/-- Inactive data can be replaced by zero instead of being read remotely. -/
def active (mask : Label n r → Bool) (y : L.Tape → Bool) (t : L.Tape) : Bool :=
  if mask (L.which t) then y t else false

open Classical in
theorem kernel_zero (i : Fin n) (g : Fin r) : L.kernel i g (fun _ => false) = 1 := by
  unfold kernel
  apply prod_eq_one
  intro v _
  rfl

open Classical in
private theorem kernel_active (i : Fin n) (g : Fin r) (mask : Label n r → Bool)
    (x : Fin B → Val a) (y : Fin B → Val b) (s : Bool → L.Slots B) (j : Fin B) :
    L.kernel i g (fun t => L.active mask (L.values mask x y s j) t.val) =
      L.kernel i g (fun t => L.values mask x y s j t.val) := by
  unfold kernel
  apply prod_congr rfl
  intro v _
  by_cases hv : mask (L.whereAt v.val) = true
  · apply congrArg (enabled (L.op v.val))
    funext q
    cases q with
    | inl k => exact ite_eq_left hv
    | inr k => exact ite_eq_left ((congrArg mask (L.arg_local v.val k)).trans hv)
  · have he : mask (L.whereAt v.val) = false := Bool.eq_false_of_not_eq_true hv
    simp [enabled, route, active, which, values, he]

variable (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

open Classical in
/-- In the case `.home g | .station g | .packet g`, this construction gives `g`. -/
def symbol : Worker r → Fin r
  | .home g | .station g | .packet g => g

open Classical in
/-- In the case `.home _ | .packet _`, this construction gives `i`. -/
def axis (hn : 2 ≤ n) (i : Fin n) : Worker r → Fin n
  | .home _ | .packet _ => i
  | .station _ => other hn i

open Classical in
private theorem owner_here (u : Worker r) (z : Label n r)
    (he : A.owner hn N R z = u) : z (axis hn R.1 u) = symbol u := by
  subst u
  unfold Expansion.owner
  split <;> rfl

open Classical in
/-- Contents of a named bit in one row of the worker's data. -/
def entry (u : Worker r) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : A.Assignment hn N R) (i : Fin n) (j : ℕ) (t : L.LocalTape i (symbol u)) : Bool :=
  if hj : j < B ∧ i = axis hn R.1 u then
    let mask := L.siteMask A (hn := hn) (N := N) (R := R) u
    L.active mask (L.values mask x y (A.rows s) ⟨j, hj.1⟩) t.val
  else false

open Classical in
theorem base_entries (u : Worker r) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : A.Assignment hn N R) (len : Fin n → ℕ) (hl : ∀ i, B ≤ len i) :
    L.base A x y s u =
      ∏ i, ∏ j : Fin (len i), L.kernel i (symbol u) (L.entry A u x y s i j.val) := by
  let i := axis hn R.1 u
  rw [Fintype.prod_eq_single i]
  · rw [L.base_kernel A u i (symbol u) (L.owner_here A u) x y s]
    symm
    rw [prod_padded (Fin.castLEEmb (hl i))]
    · refine prod_congr rfl (fun t _ => ?_)
      have he : (Fin.castLEEmb (hl i) t).val < B ∧ i = axis hn R.1 u := ⟨t.isLt, rfl⟩
      unfold entry
      simp only [dite_eq_left he]
      exact L.kernel_active _ _ _ _ _ _ _
    · intro j hj
      have he : ¬ (j.val < B ∧ i = axis hn R.1 u) := fun h => hj ⟨⟨j, h.1⟩, rfl⟩
      unfold entry
      simp only [dite_eq_right he, kernel_zero]
  · intro k hk
    apply prod_eq_one
    intro j _
    have he : ¬ (j.val < B ∧ k = axis hn R.1 u) := fun h => hk h.2
    unfold entry
    simp only [dite_eq_right he, kernel_zero]

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

/- # One set of scripts for all reports and all copies -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout

open Processor
variable {F : Type} [Field F] [Fintype F] {a b : Wire} {G : Diagram F a b}
  {n r h B K q D : ℕ} (L : Layout G n r h)
  (M : Bank (Fin n)) (u : Worker r)

open Classical in
/-- The choice of addresses is part of the script. It need not preserve
order, and can be chosen to match the controller's data layout. -/
abbrev Index := (i : Fin n) → L.LocalTape i (symbol u) → Fin (2 ^ M.width i)

open Classical in
theorem station_scripts (hG : G.Admits D (Cheap F K q))
    (hw : ∀ i, 2 * L.bill i (symbol u) K q D ≤ 2 ^ M.width i)
    (hl : ∀ i, B ≤ 2 ^ M.repetitions i) (idx : L.Index M u) :
    ∃ c : M.Bits F → Bool, ∀ (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ)
      (R : A.Report r (B * L.d)) (x : Fin B → Val a) (y : Fin B → Val b)
      (s : A.Assignment hn N R) (z : M.Data → Bool),
      (∀ i j v, z ⟨i, j, idx i v⟩ = L.entry A u x y s i j.val v) →
      M.result F (Sum.elim z c) = L.base A x y s u := by
  obtain ⟨c, hc⟩ := M.programs F (fun i => L.kernel i (symbol u)) _
    (fun i => L.kernel_net hG i (symbol u)) hw idx
  refine ⟨c, fun A hn N R x y s z hz => ?_⟩
  rw [hc, L.base_entries A u x y s _ hl]
  simp only [hz]

end MatrixMultiplicationAllFields.MatrixExponent.Diagonal.Layout
end

/-
# Public data independent of the replacement graph

A processor needs to know the exterior coloring and the number of
packets. The assignment to interior vertices and their tables is
entirely encoded by its station script.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor

open Diagonal
variable {F : Type} [Field F] {N l d B n r h : ℕ}

open Classical in
/-- Indexes the tape by the coordinates of `Label n r ⊕ (Position n r t h × Bool) ⊕ slots
(copies (Machine.tape N l l) d) ⊕ slots (copies .unit d)`. -/
abbrev Tape (N l d n r h t : ℕ) :=
  Label n r ⊕ (Position n r t h × Bool) ⊕ slots (copies (Machine.tape N l l) d) ⊕ slots (copies
    .unit d)

open Classical in
/-- The data for the format construction, including `count`, `colors`, `which`. -/
structure Format (N l d n r h : ℕ) where
  /-- The number of entries. -/
  count : ℕ
  /-- The `Format` component of type `Machine.Ports N l l → Label n r`. -/
  colors : Machine.Ports N l l → Label n r
  /-- The `Format` component of type `Tape N l d n r h count → Label n r`. -/
  which : Tape N l d n r h count → Label n r

namespace Format

open Classical in
/-- Uses `⟨S.layout.d, S.colors, S.layout.which⟩` as the representation. -/
def ofScheme {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
    (S : Scheme A hn G r B) : Format N l d n r h :=
  ⟨S.layout.d, S.colors, S.layout.which⟩

open Classical in
/-- Builds `Format N l d n r h where count` with the specified `count`, `colors`. -/
def prescribed (d h t : ℕ) (fa : Machine.Ports N l l → Label n r) : Format N l d n r h where
  count := t
  colors := fa
  which
    | .inl z => z
    | .inr (.inl (p, s)) => Expansion.endpoint p s
    | .inr (.inr (.inl i)) => fa (Machine.address N l l (port (Machine.tape N l l) d i).2)
    | .inr (.inr (.inr i)) => (port .unit d i).2.elim

open Classical in
theorem ofScheme_eq {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
    (S : Scheme A hn G r B) {fa : Machine.Ports N l l → Label n r} {t : ℕ}
    (hf : S.colors = fa) (ht : S.layout.d = t) : ofScheme S = prescribed d h t fa := by
  subst fa t
  unfold ofScheme prescribed
  congr 1
  funext u
  rcases u with z | ⟨p, s⟩ | i | i
  · rfl
  · rfl
  · exact S.exterior i
  · exact (port .unit d i).2.elim

variable (P : Format N l d n r h) (M : Bank (Fin n))

open Classical in
/-- The subtype of `u : Tape N l d n r h P.count` satisfying `P.which u i = g`. -/
abbrev LocalTape (i : Fin n) (g : Fin r) := {u : Tape N l d n r h P.count // P.which u i = g}
open Classical in
/-- The quantity computed by `(i : Fin n) → (g : Fin r) → P.LocalTape i g ↪ Fin (2 ^ M.width
i)`. -/
abbrev Index := (i : Fin n) → (g : Fin r) → P.LocalTape i g ↪ Fin (2 ^ M.width i)

variable (A : Expansion F n h) (hn : 2 ≤ n) (B : ℕ)

open Classical in
/-- The quantity computed by `A.Accepted (r := r) (d := B * P.count) hn (A.budget hn N)`. -/
abbrev Reports := A.Accepted (r := r) (d := B * P.count) hn (A.budget hn N)

open Classical in
/-- The value specified by `A.owner hn N R.val ∘ P.colors`. -/
def route (R : P.Reports A hn B) := A.owner hn N R.val ∘ P.colors

open Classical in
/-- Computes the serial by the application `A.ExtraSerial hn N R.val (Worker.index r) (Pin.src
(P.route A hn B R)) (Pin.dst (P.route A hn B R))`. -/
abbrev Serial (R : P.Reports A hn B) := A.ExtraSerial hn N R.val (Worker.index r)
  (Pin.src (P.route A hn B R)) (Pin.dst (P.route A hn B R))

variable (R : P.Reports A hn B) (s : A.Assignment hn N R.val)
  (x : Fin B → Val (copies (Machine.tape N l l) d)) (u : Worker r)

open Classical in
/-- In the case `.inl z`, this construction gives `decide (A.owner hn N R.val z = u)`. -/
def raw (j : Fin B) : Tape N l d n r h P.count → Bool
  | .inl z => decide (A.owner hn N R.val z = u)
  | .inr (.inl (p, v)) => A.rows s v (p.1.1, finProdFinEquiv (j, p.1.2)) p.2
  | .inr (.inr (.inl i)) => bits (copies (Machine.tape N l l) d) (x j) i
  | .inr (.inr (.inr i)) => bits (copies .unit d) (unitCopies d) i

open Classical in
/-- The fill of type `Bool` for the given inputs. -/
def fill (idx : P.Index M) (z : M.Data) : Bool :=
  if hv : z.2.1.val < B ∧ z.1 = Layout.axis hn R.val.1 u then
    Function.extend (idx z.1 (Layout.symbol u)) (fun t =>
      if A.owner hn N R.val (P.which t.val) = u then P.raw A hn B R s x u ⟨z.2.1.val, hv.1⟩ t.val
      else false) (fun _ => false) z.2.2
  else false

end Format
end MatrixMultiplicationAllFields.MatrixExponent.Processor
end

/- # Reading a site-independent address format at a program site -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor.Format

open Diagonal
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  (S : Scheme A hn G r B) (M : Bank (Fin n)) (idx : (ofScheme S).Index M)
  (R : S.Report) (s : A.Assignment hn N R.val)
  (x : Fin B → Val (copies (Machine.tape N l l) d)) (u : Worker r)

open Classical in
private theorem raw_eq (j : Fin B) (p : S.layout.Tape) :
    (ofScheme S).raw A hn B R s x u j p = S.layout.values
      (S.layout.siteMask A (hn := hn) (N := N) (R := R.val) u) x (fun _
        => unitCopies d) (A.rows s) j p := by
  rcases p with z|⟨p, b⟩|i|j <;> rfl

open Classical in
theorem fill_entry (i : Fin n) (j : Fin (2 ^ M.repetitions i))
    (p : S.layout.LocalTape i (Layout.symbol u)) :
    (ofScheme S).fill M A hn B R s x u idx ⟨i, j, idx i (Layout.symbol u) p⟩ =
      S.layout.entry A u x (fun _ => unitCopies d) s i j.val p := by
  unfold fill Layout.entry
  by_cases hv : j.val < B ∧ i = Layout.axis hn R.val.1 u
  · simp only [dite_eq_left hv]
    let g (t : (ofScheme S).LocalTape i (Layout.symbol u)) :=
      if A.owner hn N R.val ((ofScheme S).which t.val)
        = u then (ofScheme S).raw A hn B R s x u ⟨j.val, hv.1⟩ t.val else false
    refine ((idx i (Layout.symbol u)).injective.extend_apply g (fun _ => false) p).trans ?_
    unfold Layout.active Layout.siteMask
    simp only [decide_eq_true_eq]
    exact congrArg (fun t => if A.owner hn N R.val (S.layout.which p.val) = u then t else false)
      (raw_eq S R s x u _ p.val)
  · simp only [dite_eq_right hv]

end MatrixMultiplicationAllFields.MatrixExponent.Processor.Format
end

/-
# An interpreter independent of the interior of the graph

The only graph-specific input is the literal, consisting of a processor
number and one bank of scripts. Wire numbering may depend on the public
report. The bit lengths are fixed before any compressed diagram is given.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor
open Diagonal Machine
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}

open Classical in
/-- The data for the controller construction, including `index`, `number`, `links`, `packets`,
`pins`. -/
structure Controller (P : Format N l d n r h) (A : Expansion F n h)
    (hn : 2 ≤ n) (M : Bank (Fin n)) (B : ℕ) where
  /-- The identification of the indices of type `P.Index M`. -/
  index : P.Index M
  /-- The `Controller` component of type `(R : P.Reports A hn B) → P.Serial A hn B R`. -/
  number : (R : P.Reports A hn B) → P.Serial A hn B R
  links : 64 * (3 * r) ^ 2 ≤ N
  packets : ∀ s : Packet n r (B * P.count) → A.I, A.budget hn N (A.report hn s)
  pins : ∀ (R : A.Report r (B * P.count)) (u : Worker r),
    let f := A.owner hn N R ∘ P.colors
    128 * Fintype.card {e : Pin N l l r // Pin.src f e ≠ Pin.dst f e ∧
      (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N
  fits : Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r (B *
    P.count)) + 1)
    + 1 ≤ l
  literal : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l

namespace Controller

variable {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

open Classical in
/-- Computes the code by the application `M.literalCode F l r C.literal`. -/
abbrev code := M.literalCode F l r C.literal

open Classical in
/-- The indexed operation `feed (C.code none) (fun _ => false) (fun _ => false)`. -/
def pad : Val (tape N l l) := feed (C.code none) (fun _ => false) (fun _ => false)

open Classical in
/-- The private assignment supplies both the old exterior values and
the packet slots required by the original stations. -/
def joint (R : P.Reports A hn B) (c : M.Bits F → Bool) (ξ : Fin l → Bool) (u : Worker r)
    (y : Pin N l l r → Bool) (s : A.Assignment hn N R.val) : F :=
  let x := P.fill M A hn B R s (Pin.input C.pad y) u C.index
  Pin.mask F u ξ y * (M.result F (Sum.elim x c) * A.factor s u)

open Classical in
/-- The site used in the `Controller` construction. -/
def site (i : Fin (3 * r)) (c : M.Bits F → Bool) (R : P.Reports A hn B) (y : Fin (N / 4) → Bool) :=
  A.extraProcessor hn N R.val (Worker.index r) R.property.2 C.links
    (Pin.src (P.route A hn B R)) (Pin.dst (P.route A hn B R)) (C.pins R.val)
    (C.joint R c (C.code (some (i, c)))) (C.number R) i y

open Classical in
/-- The contents of an interpreter table at a valid script literal. -/
def run (i : Fin (3 * r)) (c : M.Bits F → Bool) (z : Fin l → Bool) (y : Fin (N / 4) → Bool) :=
  branch (A.encodeReport hn N r (B * P.count) l C.fits) (C.site i c) z y

open Classical in
/-- Requires `U C.pad () = 1 ∧ ∀ i c z y, U (feed (C.code (some (i, c))) z y) () = C.run i c z
y`. -/
def Agrees (U : Val (tape N l l) → Val .unit → F) : Prop :=
  U C.pad () = 1 ∧ ∀ i c z y, U (feed (C.code (some (i, c))) z y) () = C.run i c z y

end Controller
end MatrixMultiplicationAllFields.MatrixExponent.Processor
end

/- # Programming a replacement with its local station scripts -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor.Controller
open Diagonal Machine

variable {F : Type} [Field F] [Fintype F] {N l d B n r h K q D : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  {P : Format N l d n r h} {M : Bank (Fin n)} (C : Controller P A hn M B)
  (S : Scheme A hn G r B) (hP : Format.ofScheme S = P)
  (hG : G.Admits D (Cheap F K q))
  (hw : ∀ i g, 2 * S.layout.bill i g K q D ≤ 2 ^ M.width i)
  (hl : ∀ i, B ≤ 2 ^ M.repetitions i)

include hP hG hw hl in
open Classical in
/-- The graph-specific script is short and fixed before any report,
input assignment or physical-link value is known. -/
theorem programs (hf : S.fits) (U : Val (tape N l l) → Val .unit → F) (hu : C.Agrees U) :
    S.Programs C.pad U (S.encodeReport hf) := by
  subst P
  refine ⟨C.number, fun u => ?_⟩
  let v := (Worker.index r).symm u
  obtain ⟨c, hc⟩ := S.layout.station_scripts M v hG (fun i => hw i _) hl
    (fun i => C.index i (Layout.symbol v))
  let ξ := C.code (some (u, c))
  refine ⟨ξ, fun z y => ?_⟩
  have he (R : S.Report) : C.joint R c ξ v = S.joint C.pad R ξ v := by
    funext p a
    unfold joint Scheme.joint Layout.localWeight
    refine congrArg (fun x => Pin.mask F v ξ p * (x * A.factor a v)) ?_
    apply hc A hn N R.val (Pin.input C.pad p) (fun _ => unitCopies d) a
    exact Format.fill_entry S M C.index R a _ v
  have ht : C.site u c = fun R => S.simulate C.pad R (C.number R) u ξ := by
    funext R
    exact A.extraProcessor_congr hn N R.val (Worker.index r) R.property.2 C.links _ _ (C.pins R.val)
      (C.number R) u (he R)
  rw [hu.2 u c z y, run, ht]
  rfl

end MatrixMultiplicationAllFields.MatrixExponent.Processor.Controller
end

/- # Script and data capacity at a fixed scale -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Processor

open Diagonal
variable {F : Type} [Field F] [Fintype F] {N l d B n r h K q D C : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  (S : Scheme A hn G r B) (M : Bank (Fin n))

omit [Fintype F] in
open Classical in
theorem bill_bound (hc : S.compact C) (hd : D ^ 2 ≤ N) (hr : 0 < r) (hm : r ^ n ≤ C * N * d)
    (hw : ∀ i, 1000000 * C * N * d * rate K q (N + 2)
      ≤ 2 ^ (M.width i) * r) (i : Fin n) (g : Fin r) :
    2 * S.layout.bill i g K q D ≤ 2 ^ (M.width i) := by
  let t := C * N * d
  have hp : Fintype.card (Position n r S.layout.d h) ≤ 13 * t := by simpa [t, mul_assoc] using hc.1
  have hv : ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * t
    := by simpa [t, mul_assoc] using hc.2
  have hT := S.layout.tape_bound hv hp hm i g
  have hG : S.layout.instructions i g * r ≤ 100 * t := S.layout.gate_bound hv hp i g
  have hD : D ≤ N := (Nat.le_pow (by decide : 0 < 2)).trans hd
  let R := rate K q (N + 2)
  have hr' : 2 ≤ R := Nat.le_add_right _ _
  have hh : rate K q (D + 2) ≤ R := by unfold R rate; gcongr
  apply (Nat.mul_le_mul_right_iff hr).1
  refine le_trans ?_ (hw i)
  calc
    _ = 2 * (Fintype.card (S.layout.LocalTape i g) * r +
          (S.layout.instructions i g * r) * (1002 + 1000 * rate K q (D + 2)))
            := by unfold Layout.bill; ring
    _ ≤ 2 * (100 * t + 100 * t * (1002 + 1000 * R)) := by gcongr
    _ = t * (200 + 200 * (1002 + 1000 * R)) := by ring
    _ ≤ t * (1000000 * R) := by gcongr; omega
    _ = _ := by unfold t R; ring

open Classical in
theorem controller_exists (hf : S.fits) (hl : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l)
    (hw : ∀ i g, 2 * S.layout.bill i g K q D ≤ 2 ^ M.width i) :
    Nonempty (Controller (Format.ofScheme S) A hn M B) := by
  have h (i : Fin n) (g : Fin r) :
      Nonempty (S.layout.LocalTape i g ↪ Fin (2 ^ M.width i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    have := hw i g
    unfold Layout.bill at this
    omega
  exact ⟨⟨fun i g => (h i g).some, fun _ _ _ => (Fintype.equivFin _).symm,
    S.links, S.packets, S.pins, hf, hl⟩⟩

end MatrixMultiplicationAllFields.MatrixExponent.Processor
end
