/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Basic

/-!
# A stack sampled on a finite window

For averaging. Include the pieces even outside the window
(with zero arrows to total). `Moves` is a commuting square
for an arrow moving an individual summand.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open Sheet.Arr

open scoped Classical in
/-- A family of objects indexed by `ι` together with a stack over the finite set `F` whose parts are
those objects. -/
@[ext]
structure Rack (C : Sheet) {ι : Type} (F : Finset ι) where
  /-- The object assigned to each index in `ι`. -/
  X : ι → C.Ob
  /-- The stack over `F` whose parts are the objects `X i`. -/
  pile : C.Stack F
  part_eq (i : F) : pile.part i = X i

namespace Rack

variable {C : Sheet} {ι : Type} {F : Finset ι}

open scoped Classical in
/-- The rack on `F` obtained by stacking the objects `X i`. -/
def sample (F : Finset ι) (X : ι → C.Ob) : Rack C F :=
  ⟨X, stack (fun i => X i), fun _ => rfl⟩

variable (s t : Rack C F) {i j k : ι}

open scoped Classical in
/-- The total object of the rack's stack. -/
abbrev total := s.pile.total

open scoped Classical in
/-- The inclusion of the `i`-th object into the total if `i ∈ F`, and the zero arrow otherwise. -/
def leg (i : ι) : C.Arr :=
  if h : i ∈ F then s.pile.inc ⟨i,h⟩ else (s.X i).zero s.total

open scoped Classical in
theorem leg_on (i : ι) : s.leg i :ₒ s.X i ⟶ s.total := by
  unfold leg; split
  · next h => rw [← s.part_eq ⟨i,h⟩]; exact s.pile.inc_on _
  · exact ⟨rfl,rfl⟩

open scoped Classical in
theorem leg_eq (i : F) : s.leg i = s.pile.inc i := dite_eq_left i.property

open scoped Classical in
/-- A commuting square: an arrow `f` between totals carries the leg at `i` to the leg at `j` via
`h`. -/
structure Moves (i j : ι) (f h : C.Arr) : Prop where
  total : f :ₒ s.total ⟶ t.total
  piece : h :ₒ s.X i ⟶ t.X j
  comm : f ⊚ s.leg i = t.leg j ⊚ h

variable {s t} {f g h r : C.Arr}

open scoped Classical in
theorem Moves.id (s : Rack C F) (i : ι) :
    s.Moves s i i s.total.id (s.X i).id :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, by rw [id_comp (s.leg_on i).tgt, comp_id (s.leg_on i).src]⟩

open scoped Classical in
theorem Moves.sca (s : Rack C F) (i : ι) {K : Type*} [Field K] [C.Linear K] (a : K) :
    s.Moves s i i (s.total.sca a) ((s.X i).sca a) :=
  ⟨Ob.sca_on .., Ob.sca_on ..,
   by rw [sca_comp a (s.leg_on i).tgt, comp_sca a (s.leg_on i).src]⟩

open scoped Classical in
theorem Moves.comp {u} (a : t.Moves u j k g r) (b : s.Moves t i j f h) :
    s.Moves u i k (g ⊚ f) (r ⊚ h) :=
  ⟨a.total.comp b.total, a.piece.comp b.piece, by
    rw [comp_assoc, b.comm, ← comp_assoc, a.comm, comp_assoc]⟩

open scoped Classical in
theorem Moves.add (a : s.Moves t i j f h) (b : s.Moves t i j g r) :
    s.Moves t i j (f+g) (h+r) :=
  ⟨⟨a.total.src,a.total.tgt⟩, ⟨a.piece.src,a.piece.tgt⟩, by
    rw [add_comp (a.total.par b.total), comp_add _ (a.piece.par b.piece), a.comm, b.comm]⟩

open scoped Classical in
theorem Moves.outside (hi : i ∉ F) (hj : j ∉ F)
    (a : f :ₒ s.total ⟶ t.total) (b : h :ₒ s.X i ⟶ t.X j) :
    s.Moves t i j f h :=
  ⟨a, b, by rw [leg, dite_eq_right hi, leg, dite_eq_right hj, comp_zero, zero_comp, a.tgt, b.src]⟩

open scoped Classical in
/-- Two arrows tested equal at the piece. -/
structure Match (s : Rack C F) (i : ι) (f g : C.Arr) : Prop where
  par : f.Par g
  src : f.src = s.total
  eq : f ⊚ s.leg i = g ⊚ s.leg i

open scoped Classical in
theorem Moves.matchOf (a : s.Moves t i j f h) (b : s.Moves t i j g r) (e : h = r) :
    s.Match i f g :=
  ⟨a.total.par b.total, a.total.src, by rw [a.comm, b.comm, e]⟩

variable (s t)

open scoped Classical in
theorem test (ne : F.Nonempty) (H : ∀ i ∈ F, s.Match i f g) : f = g := by
  obtain ⟨_, hj⟩ := ne
  have p := H _ hj
  refine s.pile.inc_ext ⟨p.src,rfl⟩ ⟨p.par.src.symm.trans p.src,p.par.tgt.symm⟩ ?_
  intro i
  rw [← s.leg_eq]
  exact (H i i.property).eq

open scoped Classical in
/-- Sum arrows shifting indices, cut off at boundary. -/
def shift (w : ι → ι) (u : ι → C.Arr) : C.Arr :=
  s.pile.desc t.total (fun i => t.leg (w i) ⊚ u i)

open scoped Classical in
theorem shift_on (w u) : s.shift t w u :ₒ s.total ⟶ t.total := ⟨rfl,rfl⟩

open scoped Classical in
theorem moves_shift {w : ι → ι} {u : ι → C.Arr}
    (hu : ∀ i ∈ F, u i :ₒ s.X i ⟶ t.X (w i)) (hi : i ∈ F) :
    s.Moves t i (w i) (s.shift t w u) (u i) := by
  refine ⟨shift_on .., hu i hi, ?_⟩
  rw [leg, dite_eq_left hi, shift, s.pile.desc_inc]
  intro j
  rw [s.part_eq]
  exact (t.leg_on _).comp (hu _ j.property)

open scoped Classical in
/-- Ordinary diagonal. -/
def direct (u : ι → C.Arr) : C.Arr :=
  s.pile.diag t.pile (fun i => u i)

open scoped Classical in
theorem direct_on (u) : s.direct t u :ₒ s.total ⟶ t.total := ⟨rfl,rfl⟩

open scoped Classical in
theorem moves_direct {P : ι → Prop} {u : ι → C.Arr}
    (hp : ∀ i ∈ F, P i) (hu : ∀ i, P i → u i :ₒ s.X i ⟶ t.X i) (hi : P i) :
    s.Moves t i i (s.direct t u) (u i) := by
  by_cases h : i ∈ F
  · refine ⟨direct_on .., hu i hi, ?_⟩
    rw [leg, leg, dite_eq_left h, dite_eq_left h, direct, Stack.diag_inc]
    intro j
    rw [s.part_eq, t.part_eq]
    exact hu _ (hp _ j.property)
  · exact .outside h h (direct_on ..) (hu i hi)

open scoped Classical in
theorem direct_iso {u : ι → C.Arr}
    (hu : ∀ i ∈ F, u i :ₒ s.X i ⟶ t.X i) (hi : ∀ i ∈ F, (u i).Iso) :
    (s.direct t u).Iso :=
  (Stack.iso_diag_iff s.pile t.pile (by
    intro i; rw [s.part_eq, t.part_eq]; exact hu _ i.property)).mpr fun i => hi _ i.property

variable [C.Tensor]

open scoped Classical in
/-- The rack with every object and the stack tensored on the right by `x`. -/
def tensor (x : C.Ob) : Rack C F where
  X i := s.X i * x
  pile := s.pile.tensorRight x
  part_eq i := by rw [Stack.tensorRight_part, s.part_eq]

open scoped Classical in
theorem tensor_one : s.tensor 1 = s :=
  Rack.ext (funext fun i => mul_one _) (Stack.ext_inc _ _
    (funext fun i => mul_one _) (mul_one _) (funext fun i => by simp [tensor, Ob.id_one]))

open scoped Classical in
theorem tensor_assoc (x y) : (s.tensor x).tensor y = s.tensor (x*y) :=
  Rack.ext (funext fun i => mul_assoc ..) (Stack.ext_inc _ _
    (funext fun i => mul_assoc ..) (mul_assoc ..)
    (funext fun i => by simp [tensor, Ob.id_mul, mul_assoc]))

open scoped Classical in
theorem tensor_leg (x : C.Ob) (i) : (s.tensor x).leg i = s.leg i * x.id := by
  unfold leg
  split
  · rfl
  · rw [zero_mul_arr]; rfl

variable {s t}

open scoped Classical in
theorem Moves.tensor {x y} (a : s.Moves t i j f h) (b : g :ₒ x ⟶ y) :
    (s.tensor x).Moves (t.tensor y) i j (f * g) (h * g) := by
  refine ⟨a.total.mul b, a.piece.mul b, ?_⟩
  rw [tensor_leg, tensor_leg,
    ← comp_mul_comp ((s.leg_on i).tgt.trans a.total.src.symm) b.src.symm,
    ← comp_mul_comp (a.piece.tgt.trans (t.leg_on j).src.symm) b.tgt,
    comp_id b.src, id_comp b.tgt, a.comm]

open scoped Classical in
theorem Moves.tensor_id (a : s.Moves t i j f h) (x : C.Ob) :
    (s.tensor x).Moves (t.tensor x) i j (f * x.id) (h * x.id) :=
  a.tensor ⟨rfl,rfl⟩

end Rack
end OAI.NumberTheory.BSD.RADCOM.C05
