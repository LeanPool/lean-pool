/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- import Kepler.Graphs NARROWED (2026-09-29): the umbrella drags
-- TameClassification -> Cert{Pent,Quad,Hex} -> the full 585-shard cert
-- chain into this module's closure; this pure list-machinery layer only
-- uses ArchiveData.  Rebuild-hygiene, no semantic change.
module

public import LeanPool.Kepler.Graphs.PlaneGraphIso
public import LeanPool.Kepler.Graphs.StaticCert.TriCertArchTree
public import LeanPool.Kepler.Graphs.StaticCert.QuadCertArchTree
public import LeanPool.Kepler.Graphs.StaticCert.PentCertArchTree
public import LeanPool.Kepler.Graphs.StaticCert.HexCertArchTree
public import LeanPool.Kepler.Graphs.GoodList.GoodListCore

/-!
# Good List Defs

Kepler/Assembly/GoodListDefs - `good_list` Pure Definition Layer + Bool Reflection (P6-C).

Flyspeck references: `Kepler/Assembly.lean`.
Flyspeck references: `native_decide`, `Kepler/Assembly/GoodListShard*.lean`.
No need for Import assembly spinals (avoiding to pull the interface into the spectrojust audit).
`Kepler.Assembly` does not change the external signature of this module through the Import.

HOL Light Flyspeck, reference/flyspeck committee 1ce0353):
  - `formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl`(`list_pairs` /
    `list_of_darts` / `find_face` / `e_list` / `f_list` / `n_list` / `good_list`);
  - `tame/ssreflect/seq2-compiled.hl`(`next_el` / `prev_el`);
  - `text_formalization/general/the_kepler_conjecture.hl:40`
    (`tame_archive_lists`).
-/

@[expose] public section

open Kepler.Graphs

namespace Kepler.Assembly

/-! ### `list_hypermap` Machinery (`formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl`) -/

/--
HOL `list_pairs`(list_hypermap-compiled.hl:19):`list_pairs list = zip list (rot 1 list)`,
Of which ssreflect `rot n s = drop n s ++ take n s` (inlined `n = 1`).
-/
def listPairs {α : Type _} (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/--
HOL `list_of_darts`(list_hypermap-compiled.hl:20-21):
`foldr (λlist a. (list_pairs list) ++ a) [] L`, or `flatten (map list_pairs L)`.
-/
def listOfDarts (L : fgraph ℕ) : List (ℕ × ℕ) := (L.map listPairs).flatten

/--
Hol `next_el` (`tame/ssreflect/seq2-compiled.hl:24-25`)
`next_el s x = if (indexl x s = sizel s - 1) then (headl x s) else (nth x s (indexl x s + 1))`.
Lean's `List.idxOf` agrees with HOL `indexl`, including returning the length when `x ∉ s`.
The counterparts of `headl x s` and `nth x s i` are `s.headD x` and `s.getD i x`.
-/
def nextEl {α : Type _} [BEq α] (s : List α) (x : α) : α :=
  if s.idxOf x = s.length - 1 then s.headD x else s.getD (s.idxOf x + 1) x

/--
Hol `prev_el` (seq2-compiled.hl:26-27)
`prev_el s x = if ~(MEM x s) then x
  else if (indexl x s = 0) then (last x s) else (nth x s (indexl x s - 1))`.
-/
def prevEl {α : Type _} [DecidableEq α] (s : List α) (x : α) : α :=
  if x ∉ s then x else if s.idxOf x = 0 then s.getLastD x else s.getD (s.idxOf x - 1) x

/--
HOL `find_face` (list_hypermap-compiled.hl:47-48 by `find_list` / `list_of_faces`):
The first **dart list of `L` with `d` as face (`list_pairs l` with `d`)**; no `[]`.
-/
def findFaceDarts (L : fgraph ℕ) (d : ℕ × ℕ) : List (ℕ × ℕ) :=
  listPairs ((L.find? fun l => decide (d ∈ listPairs l)).getD [])

/-- HOL `e_list`(list_hypermap-compiled.hl:54):`e_list d = (SND d, FST d)`. -/
def eList (d : ℕ × ℕ) : ℕ × ℕ := (d.2, d.1)

/-- HOL `f_list`(list_hypermap-compiled.hl:53):`f_list L d = next_el (find_face L d) d`. -/
def fList (L : fgraph ℕ) (d : ℕ × ℕ) : ℕ × ℕ := nextEl (findFaceDarts L d) d

/-- HOL `n_list`(list_hypermap-compiled.hl:55):
`n_list L d = e_list (prev_el (find_face L d) d)`. -/
def nList (L : fgraph ℕ) (d : ℕ × ℕ) : ℕ × ℕ := eList (prevEl (findFaceDarts L d) d)

/--
Hol `good_list` (list_hypermap-compiled.hl:62-65)
`good_list L <=> uniq (list_of_darts L) /\ all (λl. ~(l = [])) L /\
  (!d. MEM d (list_of_darts L) ==> MEM (SND d, FST d) (list_of_darts L))`.
(`uniq` ↦ `List.Nodup`.)
-/
def GoodList (L : fgraph ℕ) : Prop :=
  (listOfDarts L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧
    ∀ d ∈ listOfDarts L, (d.2, d.1) ∈ listOfDarts L

/--
HOL `ALL good_list a` (the_main_statement.hl:49 adhesive, `Seq2.ALL_all` active).
-/
def AllGoodList (a : List (fgraph ℕ)) : Prop := ∀ L ∈ a, GoodList L

/--
HOL `tame_archive_lists`(`archive = set_of_list tame_archive_lists`,
the_kepler_conjecture.hl:40) side data form for Lean: pure kernel `StaticPeel` via `S2b`
Flyspeck references: `576`, `Tri=1, Quad=273, Pent=290, Hex=12`.
The face lists come from the
[Bauer–Nipkow Flyspeck-Tame archive](https://isa-afp.org/entries/Flyspeck-Tame.html).
4 Zero-Mathlib `ArchTree` (zero `ArchiveData` dependent).
-/
noncomputable def tameArchiveLists : List (fgraph ℕ) :=
  Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux [] ++
  Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux [] ++
  Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux [] ++
  Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux []

/-! ### Boolean Reflection Layer (P6-C Bulk Verification Machinery) -/

/--
`GoodList` 's Bool Checker (`GoodList` is `def`, TC does not synthesize it,
Flyspeck references: `List.all`, `decide (GoodList L)`.
Flyspeck references: `Decidable`, `decide`, `&&`.
-/
def goodListB (L : fgraph ℕ) : Bool :=
  decide ((listOfDarts L).Nodup) &&
  decide (∀ l ∈ L, l ≠ []) &&
  decide (∀ d ∈ listOfDarts L, (d.2, d.1) ∈ listOfDarts L)

/--
Reflection: `goodListB L = true → GoodList L` (pure kernel certificate).
-/
theorem good_of_goodListB {L : fgraph ℕ} (h : goodListB L = true) : GoodList L := by
  unfold goodListB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩

/--
The whole reflection: `(l.all goodListB) = true → ∀ L ∈ l, GoodList L` (pure kernel certificate).
-/
theorem good_of_all {l : List (fgraph ℕ)} (h : l.all goodListB = true) :
    ∀ L ∈ l, GoodList L :=
  fun L hL => good_of_goodListB ((List.all_eq_true.mp h) L hL)

/--
Flyspeck references: `take`, `drop`, `all goodListB`, `all goodListB`.
Flyspeck references: `GoodListAll`.
-/
theorem all_of_take_drop {l : List (fgraph ℕ)} {n : ℕ}
    (h1 : (l.take n).all goodListB = true) (h2 : (l.drop n).all goodListB = true) :
    l.all goodListB = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

/-- Exact unconditional equivalence between `goodListBK` and `goodListB`. -/
theorem goodListBK_eq (g : fgraph ℕ) : goodListBK g = goodListB g :=
  goodListBK_eq_slow g

end Kepler.Assembly

namespace Kepler.Text.LP.DenseCore

/-- `S7` archive alias matching the 576-graph S2b archive verbatim. -/
noncomputable abbrev tameArchiveListsS7 : List (Kepler.Graphs.fgraph ℕ) :=
  Kepler.Assembly.tameArchiveLists

end Kepler.Text.LP.DenseCore
