/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Lab
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Input

/-!
# Amplifying the input measurements
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

open scoped Classical in
/-- Data under test for approximate commutativization. -/
structure Contest (C : Sheet) [C.Tensor] [C.Length] (t : Tune g L) where
  /-- The object under test, of positive rank. -/
  X : C.Ob
  pos : 0 < X.rk
  /-- The measurement idempotents on `X * X`, indexed by labels. -/
  p : L → (X * X).End
  /-- The element of `K` assigned to each label. -/
  k : L → K
  meas : CompleteOrthogonalIdempotents p
  flat : Flat g.δ t.α X p k

namespace Contest
variable (M : Contest C t)

open scoped Classical in
/-- The letter of color `x` carrying the object `M.X`. -/
def atom (x : ℕ) : Letter C := ⟨x, 0, M.X, M.pos⟩

open scoped Classical in
/-- The one-letter word of color `x`. -/
def vertex (x) := Word.single (M.atom x)

open scoped Classical in
omit [C.Rectangle] in
lemma apart {x y} (h : x ≠ y) : Disjoint (M.vertex x).set (M.vertex y).set := by
  simp [vertex, atom, h]

open scoped Classical in
/-- The two-letter word on colors `x` and `y`, with index `1` on the second letter when `x = y`. -/
def edge (x y : ℕ) : Word C :=
  (M.vertex x).join (Word.single ⟨y, if x = y then 1 else 0, M.X, M.pos⟩)
    (by by_cases h : x = y <;> simp [vertex, atom, h])

open scoped Classical in
/-- The ring map from endomorphisms of `M.X * M.X` to the cylinder ring through the edge word. -/
def op (x y : ℕ) : (M.X * M.X).End →+* Cyl C := (M.edge x y).cyl

open scoped Classical in
lemma op_eq {x y} (h : x ≠ y) (f) :
    M.op x y f = ((M.vertex x).join _ (M.apart h)).cyl f :=
  Word.cyl_eq _ _ (by simp [edge,vertex,atom,Word.join,Word.single,h]) rfl
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

open Word

open scoped Classical in
lemma tests {x y z} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    Triangle g.δ t.α M.k (fun i => M.op x y (M.p i)) (fun i => M.op y z (M.p i))
      (fun i => M.op x z (M.p i)) := by
  let vx := M.vertex x
  let vy := M.vertex y
  let vz := M.vertex z
  let T := (vx.join vy (M.apart xy)).join vz (by
    rw [set_join, Set.disjoint_union_left]; exact ⟨M.apart xz, M.apart yz⟩)
  let R := vx.join (vy.join vz (M.apart yz)) (by
    rw [set_join, Set.disjoint_union_right]; exact ⟨M.apart xy, M.apart xz⟩)
  let S := (vx.join vz (M.apart xz)).join vy (by
    rw [set_join, Set.disjoint_union_left]; exact ⟨M.apart xy, M.apart yz.symm⟩)
  let a (i) : T.ob.End := (Slot.right _ _).op (M.p i)
  let b (i) : T.ob.End := ⟨M.X.id * (M.p i).arr, show _ :ₒ M.X*M.X*M.X ⟶ M.X*M.X*M.X by wt⟩
  have e (i) : M.op x y (M.p i) = T.cyl (a i) := by
    rw [M.op_eq xy]; exact (cyl_first ..).symm
  have f (i) : M.op y z (M.p i) = T.cyl (b i) := by
    rw [M.op_eq yz]
    trans R.cyl ((Slot.left _ _).op (M.p i))
    · exact (cyl_second ..).symm
    · exact cyl_eq _ _ (List.append_assoc ..).symm (Slot.arr_left_op ..)
  let s := M.X.id * M.X.swap M.X
  have r : path S T s := by
    have h := (path_id vx).mul (path_swap (M.apart yz.symm))
    change Route _ ((_ ++ _) ++ _) ((_ ++ _) ++ _) _
    rw [List.append_assoc, List.append_assoc]
    exact h
  let c (i) : T.ob.End := (Slot.ofIso s (path_on r) r.iso).op (a i)
  have h (i) : M.op x z (M.p i) = T.cyl (c i) := by
    rw [M.op_eq xz]
    trans S.cyl (a i)
    · exact (cyl_first ..).symm
    · exact (cyl_path r (a i)).symm
  have si : s.inv = s := by
    unfold s
    rwₒ [Iso.inv_mul, inv_swap, Split.invIdentity]
  have ce (i) : (c i).arr = s ⊚ (a i).arr ⊚ s := by
    unfold c
    refine (Slot.arr_ofIso_op ..).trans ?_
    rw [si]
  obtain ⟨ab,ac,bc,bad⟩ := M.flat
  have read (z : T.ob.End) : Lab.rk (T.cyl z) ≤ t.α ↔ len z.arr ≤ t.α * T.ob.rk := by
    rw [rk_cyl, div_le_iff₀ T.pos]
  simp only [Triangle, cm, e, f, h, ← map_mul, ← map_sub, read,
    Hom.arr_sub, Hom.arr_mul, ce]
  exact ⟨ab,ac,bc,bad⟩

open scoped Classical in
/-- The input data in the cylinder ring obtained by transporting the projectors and measurements of
`M` along edge words. -/
def input : Input t (Cyl C) where
  p x y i := M.op x y (M.p i)
  k := M.k
  loc x y i := (M.edge x y).on_cyl (by
    simp [colors,edge,vertex,atom, Set.insert_subset_iff]) _
  rename σ x y i := by
    refine ((M.edge x y).ren_cyl σ (M.p i)).trans ?_
    change _ = (M.edge _ _).cyl (M.p i)
    exact cyl_eq _ _ (by simp [move,edge,vertex,atom,join,single,Letter.move]) rfl
  meas x y := M.meas.map (M.op x y)
  tests := M.tests

end Contest
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
