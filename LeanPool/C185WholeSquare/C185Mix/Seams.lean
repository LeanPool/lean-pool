/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Cascade

/-!
# Seams in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Screen C185Square C185Fine C185Multi C185End
namespace C185Mix
variable {N : ℕ}
/-- Columns with room for twenty edge positions on either side. -/
abbrev Column (N : ℕ) := {x : Fin N // 20≤x.val ∧ x.val+20<N}
private def fitting (x : Column N) (y : Fin N) : {p : Patch N // atEdge p=(x.val,y)} := by
  have hx := x.property.1
  have hx' := x.property.2
  by_cases low : y.val < 20
  · let a : Start N (y.val+21) := (⟨0,by omega⟩,⟨x.val.val-20,by omega⟩)
    refine ⟨.right a (by omega) (Or.inl rfl),?_⟩
    apply Prod.ext <;> apply Fin.ext <;> simp [atEdge,trans,tip,edge,C185End.central,a]; omega
  · by_cases hi : y.val+20<N
    · let a : Cut N := (⟨x.val.val-20,by omega⟩,⟨y.val-20,by omega⟩)
      refine ⟨.mid a,?_⟩
      apply Prod.ext <;> apply Fin.ext <;> change _-20+20=_ <;> dsimp only <;> omega
    · let k := N-1-y.val
      let a : Start N (k+21) := (⟨x.val.val-k,by dsimp [k]; omega⟩,⟨y.val-20,by dsimp [k]; omega⟩)
      refine ⟨.left a (by dsimp [k]; omega) (Or.inr (by dsimp [a,k]; omega)),?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp [atEdge,tip,edge,C185End.central,a,k] <;> omega
/-- Choose an interior or boundary reconstruction window for a specified seam edge. -/
@[no_expose] def patchFor (i : Column N × Fin N) := (fitting i.1 i.2).val
theorem at_patch (i : Column N × Fin N) : atEdge (patchFor i)=(i.1.val,i.2) := (fitting ..).property
private theorem local_span (p : Patch N) (e : Edge N) (h : touches p e) :
    e.1.val ≤ (atEdge p).1.val+20 ∧ (atEdge p).1.val ≤ e.1.val+20 ∧
    e.1.val+e.2.val=(atEdge p).1.val+(atEdge p).2.val := by
  cases p with
  | mid a =>
    obtain ⟨j,rfl⟩ := h
    change a.1.val+j.val ≤ a.1.val+20+20 ∧ a.1.val+20 ≤ a.1.val+j.val+20 ∧
      a.1.val+j.val+(a.2.val+(41-(j.val+1)))=a.1.val+20+(a.2.val+20)
    omega
  | @left k a hk b =>
    obtain ⟨j,rfl⟩ := h
    simp only [atEdge,tip,edge,C185End.central]; omega
  | @right k a hk b =>
    obtain ⟨j,hj⟩ := h
    have h' : e=trans (edge N (k+21) a j) := (congrArg trans hj).symm
    subst e; simp only [atEdge,tip,edge,C185End.central,trans]; omega
/-- Distinct seam columns differ by more than twenty positions. -/
def spaced (C : Finset (Column N)) := ∀ x ∈ C, ∀ z ∈ C, x≠z →
    x.val.val+20<z.val.val ∨ z.val.val+20<x.val.val
/-- List one reconstruction window for each edge of each selected seam column. -/
def seams (C : Finset (Column N)) := (C ×ˢ (Finset.univ : Finset (Fin N))).toList.map patchFor
theorem all_seams_legal (C : Finset (Column N)) (sep : spaced C) : legal (seams C) := by
  have aux (L : List (Column N × Fin N)) (hn : L.Nodup) (bel : ∀ i ∈ L,
    i.1 ∈ C) : legal (L.map patchFor) := by
    induction L with
    | nil => trivial
    | cons i L ih =>
      rw [List.nodup_cons] at hn
      refine ⟨?_,ih hn.2 (fun u hu => bel u (List.mem_cons_of_mem i hu))⟩
      intro p hp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      have A := local_span (patchFor i) (atEdge (patchFor j)) h
      rw [at_patch,at_patch] at A; dsimp only at A
      by_cases ex : i.1=j.1
      · have xx : i.1.val.val=j.1.val.val := congrArg (fun col : Column N => col.val.val) ex
        have eq : j=i := Prod.ext ex.symm (Fin.ext (by omega))
        exact hn.1 (eq ▸ hj)
      · have apart :=
          sep i.1 (bel i (List.mem_cons_self ..)) j.1 (bel j (List.mem_cons_of_mem i hj)) ex
        rcases apart with u | u <;> omega
  apply aux _ (Finset.nodup_toList _)
  intro i hi; exact (Finset.mem_product.mp (Finset.mem_toList.mp hi)).1
theorem seam_membership (C : Finset (Column N)) (e : Edge N) :
    e ∈ (seams C).map atEdge ↔ ∃ c ∈ C, c.val=e.1 := by
  constructor
  · intro h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨i.1,(Finset.mem_product.mp (Finset.mem_toList.mp hi)).1,by rw [at_patch]⟩
  · rintro ⟨c,hc,eq⟩
    let i := (c,e.2)
    have hi : i ∈ (C ×ˢ (Finset.univ : Finset (Fin N))).toList := Finset.mem_toList.mpr
      (Finset.mem_product.mpr ⟨hc,Finset.mem_univ _⟩)
    exact List.mem_map.mpr ⟨patchFor i,List.mem_map.mpr ⟨i,hi,rfl⟩,
      (at_patch i).trans (Prod.ext eq rfl)⟩
theorem seam_count (C : Finset (Column N)) : (seams C).length=C.card*N := by simp [seams]
end C185Mix
