/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Terminals

/-!
# Interval in complete
-/

@[expose] public section
noncomputable section
open C185Mix C185Grade C185Square C185Multi
namespace C185Complete

/-- Number of cuts, the integer quotient of `N - 40` by the period `q`. -/
abbrev R (N q : ℕ) := (N-40)/q

/-- Vertical seam columns at positions `20 + i * q` for the fixed-period partition. -/
abbrev Cuts (N q : ℕ) (hq : 21 ≤ q) := columns N q hq
/-- A nonempty fiber that meets none of the four physical sides. -/
def Regular {N : ℕ} (C : Finset (Column N)) (j : BlockID N) :=
  Nonempty (Vert C j) ∧ j ∉ terminal C

theorem strict_inside {N : ℕ} {C : Finset (Column N)} {j : BlockID N}
    (H : Regular C j) (v : Vert C j) :
    0<v.val.1.val ∧ v.val.1.val<N ∧ 0<v.val.2.val ∧ v.val.2.val<N := by
  have e := mt (terminal_spec C j).mpr H.2
  have a : v.val.1.val ≠ 0 := fun h => e ⟨v,Or.inl (Fin.ext h)⟩
  have b : v.val.1.val ≠ N := fun h => e ⟨v,Or.inr (Or.inl (Fin.ext h))⟩
  have c : v.val.2.val ≠ 0 := fun h => e ⟨v,Or.inr (Or.inr (Or.inl (Fin.ext h)))⟩
  have d : v.val.2.val ≠ N := fun h => e ⟨v,Or.inr (Or.inr (Or.inr (Fin.ext h)))⟩
  have f := v.val.1.isLt; have g := v.val.2.isLt; omega

/-- No retained ID can cross a deleted column along its antidiagonal. -/
theorem no_cross {N : ℕ} {C : Finset (Column N)} {j : BlockID N}
    (v w : Vert C j) {c : Column N} (hc : c ∈ C)
    (hv : v.val.1.val ≤ c.val.val) (hw : c.val.val < w.val.1.val) : False := by
  have e := congrArg Prod.fst (v.property.trans w.property.symm)
  have a : c ∈ (blockID C w.val).1 := Finset.mem_filter.mpr ⟨hc,hw⟩
  rw [←e] at a
  exact (not_lt.mpr hv) (Finset.mem_filter.mp a).2

/-- The horizontal minimum and maximum are both created by real cuts,
not by the endpoints of the square. -/
theorem extreme_cuts {N q : ℕ} {hq : 21 ≤ q} {j : BlockID N} (H : Regular (Cuts N q hq) j) :
    ∃ v w : Vert (Cuts N q hq) j, ∃ i k : Fin (R N q),
      v.val.1.val=i.val*q+21 ∧ w.val.1.val=k.val*q+20 ∧
      ∀ u : Vert (Cuts N q hq) j, v.val.1.val≤u.val.1.val ∧ u.val.1.val≤w.val.1.val := by
  classical
  obtain ⟨u⟩ := H.1
  let f := fun (v : Vert (Cuts N q hq) j) => v.val.1.val
  obtain ⟨v,_,lo⟩ := Finset.exists_min_image Finset.univ f ⟨u,Finset.mem_univ _⟩
  obtain ⟨w,_,hi⟩ := Finset.exists_max_image Finset.univ f ⟨u,Finset.mem_univ _⟩
  have V := strict_inside H v
  have W := strict_inside H w
  let ep : Edge N := (⟨v.val.1.val-1,by omega⟩,⟨v.val.2.val,by omega⟩)
  let en : Edge N := (⟨w.val.1.val,by omega⟩,⟨w.val.2.val-1,by omega⟩)
  have EV : vRight ep=v.val := Prod.ext (Fin.ext (by change v.val.1.val-1+1=_; omega)) (Fin.ext rfl)
  have EW : vLeft en=w.val := Prod.ext (Fin.ext rfl) (Fin.ext (by change w.val.2.val-1+1=_; omega))
  have p : deleted (Cuts N q hq) ep := by
    by_contra h
    have same := (same_block_iff _ ep).mpr h
    rw [EV,v.property] at same
    have vlow := lo ⟨_,same⟩ (Finset.mem_univ _)
    change v.val.1.val≤v.val.1.val-1 at vlow; omega
  have n : deleted (Cuts N q hq) en := by
    by_contra h
    have same := (same_block_iff _ en).mpr h
    rw [EW,w.property] at same
    have whigh := hi ⟨_,same.symm⟩ (Finset.mem_univ _)
    change w.val.1.val+1≤w.val.1.val at whigh; omega
  obtain ⟨c,hc,ce⟩ := p
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨c,hc,cf⟩ := n
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hc
  have g := congrArg Fin.val ce; have h := congrArg Fin.val cf
  change i.val*q+20 = v.val.1.val-1 at g
  change k.val*q+20 = w.val.1.val at h
  exact ⟨v,w,i,k,by omega,h.symm,fun u => ⟨lo u (Finset.mem_univ _),hi u (Finset.mem_univ _)⟩⟩
end C185Complete
