/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Chart

/-!
# Inventory in complete
-/

@[expose] public section
noncomputable section
open C185Mix C185Grade C185Square C185Multi
namespace C185Complete
/-- Exhaustion: the two extreme cuts of any nonterminal fiber are consecutive.
The diagonal height parameter is determined by the rightmost physical site. -/
theorem regular_is_chart {N q : ℕ} (hq : 21 ≤ q) {j : BlockID N} (H : Regular (Cuts N q hq) j) :
    ∃ b : Chart N q, chartID hq b=j := by
  obtain ⟨v,w,i,k,hv,hw,span⟩ := extreme_cuts H
  have le := (span w).1
  have ilt : i.val < k.val := by
    by_contra! h
    have := Nat.mul_le_mul_right q h
    omega
  have next : k.val=i.val+1 := by
    by_contra! ne
    let c := rail N q hq ⟨i.val+1,by have t : k.val < (N-40)/q := k.isLt;omega⟩
    have mem : c ∈ Cuts N q hq := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have pos : c.val.val=i.val*q+q+20 := by change (i.val+1)*q+20=_;rw [Nat.succ_mul]
    have z := Nat.mul_le_mul_right q (show i.val+2≤k.val by omega)
    rw [Nat.add_mul] at z
    exact no_cross v w mem (by omega) (by omega)
  rw [next,Nat.succ_mul] at hw
  have L := strict_inside H v; have U := strict_inside H w
  have d := congrArg (fun a : BlockID N => a.2.val) (v.property.trans w.property.symm)
  change v.val.1.val+v.val.2.val=w.val.1.val+w.val.2.val at d
  let b : Chart N q := (⟨i.val,by have := k.isLt; omega⟩,⟨w.val.2.val-1,by omega⟩)
  refine ⟨b,?_⟩
  have eq : v.val=anchorSite hq b := Prod.ext (Fin.ext hv) (Fin.ext (by
    change v.val.2.val=w.val.2.val-1+q;omega))
  exact (congrArg (blockID _) eq.symm).trans v.property

/-- Identify chart coordinates with all nonempty blocks that avoid the square's sides. -/
def regularEquiv {N q : ℕ} (hq : 21 ≤ q) :
    Chart N q ≃ {j : BlockID N // Regular (Cuts N q hq) j} := Equiv.ofBijective
  (fun b => ⟨chartID hq b,chart_regular hq b⟩)
  ⟨fun _ _ e => chart_injective hq (congrArg Subtype.val e),fun j => by
    obtain ⟨b,eq⟩ := regular_is_chart hq j.property
    exact ⟨b,Subtype.ext eq⟩⟩

theorem exact_regular_count (N q : ℕ) (hq : 21 ≤ q) :
    Nat.card {j : BlockID N // Regular (Cuts N q hq) j} = (R N q-1)*(N-q) := by
  rw [←Nat.card_congr (regularEquiv hq)]; simp [Nat.card_eq_fintype_card]
end C185Complete
