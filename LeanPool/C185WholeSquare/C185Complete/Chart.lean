/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Interval

/-!
# Chart in complete
-/

@[expose] public section
noncomputable section
open C185Mix C185Grade C185Square C185Multi
namespace C185Complete

/-- Indices of regular antidiagonal blocks, by strip index and vertical offset. -/
abbrev Chart (N q : ℕ) := Fin (R N q-1) × Fin (N-q)

/-- First horizontal coordinate of a block in the regular chart. -/
abbrev base {N q : ℕ} (b : Chart N q) := b.1.val*q+21

/-- Leftmost site of the regular block, just to the right of its opening cut. -/
def anchorSite {N q : ℕ} (hq : 21 ≤ q) (b : Chart N q) : Site N :=
  (⟨base b, by
    have f := b.1.isLt
    have k : b.1.val+2 ≤ R N q := by omega
    have g := Nat.mul_le_mul_right q k
    rw [Nat.add_mul] at g
    have r := Nat.div_mul_le_self (N-40) q
    change _ ≤ R N q * q at g
    change R N q * q ≤ N-40 at r
    unfold base; omega⟩,⟨b.2.val+q,by have f := b.2.isLt;omega⟩)

/-- Physical block identifier of the chart's leftmost site. -/
def chartID {N q : ℕ} (hq : 21 ≤ q) (b : Chart N q) := blockID (Cuts N q hq) (anchorSite hq b)

theorem chart_spec {N q : ℕ} (hq : 21 ≤ q) (b : Chart N q) (v : Site N) :
    blockID (Cuts N q hq) v=chartID hq b ↔
      base b≤v.1.val ∧ v.1.val<base b+q ∧ v.1.val+v.2.val=base b+(b.2.val+q) := by
  have hb : b.1.val < (N-40)/q-1 := b.1.isLt
  let lo := rail N q hq ⟨b.1.val,by omega⟩
  let hi := rail N q hq ⟨b.1.val+1,by omega⟩
  have ml : lo ∈ Cuts N q hq := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have mh : hi ∈ Cuts N q hq := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have ll : lo.val.val+1=base b := by rfl
  have hh : hi.val.val+1=base b+q := by change (b.1.val+1)*q+20+1=b.1.val*q+21+q;ring
  constructor
  · intro eq
    have left : lo ∈ (chartID hq b).1 := Finset.mem_filter.mpr ⟨ml,by change _<base b;omega⟩
    have right : hi ∉ (chartID hq b).1 := fun h => by
      have t := (Finset.mem_filter.mp h).2;change hi.val.val<base b at t;omega
    rw [←eq] at left right
    have low := (Finset.mem_filter.mp left).2
    have high : ¬hi.val.val<v.1.val := fun t => right (Finset.mem_filter.mpr ⟨mh,t⟩)
    have d := congrArg (fun z : BlockID N => z.2.val) eq
    exact ⟨by omega,by omega,d⟩
  · rintro ⟨low,high,key⟩
    apply Prod.ext
    · ext c
      change (c∈(Cuts N q hq).filter _) ↔ c∈(Cuts N q hq).filter _
      simp only [Finset.mem_filter]
      apply and_congr_right; intro hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
      change i.val*q+20<v.1.val ↔ i.val*q+20<base b
      by_cases le : i.val ≤ b.1.val
      · have := Nat.mul_le_mul_right q le; unfold base at *; omega
      · have ib : b.1.val+1 ≤ i.val := by omega
        have g := Nat.mul_le_mul_right q ib
        rw [Nat.succ_mul] at g; unfold base at *;omega
    · exact Fin.ext key

theorem chart_regular {N q : ℕ} (hq : 21 ≤ q) (b : Chart N q) :
    Regular (Cuts N q hq) (chartID hq b) := by
  refine ⟨⟨⟨anchorSite hq b,rfl⟩⟩,?_⟩
  intro bad; obtain ⟨v,h⟩ := (terminal_spec _ _).mp bad
  obtain ⟨lo,hi,key⟩ := (chart_spec hq b _).mp v.property
  have f := b.1.isLt; have s := b.2.isLt
  have g := Nat.mul_le_mul_right q (show b.1.val+2≤R N q by omega)
  rw [Nat.add_mul] at g
  have r : R N q*q≤N-40 := Nat.div_mul_le_self ..
  unfold base at *
  rcases h with h|h|h|h <;> have z := congrArg Fin.val h
  · change v.val.1.val=0 at z; omega
  · change v.val.1.val=N at z; omega
  · change v.val.2.val=0 at z; omega
  · change v.val.2.val=N at z; omega

theorem chart_injective {N q : ℕ} (hq : 21 ≤ q) : Function.Injective (@chartID N q hq) := by
  intro b d eq
  have h := (chart_spec hq d _).mp eq
  have h' := (chart_spec hq b _).mp eq.symm
  change base d≤base b ∧ _ ∧ base b+(b.2.val+q)=base d+(d.2.val+q) at h
  change base b≤base d ∧ _ at h'
  have same := le_antisymm h'.1 h.1
  have m : b.1.val*q=d.1.val*q := Nat.add_right_cancel same
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) m))
    (Fin.ext (by have := h.2.2;omega))
end C185Complete
