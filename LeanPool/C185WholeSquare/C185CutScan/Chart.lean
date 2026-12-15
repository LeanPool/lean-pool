/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interior.Pooling

/-! The original B70 regular chart and the observed square share the same
literal edges; its margins and horizontal shift are retained. -/

@[expose] public section

noncomputable section
open C185Square C185Collar C185Complete C185Scan C185Multi Finset
namespace C185CutScan

/-- A regular block and a valid offset for a length-`K` edge window inside it. -/
abbrev Slot (N q K : ℕ) := Fin (copies N q) × Fin (q-1+1-K)

theorem slot_fits {N q K : ℕ} (p : Slot N q K) : p.2.val+K≤q-1 := by
  have h := p.2.isLt
  omega

/-- Express a within-block window offset as a start on the physical antidiagonal. -/
def start {N q K : ℕ} (hq : 21 ≤ q) (p : Slot N q K) : Start N K :=
  let b := serial N q p.1
  (⟨base b+p.2.val,by
    have fit := slot_fits p
    have h := (point hq b ⟨p.2.val+K,by omega⟩).1.isLt
    change base b+(p.2.val+K)<N+1 at h
    omega⟩,
   ⟨b.2.val+q-p.2.val-K,by
     have H := b.2.isLt
     change b.2.val<N-q at H
     omega⟩)

theorem start_injective {N q K : ℕ} (hq : 21 ≤ q) :
    Function.Injective (start (N:=N) (K:=K) hq) := by
  intro p t e
  let b := serial N q p.1
  let c := serial N q t.1
  have X := congrArg (fun a : Start N K=>a.1.val) e
  have Y := congrArg (fun a : Start N K=>a.2.val) e
  change b.1.val*q+21+p.2.val=c.1.val*q+21+t.2.val at X
  change b.2.val+q-p.2.val-K=c.2.val+q-t.2.val-K at Y
  have pp := slot_fits p
  have tt := slot_fits t
  have xp : b.1.val*q+p.2.val=c.1.val*q+t.2.val := by omega
  have o := congrArg (fun n=>n%q) xp
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show p.2.val<q by omega),
    Nat.mod_eq_of_lt (show t.2.val<q by omega)] at o
  have pp' : b.1.val*q=c.1.val*q := by omega
  have ij : b.1=c.1 := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) pp')
  have jv : b.2=c.2 := Fin.ext (show b.2.val=c.2.val by omega)
  exact Prod.ext ((serial N q).injective (Prod.ext ij jv)) (Fin.ext o)

/-- Embed regular-block window slots into all physical starts of the same length. -/
def asStart {N q K : ℕ} (hq : 21 ≤ q) : Slot N q K ↪ Start N K :=
  ⟨start hq,start_injective hq⟩

theorem start_subword {N q K : ℕ} (hq : 21 ≤ q) (w : Field N) (p : Slot N q K) :
    C185Collar.read N K w (asStart hq p) =
      slice p.2.val (slot_fits p) (C185Complete.read hq w p.1) := by
  funext j
  have h := slot_fits p
  have jlt := j.isLt
  change w (C185Collar.edge N K (start hq p) j) =
    w (sampleEdge hq (serial N q p.1) (eSlice p.2.val h j))
  congr 1
  apply Prod.ext <;> apply Fin.ext
  · change base (serial N q p.1)+p.2.val+j.val=base (serial N q p.1)+(p.2.val+j.val)
    exact Nat.add_assoc ..
  · change (serial N q p.1).2.val+q-p.2.val-K+(K-(j.val+1)) =
      (serial N q p.1).2.val+q-(p.2.val+j.val+1)
    omega

/-- The starts whose entire window lies inside a regular chart block. -/
def chartGood (N q K : ℕ) (hq : 21 ≤ q) : Finset (Start N K) := univ.map (asStart hq)

/-- The physical window starts omitted by the regular chart. -/
def chartBad (N q K : ℕ) (hq : 21 ≤ q) : Finset (Start N K) := univ \ chartGood N q K hq

theorem card_chart_good (N q K : ℕ) (hq : 21 ≤ q) :
    (chartGood N q K hq).card=copies N q*(q-K) := by
  simp [chartGood,Fintype.card_prod,show q-1+1=q by omega]

theorem card_chart_partition (N q K : ℕ) (hq : 21 ≤ q) :
    (chartBad N q K hq).card+(chartGood N q K hq).card=(N+1-K)^2 := by
  rw [chartBad,card_sdiff_add_card_eq_card (subset_univ _),card_univ,starts_card]

theorem partition_chart_sum {S : Type*} [AddCommMonoid S]
    {N q K : ℕ} (hq : 21 ≤ q) (f : Start N K → S) :
    (∑ a, f a) = (∑ a ∈ chartBad N q K hq, f a) + ∑ p : Slot N q K, f (asStart hq p) := by
  rw [← sum_sdiff (subset_univ (chartGood N q K hq)) (f:=f)]
  simp only [chartBad,chartGood,sum_map]

end C185CutScan
