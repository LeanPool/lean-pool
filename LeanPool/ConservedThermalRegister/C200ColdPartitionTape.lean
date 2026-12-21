/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdRowFold

/-! # A single bounded-wired normalization constant for every native Gaussian digit -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource Finset
/-- A linear width covering the full positive partition, raw digit dividend, all
pre-fill quotient totals and positive normalization residual. -/
def cacheWidth (b : ℕ) : ℕ :=
  6 * b + 20
/-- Readable unsigned endpoint cache, populated once per signed coordinate. -/
abbrev Cells (b : ℕ) :=
  SiteArray (EndpointWord × EndpointWord) b
/-- Compute total partition including both omitted tails on the actual word adder. -/
def partitionTape {b : ℕ} (cells : Cells b) : EndpointWord :=
  let w := cacheWidth b;
  let t := word w (2 * shortTicks b)
  sumWords w (t :: (signedSites b).map (fun i => (cells.get i).2.bits))
/-- Cell values are bounded by gridSize b; word lengths by 2b+6. -/
structure Cells.Valid {b : ℕ} (c : Cells b) (v : Sites b → ℕ × ℕ) : Prop where
  left : ∀ i, value (c.get i).1.bits = (v i).1
  right : ∀ i, value (c.get i).2.bits = (v i).2
  lwidth : ∀ i, (c.get i).1.bits.length ≤ b + (b + 1) + 4 + 1
  rwidth : ∀ i, (c.get i).2.bits.length ≤ b + (b + 1) + 4 + 1
  size : ∀ i, (v i).1 ≤ gridSize b ∧ (v i).2 ≤ gridSize b
/-- A cache physically constructed by the signed-site Gaussian tapes is valid. -/
theorem trueCellsValid {B : Box} {b H : ℕ} (fit : B.Fits H) (lo : 0 < B.cold)
    (hi : 0 < B.hot) :
    Cells.Valid (SiteArray.build (nativeCellTapes B b H)) (fixedCell B b) :=
  by
  constructor
  · intro i; rw [SiteArray.get_build]; have e := (nativeCellTapes_ok fit lo hi i).1;
    exact congrArg Prod.fst e
  · intro i; rw [SiteArray.get_build]; have e := (nativeCellTapes_ok fit lo hi i).1;
    exact congrArg Prod.snd e
  · intro i; rw [SiteArray.get_build]; apply nativeExpTape_width
  · intro i; rw [SiteArray.get_build]; apply nativeExpTape_width
  · exact fixedCell_size lo hi b
theorem cacheDenSize {b : ℕ} {v : Sites b → ℕ × ℕ} (hi : ∀ i, (v i).2 ≤ gridSize b) :
    0 < denTicks v ∧ denTicks v < 2 ^ cacheWidth b := by
  have tail : shortTicks b ≤ gridSize b := by
    rw [scale_split]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have card:Fintype.card (Sites b)=2*b+1:=by simp [Sites,Nat.mul_comm]
  have sum:=sum_le_sum (s:=univ) (fun i _=>hi i)
  simp only [sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_id] at sum
  have pos:0<denTicks v:=by unfold denTicks shortTicks;positivity
  refine ⟨pos,?_⟩
  calc
    _ ≤ (2*b+3)*gridSize b:=by unfold denTicks;nlinarith only [Nat.mul_le_mul_left 2 tail,sum]
    _ < 2 ^ (2 * b + 3) * gridSize b :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by unfold gridSize; positivity)
    _ ≤ 2 ^ cacheWidth b := by
      unfold gridSize
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold cacheWidth; omega)
/-- Actual partition word equals the once-computed true upper constant, is positive,
and has controlled width/work no matter what the permitted parameter values are. -/
theorem partitionTape_ok {b : ℕ} {v : Sites b → ℕ × ℕ} {c : Cells b} (cv : c.Valid v) :
    let w := cacheWidth b;
    let z := partitionTape c
    value z.bits = denTicks v ∧ z.bits.length ≤ w ∧ z.pay ≤ (2 * b + 2) * (8 * (w + 1)) :=
  by
  let w := cacheWidth b; let t := word w (2 * shortTicks b)
  let a := (signedSites b).map (fun i => (c.get i).2.bits)
  have U := cacheDenSize (fun i => (cv.size i).2)
  have tf : 2 * shortTicks b < 2 ^ w := (Nat.le_add_right ..).trans_lt U.2
  have wt := word_spec w _ tf
  have all : (List.map value (t :: a)).sum = denTicks v :=
    by
    simp only [List.map_cons, List.sum_cons, denTicks]
    rw [show value t = _ from wt.1]; congr 1
    change (List.map value ((signedSites b).map _)).sum = _
    rw [List.map_map]; simp only [Function.comp_def, cv.right, signedSites_sum]
  have width : ∀ s ∈ (t :: a), s.length ≤ w :=
    by
    intro s h; rcases List.mem_cons.mp h with rfl | h
    · exact wt.2.le
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact (cv.rwidth i).trans (by dsimp [w, cacheWidth]; omega)
  obtain ⟨eq, wd, work⟩ := sumWords_ok (t :: a) width (all.symm ▸ U.2)
  have len : (t :: a).length = 2 * b + 2 := by simp [a]
  exact ⟨eq.trans all, wd, len ▸ work⟩
end C200.Coding.InnerBits
