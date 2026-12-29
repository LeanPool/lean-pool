/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierListTermination
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Separated hit frequencies and terminal covers -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTerminalCover
open MeasureTheory FourierHitCover FourierMeasureGates FourierListTermination FourierMaskList
open scoped BigOperators

/-- There are `n` points of `H` whose pairwise differences all have `ρ`-value greater than `b`. -/
def SeparatedIn (H : Set ℝ) (ρ : ℝ → ℝ) (b : ℝ) (n : ℕ) : Prop :=
  ∃ s : Fin n→ℝ, (∀ i,s i∈H) ∧ ∀ i j,i≠j→b<ρ (s i-s j)

theorem separated_zero (H : Set ℝ) (ρ : ℝ → ℝ) (b : ℝ) : SeparatedIn H ρ b 0 :=
  ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩

theorem extend_separated (H : Set ℝ) (ρ : ℝ → ℝ) (b : ℝ)
    (heven : ∀ t, ρ (-t) = ρ t) (n : ℕ) (s : Fin n → ℝ)
    (hs : ∀ i, s i ∈ H) (hsep : ∀ i j, i ≠ j → b < ρ (s i - s j))
    (x : ℝ) (hx : x ∈ H) (hfar : ∀ i, b < ρ (x - s i)) : SeparatedIn H ρ b (n+1) := by
  let v : Fin (n+1)→ℝ:=Fin.cons x s
  refine ⟨v,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [v] using hx
    · simpa [v] using hs j
  · intro i j
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases ?_ (fun b=>?_) j
      · intro h
        exact False.elim (h rfl)
      · intro _
        simpa [v] using hfar b
    · refine Fin.cases ?_ (fun b=>?_) j
      · intro _
        have hh : ρ (s a-x)=ρ (x-s a):=by rw [←heven (x-s a)];congr 1;ring
        simpa [v,hh] using hfar a
      · intro h
        have hab : a≠b:=by intro he;exact h (congrArg Fin.succ he)
        simpa [v] using hsep a b hab

theorem finite_packing_cover (H : Set ℝ) (ρ : ℝ → ℝ) (b : ℝ)
    (heven : ∀ t, ρ (-t) = ρ t) (N : ℕ)
    (hNo : ¬SeparatedIn H ρ b N) :
    ∃ n<N,∃ s : Fin n→ℝ,(∀ i,s i∈H) ∧ ∀ x∈H,∃ i,ρ (x-s i)≤b := by
  classical
  let P := fun n=>¬SeparatedIn H ρ b n
  let ex : ∃ n,P n:=⟨N,hNo⟩
  let m:=Nat.find ex
  have hm : P m:=Nat.find_spec ex
  have hmN : m≤N:=Nat.find_min' ex hNo
  have hm0 : 0<m:=by
    by_contra! hh
    have hzero : m=0:=by omega
    exact (show ¬SeparatedIn H ρ b 0 by simpa [P,hzero] using hm) (separated_zero H ρ b)
  let n:=m-1
  have hn : n<m:=by unfold n;omega
  have hnN : n<N:=hn.trans_le hmN
  have hCan : SeparatedIn H ρ b n := by
    by_contra hbad
    exact (Nat.find_min ex hn) hbad
  obtain ⟨s,hs,hsep⟩:=hCan
  refine ⟨n,hnN,s,hs,?_⟩
  intro x hx
  by_contra! hfar
  have h := extend_separated H ρ b heven n s hs hsep x hx hfar
  have he : n+1=m:=by unfold n;omega
  rw [he] at h
  exact hm h

/-- The frequencies at which every row has some kernel with pair test of norm at least `1/100`. -/
def actualHitSet {H : Type*} (ν : Measure ℝ) (θ : ℝ → ℂ) (L : List MaskRow)
    (K : Fin L.length → H → ℝ × ℝ → ℝ) : Set ℝ :=
  {x|∀ i,∃ k : H,1/100≤‖pairTest ν θ x (K i k)‖}

theorem actualHitSet_closed {H : Type*} [Finite H] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (L : List MaskRow) (K : Fin L.length → H → ℝ × ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hKm : ∀ i k, Measurable (K i k)) (hKb : ∀ i k xy, |K i k xy| ≤ 1) :
    IsClosed (actualHitSet ν θ L K) := by
  cases nonempty_fintype H
  have he : actualHitSet ν θ L K =
      ⋂ i : Fin L.length, ⋃ k : H, {x : ℝ | 1/100≤‖pairTest ν θ x (K i k)‖}:=by
    ext x
    simp [actualHitSet]
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iUnion_of_finite
  intro k
  apply isClosed_le continuous_const
  exact (pairTest_continuous ν θ (K i k) hθm hθ (hKm i k) (hKb i k)).norm

theorem terminal_noarray_cover {H : List MaskRow → Type} (ν : Measure ℝ) (θ : ℝ → ℂ) (q : ℝ → ℝ)
    (K : (L : List MaskRow) → Fin L.length → H L → ℝ × ℝ → ℝ)
    (N : ℕ) (L : List MaskRow) (hq : UniformContinuous q)
    (hNo : ¬DepSeparatedHitArray ν θ q H K N L) :
    ∃ n<N,∃ s : Fin n→ℝ,
      (∀ i,s i∈actualHitSet ν θ L (K L)) ∧
      (∀ x∈actualHitSet ν θ L (K L),∃ i,phaseDefect q (x-s i)≤2*Real.pi) := by
  have hNo' : ¬SeparatedIn (actualHitSet ν θ L (K L)) (phaseDefect q) (2*Real.pi) N := by
    intro h
    obtain ⟨s,hs,hsep⟩:=h
    exact hNo ⟨s,hs,hsep⟩
  exact finite_packing_cover _ _ _ (defect_even q hq) N hNo'

end FourierTerminalCover

end
end FourierBank
