/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFourStep
public import LeanPool.SignedSwitchChoices.TraceCounterReduce
public import LeanPool.SignedSwitchChoices.TraceCounterNoCross

/-!
# Reductions in the proof of the exact switch distance

Smaller instances are measured by the number of discrepancy edges.
The induction hypothesis permits any partition of the smaller instance.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H : Graph n} {W V : Walk n}
  {P : List (Walk n)} {a b c d : Fin n}

/-- On smaller simple equal-degree pairs, each partition bounds the distance by its potential. -/
def Smaller (n bound : Nat) : Prop :=
  ∀ {X Y : Graph n} {Q : List (Walk n)},
    (diff X Y).length < bound → Simple X → Simple Y → SameDegrees X Y →
    Partition X Y Q → ∃ k, Reaches X Y k ∧ k + Q.length ≤ half X Y

/-- At maximum one, the single trail cannot contain a proper subtrail. -/
theorem oneMinimal (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (one : Maximum G H 1) (hp : Partition G H [W]) : MinimalTrail G H W := by
  refine ⟨hp.1 _ (List.mem_cons_self ..), ?_⟩
  intro V hv _
  have h : Family G H [V] := by
    refine familyOf ?_ ?_
    · simpa using hv
    · simpa using hv.1
  have e := (compareFamily sg sh hd one h).2 rfl
  have j := hp.2.2.length_eq
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at e j
  exact Nat.le_of_eq (j.trans e.symm)

theorem manyUpper (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H (W :: V :: P)) (ih : Smaller n (diff G H).length) :
    ∃ k, Reaches G H k ∧ k + (W :: V :: P).length ≤ half G H := by
  obtain ⟨st,gt,th,hw,hp'⟩ := peelPartition sg sh hd hp
  have sum := peelHalf hp hw hp'
  have a := countBound hw
  have b := countBound hp'
  simp only [List.length_cons, List.length_nil] at a b
  have small1 : (diff G (flip G W.edges)).length < (diff G H).length := by
    unfold half at sum
    omega
  have small2 : (diff (flip G W.edges) H).length < (diff G H).length := by
    unfold half at sum
    omega
  obtain ⟨i,r,u⟩ := ih small1 sg st gt hw
  obtain ⟨j,s,v⟩ := ih small2 st sh th hp'
  refine ⟨i+j,r.trans s,?_⟩
  simp only [List.length_cons, List.length_nil] at u v ⊢
  omega

theorem threeUpper (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hn : [a,b,c,d].Nodup) (ab : edge a b ∈ red G H)
    (bc : edge b c ∈ blue G H) (cd : edge c d ∈ red G H)
    (ad : edge a d ∉ diff G H) (long : 4 < (diff G H).length)
    (ih : Smaller n (diff G H).length) :
    ∃ k, Reaches G H k ∧ k + 1 ≤ half G H := by
  obtain ⟨X,Y,sx,sy,dxy,e,r⟩ := reduceThree sg sh hd hn ab bc cd ad
  obtain ⟨p,⟨P,t,rfl⟩,_⟩ := maximumExists sx sy dxy
  have pos := nonemptyCount t (by omega)
  obtain ⟨k,path,lim⟩ := ih (by omega) sx sy dxy t
  refine ⟨k+1,r k path,?_⟩
  unfold half at lim ⊢
  omega

theorem diffLengthSwap (G H : Graph n) : (diff H G).length = (diff G H).length := by
  simp only [diff, blue, List.length_append]
  omega

theorem eitherUpper (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hn : [a,b,c,d].Nodup) (ad : edge a d ∉ diff G H)
    (col : (edge a b ∈ red G H ∧ edge b c ∈ blue G H ∧ edge c d ∈ red G H) ∨
      (edge a b ∈ red H G ∧ edge b c ∈ blue H G ∧ edge c d ∈ red H G))
    (long : 4 < (diff G H).length) (ih : Smaller n (diff G H).length) :
    ∃ k, Reaches G H k ∧ k + 1 ≤ half G H := by
  rcases col with ⟨ab,bc,cd⟩|⟨ab,bc,cd⟩
  · exact threeUpper sg sh hd hn ab bc cd ad long ih
  have e := diffLengthSwap G H
  have hd' : SameDegrees H G := fun v => (hd v).symm
  have ad' : edge a d ∉ diff H G := by
    rw [discrepancy, or_comm]
    rwa [discrepancy] at ad
  obtain ⟨k,r,h⟩ := threeUpper sh sg hd' hn ab bc cd ad' (by omega) (e.symm ▸ ih)
  refine ⟨k,r.symm sh,?_⟩
  unfold half at h ⊢
  omega

end TraceCounter
