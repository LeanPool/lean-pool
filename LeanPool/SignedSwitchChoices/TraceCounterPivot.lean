/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterSegmentIndex

/-!
# Three consecutive edges with a missing chord

Work on the half-open interval of positions of a closed trail, counting its
initial vertex only once. The absence of the chord is relative to this
trail. It implies absence from the entire difference when the trail exhausts it.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat}

/-- The successor relation includes the closing step back to position zero. -/
private def PivotNext (m i j : Nat) : Prop := j = i+1 ∨ (i+1 = m ∧ j = 0)

private theorem pivotAdvance {m i : Nat} (hi : i < m) :
    ∃ j, j < m ∧ PivotNext m i j := by
  by_cases h : i+1 < m
  · exact ⟨i+1,h,.inl rfl⟩
  · exact ⟨0,by omega,.inr ⟨by omega,rfl⟩⟩

private theorem pivotOpposite {m i j : Nat} (ev : m % 2 = 0)
    (ij : PivotNext m i j) : j % 2 ≠ i % 2 := by
  unfold PivotNext at ij
  omega

private theorem pivotSame {m i j k : Nat} (ev : m % 2 = 0)
    (ij : PivotNext m i j) (jk : PivotNext m j k) : i % 2 = k % 2 := by
  have a := pivotOpposite ev ij
  have b := pivotOpposite ev jk
  omega

private theorem pivotSkipTwo {m i j k : Nat} (long : 4 < m)
    (ij : PivotNext m i j) (jk : PivotNext m j k) : i ≠ k := by
  unfold PivotNext at ij jk
  omega

private theorem pivotSkipThree {m i j k l : Nat} (long : 4 < m)
    (ij : PivotNext m i j) (jk : PivotNext m j k) (kl : PivotNext m k l) :
    i ≠ l := by
  unfold PivotNext at ij jk kl
  omega

private theorem pivotNoReturn {m i j k l : Nat} (long : 4 < m)
    (ij : PivotNext m i j) (jk : PivotNext m j k) (kl : PivotNext m k l) :
    ¬ PivotNext m l i := by
  intro li
  unfold PivotNext at ij jk kl li
  omega

private theorem pivotAt (W : Walk n) {i j : Nat} (ij : PivotNext W.edges.length i j) :
    walkAt W (i+1) = walkAt W j := by
  rcases ij with rfl | ⟨e,rfl⟩
  · rfl
  · rw [e,walkAtEnd]

private theorem pivotAdjacent (W : Walk n) (loops : ∀ e ∈ W.edges, e.1.val < e.2.val)
    {i j : Nat} (hi : i < W.edges.length) (ij : PivotNext W.edges.length i j) :
    walkAt W i ≠ walkAt W j := by
  intro eq
  have link := loops _ (walkAtEdge W i hi)
  rw [pivotAt W ij,eq] at link
  simp [edge] at link

private theorem pivotEnds {a b c d : Fin n} (e : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e
  · exact .inl e
  · exact .inr e
  · exact .inr ⟨e.2,e.1⟩
  · exact .inl ⟨e.2,e.1⟩

private theorem pivotColours (W : Walk n) (R B : Graph n)
    (hp : pairs R B W.edges = true) {i j k l : Nat}
    (hi : i < W.edges.length) (hj : j < W.edges.length) (hk : k < W.edges.length)
    (ij : PivotNext W.edges.length i j) (jk : PivotNext W.edges.length j k)
    (kl : PivotNext W.edges.length k l) :
    (edge (walkAt W i) (walkAt W j) ∈ R ∧ edge (walkAt W j) (walkAt W k) ∈ B ∧
      edge (walkAt W k) (walkAt W l) ∈ R) ∨
    (edge (walkAt W i) (walkAt W j) ∈ B ∧ edge (walkAt W j) (walkAt W k) ∈ R ∧
      edge (walkAt W k) (walkAt W l) ∈ B) := by
  obtain ⟨ev,get⟩ := (pairsByIndex R B W.edges).mp hp
  have a := get i hi
  have b := get j hj
  have c := get k hk
  rw [walkAtGet W i hi,pivotAt W ij] at a
  rw [walkAtGet W j hj,pivotAt W jk] at b
  rw [walkAtGet W k hk,pivotAt W kl] at c
  have op := pivotOpposite ev ij
  have eq := pivotSame ev ij jk
  unfold phaseAt at a b c
  by_cases phase : i % 2 = 0
  · rw [ite_eq_left phase] at a
    rw [ite_eq_right (show j % 2 ≠ 0 by omega)] at b
    rw [ite_eq_left (show k % 2 = 0 by omega)] at c
    exact .inl ⟨a,b,c⟩
  · rw [ite_eq_right phase] at a
    rw [ite_eq_left (show j % 2 = 0 by omega)] at b
    rw [ite_eq_right (show k % 2 ≠ 0 by omega)] at c
    exact .inr ⟨a,b,c⟩

/-- Starting at a vertex that occurs once gives four distinct consecutive
vertices. If their chord occurred backwards, its starting position would
have the same parity as the fourth position, forcing a four-step return. -/
theorem pivotThree {G H : Graph n} {W : Walk n}
    (sg : Simple G) (sh : Simple H) (ht : Trail G H W)
    (long : 4 < W.edges.length)
    (single : ∃ i, i < W.edges.length ∧
      ∀ j, j < W.edges.length → walkAt W i = walkAt W j → i = j)
    (parity : ∀ i j, i < W.edges.length → j < W.edges.length →
      walkAt W i = walkAt W j → i % 2 = j % 2 → i = j) :
    ∃ a b c d, [a,b,c,d].Nodup ∧ edge a d ∉ W.edges ∧
      ((edge a b ∈ red G H ∧ edge b c ∈ blue G H ∧ edge c d ∈ red G H) ∨
       (edge a b ∈ red H G ∧ edge b c ∈ blue H G ∧ edge c d ∈ red H G)) := by
  obtain ⟨i,hi,uniq⟩ := single
  obtain ⟨j,hj,ij⟩ := pivotAdvance hi
  obtain ⟨k,hk,jk⟩ := pivotAdvance hj
  obtain ⟨l,hl,kl⟩ := pivotAdvance hk
  have ev : W.edges.length % 2 = 0 := by
    rcases ht.2 with h | h
    · exact ((pairsByIndex _ _ _).mp h).1
    · exact ((pairsByIndex _ _ _).mp h).1
  have loops := trailLoopless sg sh ht
  have ab := pivotAdjacent W loops hi ij
  have bc := pivotAdjacent W loops hj jk
  have cd := pivotAdjacent W loops hk kl
  have ac : walkAt W i ≠ walkAt W k := fun e => pivotSkipTwo long ij jk (uniq k hk e)
  have ad : walkAt W i ≠ walkAt W l := fun e => pivotSkipThree long ij jk kl (uniq l hl e)
  have bd : walkAt W j ≠ walkAt W l := fun e =>
    pivotSkipTwo long jk kl (parity j l hj hl e (pivotSame ev jk kl))
  refine ⟨walkAt W i,walkAt W j,walkAt W k,walkAt W l,?_,?_,?_⟩
  · simp [ab,bc,cd,ac,ad,bd]
  · intro mem
    obtain ⟨x,hx,eq⟩ := List.mem_iff_getElem.mp mem
    rw [walkAtGet W x hx] at eq
    rcases pivotEnds eq.symm with ⟨p,q⟩ | ⟨p,q⟩
    · have ix := uniq x hx p
      rw [← ix,pivotAt W ij] at q
      exact bd q.symm
    · obtain ⟨y,hy,xy⟩ := pivotAdvance hx
      rw [pivotAt W xy] at p
      have iy := uniq y hy p
      rw [← iy] at xy
      have xl := parity x l hx hl q.symm ((pivotSame ev xy ij).trans (pivotSame ev jk kl))
      rw [xl] at xy
      exact pivotNoReturn long ij jk kl xy
  · rcases ht.2 with r | b
    · exact pivotColours W _ _ r hi hj hk ij jk kl
    · exact (pivotColours W _ _ b hi hj hk ij jk kl).symm

end TraceCounter
