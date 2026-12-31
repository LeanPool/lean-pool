/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCore

/-!
# Interleaving repetitions in a closed trail

A word with different consecutive letters either has a singleton or
has interleaved occurrences of two distinct letters. In the latter
case the first or middle pair of indices can be taken consecutive.
The closing copy of a walk's start is excluded from the word.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat}

/-- Descend on the length of an interval bounded by equal letters.
The leftmost interior letter must have another occurrence. An interior
occurrence shortens the interval. An exterior occurrence crosses it. -/
theorem crossingOrSingleStrong (m : Nat) (v : Nat → Fin n) (pos : 0 < m)
    (adj : ∀ i, i+1 < m → v i ≠ v (i+1)) :
    (∃ i, i < m ∧ ∀ j, j < m → v i = v j → i = j) ∨
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < m ∧ v a = v c ∧ v b = v d ∧
      v a ≠ v b ∧ (b = a+1 ∨ c = b+1) := by
  by_cases single : ∃ i, i < m ∧ ∀ j, j < m → v i = v j → i = j
  · exact Or.inl single
  right
  have again (i : Nat) (hi : i < m) :
      ∃ j, j < m ∧ v i = v j ∧ i ≠ j := by
    apply Classical.byContradiction
    intro no
    apply single
    refine ⟨i,hi,?_⟩
    intro j hj e
    exact Classical.byContradiction (fun h => no ⟨j,hj,e,h⟩)
  have descend (t : Nat) :
      ∀ x y, x < y → y < m → v x = v y → y-x = t →
        ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < m ∧ v a = v c ∧ v b = v d ∧
          v a ≠ v b ∧ (b = a+1 ∨ c = b+1) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro x y hxy hy eq delta
      have ne := adj x (by omega)
      have far : x+1 < y := by
        by_cases h : y = x+1
        · exact False.elim (ne (h ▸ eq))
        omega
      obtain ⟨z,hz,ez,nz⟩ := again (x+1) (by omega)
      have zx : z ≠ x := by
        intro h
        subst z
        exact ne ez.symm
      have zy : z ≠ y := by
        intro h
        subst z
        exact ne (eq.trans ez.symm)
      by_cases left : z < x
      · exact ⟨z,x,x+1,y,left,by omega,far,hy,ez.symm,eq,
          fun e => ne (e.symm.trans ez.symm),Or.inr rfl⟩
      by_cases right : y < z
      · exact ⟨x,x+1,y,z,by omega,far,right,hz,eq,ez,ne,Or.inl rfl⟩
      exact ih (z-(x+1)) (by omega) (x+1) z (by omega) hz ez rfl
  obtain ⟨y,hy,eq,ne⟩ := again 0 pos
  exact descend (y-0) 0 y (by omega) hy eq rfl

theorem crossingOrSingle (m : Nat) (v : Nat → Fin n) (pos : 0 < m)
    (adj : ∀ i, i+1 < m → v i ≠ v (i+1)) :
    (∃ i, i < m ∧ ∀ j, j < m → v i = v j → i = j) ∨
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < m ∧ v a = v c ∧ v b = v d := by
  rcases crossingOrSingleStrong m v pos adj with h | ⟨a,b,c,d,u,t,w,k,e,f,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,b,c,d,u,t,w,k,e,f⟩

/-- Circular word convention. The last letter is adjacent to the first. -/
theorem closedCrossingOrSingle (m : Nat) (v : Nat → Fin n) (pos : 0 < m)
    (adj : ∀ i, i < m → v i ≠ v ((i+1)%m)) :
    (∃ i, i < m ∧ ∀ j, j < m → v i = v j → i = j) ∨
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < m ∧ v a = v c ∧ v b = v d := by
  apply crossingOrSingle m v pos
  intro i hi
  have h := adj i (by omega)
  rwa [Nat.mod_eq_of_lt hi] at h

/-- Read the word of vertices, returning to the start at the final
step. One occurrence is counted for each outgoing edge. -/
def walkAt (W : Walk n) (i : Nat) : Fin n :=
  ((W.start :: W.via)[i]?).getD W.start

private theorem crossLength (x z : Fin n) (l : List (Fin n)) :
    (chain x z l).length = l.length + 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => simp only [chain,List.length_cons,ih]

theorem walkAtLength (W : Walk n) :
    W.edges.length = (W.start :: W.via).length :=
  crossLength _ _ _

theorem walkAtEnd (W : Walk n) : walkAt W W.edges.length = walkAt W 0 := by
  rw [walkAtLength]
  unfold walkAt
  rw [List.getElem?_eq_none (Nat.le_refl _)]
  rfl

private theorem chainOccurrence (x z : Fin n) (l : List (Fin n)) (i : Nat)
    (hi : i < (x::l).length) :
    edge (((x::l)[i]?).getD z) (((x::l)[i+1]?).getD z) ∈ chain x z l := by
  induction l generalizing x i with
  | nil =>
    have u : i = 0 := by simp only [List.length_cons,List.length_nil] at hi; omega
    subst i
    exact List.mem_cons.mpr (Or.inl rfl)
  | cons b l ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl rfl)
    | succ i =>
      have u : i < (b::l).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      exact List.mem_cons.mpr (Or.inr (ih b i u))

theorem walkAtEdge (W : Walk n) (i : Nat) (hi : i < W.edges.length) :
    edge (walkAt W i) (walkAt W (i+1)) ∈ W.edges := by
  rw [walkAtLength] at hi
  exact chainOccurrence W.start W.start W.via i hi

theorem walkAtAdjacent (W : Walk n) (loops : ∀ e ∈ W.edges, e.1.val < e.2.val)
    (i : Nat) (hi : i < W.edges.length) :
    walkAt W i ≠ walkAt W ((i+1)%W.edges.length) := by
  have link := loops _ (walkAtEdge W i hi)
  have different : walkAt W i ≠ walkAt W (i+1) := by
    intro h
    rw [h] at link
    simp [edge] at link
  by_cases u : i+1 < W.edges.length
  · rwa [Nat.mod_eq_of_lt u]
  · have eq : i+1 = W.edges.length := by omega
    rw [eq, Nat.mod_self]
    rw [eq,walkAtEnd] at different
    exact different

theorem crossingOrSingleWalk (W : Walk n) (loops : ∀ e ∈ W.edges, e.1.val < e.2.val) :
    (∃ i, i < W.edges.length ∧ ∀ j, j < W.edges.length → walkAt W i = walkAt W j → i = j) ∨
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < W.edges.length ∧
      walkAt W a = walkAt W c ∧ walkAt W b = walkAt W d := by
  have pos : 0 < W.edges.length := by rw [walkAtLength]; simp
  exact closedCrossingOrSingle _ _ pos (walkAtAdjacent W loops)

private theorem pairsLoopless (R B : Graph n) (hr : ∀ e ∈ R, e.1.val < e.2.val)
    (hb : ∀ e ∈ B, e.1.val < e.2.val) (l : Graph n) (ok : pairs R B l = true) :
    ∀ e ∈ l, e.1.val < e.2.val := by
  match l with
  | [] => simp
  | [_] => simp [pairs] at ok
  | a::b::rest =>
    have data : a ∈ R ∧ b ∈ B ∧ pairs R B rest = true := by
      simpa only [pairs,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
    intro e he
    rcases List.mem_cons.mp he with rfl | t
    · exact hr _ data.1
    rcases List.mem_cons.mp t with rfl | t'
    · exact hb _ data.2.1
    exact pairsLoopless R B hr hb rest data.2.2 e t'

theorem trailLoopless {G H : Graph n} {W : Walk n}
    (g : Simple G) (h : Simple H) (trail : Trail G H W) :
    ∀ e ∈ W.edges, e.1.val < e.2.val := by
  have r : ∀ e ∈ red G H, e.1.val < e.2.val := by
    intro e he
    exact g.2 e (List.mem_filter.mp he).1
  have b : ∀ e ∈ blue G H, e.1.val < e.2.val := by
    intro e he
    exact h.2 e (List.mem_filter.mp he).1
  rcases trail.2 with u | u
  · exact pairsLoopless _ _ r b _ u
  · exact pairsLoopless _ _ b r _ u

/-- A closed alternating trail of the difference of simple graphs.
All vertices are counted on the half-open interval of edge indices. -/
theorem crossingOrSingleTrail {G H : Graph n} {W : Walk n}
    (g : Simple G) (h : Simple H) (trail : Trail G H W) :
    (∃ i, i < W.edges.length ∧ ∀ j, j < W.edges.length → walkAt W i = walkAt W j → i = j) ∨
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < W.edges.length ∧
      walkAt W a = walkAt W c ∧ walkAt W b = walkAt W d :=
  crossingOrSingleWalk W (trailLoopless g h trail)

end TraceCounter
