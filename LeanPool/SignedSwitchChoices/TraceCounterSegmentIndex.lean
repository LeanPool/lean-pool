/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCross
public import LeanPool.SignedSwitchChoices.TraceCounterComplete

/-!
# Indexing closed alternating trails

A closed vertex word whose edges select distinct indices of another
trail is a trail whenever it has even length and the selection preserves
parity up to one global phase. The selected indices need not be increasing.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat}

private theorem chainGet (x z : Fin n) (l : List (Fin n)) (i : Nat)
    (hi : i < (x::l).length) :
    (chain x z l)[i]? = some
      (edge (((x::l)[i]?).getD z) (((x::l)[i+1]?).getD z)) := by
  induction l generalizing x i with
  | nil =>
    have u : i = 0 := by simp only [List.length_cons,List.length_nil] at hi; omega
    subst i
    rfl
  | cons b l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have u : i < (b::l).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      exact ih b i u

theorem walkAtGet (W : Walk n) (i : Nat) (hi : i < W.edges.length) :
    W.edges[i] = edge (walkAt W i) (walkAt W (i+1)) := by
  have u : i < (W.start::W.via).length := by rwa [← walkAtLength W]
  have t : W.edges[i]? = some (edge (walkAt W i) (walkAt W (i+1))) :=
    chainGet W.start W.start W.via i u
  rw [List.getElem?_eq_getElem hi] at t
  exact Option.some.inj t

/-- The edge list R at even indices and B at odd indices. -/
def phaseAt (R B : Graph n) (i : Nat) := if i%2 = 0 then R else B

private theorem phase_add_two (R B : Graph n) (i : Nat) :
    phaseAt R B (i+2) = phaseAt R B i := by
  simp only [phaseAt,Nat.add_mod_right]

theorem pairsByIndex (R B E : Graph n) :
    pairs R B E = true ↔
      E.length%2 = 0 ∧ ∀ i (hi : i < E.length), E[i] ∈ phaseAt R B i := by
  match E with
  | [] => simp [pairs]
  | [_] => simp [pairs]
  | a::b::rest =>
    have top : pairs R B (a::b::rest) = true ↔
        a ∈ R ∧ b ∈ B ∧ pairs R B rest = true := by
      simp only [pairs,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    rw [top,pairsByIndex R B rest]
    constructor
    · rintro ⟨ha,hb,even,restOK⟩
      constructor
      · change (rest.length+2)%2 = 0
        rw [Nat.add_mod_right,even]
      · intro i hi
        match i with
        | 0 => exact ha
        | 1 => exact hb
        | j+2 =>
          have hj : j < rest.length := by
            simp only [List.length_cons] at hi
            omega
          rw [phase_add_two]
          exact restOK j hj
    · rintro ⟨even,all⟩
      change (rest.length+2)%2 = 0 at even
      rw [Nat.add_mod_right] at even
      refine ⟨all 0 (by simp),all 1 (by simp),even,?_⟩
      intro i hi
      have h := all (i+2) (by simp only [List.length_cons]; omega)
      rw [phase_add_two] at h
      exact h

private theorem phaseTransfer {R B E S : Graph n} (ok : pairs R B E = true)
    (even : S.length%2 = 0) (f : Nat → Nat) (s : Nat)
    (idx : ∀ i (hi : i < S.length), ∃ u : f i < E.length, S[i] = E[f i]'u)
    (par : ∀ i, i < S.length → f i % 2 = (s+i)%2) :
    pairs R B S = true ∨ pairs B R S = true := by
  have old := ((pairsByIndex R B E).mp ok).2
  by_cases hs : s%2 = 0
  · left
    refine (pairsByIndex _ _ _).mpr ⟨even,?_⟩
    intro i hi
    obtain ⟨u,h⟩ := idx i hi
    have z := old (f i) u
    have e := par i hi
    have p : phaseAt R B (f i) = phaseAt R B i := by
      unfold phaseAt
      split <;> split <;> first | rfl | omega
    rw [p] at z
    rw [h]
    exact z
  · right
    refine (pairsByIndex _ _ _).mpr ⟨even,?_⟩
    intro i hi
    obtain ⟨u,h⟩ := idx i hi
    have z := old (f i) u
    have e := par i hi
    have p : phaseAt R B (f i) = phaseAt B R i := by
      unfold phaseAt
      split <;> split <;> first | rfl | omega
    rw [p] at z
    rw [h]
    exact z

/-- The closed walk starting at v 0 and visiting v i for all positive i below m in order. -/
def closeWord (m : Nat) (v : Nat → Fin n) : Walk n :=
  ⟨v 0,(List.range (m-1)).map (fun i => v (i+1))⟩

theorem closeWordLength {m : Nat} (v : Nat → Fin n) (pos : 0 < m) :
    (closeWord m v).edges.length = m := by
  rw [walkAtLength]
  simp only [closeWord,List.length_cons,List.length_map,List.length_range]
  omega

theorem closeWordAt {m : Nat} (v : Nat → Fin n) (pos : 0 < m) (close : v m = v 0)
    (i : Nat) (hi : i ≤ m) : walkAt (closeWord m v) i = v i := by
  by_cases endp : i = m
  · subst i
    have t := walkAtEnd (closeWord m v)
    rw [closeWordLength v pos] at t
    rw [t,close]
    rfl
  cases i with
  | zero => rfl
  | succ i =>
    simp only [walkAt,closeWord,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_range (show i < m-1 by omega)]
    rfl

/-- Build an actual Core.Walk from an indexed closed vertex word.
Even length and phase-compatible selection imply alternation. Distinct
indices guarantee that no original undirected edge is used twice. -/
theorem selectedTrail {G H : Graph n} {W : Walk n} (h : Trail G H W)
    (m s : Nat) (v : Nat → Fin n) (f : Nat → Nat)
    (pos : 0 < m) (even : m%2 = 0) (closed : v m = v 0)
    (bound : ∀ i, i < m → f i < W.edges.length)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (par : ∀ i, i < m → f i % 2 = (s+i)%2)
    (eq : ∀ i, i < m → edge (v i) (v (i+1)) =
      edge (walkAt W (f i)) (walkAt W (f i+1))) :
    Trail G H (closeWord m v) ∧ (closeWord m v).edges ⊆ W.edges ∧
      (closeWord m v).edges.length = m := by
  let V := closeWord m v
  have len : V.edges.length = m := closeWordLength _ pos
  have idx (i : Nat) (hi : i < V.edges.length) :
      ∃ u : f i < W.edges.length, V.edges[i] = W.edges[f i]'u := by
    have t : i < m := by omega
    have u := bound i t
    refine ⟨u,?_⟩
    rw [walkAtGet V i hi,walkAtGet W _ u]
    unfold V
    rw [closeWordAt v pos closed i (by omega),closeWordAt v pos closed (i+1) (by omega)]
    exact eq i t
  have nd : V.edges.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj e
    obtain ⟨a,x⟩ := idx i hi
    obtain ⟨b,y⟩ := idx j hj
    exact inj _ _ (by omega) (by omega) (h.1.eq_of_getElem_eq a b (x.symm.trans (e.trans y)))
  have sub : V.edges ⊆ W.edges := by
    intro e he
    obtain ⟨i,hi,p⟩ := List.mem_iff_getElem.mp he
    obtain ⟨a,x⟩ := idx i hi
    exact List.mem_iff_getElem.mpr ⟨f i,a,x.symm.trans p⟩
  have even' : V.edges.length%2 = 0 := by rw [len,even]
  have par' : ∀ i, i < V.edges.length → f i % 2 = (s+i)%2 :=
    fun i hi => par i (by omega)
  refine ⟨⟨nd,?_⟩,sub,len⟩
  rcases h.2 with r | b
  · exact phaseTransfer r even' f s idx par'
  · exact (phaseTransfer b even' f s idx par').symm

end TraceCounter
