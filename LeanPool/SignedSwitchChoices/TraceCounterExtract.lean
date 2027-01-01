/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCore

/-!
# Extracting an alternating closed trail

Starting at z, consume a red step a--b followed by a blue step b--c.
The unused edges have exactly one extra red incidence at the current
vertex and one extra blue incidence at z, cancelling when these coincide.
Induction on the number of unused red edges forces a return to z.
The permutation in the induction conclusion accounts for every edge,
so vertex repetitions are harmless and edge repetitions are excluded.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G R B : Graph n} {a b : Fin n}

private def pin (u v : Fin n) : Nat := if u = v then 1 else 0

private theorem headDegree (G : Graph n) (ne : a ≠ b) (v : Fin n) :
    degree (edge a b :: G) v = degree G v + pin a v + pin b v := by
  have incident : ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ (a = v ∨ b = v) := by
    unfold edge
    split
    · rfl
    · exact or_comm
  unfold degree
  rw [List.filter_cons]
  simp only [decide_eq_true_eq, incident]
  by_cases ha : a = v
  · have hb : b ≠ v := fun h => ne (ha.trans h.symm)
    simp [pin, ha, hb]
  · by_cases hb : b = v <;> simp [pin, ha, hb]

private theorem removeDegree (h : edge a b ∈ G) (ne : a ≠ b) (v : Fin n) :
    degree G v = degree (G.erase (edge a b)) v + pin a v + pin b v := by
  have p : degree G v = degree (edge a b :: G.erase (edge a b)) v :=
    ((List.perm_cons_erase h).filter (fun e : Edge n => decide (e.1 = v ∨ e.2 = v))).length_eq
  exact p.trans (headDegree _ ne v)

private theorem firstNeighbor (s : Simple G) (pos : 0 < degree G a) :
    ∃ b, a ≠ b ∧ edge a b ∈ G := by
  unfold degree at pos
  obtain ⟨⟨i,j⟩,h⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨mem,inc⟩ := List.mem_filter.mp h
  have lt : i.val < j.val := s.2 (i,j) mem
  have ne : i ≠ j := fun h => Nat.ne_of_lt lt (congrArg Fin.val h)
  have eq : edge i j = (i,j) := by simp [edge, Nat.le_of_lt lt]
  change decide (i = a ∨ j = a) = true at inc
  rcases of_decide_eq_true inc with ia | ja
  · subst a
    exact ⟨j, ne, by rw [eq]; exact mem⟩
  · subst a
    exact ⟨i, Ne.symm ne, by rw [edge_comm, eq]; exact mem⟩

private theorem eraseSimple (s : Simple G) (e : Edge n) : Simple (G.erase e) :=
  ⟨s.1.erase e, fun f hf => s.2 f (List.mem_of_mem_erase hf)⟩

private theorem pullTwo {e f : Edge n} (er : e ∈ R) (fb : f ∈ B) :
    List.Perm (R ++ B) (e :: f :: (R.erase e ++ B.erase f)) := by
  have p := (List.perm_cons_erase er).append (List.perm_cons_erase fb)
  exact p.trans (List.perm_middle.cons e)

/-- R₀ and B₀ are the original colours. R and B are the edges still
available. The returned chain begins with red and ends with blue. -/
private theorem finishChain (R₀ B₀ : Graph n) (z : Fin n) (k : Nat) :
    ∀ (R B : Graph n) (a : Fin n), R.length ≤ k →
      Simple R → Simple B → R ⊆ R₀ → B ⊆ B₀ →
      (∀ v, degree R v + pin z v = degree B v + pin a v) →
      0 < degree R a →
      ∃ (vs : List (Fin n)) (rest : Graph n),
        List.Perm (R ++ B) (chain a z vs ++ rest) ∧
        pairs R₀ B₀ (chain a z vs) = true := by
  induction k with
  | zero =>
    intro R B a len _ _ _ _ _ pos
    have h : R = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, degree] at pos
  | succ k ih =>
    intro R B a len sr sb subR subB bal pos
    obtain ⟨b,ab,er⟩ := firstNeighbor sr pos
    have next : 0 < degree B b := by
      have u := removeDegree er ab b
      have v := bal b
      simp [pin, ab] at u v
      omega
    obtain ⟨c,bc,fb⟩ := firstNeighbor sb next
    have er₀ := subR er
    have fb₀ := subB fb
    have pull := pullTwo er fb
    by_cases closed : c = z
    · subst c
      refine ⟨[b], R.erase (edge a b) ++ B.erase (edge b z), pull, ?_⟩
      simp [chain, pairs, er₀, fb₀]
    have bal' (v : Fin n) :
        degree (R.erase (edge a b)) v + pin z v =
          degree (B.erase (edge b c)) v + pin c v := by
      have eq := bal v
      rw [removeDegree er ab v, removeDegree fb bc v] at eq
      omega
    have pos' : 0 < degree (R.erase (edge a b)) c := by
      have h := bal' c
      simp [pin, Ne.symm closed] at h
      omega
    have len' : (R.erase (edge a b)).length ≤ k := by
      rw [List.length_erase_of_mem er]
      omega
    obtain ⟨vs,rest,tailPerm,tailPairs⟩ :=
      ih (R.erase (edge a b)) (B.erase (edge b c)) c len'
        (eraseSimple sr _) (eraseSimple sb _)
        (fun _ h => subR (List.mem_of_mem_erase h))
        (fun _ h => subB (List.mem_of_mem_erase h)) bal' pos'
    refine ⟨b :: c :: vs, rest, ?_, ?_⟩
    · exact pull.trans ((tailPerm.cons (edge b c)).cons (edge a b))
    · simp [chain, pairs, er₀, fb₀, tailPairs]

/-- The start can be any vertex of positive red degree. -/
theorem extractTrailFrom (R B : Graph n) (z : Fin n)
    (sr : Simple R) (sb : Simple B) (nd : (R ++ B).Nodup)
    (bal : ∀ v, degree R v = degree B v) (pos : 0 < degree R z) :
    ∃ W : Walk n, W.start = z ∧ W.edges.Nodup ∧ pairs R B W.edges = true := by
  obtain ⟨vs,rest,p,alt⟩ :=
    finishChain R B z R.length R B z (Nat.le_refl _)
      sr sb (fun _ h => h) (fun _ h => h)
      (fun v => congrArg (fun d => d + pin z v) (bal v)) pos
  exact ⟨⟨z,vs⟩, rfl, (List.nodup_append.mp (p.nodup nd)).1, alt⟩

private theorem firstPositive {e : Edge n} (h : e ∈ G) :
    0 < degree G e.1 := by
  unfold degree
  exact List.length_pos_iff_exists_mem.mpr
    ⟨e, List.mem_filter.mpr ⟨h, by simp⟩⟩

/-- Every nonempty balanced simple red-blue graph has a nonempty
closed alternating trail, with its phase chosen to start in red. -/
theorem extractTrail (R B : Graph n)
    (sr : Simple R) (sb : Simple B) (nd : (R ++ B).Nodup)
    (bal : ∀ v, degree R v = degree B v) (pos : 0 < (R ++ B).length) :
    ∃ W : Walk n, W.edges.Nodup ∧ pairs R B W.edges = true := by
  obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp pos
  have start : 0 < degree R e.1 := by
    rcases List.mem_append.mp he with er | eb
    · exact firstPositive er
    · rw [bal e.1]
      exact firstPositive eb
  obtain ⟨W,_,ndW,alt⟩ := extractTrailFrom R B e.1 sr sb nd bal start
  exact ⟨W,ndW,alt⟩

end TraceCounter
