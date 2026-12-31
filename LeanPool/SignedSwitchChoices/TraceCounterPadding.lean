/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterDistance

/-!
# Padding switch paths and rounding arbitrary partition bounds

One return over the final switch costs exactly two steps. The zero
distance case needs no return because its difference is empty.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G H X Y : Graph n} {k p i j : Nat} {P : List (Walk n)}

/-- The source of the last switch must be simple. This follows from
simplicity of the original graph, or automatically after a prior step. -/
theorem SwitchPath.lastReturn (r : SwitchPath G H k) :
    0 < k → (Simple G ∨ 1 < k) → SwitchPath H H 2 := by
  induction r with
  | done => intro pos; omega
  | @step A B T a b c d l sb sw tail ih =>
    intro _ ok
    by_cases z : l = 0
    · subst l
      cases tail
      have sa : Simple A := ok.resolve_right (by omega)
      exact .step sa (switchInverse sa sw) (.step sb sw (.done _))
    · exact ih (by omega) (Or.inl sb)

private theorem returns (r : SwitchPath H H 2) (j : Nat) : SwitchPath H H (2*j) := by
  induction j with
  | zero => exact .done _
  | succ j ih =>
    rw [Nat.mul_succ]
    exact ih.trans r

theorem Reaches.padOfSimpleOrLong (r : Reaches G H k) (pos : 0 < k)
    (ok : Simple G ∨ 1 < k) (j : Nat) : Reaches G H (k+2*j) := by
  have path := r.toPath pos
  exact .ofPath (path.trans (returns (path.lastReturn pos ok) j))

/-- Repeat the last switch backwards and forwards any number of times. -/
theorem Reaches.pad (r : Reaches G H k) (sg : Simple G) (pos : 0 < k) (j : Nat) :
    Reaches G H (k+2*j) :=
  r.padOfSimpleOrLong pos (Or.inl sg) j

/-- The attainable length obtained by rounding down to the parity
of the shortest path. The correction term is always zero or one. -/
theorem partitionRounded (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H P) (m : Maximum G H p) :
    ∃ k, Reaches G H k ∧ k + P.length + (p - P.length) % 2 = half G H := by
  obtain ⟨d,⟨r,_⟩,eq⟩ := exactDistance sg sh hd m
  have bound := m.2 P hp
  by_cases z : d = 0
  · subst d
    have q := reachesZero.mp r
    have empty : diff G H = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e
      simp [discrepancy,q.mem_iff]
    have zero : half G H = 0 := by simp [half,empty]
    exact ⟨0,r,by omega⟩
  · exact ⟨_,r.pad sg (by omega) ((p - P.length)/2),by omega⟩

/-- Any given partition has a path at its advertised length or one less. -/
theorem partitionNear (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H P) :
    ∃ k, Reaches G H k ∧
      (k + P.length = half G H ∨ k + P.length + 1 = half G H) := by
  obtain ⟨p,m⟩ := maximumExists sg sh hd
  obtain ⟨k,r,e⟩ := partitionRounded sg sh hd hp m
  exact ⟨k,r,by omega⟩

/-- Matching the parity of the maximum suffices for exact attainment. -/
theorem partitionExact (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (hp : Partition G H P) (m : Maximum G H p) (par : p % 2 = P.length % 2) :
    ∃ k, Reaches G H k ∧ k + P.length = half G H := by
  obtain ⟨k,r,e⟩ := partitionRounded sg sh hd hp m
  exact ⟨k,r,by omega⟩

/-- If a step admits a two-step replacement, the route through that
step can attain every length at least as large as the original one. -/
theorem extendAtTriangle (sg : Simple G) (u : Reaches G X i)
    (one : Reaches X Y 1) (two : Reaches X Y 2) (v : Reaches Y H j)
    (le : i+1+j ≤ k) : Reaches G H k := by
  let d := k - (i+1+j)
  by_cases even : d % 2 = 0
  · have t := ((u.trans one).trans v).pad sg (by omega) (d/2)
    have e : i+1+j + 2*(d/2) = k := by unfold d at *; omega
    exact e ▸ t
  · have t := ((u.trans two).trans v).pad sg (by omega) (d/2)
    have e : i+2+j + 2*(d/2) = k := by unfold d at *; omega
    exact e ▸ t

/-- A single triangle on one shortest path handles all partitions. -/
theorem partitionTriangle (sg : Simple G) (hp : Partition G H P) (m : Maximum G H p)
    (u : Reaches G X i) (one : Reaches X Y 1) (two : Reaches X Y 2)
    (v : Reaches Y H j) (tight : i+1+j+p = half G H) :
    ∃ k, Reaches G H k ∧ k + P.length = half G H := by
  have b := m.2 P hp
  exact ⟨half G H - P.length,extendAtTriangle sg u one two v (by omega),by omega⟩

variable {a b c d : Fin n} {R : Graph n}

private theorem endpointSum (u v : Fin n) :
    (edge u v).1.val + (edge u v).2.val = u.val + v.val := by
  unfold edge
  split
  · rfl
  · exact Nat.add_comm _ _

private theorem sharedEndpoint (eq : edge a b = edge a c) : b = c := by
  have e := endpointSum a b
  rw [eq,endpointSum] at e
  exact Fin.ext (by omega)

private theorem thirdAbsent (h : edge a d ∉ R) (ab : a ≠ b) (cd : c ≠ d) :
    edge a d ∉ edge a c :: edge b d :: R := by
  intro e
  rcases List.mem_cons.mp e with left | e
  · exact cd (sharedEndpoint left).symm
  rcases List.mem_cons.mp e with right | e
  · rw [edge_comm a d,edge_comm b d] at right
    exact ab (sharedEndpoint right)
  · exact h e

private theorem viaThird (p : G.Perm (edge a b :: edge c d :: R))
    (hn : [a,b,c,d].Nodup) (nad : edge a d ∉ G) (nbc : edge b c ∉ G) :
    Switch G (edge a d :: edge b c :: R) a b d c := by
  have nd : [a,b,d,c].Nodup :=
    (List.Perm.cons a (List.Perm.cons b (List.Perm.swap d c []))).nodup hn
  refine switchPermLeft ?_ p.symm
  refine ⟨nd,List.mem_cons_self ..,?_,fun e => nad (p.mem_iff.mpr e),
    fun e => nbc (p.mem_iff.mpr e),?_⟩
  · rw [edge_comm d c]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rw [edge_comm d c]
    simp

/-- An induced matching on the four vertices gives an explicit triangle.
The third pairing is used as the intermediate matching. -/
theorem switchTriangle (sg : Simple G) (sw : Switch G H a b c d)
    (nad : edge a d ∉ G) (nbc : edge b c ∉ G) : Reaches G H 2 := by
  obtain ⟨T,p,q⟩ := switchSplit sw
  have nd := sw.1
  obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
  have nc := (List.nodup_cons.mp (List.nodup_cons.mp tail).2).1
  have ab : a ≠ b := fun e => na (by simp [e])
  have cd : c ≠ d := fun e => nc (by simp [e])
  have sub : T ⊆ G := by
    intro e he
    exact p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have ha : edge a d ∉ H :=
    fun h => thirdAbsent (R := T) (fun he => nad (sub he)) ab cd (q.mem_iff.mp h)
  have hb : edge c b ∉ H := by
    have off : edge c b ∉ T := by
      rw [edge_comm c b]
      exact fun he => nbc (sub he)
    intro h
    have hit := q.mem_iff.mp h
    rw [edge_comm a c,edge_comm b d] at hit
    exact thirdAbsent off cd ab hit
  have fst := viaThird p sw.1 nad nbc
  have snd := viaThird q (switchInverse sg sw).1 ha hb
  rw [edge_comm c b] at snd
  have sh := simpleSwitched sg sw
  exact (Reaches.single sg fst).trans ((Reaches.single sh snd).symm sh)

end TraceCounter
