/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Mixed failures force every identity of a complete split multigraph

Vertex names are natural numbers below r. Each edge identity stores the
two endpoints in increasing order and a parallel-copy number. A subgraph is
a predicate on identities. A path records its vertices in reverse order,
and every step requires an actual surviving identity. The fault budget
counts vertices and edge identities separately by injective slot numbers.
-/

@[expose] public section
namespace ParityForcing

/-- An edge identity encoded by two vertex numbers and a tag for parallel copies. -/
structure Copy where
  /-- The first stored endpoint, which is the smaller one in the split graph. -/
  lo : Nat
  /-- The second stored endpoint, which is the larger one in the split graph. -/
  hi : Nat
  /-- The numerical tag distinguishing copies with the same stored endpoints. -/
  tag : Nat
deriving DecidableEq

/-- A set of edge identities represented by its membership predicate. -/
abbrev Graph := Copy → Prop
/-- A set of vertex numbers represented by its membership predicate. -/
abbrev VSet := Nat → Prop

/-- The first d vertices form the clique. The remainder are independent. -/
def splitGraph (r d m : Nat) (e : Copy) : Prop :=
  e.lo < d ∧ e.lo < e.hi ∧ e.hi < r ∧ e.tag < m

/-- The endpoints of e are x and y in either order. -/
def Ends (e : Copy) (x y : Nat) : Prop :=
  (e.lo = x ∧ e.hi = y) ∨ (e.lo = y ∧ e.hi = x)

private theorem copy_eq {e c : Copy}
    (lo : e.lo = c.lo) (hi : e.hi = c.hi) (tag : e.tag = c.tag) : e = c := by
  cases e
  cases c
  simp_all

/-- No loops, one copy of each permitted label on each support pair. -/
theorem copy_exists_iff {r d m x y j : Nat} :
    (∃ e, splitGraph r d m e ∧ e.tag = j ∧ Ends e x y) ↔
      x < r ∧ y < r ∧ x ≠ y ∧ (x < d ∨ y < d) ∧ j < m := by
  constructor
  · rintro ⟨e, ⟨_, _, _, _⟩, _, h⟩
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro ⟨hx, hy, ne, shore, hj⟩
    by_cases h : x < y
    · have xd : x < d := by omega
      exact ⟨⟨x,y,j⟩, ⟨xd, h, hy, hj⟩, rfl, .inl ⟨rfl,rfl⟩⟩
    · have yd : y < d := by omega
      have yl : y < x := by omega
      exact ⟨⟨y,x,j⟩, ⟨yd, yl, hx, hj⟩, rfl, .inr ⟨rfl,rfl⟩⟩

theorem copy_unique {r d m x y : Nat} {e c : Copy}
    (he : splitGraph r d m e) (hc : splitGraph r d m c)
    (ae : Ends e x y) (ac : Ends c x y) (same : e.tag = c.tag) : e = c := by
  have el := he.2.1
  have cl := hc.2.1
  refine copy_eq ?_ ?_ same
  · rcases ae with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ac with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases ae with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ac with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- An injection from the indicated set into the first k slots. -/
def AtMost {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ key : α → Nat, (∀ x, P x → key x < k) ∧
    ∀ x y, P x → P y → key x = key y → x = y

private def lower (cut i : Nat) := if i < cut then i else i-1

private theorem lower_lt {i cut k : Nat} (hi : i < k) (hc : cut < k)
    (ne : i ≠ cut) : lower cut i < k-1 := by
  unfold lower
  split <;> omega

private theorem lower_inj {i j cut : Nat} (hi : i ≠ cut) (hj : j ≠ cut)
    (eq : lower cut i = lower cut j) : i = j := by
  by_cases a : i < cut <;> by_cases b : j < cut <;>
    simp only [lower, a, b, ite_true, ite_false] at eq <;> omega

theorem AtMost.erase {α : Type} {P : α → Prop} {k : Nat} {a : α}
    (h : AtMost P k) (ha : P a) : AtMost (fun x => P x ∧ x ≠ a) (k-1) := by
  obtain ⟨key, bound, inj⟩ := h
  have ne (x : α) (hx : P x ∧ x ≠ a) : key x ≠ key a :=
    fun eq => hx.2 (inj x a hx.1 ha eq)
  exact ⟨fun x => lower (key a) (key x),
    fun x hx => lower_lt (bound x hx.1) (bound a ha) (ne x hx),
    fun x y hx hy eq =>
      inj x y hx.1 hy.1 (lower_inj (ne x hx) (ne y hy) eq)⟩

/-- The failed vertices and input edge identities share a budget of f failures. -/
structure Legal (r f : Nat) (G : Graph) (X : VSet) (F : Graph) : Prop where
  /-- Every failed vertex has a number below r. -/
  vertices : ∀ x, X x → x < r
  /-- Every failed edge identity belongs to the input graph. -/
  identities : ∀ e, F e → G e
  /-- Distinct failed vertices and edges fit in separate sets of slots totaling at most f. -/
  slots : ∃ i j, i + j ≤ f ∧ AtMost X i ∧ AtMost F j

/-- The vertex number is below r and the vertex has not failed. -/
def Alive (r : Nat) (X : VSet) (x : Nat) := x < r ∧ ¬ X x

/-- A surviving edge of G permits a step between two surviving vertices. -/
structure Step (r : Nat) (G : Graph) (X : VSet) (F : Graph) (u v : Nat) : Prop where
  /-- The starting vertex of the step survives. -/
  src : Alive r X u
  /-- The destination vertex of the step survives. -/
  dst : Alive r X v
  /-- Some edge identity of G joins the two vertices and has not failed. -/
  edge : ∃ e, G e ∧ ¬ F e ∧ Ends e u v

/-- A step may extend the path only to a vertex absent from the entire prefix. -/
inductive Path (r : Nat) (G : Graph) (X : VSet) (F : Graph) (s : Nat) :
    Nat → List Nat → Nat → Prop where
  /-- Start a path of length zero at the surviving vertex s. -/
  | start (ok : Alive r X s) : Path r G X F s s [s] 0
  /-- Take one surviving step to a fresh vertex and prepend it to the reverse vertex list. -/
  | snoc {u v : Nat} {vs : List Nat} {n : Nat}
      (prev : Path r G X F s u vs n) (edge : Step r G X F u v) (fresh : v ∉ vs) :
      Path r G X F s v (v :: vs) (n+1)

/-- Some surviving simple path from s to t has length modulo two equal to p. -/
def HasParity (r : Nat) (G : Graph) (X : VSet) (F : Graph) (s t p : Nat) : Prop :=
  ∃ vs n, Path r G X F s t vs n ∧ n % 2 = p

/-- A spanning subgraph preserves all simple path parity answers under legal failures. -/
structure Certificate (r f : Nat) (G S : Graph) : Prop where
  /-- Every retained edge identity belongs to the input graph. -/
  sub : ∀ e, S e → G e
  /-- After any legal failures, G and S agree on each parity for every surviving pair. -/
  preserve : ∀ X F, Legal r f G X F → ∀ s t, Alive r X s → Alive r X t →
    ∀ p, HasParity r G X F s t p ↔ HasParity r S X F s t p

/-- One common choice of failures and a query certifies the need for e
against all spanning subgraphs. Both endpoints of e survive as well. -/
def ForcesAt (r f : Nat) (G : Graph) (e : Copy) (s t p : Nat) : Prop :=
  ∃ X F, Legal r f G X F ∧ Alive r X e.lo ∧ Alive r X e.hi ∧ ¬ F e ∧
    Alive r X s ∧ Alive r X t ∧ HasParity r G X F s t p ∧
    ∀ S : Graph, (∀ c, S c → G c) → HasParity r S X F s t p → S e

variable {r d m f s t n : Nat} {G S : Graph} {X : VSet} {F : Graph}
  {vs : List Nat} {e : Copy}

theorem Path.source_mem (P : Path r G X F s t vs n) : s ∈ vs := by
  induction P with
  | start => simp
  | snoc _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Path.simple (P : Path r G X F s t vs n) : vs.Nodup ∧ vs.length = n+1 := by
  induction P with
  | start => simp
  | snoc _ _ fresh ih =>
    exact ⟨List.nodup_cons.mpr ⟨fresh, ih.1⟩, by simp [ih.2]⟩

theorem Path.zero_of_eq (P : Path r G X F s t vs n) (same : t = s) : n = 0 := by
  cases P with
  | start => rfl
  | snoc prev _ fresh =>
    rw [same] at fresh
    exact False.elim (fresh prev.source_mem)

/-- If the destination can only be entered from the source, a nonempty
simple path has exactly one step. This would fail for walks. -/
theorem Path.one_of_last (P : Path r G X F s t vs n) (ne : s ≠ t)
    (only : ∀ u, Step r G X F u t → u = s) : n = 1 := by
  cases P with
  | start => exact False.elim (ne rfl)
  | snoc prev last _ =>
    have h := prev.zero_of_eq (only _ last)
    omega

/-- Assign side zero to vertices below d and side one to all others. -/
def side (d x : Nat) := if x < d then 0 else 1

theorem Path.parity_of_cut (P : Path r G X F s t vs n) (hs : s < d)
    (cut : ∀ x y, Step r G X F x y → side d x + side d y = 1) :
    side d t = n % 2 := by
  induction P with
  | start => simp [side, hs]
  | snoc _ edge _ ih =>
    have h := cut _ _ edge
    omega

/-! ## The common fault record -/

/-- Delete every clique vertex except a and b. -/
def offPair (d a b x : Nat) : Prop := (x < d ∧ x ≠ a) ∧ x ≠ b

/-- The copy c has the same ordered endpoints as e and a tag below m. -/
def samePair (m : Nat) (e c : Copy) : Prop :=
  c.lo = e.lo ∧ c.hi = e.hi ∧ c.tag < m

/-- Delete every other identity of the tested pair. -/
def otherCopies (m : Nat) (e c : Copy) : Prop := samePair m e c ∧ c ≠ e

theorem vertex_slots {a b : Nat} (ha : a < d) (hb : b < d) (ne : a ≠ b) :
    AtMost (offPair d a b) (d-2) := by
  have all : AtMost (fun x : Nat => x < d) d :=
    ⟨fun x => x, fun _ h => h, fun _ _ _ _ h => h⟩
  have one := all.erase (a := a) ha
  have two := one.erase (a := b) ⟨hb, Ne.symm ne⟩
  rw [show d-2 = d-1-1 by omega]
  exact two

theorem copy_slots (he : splitGraph r d m e) : AtMost (otherCopies m e) (m-1) := by
  have all : AtMost (samePair m e) m := by
    refine ⟨Copy.tag, fun _ h => h.2.2, ?_⟩
    intro x y hx hy eq
    exact copy_eq (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm) eq
  exact all.erase (a := e) ⟨rfl, rfl, he.2.2.2⟩

theorem mixed_faults {a b : Nat} (hd : d ≤ r) (ha : a < d) (hb : b < d)
    (ne : a ≠ b) (he : splitGraph r d m e) (budget : d-2 + (m-1) ≤ f) :
    Legal r f (splitGraph r d m) (offPair d a b) (otherCopies m e) := by
  constructor
  · intro x hx
    exact Nat.lt_of_lt_of_le hx.1.1 hd
  · intro c hc
    obtain ⟨⟨lo, hi, tag⟩, _⟩ := hc
    unfold splitGraph
    rw [lo, hi]
    exact ⟨he.1, he.2.1, he.2.2.1, tag⟩
  · exact ⟨d-2, m-1, budget, vertex_slots ha hb ne, copy_slots he⟩

private theorem survives (m : Nat) (c : Copy) : ¬ otherCopies m c c :=
  fun h => h.2 rfl

private theorem not_tested {u v : Nat}
    (he : splitGraph r d m e) (sub : ∀ c, S c → splitGraph r d m c)
    (miss : ¬ S e) (edge : Step r S X (otherCopies m e) u v) : ¬ Ends e u v := by
  intro ends
  obtain ⟨c, hc, live, inc⟩ := edge.edge
  have h := sub c hc
  have hlt := h.2.1
  have elt := he.2.1
  have same : c.lo = e.lo ∧ c.hi = e.hi := by
    rcases inc with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases ends with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  apply live
  refine ⟨⟨same.1, same.2, h.2.2.2⟩, ?_⟩
  intro eq
  exact miss (eq ▸ hc)

private theorem support_step {u v : Nat} (sub : ∀ c, S c → splitGraph r d m c)
    (edge : Step r S X F u v) : u ≠ v ∧ (u < d ∨ v < d) := by
  obtain ⟨c, hc, _, inc⟩ := edge.edge
  have lo := (sub c hc).1
  have lt := (sub c hc).2.1
  rcases inc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-! ## Clique identity: the odd query at its own endpoints -/

theorem clique_forced (hd : d ≤ r) (budget : d-2 + (m-1) ≤ f)
    (he : splitGraph r d m e) (clique : e.hi < d) :
    ForcesAt r f (splitGraph r d m) e e.lo e.hi 1 := by
  have lo := he.1
  have lt := he.2.1
  have hX : Alive r (offPair d e.lo e.hi) e.lo :=
    ⟨by omega, fun h => h.1.2 rfl⟩
  have hY : Alive r (offPair d e.lo e.hi) e.hi :=
    ⟨he.2.2.1, fun h => h.2 rfl⟩
  refine ⟨offPair d e.lo e.hi, otherCopies m e,
    mixed_faults hd lo clique (by omega) he budget, hX, hY, survives m e, hX, hY, ?_, ?_⟩
  · have step : Step r (splitGraph r d m) (offPair d e.lo e.hi)
        (otherCopies m e) e.lo e.hi :=
      ⟨hX, hY, e, he, survives m e, .inl ⟨rfl,rfl⟩⟩
    have fresh : e.hi ∉ [e.lo] := by simp [show e.hi ≠ e.lo by omega]
    exact ⟨[e.hi,e.lo], 1, .snoc (.start hX) step fresh, rfl⟩
  · intro S sub query
    apply Classical.byContradiction
    intro miss
    have cut (x y : Nat)
        (edge : Step r S (offPair d e.lo e.hi) (otherCopies m e) x y) :
        side d x + side d y = 1 := by
      have absent := not_tested he sub miss edge
      have ux := edge.src.2
      have uy := edge.dst.2
      have hh := support_step sub edge
      unfold offPair at ux uy
      unfold Ends at absent
      unfold side
      split <;> split <;> omega
    obtain ⟨vs, n, P, odd⟩ := query
    have eq := P.parity_of_cut lo cut
    rw [odd] at eq
    simp [side, clique] at eq

/-! ## Cross identity: the even query via another clique vertex -/

theorem cross_forced {b : Nat} (hd : d ≤ r) (budget : d-2 + (m-1) ≤ f)
    (he : splitGraph r d m e) (outside : d ≤ e.hi)
    (hb : b < d) (ne : e.lo ≠ b) :
    ForcesAt r f (splitGraph r d m) e b e.hi 0 := by
  have lo := he.1
  have hi := he.2.2.1
  have lt := he.2.1
  have ha : Alive r (offPair d e.lo b) e.lo :=
    ⟨by omega, fun h => h.1.2 rfl⟩
  have hb' : Alive r (offPair d e.lo b) b :=
    ⟨by omega, fun h => h.2 rfl⟩
  have hw : Alive r (offPair d e.lo b) e.hi :=
    ⟨hi, fun h => Nat.not_lt_of_ge outside h.1.1⟩
  refine ⟨offPair d e.lo b, otherCopies m e,
    mixed_faults hd lo hb ne he budget, ha, hw, survives m e, hb', hw, ?_, ?_⟩
  · obtain ⟨c, hc, _, inc⟩ := (copy_exists_iff
      (r := r) (d := d) (m := m) (x := b) (y := e.lo) (j := e.tag)).mpr
        ⟨by omega, by omega, Ne.symm ne, .inl hb, he.2.2.2⟩
    have ch : c.hi < d := by
      rcases inc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have ok : ¬ otherCopies m e c := by
      intro h
      have h' := h.1.2.1
      omega
    have first : Step r (splitGraph r d m) (offPair d e.lo b)
        (otherCopies m e) b e.lo := ⟨hb', ha, c, hc, ok, inc⟩
    have last : Step r (splitGraph r d m) (offPair d e.lo b)
        (otherCopies m e) e.lo e.hi :=
      ⟨ha, hw, e, he, survives m e, .inl ⟨rfl,rfl⟩⟩
    have fresh₁ : e.lo ∉ [b] := by simp [ne]
    have fresh₂ : e.hi ∉ [e.lo,b] := by
      simp [show e.hi ≠ e.lo by omega, show e.hi ≠ b by omega]
    exact ⟨[e.hi,e.lo,b], 2,
      .snoc (.snoc (.start hb') first fresh₁) last fresh₂, rfl⟩
  · intro S sub query
    apply Classical.byContradiction
    intro miss
    have only (x : Nat) (edge : Step r S (offPair d e.lo b)
        (otherCopies m e) x e.hi) : x = b := by
      have absent := not_tested he sub miss edge
      have ux := edge.src.2
      have hh := support_step sub edge
      unfold offPair at ux
      unfold Ends at absent
      omega
    obtain ⟨vs, n, P, even⟩ := query
    have one := P.one_of_last (by omega) only
    omega

theorem force_every (two : 2 ≤ d) (hd : d ≤ r)
    (budget : d-2 + (m-1) ≤ f) (he : splitGraph r d m e) :
    ∃ a b p : Nat, a ≠ b ∧ p < 2 ∧ ForcesAt r f (splitGraph r d m) e a b p := by
  have lt := he.2.1
  by_cases h : e.hi < d
  · exact ⟨e.lo, e.hi, 1, by omega, by omega, clique_forced hd budget he h⟩
  · have pick : ∃ b : Nat, b < d ∧ e.lo ≠ b := by
      by_cases z : e.lo = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, z⟩
    obtain ⟨b,hb,ne⟩ := pick
    exact ⟨b, e.hi, 0, by omega, by omega,
      cross_forced hd budget he (by omega) hb ne⟩

theorem Certificate.full (C : Certificate r f (splitGraph r d m) S)
    (two : 2 ≤ d) (hd : d ≤ r) (budget : d-2 + (m-1) ≤ f) :
    S = splitGraph r d m := by
  funext c
  apply propext
  refine ⟨C.sub c, ?_⟩
  intro hc
  obtain ⟨a, b, p, _, _, X, F, legal, _, _, _, ha, hb, query, need⟩ :=
    force_every two hd budget hc
  exact need S C.sub ((C.preserve X F legal a b ha hb p).mp query)

/-! ## Connectivity and the actual list of distinct identities -/

private theorem intact_step {u v : Nat} (hu : u < r) (hv : v < r) (ne : u ≠ v)
    (support : u < d ∨ v < d) (hm : 0 < m) :
    Step r (splitGraph r d m) (fun _ => False) (fun _ => False) u v := by
  obtain ⟨c, hc, _, inc⟩ := (copy_exists_iff (r := r) (d := d) (m := m)
    (x := u) (y := v) (j := 0)).mpr ⟨hu,hv,ne,support,hm⟩
  exact ⟨⟨hu,id⟩, ⟨hv,id⟩, c, hc, id, inc⟩

theorem connected (pos : 0 < d) (hd : d ≤ r) (hm : 0 < m)
    (hs : s < r) (ht : t < r) :
    ∃ vs n, Path r (splitGraph r d m) (fun _ => False) (fun _ => False) s t vs n ∧
      n ≤ 2 := by
  have start : Alive r (fun _ => False) s := ⟨hs,id⟩
  by_cases same : s = t
  · subst t
    exact ⟨[s], 0, .start start, by omega⟩
  by_cases support : s < d ∨ t < d
  · have edge := intact_step hs ht same support hm
    have fresh : t ∉ [s] := by simp [Ne.symm same]
    exact ⟨[t,s], 1, .snoc (.start start) edge fresh, by omega⟩
  · have hz : 0 < r := Nat.lt_of_lt_of_le pos hd
    have first := intact_step (d := d) hs hz (by omega) (.inr pos) hm
    have last := intact_step (d := d) hz ht (by omega) (.inl pos) hm
    have fresh₁ : 0 ∉ [s] := by simp [show 0 ≠ s by omega]
    have fresh₂ : t ∉ [0,s] := by simp [show t ≠ 0 by omega, Ne.symm same]
    exact ⟨[t,0,s], 2, .snoc (.snoc (.start start) first fresh₁) last fresh₂,
      by omega⟩

/-- One row per smaller endpoint a, one batch per larger endpoint b. -/
def batch (a b : Nat) : Nat → List Copy
  | 0 => []
  | k+1 => ⟨a,b,k⟩ :: batch a b k

/-- List all m copies from a to each larger vertex below the given upper bound. -/
def row (a m : Nat) : Nat → List Copy
  | 0 => []
  | b+1 => if a < b then batch a b m ++ row a m b else row a m b

/-- For a bound d, list all m copies of each distinct pair below r with smaller end below d. -/
def identities (r m : Nat) : Nat → List Copy
  | 0 => []
  | a+1 => row a m r ++ identities r m a

theorem mem_batch {a b : Nat} :
    e ∈ batch a b m ↔ e.lo = a ∧ e.hi = b ∧ e.tag < m := by
  induction m with
  | zero => simp [batch]
  | succ m ih =>
    rw [batch, List.mem_cons, ih]
    constructor
    · rintro (eq | ⟨lo,hi,tag⟩)
      · subst e
        exact ⟨rfl,rfl,Nat.lt_succ_self m⟩
      · exact ⟨lo,hi,by omega⟩
    · rintro ⟨lo,hi,tag⟩
      by_cases eq : e.tag = m
      · exact .inl (copy_eq lo hi eq)
      · exact .inr ⟨lo,hi,by omega⟩

theorem mem_row {a : Nat} :
    e ∈ row a m r ↔ e.lo = a ∧ a < e.hi ∧ e.hi < r ∧ e.tag < m := by
  induction r with
  | zero => simp [row]
  | succ b ih =>
    by_cases h : a < b
    · rw [row, ite_eq_left h, List.mem_append, mem_batch, ih]
      omega
    · rw [row, ite_eq_right h, ih]
      omega

theorem mem_identities :
    e ∈ identities r m d ↔ splitGraph r d m e := by
  induction d with
  | zero => simp [identities, splitGraph]
  | succ a ih =>
    rw [identities, List.mem_append, mem_row, ih]
    unfold splitGraph
    omega

private theorem append_nodup (xs ys : List Copy) (hx : xs.Nodup) (hy : ys.Nodup)
    (sep : ∀ c, c ∈ xs → c ∈ ys → False) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons c xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    constructor
    · intro h
      rcases List.mem_append.mp h with left | right
      · exact hx.1 left
      · exact sep c (by simp) right
    · exact ih hx.2 (fun e he => sep e (List.mem_cons_of_mem _ he))

theorem batch_nodup (a b m : Nat) : (batch a b m).Nodup := by
  induction m with
  | zero => simp [batch]
  | succ m ih =>
    rw [batch, List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    exact Nat.lt_irrefl m (mem_batch.mp h).2.2

theorem row_nodup (a m r : Nat) : (row a m r).Nodup := by
  induction r with
  | zero => simp [row]
  | succ b ih =>
    by_cases h : a < b
    · rw [row, ite_eq_left h]
      apply append_nodup _ _ (batch_nodup a b m) ih
      intro c hc hc'
      have x := (mem_batch.mp hc).2.1
      have y := (mem_row.mp hc').2.2.1
      omega
    · rw [row, ite_eq_right h]
      exact ih

theorem identities_nodup (r m d : Nat) : (identities r m d).Nodup := by
  induction d with
  | zero => simp [identities]
  | succ a ih =>
    rw [identities]
    apply append_nodup _ _ (row_nodup a m r) ih
    intro c hc hc'
    have x := (mem_row.mp hc).1
    have y := (mem_identities.mp hc').1
    omega

theorem batch_length (a b m : Nat) : (batch a b m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [batch, ih]

theorem row_length (a m r : Nat) : (row a m r).length = m * (r-(a+1)) := by
  induction r with
  | zero => simp [row]
  | succ b ih =>
    by_cases h : a < b
    · rw [row, ite_eq_left h, List.length_append, batch_length, ih]
      rw [show b+1-(a+1) = (b-(a+1))+1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    · rw [row, ite_eq_right h, ih]
      rw [show b+1-(a+1) = b-(a+1) by omega]

private theorem volume_step {a r : Nat} (h : a < r) :
    (a+1)*r - (a+1)*(a+1+1)/2 = (r-(a+1)) + (a*r - a*(a+1)/2) := by
  have bd := Nat.mul_le_mul_left a (show a+1 ≤ r by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at bd ⊢
  omega

/-- The same closed form as ParityLayerBound.volume, without importing it. -/
theorem identities_length (m : Nat) (hd : d ≤ r) :
    (identities r m d).length = m * (d*r-d*(d+1)/2) := by
  induction d with
  | zero => simp [identities]
  | succ a ih =>
    rw [identities, List.length_append, row_length, ih (by omega),
      volume_step (a := a) (r := r) (by omega)]
    exact (Nat.mul_add _ _ _).symm

/-- The complete list of the input identities is also a duplicate-free
listing of the identities of every certificate, with the sharp length. -/
theorem Certificate.list (C : Certificate r f (splitGraph r d m) S)
    (two : 2 ≤ d) (hd : d ≤ r) (budget : d-2 + (m-1) ≤ f) :
    (∀ c, c ∈ identities r m d ↔ S c) ∧ (identities r m d).Nodup ∧
    (identities r m d).length = m * (d*r-d*(d+1)/2) := by
  have eq := C.full two hd budget
  exact ⟨fun c => by rw [eq, mem_identities], identities_nodup _ _ _, identities_length m hd⟩

theorem self_certificate (r f : Nat) (G : Graph) : Certificate r f G G :=
  ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

/-- For any admissible d this is the term of the capped optimization.
The no-cap case uses μ = f+1. -/
theorem capped {μ : Nat} (cap : 0 < μ) (two : 2 ≤ d) (hd : d ≤ r)
    (range : d ≤ f+2) :
    let w := min μ (f+3-d)
    let G := splitGraph r d w
    0 < w ∧ w ≤ μ ∧
    (∀ s t, s < r → t < r → ∃ vs n, Path r G (fun _ => False)
      (fun _ => False) s t vs n ∧ n ≤ 2) ∧
    (∀ c, G c → ∃ a b p : Nat, a ≠ b ∧ p < 2 ∧ ForcesAt r f G c a b p) ∧
    (∀ S, Certificate r f G S → S = G) ∧
    (identities r w d).Nodup ∧
    (∀ c, c ∈ identities r w d ↔ G c) ∧
    (identities r w d).length = w * (d*r-d*(d+1)/2) := by
  let w := min μ (f+3-d)
  have pos : 0 < w := by unfold w; omega
  have bd : w ≤ μ := by unfold w; omega
  have cost : d-2 + (w-1) ≤ f := by unfold w; omega
  exact ⟨pos, bd, fun _ _ hs ht => connected (by omega) hd pos hs ht,
    fun _ hc => force_every two hd cost hc, fun _ C => C.full two hd cost,
    identities_nodup _ _ _, fun _ => mem_identities, identities_length w hd⟩

private theorem split_at_mem {c : Copy} {xs : List Copy} (h : c ∈ xs) :
    ∃ l v : List Copy, xs = l ++ (c :: v) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst c
      exact ⟨[], xs, rfl⟩
    · obtain ⟨l,v,eq⟩ := ih mem
      exact ⟨a :: l, v, by simp only [eq, List.cons_append]⟩

private theorem list_bound {xs ys : List Copy} (nd : xs.Nodup)
    (sub : ∀ c, c ∈ xs → c ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l,v,eq⟩ := split_at_mem (sub a (by simp))
    subst ys
    rw [List.nodup_cons] at nd
    have small (c : Copy) (hc : c ∈ xs) : c ∈ l ++ v := by
      have mem := sub c (List.mem_cons_of_mem a hc)
      rw [List.mem_append, List.mem_cons] at mem
      rw [List.mem_append]
      rcases mem with left | eq | right
      · exact .inl left
      · subst c
        exact False.elim (nd.1 hc)
      · exact .inr right
    have bound := ih nd.2 small
    simp only [List.length_append, List.length_cons] at bound ⊢
    omega

/-- An arbitrary output list covering all retained identities cannot be
shorter, even when it contains repetitions. -/
theorem Certificate.lower_bound (C : Certificate r f (splitGraph r d m) S)
    (two : 2 ≤ d) (hd : d ≤ r) (budget : d-2 + (m-1) ≤ f)
    (out : List Copy) (covers : ∀ c, S c → c ∈ out) :
    m * (d*r-d*(d+1)/2) ≤ out.length := by
  obtain ⟨mem, nd, len⟩ := C.list two hd budget
  rw [← len]
  exact list_bound nd (fun c hc => covers c ((mem c).mp hc))

/-- A numerical maximizer, for example from ParityLayerBound.peak_attained,
is enough to select a connected graph requiring the indicated list length. -/
theorem from_term {μ z : Nat} (cap : 0 < μ)
    (term : ∃ i, 2 ≤ i ∧ i ≤ min (f+2) r ∧
      z = min μ (f+3-i) * (i*r-i*(i+1)/2)) :
    ∃ d m, 2 ≤ d ∧ d ≤ r ∧ 0 < m ∧ m ≤ μ ∧
      (∀ s t, s < r → t < r → ∃ vs n,
        Path r (splitGraph r d m) (fun _ => False) (fun _ => False) s t vs n ∧ n ≤ 2) ∧
      (identities r m d).length = z ∧
      (∀ S, Certificate r f (splitGraph r d m) S →
        ∀ out : List Copy, (∀ c, S c → c ∈ out) → z ≤ out.length) := by
  obtain ⟨i, two, hi, eq⟩ := term
  have hd : i ≤ r := by omega
  let w := min μ (f+3-i)
  have pos : 0 < w := by unfold w; omega
  have bd : w ≤ μ := by unfold w; omega
  have cost : i-2 + (w-1) ≤ f := by unfold w; omega
  refine ⟨i,w,two,hd,pos,bd,?_,?_,?_⟩
  · exact fun _ _ hs ht => connected (by omega) hd pos hs ht
  · exact (identities_length w hd).trans eq.symm
  · intro S C out covers
    rw [eq]
    exact C.lower_bound two hd cost out covers

end ParityForcing
end
