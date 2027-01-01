/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityForcing

/-!
# Finite undirected multigraphs with named edges

An edge has two endpoints in either order. Paths use a forward vertex
list and a forward list of edge identities. Simplicity is tested on the
entire walk. The representation by natural numbers and copies is fixed
once for the input graph, never recomputed after a deletion.
-/

@[expose] public section
namespace ParityModel
open ParityForcing

variable {α β : Type}

/-- The value y is the image under g of some element satisfying P. -/
def image (g : α → β) (P : α → Prop) (y : β) : Prop :=
  ∃ x, P x ∧ g x = y

theorem image_apply {g : α → β} (inj : ∀ x y, g x = g y → x = y)
    (P : α → Prop) (x : α) : image g P (g x) ↔ P x := by
  constructor
  · rintro ⟨y, hy, eq⟩
    exact inj y x eq ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem image_pull (g : α → β) (P : β → Prop)
    (inside : ∀ y, P y → ∃ x, g x = y) :
    image g (fun x => P (g x)) = P := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, eq⟩ := inside y hy
    exact ⟨x, Eq.mpr (congrArg P eq) hy, eq⟩

theorem image_list (g : α → β) (xs : List α) :
    image g (fun x => x ∈ xs) = (fun y => y ∈ xs.map g) := by
  funext y
  apply propext
  exact ⟨fun h => List.mem_map.mpr h, fun h => List.mem_map.mp h⟩

theorem list_lift (g : α → β) (ys : List β)
    (inside : ∀ y, y ∈ ys → ∃ x, g x = y) :
    ∃ xs : List α, xs.map g = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨x, hx⟩ := inside y (by simp)
    obtain ⟨xs, eq⟩ := ih (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    exact ⟨x :: xs, by rw [List.map_cons, eq, hx]⟩

/-- A list can always be charged to its positions, even with repetitions. -/
theorem list_slots (xs : List α) : AtMost (fun x => x ∈ xs) xs.length := by
  classical
  induction xs with
  | nil =>
    exact ⟨fun _ => 0, fun x hx => by simp at hx, fun x _ hx => by simp at hx⟩
  | cons a xs ih =>
    obtain ⟨key, small, inj⟩ := ih
    refine ⟨fun x => if x = a then 0 else key x + 1, ?_, ?_⟩
    · intro x hx
      change x ∈ a :: xs at hx
      by_cases eq : x = a
      · simp [eq]
      · have h := small x ((List.mem_cons.mp hx).resolve_left eq)
        simp [eq, h]
    · intro x y hx hy eq
      change x ∈ a :: xs at hx
      change y ∈ a :: xs at hy
      by_cases ex : x = a
      · by_cases ey : y = a
        · exact ex.trans ey.symm
        · simp [ex, ey] at eq
      · by_cases ey : y = a
        · simp [ex, ey] at eq
        · simp [ex, ey] at eq
          exact inj x y ((List.mem_cons.mp hx).resolve_left ex)
            ((List.mem_cons.mp hy).resolve_left ey) eq

theorem slots_list {P : α → Prop} {k : Nat} (h : AtMost P k) :
    ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ P x) ∧ xs.length ≤ k := by
  induction k generalizing P with
  | zero =>
    obtain ⟨_, small, _⟩ := h
    have none (x : α) : ¬ P x := fun hx => Nat.not_lt_zero _ (small x hx)
    exact ⟨[], by simp, fun x => by simp [none x], by simp⟩
  | succ k ih =>
    by_cases ex : ∃ x, P x
    · obtain ⟨a, ha⟩ := ex
      have rest : AtMost (fun x => P x ∧ x ≠ a) k := h.erase ha
      obtain ⟨xs, nd, mem, len⟩ := ih rest
      refine ⟨a :: xs, List.nodup_cons.mpr ⟨fun hx => ((mem a).mp hx).2 rfl, nd⟩,
        ?_, Nat.succ_le_succ len⟩
      intro x
      rw [List.mem_cons, mem]
      by_cases eq : x = a
      · subst x
        simp [ha]
      · simp [eq]
    · have none (x : α) : ¬ P x := fun hx => ex ⟨x, hx⟩
      exact ⟨[], by simp, fun x => by simp [none x], by simp⟩

theorem slots_of_list {P : α → Prop} {k : Nat} {xs : List α}
    (mem : ∀ x, x ∈ xs ↔ P x) (len : xs.length ≤ k) : AtMost P k := by
  obtain ⟨key, small, inj⟩ := list_slots xs
  exact ⟨key, fun x hx => Nat.lt_of_lt_of_le (small x ((mem x).mpr hx)) len,
    fun x y hx hy => inj x y ((mem x).mpr hx) ((mem y).mpr hy)⟩

theorem slots_pull {g : α → β} (inj : ∀ x y, g x = g y → x = y)
    {P : β → Prop} {k : Nat} (h : AtMost P k) :
    AtMost (fun x => P (g x)) k := by
  obtain ⟨key, small, unique⟩ := h
  exact ⟨fun x => key (g x), fun x hx => small _ hx,
    fun x y hx hy eq => inj x y (unique _ _ hx hy eq)⟩

theorem slots_image (g : α → β) {P : α → Prop} {k : Nat} (h : AtMost P k) :
    AtMost (image g P) k := by
  obtain ⟨xs, _, mem, len⟩ := slots_list h
  have eq : (fun x => x ∈ xs) = P := funext fun x => propext (mem x)
  rw [← eq, image_list]
  exact slots_of_list (xs := xs.map g) (fun _ => Iff.rfl) (by simpa using len)

variable {V E : Type} {r f : Nat}

/-- Vertex numbering and edge encoding are independent of any query.
Edges may be parallel or loops. Traversal does not orient them. -/
structure Network (V E : Type) (r : Nat) where
  /-- The first stored endpoint of each undirected edge. -/
  src : E → V
  /-- The second stored endpoint of each undirected edge. -/
  dst : E → V
  /-- The fixed number assigned to each vertex. -/
  num : V → Nat
  /-- Every vertex number is below r. -/
  bound : ∀ v, num v < r
  /-- Distinct vertices have distinct numbers. -/
  vinj : ∀ x y, num x = num y → x = y
  /-- Every number below r labels a vertex. -/
  onto : ∀ n, n < r → ∃ v, num v = n
  /-- All edge identities fit into a finite set of distinct slots. -/
  finite : ∃ k, AtMost (fun _ : E => True) k
  /-- The copy code assigned to each edge identity. -/
  code : E → Copy
  /-- Distinct edge identities have distinct copy codes. -/
  einj : ∀ x y, code x = code y → x = y
  /-- The first number in each copy code is the label of the first stored endpoint. -/
  lo : ∀ e, (code e).lo = num (src e)
  /-- The second number in each copy code is the label of the second stored endpoint. -/
  hi : ∀ e, (code e).hi = num (dst e)

namespace Network
variable (M : Network V E r)

/-- The graph consisting of the codes of all input edge identities. -/
def input : Graph := image M.code (fun _ => True)

/-- The edge e has endpoints x and y in either order. -/
def Meets (e : E) (x y : V) : Prop :=
  (M.src e = x ∧ M.dst e = y) ∨ (M.src e = y ∧ M.dst e = x)

theorem num_eq (x y : V) : M.num x = M.num y ↔ x = y :=
  ⟨M.vinj x y, congrArg M.num⟩

theorem ends_iff (e : E) (x y : V) :
    Ends (M.code e) (M.num x) (M.num y) ↔ M.Meets e x y := by
  simp only [Ends, Meets, M.lo, M.hi, M.num_eq]

theorem alive_iff (X : V → Prop) (v : V) :
    Alive r (image M.num X) (M.num v) ↔ ¬ X v := by
  unfold Alive
  rw [image_apply M.vinj]
  exact ⟨fun h => h.2, fun h => ⟨M.bound v, h⟩⟩

/-- The retained edge e joins u and v, and both vertices and the edge survive. -/
structure Link (S : E → Prop) (X : V → Prop) (F : E → Prop)
    (u v : V) (e : E) : Prop where
  /-- The vertex u has not failed. -/
  left : ¬ X u
  /-- The vertex v has not failed. -/
  right : ¬ X v
  /-- The edge identity e is retained in S. -/
  kept : S e
  /-- The edge identity e has not failed. -/
  live : ¬ F e
  /-- The endpoints of e are u and v in either order. -/
  joins : M.Meets e u v

variable {M} {S F : E → Prop} {X : V → Prop} {s t u v : V}

theorem step_iff :
    Step r (image M.code S) (image M.num X) (image M.code F) (M.num u) (M.num v)
    ↔ ∃ e, M.Link S X F u v e := by
  constructor
  · rintro ⟨hu, hv, c, ⟨e, he, rfl⟩, good, hit⟩
    exact ⟨e, (M.alive_iff X u).mp hu, (M.alive_iff X v).mp hv, he,
      fun bad => good ⟨e, bad, rfl⟩, (M.ends_iff e u v).mp hit⟩
  · rintro ⟨e, he⟩
    exact ⟨(M.alive_iff X u).mpr he.left, (M.alive_iff X v).mpr he.right,
      M.code e, ⟨e, he.kept, rfl⟩,
      fun bad => he.live ((image_apply M.einj F e).mp bad),
      (M.ends_iff e u v).mpr he.joins⟩

/-- The walk may visit a vertex repeatedly. An edge identity is mandatory
at every step, including when several edges have the same endpoints. -/
inductive Walk (A : Network V E r) (S : E → Prop) (X : V → Prop) (F : E → Prop)
    (s : V) : V → List V → List E → Prop where
  /-- Start a walk with the surviving vertex s and no edges. -/
  | start (ok : ¬ X s) : Walk A S X F s s [s] []
  /-- Extend the walk by appending a surviving retained edge and its destination. -/
  | extend {u v : V} {xs : List V} {es : List E} {e : E}
      (prev : Walk A S X F s u xs es) (link : A.Link S X F u v e) :
      Walk A S X F s v (xs ++ [v]) (es ++ [e])

theorem nodup_last {xs : List α} {a : α} :
    (xs ++ [a]).Nodup ↔ xs.Nodup ∧ a ∉ xs := by
  constructor
  · intro nd
    obtain ⟨left, _, cross⟩ := List.nodup_append.mp nd
    exact ⟨left, fun ha => cross a ha a (by simp) rfl⟩
  · rintro ⟨nd, fresh⟩
    refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
    intro x hx y hy eq
    have ya : y = a := List.mem_singleton.mp hy
    exact fresh ((eq.trans ya) ▸ hx)

variable {xs : List V} {es : List E}

theorem Walk.last_mem (w : M.Walk S X F s t xs es) : t ∈ xs := by
  cases w <;> simp

theorem Walk.length (w : M.Walk S X F s t xs es) : xs.length = es.length + 1 := by
  induction w with
  | start => simp
  | extend _ _ ih => simp [ih]

theorem Walk.endpoints (w : M.Walk S X F s t xs es) {e : E} (h : e ∈ es) :
    M.src e ∈ xs ∧ M.dst e ∈ xs := by
  induction w with
  | start => simp at h
  | extend prev link ih =>
    rcases List.mem_append.mp h with earlier | last
    · obtain ⟨h₁, h₂⟩ := ih earlier
      exact ⟨List.mem_append.mpr (.inl h₁), List.mem_append.mpr (.inl h₂)⟩
    · have eq := List.mem_singleton.mp last
      subst e
      have tail := prev.last_mem
      rcases link.joins with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, tail]

/-- Vertex simplicity excludes even a reversed reuse of the same edge. -/
theorem Walk.edge_simple (w : M.Walk S X F s t xs es) (nd : xs.Nodup) :
    es.Nodup := by
  induction w with
  | start => simp
  | extend prev link ih =>
    obtain ⟨simple, fresh⟩ := nodup_last.mp nd
    refine nodup_last.mpr ⟨ih simple, ?_⟩
    intro earlier
    obtain ⟨ha, hb⟩ := prev.endpoints earlier
    rcases link.joins with ⟨_, eq⟩ | ⟨eq, _⟩
    · exact fresh (eq ▸ hb)
    · exact fresh (eq ▸ ha)

/-- Replace the vertices by their numbers and reverse the resulting list. -/
def reverseNumbers (A : Network V E r) (vs : List V) : List Nat :=
  (vs.map A.num).reverse

theorem reverse_last (vs : List V) (a : V) :
    M.reverseNumbers (vs ++ [a]) = M.num a :: M.reverseNumbers vs := by
  simp [reverseNumbers, List.reverse_append]

theorem reverse_mem (a : V) (vs : List V) :
    M.num a ∈ M.reverseNumbers vs ↔ a ∈ vs := by
  unfold reverseNumbers
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨v, hv, eq⟩
    exact M.vinj v a eq ▸ hv
  · exact fun h => ⟨a, h, rfl⟩

theorem Walk.toPath (w : M.Walk S X F s t xs es) (nd : xs.Nodup) :
    Path r (image M.code S) (image M.num X) (image M.code F)
      (M.num s) (M.num t) (M.reverseNumbers xs) es.length := by
  induction w with
  | start ok => exact .start ((M.alive_iff X _).mpr ok)
  | extend _ link ih =>
    obtain ⟨simple, fresh⟩ := nodup_last.mp nd
    rw [reverse_last, List.length_append]
    exact .snoc (ih simple) (step_iff.mpr ⟨_, link⟩)
      (fun h => fresh ((reverse_mem _ _).mp h))

theorem lift_path {b n : Nat} {vs : List Nat}
    (p : Path r (image M.code S) (image M.num X) (image M.code F)
      (M.num s) b vs n) :
    ∃ (v : V) (ys : List V) (ds : List E), M.num v = b ∧
      M.Walk S X F s v ys ds ∧ ys.Nodup ∧ M.reverseNumbers ys = vs ∧ ds.length = n := by
  induction p with
  | start ok =>
    exact ⟨s, [s], [], rfl, .start ((M.alive_iff X s).mp ok), by simp, rfl, rfl⟩
  | snoc _ step fresh ih =>
    obtain ⟨a, ys, ds, ea, w, nd, rev, len⟩ := ih
    obtain ⟨b, eb⟩ := M.onto _ step.dst.1
    have adj : Step r (image M.code S) (image M.num X) (image M.code F)
        (M.num a) (M.num b) := by
      rw [ea, eb]
      exact step
    obtain ⟨e, link⟩ := step_iff.mp adj
    have new : b ∉ ys := by
      intro h
      apply fresh
      rw [← eb, ← rev]
      exact (reverse_mem b ys).mpr h
    exact ⟨b, ys ++ [b], ds ++ [e], eb, .extend w link,
      nodup_last.mpr ⟨nd, new⟩, by rw [reverse_last, eb, rev], by simp [len]⟩

/-- Every specified reverse vertex list and exact length are preserved.
The forward identity sequence need not be unique. -/
theorem path_iff {vs : List Nat} {n : Nat} :
    Path r (image M.code S) (image M.num X) (image M.code F)
      (M.num s) (M.num t) vs n ↔
    ∃ (ys : List V) (ds : List E), M.Walk S X F s t ys ds ∧ ys.Nodup ∧
      ds.Nodup ∧ M.reverseNumbers ys = vs ∧ ds.length = n := by
  constructor
  · intro p
    obtain ⟨a, ys, ds, ea, w, nd, rev, len⟩ := lift_path p
    have eq := M.vinj a t ea
    subst a
    exact ⟨ys, ds, w, nd, w.edge_simple nd, rev, len⟩
  · rintro ⟨ys, ds, w, nd, _, rev, len⟩
    rw [← rev, ← len]
    exact w.toPath nd

/-- A surviving simple path in S from s to t has edge count modulo two equal to p. -/
def Answer (A : Network V E r) (S : E → Prop) (X : V → Prop) (F : E → Prop)
    (s t : V) (p : Nat) : Prop :=
  ∃ (ys : List V) (ds : List E), A.Walk S X F s t ys ds ∧ ys.Nodup ∧ ds.length % 2 = p

theorem answer_iff {p : Nat} :
    M.Answer S X F s t p ↔
    HasParity r (image M.code S) (image M.num X) (image M.code F) (M.num s) (M.num t) p := by
  constructor
  · rintro ⟨ys, ds, w, nd, parity⟩
    exact ⟨M.reverseNumbers ys, ds.length, w.toPath nd, parity⟩
  · rintro ⟨vs, n, h, parity⟩
    obtain ⟨ys, ds, w, nd, _, _, len⟩ := path_iff.mp h
    exact ⟨ys, ds, w, nd, by rw [len, parity]⟩

/-- Two ordinary duplicate-free lists, charged by their joint length. -/
def Mixed (f : Nat) (X : V → Prop) (F : E → Prop) : Prop :=
  ∃ (vs : List V) (es : List E), vs.Nodup ∧ es.Nodup ∧
    (∀ v, v ∈ vs ↔ X v) ∧ (∀ e, e ∈ es ↔ F e) ∧ vs.length + es.length ≤ f

theorem legal_image (A : Network V E r) (h : Mixed f X F) :
    Legal r f A.input (image A.num X) (image A.code F) := by
  obtain ⟨vs, ds, _, _, vx, ef, budget⟩ := h
  constructor
  · rintro _ ⟨v, _, rfl⟩
    exact A.bound v
  · rintro _ ⟨e, _, rfl⟩
    exact ⟨e, trivial, rfl⟩
  · exact ⟨vs.length, ds.length, budget,
      slots_image A.num (slots_of_list vx (Nat.le_refl _)),
      slots_image A.code (slots_of_list ef (Nat.le_refl _))⟩

theorem legal_pull {Y : VSet} {D : Graph} (h : Legal r f M.input Y D) :
    Mixed f (fun v => Y (M.num v)) (fun e => D (M.code e)) ∧
    image M.num (fun v => Y (M.num v)) = Y ∧
    image M.code (fun e => D (M.code e)) = D := by
  obtain ⟨i, j, budget, vx, ef⟩ := h.slots
  obtain ⟨vs, nv, mv, lv⟩ := slots_list (slots_pull M.vinj vx)
  obtain ⟨ds, ne, me, le⟩ := slots_list (slots_pull M.einj ef)
  refine ⟨⟨vs, ds, nv, ne, mv, me, Nat.le_trans (Nat.add_le_add lv le) budget⟩,
    image_pull M.num Y (fun v hv => M.onto v (h.vertices v hv)), image_pull M.code D ?_⟩
  intro c hc
  obtain ⟨e, _, eq⟩ := h.identities c hc
  exact ⟨e, eq⟩

/-- The failed edge set ranges over all input edges, including omitted ones. -/
def Good (A : Network V E r) (f : Nat) (S : E → Prop) : Prop :=
  ∀ X F, Mixed f X F → ∀ s t, ¬ X s → ¬ X t → ∀ p,
    A.Answer (fun _ => True) X F s t p ↔ A.Answer S X F s t p

theorem good_iff :
    M.Good f S ↔ Certificate r f M.input (image M.code S) := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨e, _, rfl⟩
      exact ⟨e, trivial, rfl⟩
    · intro Y D legal a b ha hb p
      obtain ⟨mixed, vy, ed⟩ := legal_pull legal
      obtain ⟨x, ex⟩ := M.onto a ha.1
      obtain ⟨y, ey⟩ := M.onto b hb.1
      have hx : ¬ Y (M.num x) := by rw [ex]; exact ha.2
      have hy : ¬ Y (M.num y) := by rw [ey]; exact hb.2
      have result := h _ _ mixed x y hx hy p
      rw [answer_iff, answer_iff, vy, ed, ex, ey] at result
      exact result
  · intro h X F mixed a b ha hb p
    rw [answer_iff, answer_iff]
    exact h.preserve _ _ (M.legal_image mixed) _ _
      ((M.alive_iff X a).mpr ha) ((M.alive_iff X b).mpr hb) p

/-- Recover every subgraph certificate in the original edge type. -/
theorem certificate_pull {R : Graph} (h : Certificate r f M.input R) :
    M.Good f (fun e => R (M.code e)) ∧ image M.code (fun e => R (M.code e)) = R := by
  have same : image M.code (fun e => R (M.code e)) = R := by
    apply image_pull
    intro c hc
    obtain ⟨e, _, eq⟩ := h.sub c hc
    exact ⟨e, eq⟩
  refine ⟨good_iff.mpr ?_, same⟩
  rw [same]
  exact h

/-- No sortedness, minimality or distinctness of an output is assumed. -/
theorem list_iff (A : Network V E r) (out : List E) :
    A.Good f (fun e => e ∈ out) ↔
      Certificate r f A.input (fun c => c ∈ out.map A.code) := by
  rw [good_iff, image_list]

theorem lift_certificate {out : List Copy}
    (h : Certificate r f M.input (fun c => c ∈ out)) :
    ∃ ds : List E, ds.map M.code = out ∧ M.Good f (fun e => e ∈ ds) := by
  have inside (c : Copy) (hc : c ∈ out) : ∃ e, M.code e = c := by
    obtain ⟨e, _, eq⟩ := h.sub c hc
    exact ⟨e, eq⟩
  obtain ⟨ds, eq⟩ := list_lift M.code out inside
  refine ⟨ds, eq, (M.list_iff ds).mpr ?_⟩
  rw [eq]
  exact h

/-- Quantifying even over lists of arbitrary copy codes loses no valid
certificates. Equality here keeps both order and multiplicity. -/
theorem raw_list_iff (A : Network V E r) (out : List Copy) :
    Certificate r f A.input (fun c => c ∈ out) ↔
      ∃ ds : List E, ds.map A.code = out ∧ A.Good f (fun e => e ∈ ds) := by
  constructor
  · exact lift_certificate
  · rintro ⟨ds, rfl, good⟩
    exact (A.list_iff ds).mp good

/-- A list of at most k edges, possibly with repeats, gives a parity certificate for budget f. -/
def Fits (A : Network V E r) (f k : Nat) : Prop :=
  ∃ out : List E, A.Good f (fun e => e ∈ out) ∧ out.length ≤ k

/-- The right hand side is definitionally ParitySharp.Fits. -/
theorem fits_iff (A : Network V E r) (f k : Nat) :
    A.Fits f k ↔ ∃ R : Graph, Certificate r f A.input R ∧
      ∃ out : List Copy, (∀ c, c ∈ out ↔ R c) ∧ out.length ≤ k := by
  constructor
  · rintro ⟨ds, good, len⟩
    exact ⟨_, (A.list_iff ds).mp good, ds.map A.code, fun _ => Iff.rfl, by simpa using len⟩
  · rintro ⟨R, cert, out, mem, len⟩
    have eq : (fun c => c ∈ out) = R := funext fun c => propext (mem c)
    rw [← eq] at cert
    obtain ⟨ds, same, good⟩ := lift_certificate cert
    refine ⟨ds, good, ?_⟩
    rw [← same, List.length_map] at len
    exact len

/-- Every finite incidence structure with a vertex numbering admits the
encoding. Numbering the edges globally works even if endpoints coincide. -/
theorem encode (L R : E → V) (num : V → Nat)
    (bound : ∀ v, num v < r)
    (inj : ∀ x y, num x = num y → x = y)
    (onto : ∀ n, n < r → ∃ v, num v = n)
    (finite : ∃ k, AtMost (fun _ : E => True) k) :
    ∃ A : Network V E r, A.src = L ∧ A.dst = R ∧ A.num = num := by
  obtain ⟨k, key, small, unique⟩ := finite
  let A : Network V E r := {
    src := L
    dst := R
    num := num
    bound := bound
    vinj := inj
    onto := onto
    finite := ⟨k, key, small, unique⟩
    code := fun e => ⟨num (L e), num (R e), key e⟩
    einj := fun e c eq => unique e c trivial trivial (congrArg Copy.tag eq)
    lo := fun _ => rfl
    hi := fun _ => rfl
  }
  exact ⟨A, rfl, rfl, rfl⟩

variable {G : Graph} {cs : List Copy}

/-- Direct realization of a listed, ordered input. The edge type consists
of the copies themselves, never their positions in the list. -/
def ofListed (bounds : ∀ c, G c → c.lo < c.hi ∧ c.hi < r)
    (listed : ∀ c, c ∈ cs ↔ G c) : Network (Fin r) {c // c ∈ cs} r where
  src := fun c => ⟨c.val.lo, by
    have h := bounds c.val ((listed c.val).mp c.property)
    exact Nat.lt_trans h.1 h.2⟩
  dst := fun c => ⟨c.val.hi, (bounds c.val ((listed c.val).mp c.property)).2⟩
  num := Fin.val
  bound := Fin.isLt
  vinj := fun _ _ eq => Fin.ext eq
  onto := fun n h => ⟨⟨n, h⟩, rfl⟩
  finite := by
    obtain ⟨key, small, unique⟩ := list_slots cs
    exact ⟨cs.length, fun e => key e.val, fun e _ => small e.val e.property,
      fun x y _ _ eq => Subtype.ext (unique _ _ x.property y.property eq)⟩
  code := Subtype.val
  einj := fun _ _ eq => Subtype.ext eq
  lo := fun _ => rfl
  hi := fun _ => rfl

theorem input_ofListed (bounds : ∀ c, G c → c.lo < c.hi ∧ c.hi < r)
    (listed : ∀ c, c ∈ cs ↔ G c) :
    (ofListed bounds listed).input = G := by
  funext c
  apply propext
  constructor
  · rintro ⟨e, _, rfl⟩
    exact (listed e.val).mp e.property
  · intro h
    exact ⟨⟨c, (listed c).mpr h⟩, trivial, rfl⟩

theorem no_loops (A : Network V E r)
    (bounds : ∀ c, A.input c → c.lo < c.hi ∧ c.hi < r) (e : E) :
    A.src e ≠ A.dst e := by
  intro eq
  have h := (bounds (A.code e) ⟨e, trivial, rfl⟩).1
  rw [A.lo, A.hi, eq] at h
  exact Nat.lt_irrefl _ h

theorem multiplicity (A : Network V E r) {μ : Nat}
    (cap : ∀ x y, AtMost (fun c => A.input c ∧ Ends c x y) μ) (x y : V) :
    AtMost (fun e => A.Meets e x y) μ := by
  obtain ⟨key, small, unique⟩ := cap (A.num x) (A.num y)
  have hit (e : E) (h : A.Meets e x y) :
      A.input (A.code e) ∧ Ends (A.code e) (A.num x) (A.num y) :=
    ⟨⟨e, trivial, rfl⟩, (A.ends_iff e x y).mpr h⟩
  exact ⟨fun e => key (A.code e), fun e h => small _ (hit e h),
    fun e c he hc eq => A.einj e c (unique _ _ (hit e he) (hit c hc) eq)⟩

theorem image_empty (g : α → β) :
    image g (fun _ => False) = (fun _ => False) := by
  funext y
  simp [image]

theorem two_steps (A : Network V E r)
    (short : ∀ a b, a < r → b < r → ∃ vs n,
      Path r A.input (fun _ => False) (fun _ => False) a b vs n ∧ n ≤ 2)
    (x y : V) :
    ∃ vs ds, A.Walk (fun _ => True) (fun _ => False) (fun _ => False) x y vs ds ∧
      vs.Nodup ∧ ds.Nodup ∧ ds.length ≤ 2 := by
  obtain ⟨vs, n, p, bound⟩ := short _ _ (A.bound x) (A.bound y)
  have raw : Path r (image A.code (fun _ => True)) (image A.num (fun _ => False))
      (image A.code (fun _ => False)) (A.num x) (A.num y) vs n := by
    rw [image_empty, image_empty]
    exact p
  obtain ⟨ys, ds, w, nd, ne, _, len⟩ := path_iff.mp raw
  exact ⟨ys, ds, w, nd, ne, len.symm ▸ bound⟩

theorem nodup_of_image_list (g : α → β) {ys : List α}
    (h : (ys.map g).Nodup) : ys.Nodup := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hy => h.1 (List.mem_map.mpr ⟨y, hy, rfl⟩), ih h.2⟩

theorem full_list (A : Network V E r)
    (listed : ∀ c, c ∈ cs ↔ A.input c) (nd : cs.Nodup) :
    ∃ ds : List E, ds.map A.code = cs ∧ ds.Nodup ∧ (∀ e, e ∈ ds) ∧ ds.length = cs.length := by
  have inside (c : Copy) (hc : c ∈ cs) : ∃ e, A.code e = c := by
    obtain ⟨e, _, eq⟩ := (listed c).mp hc
    exact ⟨e, eq⟩
  obtain ⟨ds, same⟩ := list_lift A.code cs inside
  refine ⟨ds, same, nodup_of_image_list A.code (by rw [same]; exact nd), ?_, ?_⟩
  · intro e
    have h := (listed (A.code e)).mpr ⟨e, trivial, rfl⟩
    rw [← same, List.mem_map] at h
    obtain ⟨c, hc, eq⟩ := h
    exact A.einj c e eq ▸ hc
  · rw [← same, List.length_map]

theorem all_required (A : Network V E r)
    (full : ∀ R, Certificate r f A.input R → R = A.input)
    (good : A.Good f S) (e : E) : S e := by
  have eq := full _ (good_iff.mp good)
  apply (image_apply A.einj S e).mp
  rw [eq]
  exact ⟨e, trivial, rfl⟩

/-- Count distinct required identities by erasing the first charged slot.
The competing output may repeat identities arbitrarily. -/
theorem slots_lower {ys : List α} {P : α → Prop} {k : Nat}
    (nd : ys.Nodup) (inside : ∀ y, y ∈ ys → P y) (budget : AtMost P k) :
    ys.length ≤ k := by
  induction ys generalizing P k with
  | nil => exact Nat.zero_le _
  | cons a ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have ha := inside a (by simp)
    have positive : 0 < k := by
      obtain ⟨key, small, _⟩ := budget
      exact Nat.lt_of_le_of_lt (Nat.zero_le (key a)) (small a ha)
    have lower := ih rest (P := fun x => P x ∧ x ≠ a)
      (fun x hx => ⟨inside x (List.mem_cons_of_mem _ hx), fun eq => fresh (eq ▸ hx)⟩)
      (budget.erase ha)
    rw [List.length_cons]
    omega

theorem exact_size (A : Network V E r) {ds : List E}
    (nd : ds.Nodup) (all : ∀ e, e ∈ ds)
    (full : ∀ R, Certificate r f A.input R → R = A.input) (k : Nat) :
    A.Fits f k ↔ ds.length ≤ k := by
  constructor
  · rintro ⟨out, good, len⟩
    exact Nat.le_trans
      (slots_lower nd (fun e _ => A.all_required full good e) (list_slots out)) len
  · intro len
    refine ⟨ds, ?_, len⟩
    have eq : (fun e => e ∈ ds) = (fun _ => True) :=
      funext fun e => propext ⟨fun _ => trivial, fun _ => all e⟩
    rw [eq]
    exact fun _ _ _ _ _ _ _ _ => Iff.rfl

/-- Typed target of the transfer. The output bound is about all lists,
including those with repeated edge identities. -/
structure Attains (A : Network V E r) (f μ z : Nat) : Prop where
  /-- Each input edge has two distinct endpoints. -/
  loopless : ∀ e, A.src e ≠ A.dst e
  /-- At most mu identities join each unordered vertex pair, including equal endpoints. -/
  cap : ∀ x y, AtMost (fun e => A.Meets e x y) μ
  /-- Before failures every pair is joined by a simple path of at most two edges. -/
  short : ∀ x y, ∃ vs ds,
    A.Walk (fun _ => True) (fun _ => False) (fun _ => False) x y vs ds ∧
    vs.Nodup ∧ ds.Nodup ∧ ds.length ≤ 2
  /-- A list of length z contains each input edge identity exactly once. -/
  edges : ∃ ds : List E, ds.Nodup ∧ (∀ e, e ∈ ds) ∧ ds.length = z
  /-- Every parity certificate for budget f retains every edge identity. -/
  necessary : ∀ S, A.Good f S → ∀ e, S e
  /-- A certificate for budget f fits in k list entries exactly when k is at least z. -/
  threshold : ∀ k, A.Fits f k ↔ z ≤ k

/-- Supply the indicated seven fields of a single ParitySharp.Realizes
witness. No extremal-value inequality is needed as an extra hypothesis. -/
theorem transfer {μ z : Nat}
    (bounds : ∀ c, G c → c.lo < c.hi ∧ c.hi < r)
    (cap : ∀ x y, AtMost (fun c => G c ∧ Ends c x y) μ)
    (short : ∀ a b, a < r → b < r → ∃ vs n,
      Path r G (fun _ => False) (fun _ => False) a b vs n ∧ n ≤ 2)
    (nd : cs.Nodup) (listed : ∀ c, c ∈ cs ↔ G c) (len : cs.length = z)
    (full : ∀ R, Certificate r f G R → R = G) :
    ∃ A : Network (Fin r) {c // c ∈ cs} r, A.input = G ∧ A.Attains f μ z := by
  let A := ofListed bounds listed
  have eq : A.input = G := input_ofListed bounds listed
  have listA : ∀ c, c ∈ cs ↔ A.input c := by rw [eq]; exact listed
  have fullA : ∀ R, Certificate r f A.input R → R = A.input := by rw [eq]; exact full
  obtain ⟨ds, _, clean, all, same⟩ := A.full_list listA nd
  have size := same.trans len
  refine ⟨A, eq, A.no_loops (by rw [eq]; exact bounds),
    A.multiplicity (by rw [eq]; exact cap), A.two_steps (by rw [eq]; exact short),
    ⟨ds, clean, all, size⟩, fun _ h => A.all_required fullA h, ?_⟩
  intro k
  rw [A.exact_size clean all fullA k, size]

end Network
end ParityModel
end
