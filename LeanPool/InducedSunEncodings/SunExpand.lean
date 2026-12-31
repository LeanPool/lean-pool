/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunRing

/-!
# Subdividing the junction ring

Edge (b,n) goes from coordinate n to coordinate n+1 on branch b. The
vertex inner b n is the private vertex at coordinate n+1. Only coordinates
strictly between the junctions make vertices. A path of length one has
no inner vertex. The edge labels and lengths are those of SunSelection.
-/

@[expose] public section
namespace SunExpand
open SunFormula SunSelection SunRing

variable {q r : Nat}

/-- A junction or an interior vertex of a branch in the subdivided ring for F. -/
inductive Vertex (F : Formula q r) where
  /-- The ring junction at index i. -/
  | joint (i : Fin (q + r + 3))
  /-- The vertex at coordinate n plus one on branch b, strictly between its two junctions. -/
  | inner (b : Branch q r) (n : Nat) (bound : n + 1 < pathLength F b)

/-- The starting coordinate of e is strictly less than the length of its branch. -/
def Valid (F : Formula q r) (e : Edge q r) : Prop :=
  e.start < pathLength F e.branch

/-- The incidence relation is independent of the edge selection. -/
def Inc (F : Formula q r) (e : Edge q r) : Vertex F → Prop
  | .joint i =>
    (e.start = 0 ∧ segment e.branch = i) ∨
    (e.start + 1 = pathLength F e.branch ∧ step (segment e.branch) = i)
  | .inner b n _ => e = ⟨b, n⟩ ∨ e = ⟨b, n + 1⟩

/-- Exactly two distinct selected edges are incident to vertex v. -/
def AtTwo (F : Formula q r) (E : Edge q r → Prop) (v : Vertex F) : Prop :=
  ∃ e f : Edge q r, e ≠ f ∧ ∀ g, E g ∧ Inc F g v ↔ g = e ∨ g = f

/-- At every vertex the number of incident selected edges is either zero or two. -/
def ZeroTwo (F : Formula q r) (E : Edge q r → Prop) : Prop :=
  ∀ v : Vertex F, (∀ e, ¬ (E e ∧ Inc F e v)) ∨ AtTwo F E v

/-- No matched pair of edges has both members in E. -/
def AvoidPairs (F : Formula q r) (E : Edge q r → Prop) : Prop :=
  ∀ e f, Paired F e f → ¬ (E e ∧ E f)

/-- An arbitrary nonempty edge set subject to validity, local degrees and bans. -/
structure Legal (F : Formula q r) (E : Edge q r → Prop) : Prop where
  /-- Every selected edge has a starting coordinate within the edge range of its branch. -/
  valid : ∀ e, E e → Valid F e
  /-- At least one edge is selected. -/
  used : ∃ e, E e
  /-- Every vertex is incident to zero or two selected edges. -/
  localDegree : ZeroTwo F E
  /-- At least one edge of each matched pair is omitted from the selection. -/
  avoids : AvoidPairs F E

/-- Select exactly the valid edges whose branches belong to T. -/
def expand (F : Formula q r) (T : Branch q r → Prop) (e : Edge q r) : Prop :=
  Valid F e ∧ T e.branch

/-- Select a branch exactly when its edge starting at coordinate zero belongs to E. -/
def compress (E : Edge q r → Prop) (b : Branch q r) : Prop := E ⟨b, 0⟩

variable {F : Formula q r} {E : Edge q r → Prop} {T : Branch q r → Prop}

theorem first_valid (F : Formula q r) (b : Branch q r) : Valid F ⟨b, 0⟩ := by
  change 0 < 2 * degree F b + 1
  omega

theorem last_valid (F : Formula q r) (b : Branch q r) :
    Valid F ⟨b, 2 * degree F b⟩ := by
  change 2 * degree F b < 2 * degree F b + 1
  omega

theorem assigned_valid (F : Formula q r) (t : Row q r) (s : Side) :
    Valid F (assigned F t s) := by
  have h := (interior F t s).2
  unfold Valid
  omega

theorem paired_valid {e f : Edge q r} (hp : Paired F e f) : Valid F e ∧ Valid F f := by
  obtain ⟨t, s, rfl, rfl⟩ := hp
  exact ⟨assigned_valid F t s, assigned_valid F t (other s)⟩

/-! ## Each real edge has exactly two distinct endpoints -/

/-- The vertex is the endpoint of e at its starting coordinate in branch order. -/
def Origin (F : Formula q r) (e : Edge q r) : Vertex F → Prop
  | .joint i => e.start = 0 ∧ segment e.branch = i
  | .inner b n _ => e = ⟨b, n + 1⟩

/-- The vertex is the endpoint of e one coordinate past its start in branch order. -/
def Destination (F : Formula q r) (e : Edge q r) : Vertex F → Prop
  | .joint i => e.start + 1 = pathLength F e.branch ∧ step (segment e.branch) = i
  | .inner b n _ => e = ⟨b, n⟩

theorem inc_iff_ends (F : Formula q r) (e : Edge q r) (v : Vertex F) :
    Inc F e v ↔ Origin F e v ∨ Destination F e v := by
  cases v
  · exact Iff.rfl
  · exact or_comm

theorem inc_valid {e : Edge q r} {v : Vertex F} (hi : Inc F e v) : Valid F e := by
  cases v with
  | joint i =>
    rcases hi with h | h
    · have hs := h.1
      unfold Valid pathLength
      omega
    · have hs := h.1
      unfold Valid
      omega
  | inner b n hn =>
    change e = ⟨b, n⟩ ∨ e = ⟨b, n + 1⟩ at hi
    rcases hi with rfl | rfl
    · change n < pathLength F b
      omega
    · exact hn

theorem origin_unique {e : Edge q r} {x y : Vertex F}
    (hx : Origin F e x) (hy : Origin F e y) : x = y := by
  cases x with
  | joint i =>
    cases y with
    | joint j => exact congrArg Vertex.joint (hx.2.symm.trans hy.2)
    | inner b n hn =>
      change e = ⟨b, n + 1⟩ at hy
      subst e
      have h : n + 1 = 0 := hx.1
      omega
  | inner b n hn =>
    change e = ⟨b, n + 1⟩ at hx
    subst e
    cases y with
    | joint j =>
      have h : n + 1 = 0 := hy.1
      omega
    | inner c k hk =>
      change (⟨b, n + 1⟩ : Edge q r) = ⟨c, k + 1⟩ at hy
      have bc : b = c := congrArg Edge.branch hy
      have nk : n + 1 = k + 1 := congrArg Edge.start hy
      have eq : n = k := by omega
      subst c
      subst k
      rfl

theorem destination_unique {e : Edge q r} {x y : Vertex F}
    (hx : Destination F e x) (hy : Destination F e y) : x = y := by
  cases x with
  | joint i =>
    cases y with
    | joint j => exact congrArg Vertex.joint (hx.2.symm.trans hy.2)
    | inner b n hn =>
      change e = ⟨b, n⟩ at hy
      subst e
      have h : n + 1 = pathLength F b := hx.1
      omega
  | inner b n hn =>
    change e = ⟨b, n⟩ at hx
    subst e
    cases y with
    | joint j =>
      have h : n + 1 = pathLength F b := hy.1
      omega
    | inner c k hk =>
      change (⟨b, n⟩ : Edge q r) = ⟨c, k⟩ at hy
      have bc : b = c := congrArg Edge.branch hy
      have eq : n = k := congrArg Edge.start hy
      subst c
      subst k
      rfl

theorem no_loop {e : Edge q r} {x : Vertex F} (hx : Origin F e x)
    (hy : Destination F e x) : False := by
  cases x with
  | joint i =>
    exact step_ne (by omega) (segment e.branch) (hy.2.trans hx.2.symm)
  | inner b n hn =>
    change e = ⟨b, n + 1⟩ at hx
    change e = ⟨b, n⟩ at hy
    have he : n + 1 = n := congrArg Edge.start (hx.symm.trans hy)
    omega

theorem two_ends {e : Edge q r} (he : Valid F e) :
    ∃ x y : Vertex F, x ≠ y ∧ ∀ z, Inc F e z ↔ z = x ∨ z = y := by
  have src : ∃ x, Origin F e x := by
    cases e with
    | mk b n =>
      cases n with
      | zero => exact ⟨.joint (segment b), ⟨rfl, rfl⟩⟩
      | succ n => exact ⟨.inner b n he, rfl⟩
  have dst : ∃ y, Destination F e y := by
    cases e with
    | mk b n =>
      change n < pathLength F b at he
      by_cases hn : n + 1 < pathLength F b
      · exact ⟨.inner b n hn, rfl⟩
      · have eq : n + 1 = pathLength F b := by omega
        exact ⟨.joint (step (segment b)), ⟨eq, rfl⟩⟩
  obtain ⟨x, hx⟩ := src
  obtain ⟨y, hy⟩ := dst
  refine ⟨x, y, ?_, ?_⟩
  · intro h
    subst y
    exact no_loop hx hy
  intro z
  rw [inc_iff_ends]
  constructor
  · rintro (h | h)
    · exact .inl (origin_unique h hx)
    · exact .inr (destination_unique h hy)
  · rintro (rfl | rfl)
    · exact .inl hx
    · exact .inr hy

theorem incidence_bound (F : Formula q r) (e : Edge q r) (x y z : Vertex F)
    (hx : Inc F e x) (hy : Inc F e y) (ne : x ≠ y) (hz : Inc F e z) :
    z = x ∨ z = y := by
  obtain ⟨a, b, _, ends⟩ := two_ends (inc_valid hx)
  rcases (ends x).mp hx with ex | ex <;> rcases (ends y).mp hy with ey | ey
  · exact False.elim (ne (ex.trans ey.symm))
  · rw [ex, ey]
    exact (ends z).mp hz
  · rw [ex, ey]
    exact or_comm.mp ((ends z).mp hz)
  · exact False.elim (ne (ex.trans ey.symm))

theorem paired_disjoint {e f : Edge q r} (hp : Paired F e f) (v : Vertex F) :
    ¬ (Inc F e v ∧ Inc F f v) := by
  rintro ⟨he, hf⟩
  cases v with
  | joint i =>
    obtain ⟨t, s, rfl, rfl⟩ := hp
    have h := interior F t s
    rcases he with h₁ | h₂
    · have hz := h₁.1
      omega
    · have hend := h₂.1
      omega
  | inner b n hn =>
    have branch : ∀ g, Inc F g (.inner b n hn) → g.branch = b := by
      intro g h
      change g = ⟨b, n⟩ ∨ g = ⟨b, n + 1⟩ at h
      rcases h with rfl | rfl <;> rfl
    exact paired_distinct_paths F hp ((branch e he).trans (branch f hf).symm)

theorem avoids_iff (F : Formula q r) (T : Branch q r → Prop) :
    AvoidPairs F (expand F T) ↔ Avoids F T := by
  constructor
  · intro ha e f hp h
    have hv := paired_valid hp
    exact ha e f hp ⟨⟨hv.1, h.1⟩, ⟨hv.2, h.2⟩⟩
  · intro ha e f hp h
    exact ha e f hp ⟨h.1.2, h.2.2⟩

theorem compress_expand (F : Formula q r) (T : Branch q r → Prop) :
    compress (expand F T) = T := by
  funext b
  apply propext
  exact ⟨fun h => h.2, fun h => ⟨first_valid F b, h⟩⟩

/-! ## A local degree constraint forces each path to be constant -/

theorem second_edge (hd : ZeroTwo F E) {v : Vertex F} {e : Edge q r}
    (he : E e) (hi : Inc F e v) : ∃ f, E f ∧ Inc F f v ∧ f ≠ e := by
  rcases hd v with empty | ⟨x, y, ne, h⟩
  · exact False.elim (empty e ⟨he, hi⟩)
  rcases (h e).mp ⟨he, hi⟩ with ex | ey
  · have hy := (h y).mpr (.inr rfl)
    exact ⟨y, hy.1, hy.2, fun eq => ne (ex.symm.trans eq.symm)⟩
  · have hx := (h x).mpr (.inl rfl)
    exact ⟨x, hx.1, hx.2, fun eq => ne (eq.trans ey)⟩

theorem consecutive (hd : ZeroTwo F E) (b : Branch q r) (n : Nat)
    (hn : n + 1 < pathLength F b) : E ⟨b, n⟩ ↔ E ⟨b, n + 1⟩ := by
  let v : Vertex F := .inner b n hn
  constructor
  · intro h
    have hi : Inc F ⟨b, n⟩ v := Or.inl rfl
    obtain ⟨f, hf, inc, ne⟩ := second_edge hd h hi
    change f = ⟨b, n⟩ ∨ f = ⟨b, n + 1⟩ at inc
    exact (inc.resolve_left ne) ▸ hf
  · intro h
    have hi : Inc F ⟨b, n + 1⟩ v := Or.inr rfl
    obtain ⟨f, hf, inc, ne⟩ := second_edge hd h hi
    change f = ⟨b, n⟩ ∨ f = ⟨b, n + 1⟩ at inc
    exact (inc.resolve_right ne) ▸ hf

theorem whole_path (hd : ZeroTwo F E) (b : Branch q r) (n : Nat)
    (hn : n < pathLength F b) : E ⟨b, n⟩ ↔ compress E b := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (consecutive hd b n hn).symm.trans (ih (by omega))

theorem expand_compress (hv : ∀ e, E e → Valid F e) (hd : ZeroTwo F E) :
    expand F (compress E) = E := by
  funext e
  cases e with
  | mk b n =>
    apply propext
    constructor
    · intro h
      exact (whole_path hd b n h.1).mpr h.2
    · intro h
      exact ⟨hv _ h, (whole_path hd b n (hv _ h)).mp h⟩

/-! ## The selected edges at a junction project bijectively to its branches -/

theorem joint_project {e : Edge q r} {i : Fin (q + r + 3)}
    (h : expand F T e) (hi : Inc F e (.joint i)) : Incident segment T i e.branch := by
  rcases hi with h₁ | h₂
  · exact ⟨h.2, .inl h₁.2⟩
  · exact ⟨h.2, .inr h₂.2⟩

theorem joint_lift (F : Formula q r) {i : Fin (q + r + 3)} {b : Branch q r}
    (h : Incident segment T i b) :
    ∃ e, expand F T e ∧ Inc F e (.joint i) ∧ e.branch = b := by
  rcases h with ⟨hb, h | h⟩
  · exact ⟨⟨b, 0⟩, ⟨first_valid F b, hb⟩, Or.inl ⟨rfl, h⟩, rfl⟩
  · exact ⟨⟨b, 2 * degree F b⟩, ⟨last_valid F b, hb⟩, Or.inr ⟨rfl, h⟩, rfl⟩

theorem joint_injective {e f : Edge q r} {i : Fin (q + r + 3)}
    (he : Inc F e (.joint i)) (hf : Inc F f (.joint i))
    (hb : e.branch = f.branch) : e = f := by
  cases e with
  | mk b n =>
    cases f with
    | mk c k =>
      change b = c at hb
      subst c
      change (n = 0 ∧ segment b = i) ∨
        (n + 1 = pathLength F b ∧ step (segment b) = i) at he
      change (k = 0 ∧ segment b = i) ∨
        (k + 1 = pathLength F b ∧ step (segment b) = i) at hf
      have ne := step_ne (by omega) (segment b)
      have nk : n = k := by
        rcases he with h | h <;> rcases hf with g | g
        · exact h.1.trans g.1.symm
        · exact False.elim (ne (g.2.trans h.2.symm))
        · exact False.elim (ne (h.2.trans g.2.symm))
        · exact Nat.succ.inj (h.1.trans g.1.symm)
      subst k
      rfl

/-! ## Simplicity, including the possible one-edge paths -/

theorem ban_positive (F : Formula q r) (a : Ban q r) (ha : a ∈ bans q r) :
    0 < degree F (paths F a).1 ∧ 0 < degree F (paths F a).2 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp ha
  let t : Row q r := ⟨n, hn⟩
  have pos : ∀ s, 0 < degree F (owner F t s) := by
    intro s
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (slot F t s).isLt
  exact ⟨pos .left, pos .right⟩

theorem short_padding (F : Formula q r) (b : Branch q r) (h : pathLength F b = 1) :
    ∃ k, b = .padding k := by
  unfold pathLength at h
  cases b with
  | varPath x v =>
    have hm : Ban.varBoth x ∈ bans q r := by
      unfold bans
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
    have pos : 0 < degree F (.varPath x v) := by
      cases v
      · exact (ban_positive F _ hm).1
      · exact (ban_positive F _ hm).2
    omega
  | clausePath j i =>
    have hm : Ban.falseAt j i ∈ crossBans q j := by
      unfold crossBans
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    have pos : 0 < degree F (.clausePath j i) := (ban_positive F _ (cross_mem j _ hm)).1
    omega
  | padding k => exact ⟨k, rfl⟩

theorem across {e : Edge q r} {i j : Fin (q + r + 3)} (ne : i ≠ j)
    (hi : Inc F e (.joint i)) (hj : Inc F e (.joint j)) :
    pathLength F e.branch = 1 ∧
      ((segment e.branch = i ∧ step i = j) ∨ (segment e.branch = j ∧ step j = i)) := by
  rcases hi with a | b <;> rcases hj with c | d
  · exact False.elim (ne (a.2.symm.trans c.2))
  · exact ⟨d.1.symm.trans (congrArg Nat.succ a.1),
      .inl ⟨a.2, (congrArg step a.2).symm.trans d.2⟩⟩
  · exact ⟨b.1.symm.trans (congrArg Nat.succ c.1),
      .inr ⟨c.2, (congrArg step c.2).symm.trans b.2⟩⟩
  · exact False.elim (ne (b.2.symm.trans d.2))

theorem joint_pair_unique {e f : Edge q r} {i j : Fin (q + r + 3)} (ne : i ≠ j)
    (ei : Inc F e (.joint i)) (ej : Inc F e (.joint j))
    (fi : Inc F f (.joint i)) (fj : Inc F f (.joint j)) : e = f := by
  obtain ⟨le, de⟩ := across ne ei ej
  obtain ⟨lf, df⟩ := across ne fi fj
  have oneWay : step i = j → step j = i → False := by
    intro hi hj
    have si := step_cases i
    have sj := step_cases j
    have vi := congrArg Fin.val hi
    have vj := congrArg Fin.val hj
    omega
  have same : segment e.branch = segment f.branch := by
    rcases de with a | b <;> rcases df with c | d
    · exact a.1.trans c.1.symm
    · exact False.elim (oneWay a.2 d.2)
    · exact False.elim (oneWay c.2 b.2)
    · exact b.1.trans d.1.symm
  obtain ⟨k, hk⟩ := short_padding F _ le
  obtain ⟨l, hl⟩ := short_padding F _ lf
  rw [hk, hl] at same
  have hv := congrArg Fin.val same
  change q + r + k.val = q + r + l.val at hv
  have kl : k = l := Fin.ext (by omega)
  apply joint_injective ei fi
  rw [hk, hl, kl]

theorem inner_coordinate {e : Edge q r} {b : Branch q r} {n : Nat}
    {hn : n + 1 < pathLength F b} (hi : Inc F e (.inner b n hn)) :
    e.branch = b ∧ (e.start = n ∨ e.start = n + 1) := by
  change e = ⟨b, n⟩ ∨ e = ⟨b, n + 1⟩ at hi
  rcases hi with rfl | rfl
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr rfl⟩

theorem edge_unique {e f : Edge q r} {x y : Vertex F} (ne : x ≠ y)
    (ex : Inc F e x) (ey : Inc F e y) (fx : Inc F f x) (fy : Inc F f y) : e = f := by
  cases x with
  | joint i =>
    cases y with
    | joint j =>
      have ij : i ≠ j := fun h => ne (congrArg Vertex.joint h)
      exact joint_pair_unique ij ex ey fx fy
    | inner b n hn =>
      exact joint_injective ex fx ((inner_coordinate ey).1.trans (inner_coordinate fy).1.symm)
  | inner b n hn =>
    have eb := inner_coordinate ex
    have fb := inner_coordinate fx
    have same : e.branch = f.branch := eb.1.trans fb.1.symm
    cases y with
    | joint j => exact joint_injective ey fy same
    | inner c k hk =>
      have bc : b = c := eb.1.symm.trans (inner_coordinate ey).1
      subst c
      have nk : n ≠ k := by
        intro h
        subst k
        exact ne rfl
      have e₁ := eb.2
      have f₁ := fb.2
      have e₂ := (inner_coordinate ey).2
      have f₂ := (inner_coordinate fy).2
      have coord : e.start = f.start := by omega
      calc
        e = (⟨f.branch, e.start⟩ : Edge q r) := congrArg (fun p => Edge.mk p e.start) same
        _ = f := congrArg (fun n => Edge.mk f.branch n) coord

theorem contracted_noLeaves (hd : ZeroTwo F (expand F T)) : NoLeaves segment T := by
  intro i b hb
  obtain ⟨e, he, hi, eb⟩ := joint_lift F hb
  obtain ⟨f, hf, hj, ne⟩ := second_edge hd he hi
  exact ⟨f.branch, joint_project hf hj,
    fun h => ne (joint_injective hj hi (h.trans eb.symm))⟩

theorem contract (h : Legal F E) :
    expand F (compress E) = E ∧ Avoids F (compress E) ∧ Full segment (compress E) := by
  have eq := expand_compress h.valid h.localDegree
  have ha : AvoidPairs F (expand F (compress E)) := by
    rw [eq]
    exact h.avoids
  have hd : ZeroTwo F (expand F (compress E)) := by
    rw [eq]
    exact h.localDegree
  have avoid := (avoids_iff F _).mp ha
  obtain ⟨e, he⟩ := h.used
  have hex : expand F (compress E) e := by
    rw [eq]
    exact he
  exact ⟨eq, avoid, full_of_noLeaves (exclusive_of_avoids avoid)
    ⟨e.branch, hex.2⟩ (contracted_noLeaves hd)⟩

/-! ## Degrees in the reverse construction -/

theorem two_at_joint (F : Formula q r) (hx : Exclusive segment T)
    (hf : Full segment T) (i : Fin (q + r + 3)) :
    AtTwo F (expand F T) (.joint i) := by
  obtain ⟨j, hj⟩ := preceding i
  obtain ⟨b, hb, eb⟩ := hf i
  obtain ⟨c, hc, ec⟩ := hf j
  have ib : Incident segment T i b := ⟨hb, .inl eb⟩
  have ic : Incident segment T i c := ⟨hc, .inr ((congrArg step ec).trans hj)⟩
  obtain ⟨e, he, ie, pe⟩ := joint_lift F ib
  obtain ⟨f, hh, incf, pf⟩ := joint_lift F ic
  have ne : e ≠ f := by
    intro heq
    have bc : b = c := pe.symm.trans ((congrArg Edge.branch heq).trans pf)
    have ij : i = j := eb.symm.trans ((congrArg segment bc).trans ec)
    exact step_ne (by omega) j (hj.trans ij)
  refine ⟨e, f, ne, ?_⟩
  intro g
  constructor
  · rintro ⟨hg, ig⟩
    have proj := joint_project hg ig
    rcases proj.2 with out | back
    · have gb := hx _ b proj.1 hb (out.trans eb.symm)
      exact .inl (joint_injective ig ie (gb.trans pe.symm))
    · have gc := hx _ c proj.1 hc ((step_inj (back.trans hj.symm)).trans ec.symm)
      exact .inr (joint_injective ig incf (gc.trans pf.symm))
  · rintro (rfl | rfl)
    · exact ⟨he, ie⟩
    · exact ⟨hh, incf⟩

theorem degree_expand (F : Formula q r) (hx : Exclusive segment T)
    (hf : Full segment T) : ZeroTwo F (expand F T) := by
  intro v
  cases v with
  | joint i => exact .inr (two_at_joint F hx hf i)
  | inner b n hn =>
    by_cases hb : T b
    · right
      have ne : (⟨b, n⟩ : Edge q r) ≠ ⟨b, n + 1⟩ := by
        intro he
        have eq : n = n + 1 := congrArg Edge.start he
        omega
      refine ⟨⟨b, n⟩, ⟨b, n + 1⟩, ne, ?_⟩
      intro g
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · have hv : Valid F ⟨b, n⟩ := by
            change n < pathLength F b
            omega
          exact ⟨⟨hv, hb⟩, Or.inl rfl⟩
        · exact ⟨⟨hn, hb⟩, Or.inr rfl⟩
    · left
      intro g h
      have inc : g = ⟨b, n⟩ ∨ g = ⟨b, n + 1⟩ := h.2
      rcases inc with rfl | rfl
      · exact hb h.1.2
      · exact hb h.1.2

theorem legal_expand (ha : Avoids F T) (hf : Full segment T) : Legal F (expand F T) := by
  obtain ⟨b, hb, _⟩ := hf ⟨0, by omega⟩
  exact ⟨fun _ he => he.1, ⟨⟨b, 0⟩, ⟨first_valid F b, hb⟩⟩,
    degree_expand F (exclusive_of_avoids ha) hf, (avoids_iff F T).mpr ha⟩

theorem legal_iff (F : Formula q r) (E : Edge q r → Prop) :
    Legal F E ↔ expand F (compress E) = E ∧ Avoids F (compress E) ∧
      Full segment (compress E) := by
  constructor
  · exact contract
  · rintro ⟨eq, ha, hf⟩
    exact Eq.mp (congrArg (Legal F) eq) (legal_expand ha hf)

/-! ## Connectivity on the used vertex set -/

/-- Membership in P passes from either endpoint of each selected edge to the other. -/
def Closed (F : Formula q r) (E : Edge q r → Prop) (P : Vertex F → Prop) : Prop :=
  ∀ e x y, E e → Inc F e x → Inc F e y → P x → P y

/-- Every set closed under selected edges contains either all or none of their endpoints. -/
def Connected (F : Formula q r) (E : Edge q r → Prop) : Prop :=
  ∀ P, Closed F E P → ∀ e f x y, E e → E f → Inc F e x → Inc F f y → P x → P y

theorem along_edge {P : Vertex F → Prop} (hc : Closed F E P)
    {e : Edge q r} {x y : Vertex F} (he : E e) (hx : Inc F e x) (hy : Inc F e y) :
    P x ↔ P y :=
  ⟨hc e x y he hx hy, hc e y x he hy hx⟩

theorem along_path {P : Vertex F → Prop} (hc : Closed F (expand F T) P)
    {b : Branch q r} (hb : T b) : ∀ n : Nat, n < pathLength F b →
    ∀ v : Vertex F, Inc F ⟨b, n⟩ v → (P v ↔ P (.joint (segment b))) := by
  intro n
  induction n with
  | zero =>
    intro hn v hv
    have h₀ : Inc F ⟨b, 0⟩ (.joint (segment b)) := Or.inl ⟨rfl, rfl⟩
    exact along_edge hc (e := ⟨b, 0⟩) ⟨hn, hb⟩ hv h₀
  | succ n ih =>
    intro hn v hv
    let w : Vertex F := .inner b n hn
    have hw : Inc F ⟨b, n + 1⟩ w := Or.inr rfl
    have hw' : Inc F ⟨b, n⟩ w := Or.inl rfl
    have edge := along_edge hc (e := ⟨b, n + 1⟩) ⟨hn, hb⟩ hv hw
    exact edge.trans (ih (by omega) w hw')

theorem to_joint {P : Vertex F → Prop} (hc : Closed F (expand F T) P)
    {e : Edge q r} {v : Vertex F} (he : expand F T e) (hv : Inc F e v) :
    P v ↔ P (.joint (segment e.branch)) :=
  along_path hc he.2 e.start he.1 v hv

theorem connected_expand (F : Formula q r) (hf : Full segment T) :
    Connected F (expand F T) := by
  intro P hc e f x y he hh hx hy px
  have eq : ∀ i, P (.joint i) ↔ P (.joint (step i)) := by
    intro i
    obtain ⟨b, hb, eb⟩ := hf i
    subst i
    have hi : Inc F ⟨b, 2 * degree F b⟩ (.joint (step (segment b))) :=
      Or.inr ⟨rfl, rfl⟩
    exact (along_path hc hb _ (last_valid F b) _ hi).symm
  have p₀ := (to_joint hc he hx).mp px
  exact (to_joint hc hh hy).mpr
    (propagate (fun i => P (.joint i)) eq p₀ (segment f.branch))

theorem Legal.connected (h : Legal F E) : Connected F E := by
  obtain ⟨eq, _, hf⟩ := contract h
  exact Eq.mp (congrArg (Connected F) eq) (connected_expand F hf)

/-! ## Exact correspondence on unordered edge sets -/

/-- Expand the branches of the assignment, its canonical clause picks and all padding segments. -/
def modelEdges (F : Formula q r) (a : Assignment q) : Edge q r → Prop :=
  expand F (selected a (canonical F a))

theorem model_legal (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    Legal F (modelEdges F a) := by
  obtain ⟨e, h⟩ := model_circuit F a hs
  exact legal_expand ((selected_iff F a _).mpr ⟨hs, rfl⟩) h.full

theorem edge_set_iff_model (F : Formula q r) (E : Edge q r → Prop) :
    Legal F E ↔ ∃ a, Satisfies F a ∧ E = modelEdges F a ∧
      ∀ a', E = modelEdges F a' → a' = a := by
  constructor
  · intro h
    obtain ⟨eq, ha, hf⟩ := contract h
    obtain ⟨a, hs, sel, unique⟩ := (selection_iff F (compress E)).mp
      ⟨(covers_iff_full _).mpr hf, ha⟩
    refine ⟨a, hs, eq.symm.trans (congrArg (expand F) sel), ?_⟩
    intro a' eq'
    apply unique
    rw [eq', modelEdges, compress_expand]
  · rintro ⟨a, hs, rfl, _⟩
    exact model_legal F a hs

theorem connected_cycle_iff_model (F : Formula q r) (E : Edge q r → Prop) :
    (Legal F E ∧ Connected F E) ↔ ∃ a, Satisfies F a ∧ E = modelEdges F a := by
  constructor
  · intro h
    obtain ⟨a, hs, eq, _⟩ := (edge_set_iff_model F E).mp h.1
    exact ⟨a, hs, eq⟩
  · rintro ⟨a, hs, rfl⟩
    have h := model_legal F a hs
    exact ⟨h, h.connected⟩

end SunExpand
end
