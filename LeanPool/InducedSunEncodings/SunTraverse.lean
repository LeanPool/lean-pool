/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunExpand
public import LeanPool.InducedSunEncodings.SunCycle

/-!
# Traversing the selected paths in junction order

For each segment the local coordinates run from zero to its length minus
one. A position records the edge starting there and its origin. The final
edge of each block ends at the next junction, including the wrap to zero.
-/

@[expose] public section
namespace SunTraverse

/-! ## A computable numbering of variable-length blocks -/

variable {m : Nat}

/-- The sum of the widths at all block indices strictly below the given natural number. -/
def offset (w : Fin m → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => offset w k + (if h : k < m then w ⟨k, h⟩ else 0)

/-- The sum of the widths of all blocks. -/
def total (w : Fin m → Nat) : Nat := offset w m

theorem offset_succ (w : Fin m → Nat) (i : Fin m) :
    offset w (i.val + 1) = offset w i.val + w i := by
  rw [offset, dite_eq_left i.isLt]

theorem offset_mono (w : Fin m → Nat) {a b : Nat} (h : a ≤ b) :
    offset w a ≤ offset w b := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    exact Nat.le_of_eq (congrArg (offset w) e)
  | succ b ih =>
    by_cases e : a = b + 1
    · exact Nat.le_of_eq (congrArg (offset w) e)
    have prev := ih (by omega)
    rw [offset]
    exact Nat.le_trans prev (Nat.le_add_right _ _)

theorem offset_before (w : Fin m → Nat) (i j : Fin m) (h : i.val < j.val) :
    offset w i.val + w i ≤ offset w j.val := by
  rw [← offset_succ w i]
  exact offset_mono w h

theorem offset_bound (w : Fin m → Nat) (i : Fin m) :
    offset w i.val + w i ≤ total w := by
  rw [← offset_succ w i]
  exact offset_mono w i.isLt

theorem total_ge (w : Fin m → Nat) (hp : ∀ i, 0 < w i) : m ≤ total w := by
  have aux : ∀ k, k ≤ m → k ≤ offset w k := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro hk
      have small := ih (by omega)
      have pos := hp ⟨k, hk⟩
      rw [offset, dite_eq_left (show k < m from hk)]
      omega
  exact aux m (Nat.le_refl m)

/-- Search the first k blocks backwards. The input bound rules out failure. -/
def locate (w : Fin m → Nat) (n : Nat) :
    (k : Nat) → k ≤ m → n < offset w k → Fin m
  | 0, _, hn => False.elim (Nat.not_lt_zero n hn)
  | k + 1, hk, _ =>
    if low : n < offset w k then locate w n k (by omega) low else ⟨k, hk⟩

theorem locate_spec (w : Fin m → Nat) (n : Nat) :
    ∀ k (hk : k ≤ m) (hn : n < offset w k),
      offset w (locate w n k hk hn).val ≤ n ∧
      n < offset w (locate w n k hk hn).val + w (locate w n k hk hn) := by
  intro k
  induction k with
  | zero =>
    intro hk hn
    exact False.elim (Nat.not_lt_zero n hn)
  | succ k ih =>
    intro hk hn
    rw [locate]
    by_cases low : n < offset w k
    · rw [dite_eq_left low]
      exact ih (by omega) low
    · rw [dite_eq_right low]
      change offset w k ≤ n ∧ n < offset w k + w ⟨k, hk⟩
      rw [offset, dite_eq_left (show k < m from hk)] at hn
      exact ⟨by omega, hn⟩

/-- The block whose interval of global positions contains t. -/
def block (w : Fin m → Nat) (t : Fin (total w)) : Fin m :=
  locate w t.val m (Nat.le_refl m) t.isLt

/-- The zero-based position of t within its block. -/
def coord (w : Fin m → Nat) (t : Fin (total w)) : Nat :=
  t.val - offset w (block w t).val

theorem decode_spec (w : Fin m → Nat) (t : Fin (total w)) :
    t.val = offset w (block w t).val + coord w t ∧ coord w t < w (block w t) := by
  have h : offset w (block w t).val ≤ t.val ∧
      t.val < offset w (block w t).val + w (block w t) :=
    locate_spec w t.val m (Nat.le_refl m) t.isLt
  unfold coord
  omega

theorem decode_at (w : Fin m → Nat) (t : Fin (total w)) (i : Fin m) (n : Nat)
    (ht : t.val = offset w i.val + n) (hn : n < w i) :
    block w t = i ∧ coord w t = n := by
  have hs := decode_spec w t
  have left : ¬ (block w t).val < i.val := by
    intro h
    have stop := offset_before w (block w t) i h
    omega
  have right : ¬ i.val < (block w t).val := by
    intro h
    have stop := offset_before w i (block w t) h
    omega
  have hi : block w t = i := Fin.ext (by omega)
  rw [hi] at hs
  exact ⟨hi, by omega⟩

/-- The global position corresponding to the local coordinate n in block i. -/
def encode (w : Fin m → Nat) (i : Fin m) (n : Nat) (hn : n < w i) : Fin (total w) :=
  ⟨offset w i.val + n, by
    have bound := offset_bound w i
    omega⟩

theorem decode_encode (w : Fin m → Nat) (i : Fin m) (n : Nat) (hn : n < w i) :
    block w (encode w i n hn) = i ∧ coord w (encode w i n hn) = n :=
  decode_at w (encode w i n hn) i n rfl hn

theorem next_inside (w : Fin m → Nat) (t : Fin (total w))
    (h : coord w t + 1 < w (block w t)) :
    block w (SunCycle.step t) = block w t ∧
      coord w (SunCycle.step t) = coord w t + 1 := by
  have dec := (decode_spec w t).1
  have bound := offset_bound w (block w t)
  have next := SunCycle.step_cases t
  exact decode_at w (SunCycle.step t) (block w t) (coord w t + 1) (by omega) h

theorem next_block (w : Fin m → Nat) (hp : ∀ i, 0 < w i) (t : Fin (total w))
    (h : coord w t + 1 = w (block w t)) :
    block w (SunCycle.step t) = SunRing.step (block w t) ∧
      coord w (SunCycle.step t) = 0 := by
  have dec := (decode_spec w t).1
  have finish : t.val + 1 = offset w ((block w t).val + 1) := by
    rw [offset_succ w (block w t)]
    omega
  have next := SunCycle.step_cases t
  refine decode_at w (SunCycle.step t) (SunRing.step (block w t)) 0 ?_
    (hp (SunRing.step (block w t)))
  rcases SunRing.step_cases (block w t) with ⟨_, hs⟩ | ⟨last, hs⟩
  · have bound := offset_bound w (SunRing.step (block w t))
    have pos := hp (SunRing.step (block w t))
    rw [hs] at bound ⊢
    omega
  · have final : t.val + 1 = total w := by
      change t.val + 1 = offset w m
      rw [finish, last]
    rw [hs]
    change (SunCycle.step t).val = 0
    omega

/-! ## The actual edge and vertex at each position -/

open SunFormula SunSelection SunRing SunExpand

variable {q r : Nat}
/-- A sequence of q plus r plus three branches, with no segment or compatibility constraint. -/
abbrev Order (q r : Nat) := Fin (q + r + 3) → Branch q r

/-- The path length of the branch at position i in the order p. -/
def width (F : Formula q r) (p : Order q r) (i : Fin (q + r + 3)) : Nat :=
  pathLength F (p i)

theorem width_pos (F : Formula q r) (p : Order q r) (i : Fin (q + r + 3)) :
    0 < width F p i := by
  change 0 < 2 * degree F (p i) + 1
  omega

/-- The global positions obtained by concatenating the branch paths in order p. -/
abbrev Index (F : Formula q r) (p : Order q r) := Fin (total (width F p))

/-- The edge at t, labeled by the branch of its block and its local coordinate. -/
def edge (F : Formula q r) (p : Order q r) (t : Index F p) : Edge q r :=
  ⟨p (block (width F p) t), coord (width F p) t⟩

theorem edge_valid (F : Formula q r) (p : Order q r) (t : Index F p) :
    Valid F (edge F p t) :=
  (decode_spec (width F p) t).2

/-- The starting vertex of a valid edge in the direction of increasing branch coordinates. -/
def source (F : Formula q r) : (a : Edge q r) → Valid F a → Vertex F
  | ⟨b, 0⟩, _ => .joint (segment b)
  | ⟨b, n + 1⟩, hn => .inner b n hn

theorem source_spec (F : Formula q r) (a : Edge q r) (h : Valid F a) :
    Origin F a (source F a h) := by
  cases a with
  | mk b n =>
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n => exact rfl

/-- The starting vertex of the edge at global position t. -/
def point (F : Formula q r) (p : Order q r) (t : Index F p) : Vertex F :=
  source F (edge F p t) (edge_valid F p t)

theorem origin (F : Formula q r) (p : Order q r) (t : Index F p) :
    Origin F (edge F p t) (point F p t) :=
  source_spec F (edge F p t) (edge_valid F p t)

variable {F : Formula q r} {p : Order q r} {T : Branch q r → Prop}

theorem edge_eq {a b : Edge q r} (hb : a.branch = b.branch) (hn : a.start = b.start) :
    a = b := by
  calc
    a = (⟨b.branch, a.start⟩ : Edge q r) := congrArg (fun x => Edge.mk x a.start) hb
    _ = b := congrArg (fun n => Edge.mk b.branch n) hn

theorem edge_injective (F : Formula q r) (h : Circuit segment T p)
    (t u : Index F p) (he : edge F p t = edge F p u) : t = u := by
  have eq : block (width F p) t = block (width F p) u :=
    h.simple _ _ (congrArg Edge.branch he)
  have ec : coord (width F p) t = coord (width F p) u := congrArg Edge.start he
  have ht := (decode_spec (width F p) t).1
  have hu := (decode_spec (width F p) u).1
  rw [eq, ec] at ht
  exact Fin.ext (ht.trans hu.symm)

theorem edge_mem (F : Formula q r) (h : Circuit segment T p) (t : Index F p) :
    expand F T (edge F p t) :=
  ⟨edge_valid F p t, (h.support _).mpr ⟨block (width F p) t, rfl⟩⟩

theorem edge_support (F : Formula q r) (h : Circuit segment T p) (a : Edge q r) :
    expand F T a ↔ ∃ t, edge F p t = a := by
  constructor
  · intro ha
    obtain ⟨i, hi⟩ := (h.support _).mp ha.2
    have hn : a.start < width F p i := by
      rw [width, hi]
      exact ha.1
    obtain ⟨bi, ci⟩ := decode_encode (width F p) i a.start hn
    exact ⟨encode (width F p) i a.start hn, edge_eq ((congrArg p bi).trans hi) ci⟩
  · rintro ⟨t, rfl⟩
    exact edge_mem F h t

theorem selected_origin_unique {a b : Edge q r} {v : Vertex F} (hx : Exclusive segment T)
    (ha : expand F T a) (hb : expand F T b) (oa : Origin F a v) (ob : Origin F b v) :
    a = b := by
  cases v with
  | joint i =>
    have eq := hx _ _ ha.2 hb.2 (oa.2.trans ob.2.symm)
    exact edge_eq eq (oa.1.trans ob.1.symm)
  | inner c n hn =>
    change a = ⟨c, n + 1⟩ at oa
    change b = ⟨c, n + 1⟩ at ob
    exact oa.trans ob.symm

theorem point_injective (F : Formula q r) (h : Circuit segment T p)
    (t u : Index F p) (he : point F p t = point F p u) : t = u := by
  have oa := origin F p t
  rw [he] at oa
  exact edge_injective F h t u (selected_origin_unique h.exclusive
    (edge_mem F h t) (edge_mem F h u) oa (origin F p u))

/-! ## End-to-start incidence within blocks and across their boundaries -/

theorem inner_join {a b : Edge q r} {v : Vertex F} (o : Origin F b v)
    (hb : b.branch = a.branch) (hn : b.start = a.start + 1) : Destination F a v := by
  cases v with
  | joint i =>
    have hz := o.1
    omega
  | inner c n h =>
    change b = ⟨c, n + 1⟩ at o
    have bc : b.branch = c := congrArg Edge.branch o
    have bn : b.start = n + 1 := congrArg Edge.start o
    change a = ⟨c, n⟩
    exact edge_eq (hb.symm.trans bc) (show a.start = n by omega)

theorem joint_join {a b : Edge q r} {v : Vertex F} (o : Origin F b v)
    (last : a.start + 1 = pathLength F a.branch) (first : b.start = 0)
    (stepEq : segment b.branch = SunRing.step (segment a.branch)) :
    Destination F a v := by
  cases v with
  | joint i => exact ⟨last, stepEq.symm.trans o.2⟩
  | inner c n h =>
    change b = ⟨c, n + 1⟩ at o
    have bn : b.start = n + 1 := congrArg Edge.start o
    omega

theorem destination (F : Formula q r) (h : Circuit segment T p) (t : Index F p) :
    Destination F (edge F p t) (point F p (SunCycle.step t)) := by
  let w := width F p
  have valid : coord w t < w (block w t) := (decode_spec w t).2
  have o := origin F p (SunCycle.step t)
  by_cases inside : coord w t + 1 < w (block w t)
  · obtain ⟨bi, ci⟩ := next_inside w t inside
    exact inner_join (a := edge F p t) o (congrArg p bi) ci
  · have last : coord w t + 1 = w (block w t) := by omega
    obtain ⟨bi, ci⟩ := next_block w (width_pos F p) t last
    refine joint_join (a := edge F p t) o last ci ?_
    change segment (p (block w (SunCycle.step t))) = SunRing.step (segment (p (block w t)))
    rw [h.place, h.place, bi]

theorem point_support (F : Formula q r) (h : Circuit segment T p) (v : Vertex F) :
    (∃ a, expand F T a ∧ Inc F a v) ↔ ∃ t, point F p t = v := by
  constructor
  · rintro ⟨a, ha, hv⟩
    obtain ⟨t, rfl⟩ := (edge_support F h a).mp ha
    rcases (inc_iff_ends F _ _).mp hv with ho | hd
    · exact ⟨t, origin_unique (origin F p t) ho⟩
    · exact ⟨SunCycle.step t, destination_unique (destination F h t) hd⟩
  · rintro ⟨t, rfl⟩
    exact ⟨edge F p t, edge_mem F h t, (inc_iff_ends F _ _).mpr (.inl (origin F p t))⟩

theorem compatible (h : Circuit segment T p) (ha : Avoids F T) :
    SunCycle.Compatible (Inc F) (Paired F) (point F p) (edge F p) := by
  refine ⟨Nat.le_trans h.size (total_ge _ (width_pos F p)), point_injective F h, ?_, ?_⟩
  · intro t
    exact ⟨(inc_iff_ends F _ _).mpr (.inl (origin F p t)),
      (inc_iff_ends F _ _).mpr (.inr (destination F h t))⟩
  · intro t u _ hp
    exact ha _ _ hp ⟨(edge_mem F h t).2, (edge_mem F h u).2⟩

theorem first_point (F : Formula q r) (h : Circuit segment T p)
    (t : Index F p) (hz : t.val = 0) : point F p t = .joint ⟨0, by omega⟩ := by
  let i : Fin (q + r + 3) := ⟨0, by omega⟩
  obtain ⟨bi, ci⟩ := decode_at (width F p) t i 0 hz (width_pos F p i)
  have h₀ : Origin F (edge F p t) (.joint i) :=
    ⟨ci, (h.place (block (width F p) t)).trans bi⟩
  exact origin_unique (origin F p t) h₀

theorem last_returns (F : Formula q r) (h : Circuit segment T p)
    (t : Index F p) (ht : t.val + 1 = total (width F p)) :
    Destination F (edge F p t) (.joint ⟨0, by omega⟩) := by
  have hs := SunCycle.step_cases t
  have hz : (SunCycle.step t).val = 0 := by omega
  rw [← first_point F h (SunCycle.step t) hz]
  exact destination F h t

/-! ## Ordered lists and exact supports -/

/-- The edge labels in the order of the global traversal positions. -/
def edgeList (F : Formula q r) (p : Order q r) : List (Edge q r) :=
  (List.finRange (total (width F p))).map (edge F p)

/-- The starting vertices of the edges in the order of the global traversal positions. -/
def vertexList (F : Formula q r) (p : Order q r) : List (Vertex F) :=
  (List.finRange (total (width F p))).map (point F p)

theorem map_nodup {A B : Type} (f : A → B) (inj : ∀ x y, f x = f y → x = y)
    (L : List A) (nd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih tail⟩
    intro bad
    obtain ⟨y, hy, he⟩ := List.mem_map.mp bad
    exact fresh ((inj y x he) ▸ hy)

theorem lists_nodup (F : Formula q r) (h : Circuit segment T p) :
    (edgeList F p).Nodup ∧ (vertexList F p).Nodup :=
  ⟨map_nodup (edge F p) (edge_injective F h) _ (List.nodup_finRange _),
    map_nodup (point F p) (point_injective F h) _ (List.nodup_finRange _)⟩

theorem lists_length (F : Formula q r) (p : Order q r) :
    (edgeList F p).length = total (width F p) ∧
    (vertexList F p).length = total (width F p) := by
  constructor
  · rw [edgeList, List.length_map, List.length_finRange]
  · rw [vertexList, List.length_map, List.length_finRange]

theorem mem_edgeList (F : Formula q r) (h : Circuit segment T p) (a : Edge q r) :
    a ∈ edgeList F p ↔ expand F T a := by
  rw [edge_support F h a, edgeList]
  constructor
  · intro hm
    obtain ⟨t, _, eq⟩ := List.mem_map.mp hm
    exact ⟨t, eq⟩
  · rintro ⟨t, eq⟩
    exact List.mem_map.mpr ⟨t, List.mem_finRange t, eq⟩

theorem mem_vertexList (F : Formula q r) (h : Circuit segment T p) (v : Vertex F) :
    v ∈ vertexList F p ↔ ∃ a, expand F T a ∧ Inc F a v := by
  rw [point_support F h v, vertexList]
  constructor
  · intro hm
    obtain ⟨t, _, eq⟩ := List.mem_map.mp hm
    exact ⟨t, eq⟩
  · rintro ⟨t, eq⟩
    exact List.mem_map.mpr ⟨t, List.mem_finRange t, eq⟩

/-- Some compatible cycle has label set E and visits exactly the vertices incident to E. -/
def Enumerated (F : Formula q r) (E : Edge q r → Prop) : Prop :=
  ∃ (k : Nat) (x : Fin k → Vertex F) (a : Fin k → Edge q r),
    SunCycle.Compatible (Inc F) (Paired F) x a ∧
    (∀ e, E e ↔ ∃ t, a t = e) ∧
    (∀ v, (∃ e, E e ∧ Inc F e v) ↔ ∃ t, x t = v)

theorem traverse_selection (hc : Covers T) (ha : Avoids F T) :
    Enumerated F (expand F T) := by
  obtain ⟨p, h⟩ := circuit_of_full (by omega) (exclusive_of_avoids ha)
    ((covers_iff_full T).mp hc)
  exact ⟨total (width F p), point F p, edge F p, compatible h ha,
    edge_support F h, point_support F h⟩

theorem traverse_legal {E : Edge q r → Prop} (h : Legal F E) : Enumerated F E := by
  obtain ⟨eq, ha, hf⟩ := contract h
  exact Eq.mp (congrArg (Enumerated F) eq)
    (traverse_selection ((covers_iff_full _).mpr hf) ha)

/-! ## A concrete order computed directly from an assignment and its picks -/

/-- The branch at segment i chosen by the assignment, the clause picks or the fixed padding. -/
def orderOf (a : Assignment q) (s : Picks r) (i : Fin (q + r + 3)) : Branch q r :=
  if hx : i.val < q then
    .varPath ⟨i.val, hx⟩ (a ⟨i.val, hx⟩)
  else if hj : i.val < q + r then
    let j : Fin r := ⟨i.val - q, by omega⟩
    .clausePath j (s j)
  else
    .padding ⟨i.val - (q + r), by omega⟩

theorem order_spec (a : Assignment q) (s : Picks r) (i : Fin (q + r + 3)) :
    segment (orderOf a s i) = i ∧ selected a s (orderOf a s i) := by
  unfold orderOf
  split
  · exact ⟨Fin.ext rfl, rfl⟩
  · split
    · refine ⟨Fin.ext ?_, rfl⟩
      change q + (i.val - q) = i.val
      omega
    · refine ⟨Fin.ext ?_, True.intro⟩
      change q + r + (i.val - (q + r)) = i.val
      omega

theorem order_circuit (a : Assignment q) (s : Picks r) (ha : Avoids F (selected a s)) :
    Circuit segment (selected a s) (orderOf a s) := by
  have hx := exclusive_of_avoids ha
  have hf : Full segment (selected a s) :=
    fun i => ⟨orderOf a s i, (order_spec a s i).2, (order_spec a s i).1⟩
  obtain ⟨e, h⟩ := circuit_of_full (by omega) hx hf
  have eq : e = orderOf a s := by
    funext i
    exact hx (e i) (orderOf a s i) ((h.support _).mpr ⟨i, rfl⟩)
      (order_spec a s i).2 ((h.place i).trans (order_spec a s i).1.symm)
  exact Eq.mp (congrArg (Circuit segment (selected a s)) eq) h

/-- The branch order obtained from assignment a and its canonical clause picks for F. -/
def modelOrder (F : Formula q r) (a : Assignment q) : Order q r :=
  orderOf a (canonical F a)

theorem model_compatible (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    SunCycle.Compatible (Inc F) (Paired F)
      (point F (modelOrder F a)) (edge F (modelOrder F a)) := by
  have ha := (selected_iff F a (canonical F a)).mpr ⟨hs, rfl⟩
  exact compatible (order_circuit a _ ha) ha

theorem traverse_model (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    Enumerated F (modelEdges F a) := by
  have ha := (selected_iff F a (canonical F a)).mpr ⟨hs, rfl⟩
  have h : Circuit segment (selected a (canonical F a)) (modelOrder F a) :=
    order_circuit a _ ha
  exact ⟨total (width F (modelOrder F a)), point F (modelOrder F a), edge F (modelOrder F a),
    model_compatible F a hs, edge_support F h, point_support F h⟩

end SunTraverse
end
