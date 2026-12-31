/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityObstruction

/-!
# Both simple-path parities in a nonbipartite block

Build an order from s to t by inserting ears between ranked vertices.
Under a missing parity all prefixes ending at a vertex of maximum
prefix rank have the same parity. Indeed two such prefixes can always
be extended simultaneously to a common higher neighbor until reaching t.
Their parities then give a proper two-coloring, a contradiction.
-/

@[expose] public section
namespace ParityOddBlock

open ParityForcing ParityObstruction ParityCover

/-- A function assigning a natural number rank to each vertex label. -/
abbrev Rank := Nat → Nat

variable {r s t u v a b x y z k n m f p : Nat} {G K F : Graph} {X U W : VSet}
  {pos idx : Rank} {vs : List Nat}

/-- A partial ordering of the vertices. Only internal vertices need
neighbors on both sides. Thus the initial order may contain s,t alone. -/
structure Ranked (r : Nat) (G : Graph) (X : VSet) (F : Graph)
    (s t : Nat) (U : VSet) (pos : Rank) : Prop where
  /-- The initial vertex s belongs to U. -/
  first : U s
  /-- The terminal vertex t belongs to U. -/
  last : U t
  /-- Every vertex in U is in range and has not failed. -/
  live : ∀ x, U x → Alive r X x
  /-- Distinct vertices of U have distinct ranks. -/
  inj : ∀ x y, U x → U y → pos x = pos y → x = y
  /-- The rank of s is strictly below that of every other vertex in U. -/
  least : ∀ x, U x → x ≠ s → pos s < pos x
  /-- The rank of t is strictly above that of every other vertex in U. -/
  greatest : ∀ x, U x → x ≠ t → pos x < pos t
  /-- Each internal vertex has surviving neighbors of both lower and higher rank in U. -/
  inner : ∀ x, U x → x ≠ s → x ≠ t →
    (∃ u, U u ∧ Step r G X F u x ∧ pos u < pos x) ∧
    (∃ v, U v ∧ Step r G X F x v ∧ pos x < pos v)

theorem Ranked.left_le (order : Ranked r G X F s t U pos) (hx : U x) :
    pos s ≤ pos x := by
  by_cases eq : x = s
  · exact Nat.le_of_eq (congrArg pos eq.symm)
  · exact Nat.le_of_lt (order.least _ hx eq)

theorem Ranked.right_le (order : Ranked r G X F s t U pos) (hx : U x) :
    pos x ≤ pos t := by
  by_cases eq : x = t
  · exact Nat.le_of_eq (congrArg pos eq)
  · exact Nat.le_of_lt (order.greatest _ hx eq)

/-! ## A missing parity forces a two-coloring -/

/-- We only need the rank bound at the last vertex. This includes all
strictly increasing paths, without carrying a list of inequalities. -/
def Low (r : Nat) (G : Graph) (X : VSet) (F : Graph) (s : Nat) (pos : Rank)
    (x n : Nat) : Prop :=
  ∃ vs, Path r G X F s x vs n ∧ ∀ w, w ∈ vs → pos w ≤ pos x

theorem Low.extend (h : Low r G X F s pos x n) (edge : Step r G X F x y)
    (lt : pos x < pos y) : Low r G X F s pos y (n+1) := by
  obtain ⟨ys, path, bound⟩ := h
  have fresh : y ∉ ys := by
    intro hit
    have bad := bound y hit
    omega
  refine ⟨y :: ys, .snoc path edge fresh, ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with eq | prev
  · exact Nat.le_of_eq (congrArg pos eq)
  · exact Nat.le_trans (bound w prev) (Nat.le_of_lt lt)

theorem Ranked.low_exists (order : Ranked r G X F s t U pos) (hx : U x) (xt : x ≠ t)
    (bound : pos x < k) : ∃ n, Low r G X F s pos x n := by
  induction k generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ k ih =>
    by_cases eq : x = s
    · subst x
      refine ⟨0, [s], .start (order.live s order.first), ?_⟩
      intro w hw
      exact Nat.le_of_eq (congrArg pos (List.mem_singleton.mp hw))
    obtain ⟨u, hu, edge, lt⟩ := (order.inner x hx eq xt).1
    have ut : u ≠ t := by
      intro same
      have top := order.right_le hx
      rw [same] at lt
      omega
    obtain ⟨n, h⟩ := ih hu ut (by omega)
    exact ⟨n+1, h.extend edge lt⟩

/-- A common extension changes both parities simultaneously. A missing
bit at t therefore forces equality already at x. -/
theorem Ranked.same_bit (order : Ranked r G X F s t U pos)
    (bit : p < 2) (missing : ¬ HasParity r G X F s t p)
    (hx : U x) (first : Low r G X F s pos x n) (second : Low r G X F s pos x m)
    (bound : pos t < pos x + k) : n % 2 = m % 2 := by
  induction k generalizing x n m with
  | zero =>
    have top := order.right_le hx
    omega
  | succ k ih =>
    by_cases xs : x = s
    · obtain ⟨_, one, _⟩ := first
      obtain ⟨_, two, _⟩ := second
      rw [one.zero_of_eq xs, two.zero_of_eq xs]
    by_cases xt : x = t
    · subst x
      obtain ⟨ys, one, _⟩ := first
      obtain ⟨zs, two, _⟩ := second
      have h₁ : n%2 ≠ p := fun eq => missing ⟨ys, n, one, eq⟩
      have h₂ : m%2 ≠ p := fun eq => missing ⟨zs, m, two, eq⟩
      omega
    obtain ⟨v, hv, edge, lt⟩ := (order.inner x hx xs xt).2
    have same := ih hv (first.extend edge lt) (second.extend edge lt) (by omega)
    omega

theorem Ranked.color_of_missing (order : Ranked r G X F s t (Alive r X) pos)
    (bit : p < 2) (missing : ¬ HasParity r G X F s t p) :
    ∃ c, Proper (Step r G X F) c := by
  classical
  let even : Nat → Prop := fun x => ∃ n, Low r G X F s pos x n ∧ n%2 = 0
  let c : Nat → Bool := fun x => if even x then true else false
  have value (x n : Nat) (hx : Alive r X x) (h : Low r G X F s pos x n) :
      c x = true ↔ n%2 = 0 := by
    have test : c x = true ↔ even x := by
      by_cases hEven : even x <;> simp [c, hEven]
    rw [test]
    constructor
    · rintro ⟨m, other, eq⟩
      exact (order.same_bit (k := pos t+1) bit missing hx h other (by omega)).trans eq
    · exact fun eq => ⟨n, h, eq⟩
  have across (x y : Nat) (edge : Step r G X F x y) (lt : pos x < pos y) :
      c x ≠ c y := by
    have xt : x ≠ t := by
      intro same
      have top := order.right_le edge.dst
      rw [same] at lt
      omega
    obtain ⟨n, h⟩ := order.low_exists (k := pos x+1) edge.src xt (by omega)
    have left := value x n edge.src h
    have right := value y (n+1) edge.dst (h.extend edge lt)
    intro eq
    rw [eq] at left
    have bad := left.symm.trans right
    by_cases zero : n%2 = 0
    · have nextZero := bad.mp zero
      omega
    · exact zero (bad.mpr (by omega))
  refine ⟨c, ?_⟩
  intro x y edge ne
  have diff : pos x ≠ pos y := fun eq => ne (order.inj x y edge.src edge.dst eq)
  by_cases lt : pos x < pos y
  · exact across x y edge lt
  · exact Ne.symm (across y x (symm_step edge) (by omega))

/-! ## Ordering the interior of an ear -/

/-- Local positive ranks of a chain, between 1 and k. The one-vertex
chain represents an ear with a single internal vertex. -/
structure Chain (r : Nat) (G : Graph) (X : VSet) (F : Graph)
    (u v : Nat) (W : VSet) (idx : Rank) (k : Nat) : Prop where
  /-- The initial vertex u belongs to W. -/
  first : W u
  /-- The terminal vertex v belongs to W. -/
  last : W v
  /-- Every vertex in W is in range and has not failed. -/
  live : ∀ x, W x → Alive r X x
  /-- The indices of vertices in W lie between one and k inclusive. -/
  range : ∀ x, W x → 0 < idx x ∧ idx x ≤ k
  /-- Distinct vertices of W have distinct indices. -/
  inj : ∀ x y, W x → W y → idx x = idx y → x = y
  /-- Every vertex of W other than u has a surviving neighbor in W with a lower index. -/
  lower : ∀ x, W x → x = u ∨ ∃ y, W y ∧ Step r G X F y x ∧ idx y < idx x
  /-- Every vertex of W other than v has a surviving neighbor in W with a higher index. -/
  higher : ∀ x, W x → x = v ∨ ∃ y, W y ∧ Step r G X F x y ∧ idx x < idx y

theorem Chain.reverse (h : Chain r G X F u v W idx k) :
    Chain r G X F v u W (fun w => k+1-idx w) k := by
  refine ⟨h.last, h.first, h.live, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have bound := h.range x hx
    change 0 < k+1-idx x ∧ k+1-idx x ≤ k
    omega
  · intro x y hx hy eq
    have left := h.range x hx
    have right := h.range y hy
    change k+1-idx x = k+1-idx y at eq
    exact h.inj x y hx hy (by omega)
  · intro x hx
    rcases h.higher x hx with eq | ⟨y, hy, step, lt⟩
    · exact .inl eq
    · have bound := h.range y hy
      refine .inr ⟨y, hy, symm_step step, ?_⟩
      change k+1-idx y < k+1-idx x
      omega
  · intro x hx
    rcases h.lower x hx with eq | ⟨y, hy, step, lt⟩
    · exact .inl eq
    · have bound := h.range x hx
      refine .inr ⟨y, hy, symm_step step, ?_⟩
      change k+1-idx x < k+1-idx y
      omega

theorem chain_of_path (path : Path r G X F u v vs n) :
    ∃ idx, Chain r G X F u v (fun w => w ∈ vs) idx (n+1) := by
  induction path with
  | start live =>
    refine ⟨fun _ => 1, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact (List.mem_singleton.mp hx).symm ▸ live
    · intro _ _
      exact ⟨Nat.zero_lt_succ 0, Nat.le_refl 1⟩
    · intro x y hx hy _
      exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
    · exact fun _ hx => .inl (List.mem_singleton.mp hx)
    · exact fun _ hx => .inl (List.mem_singleton.mp hx)
  | @snoc a b ys j _ edge fresh ih =>
    obtain ⟨idx, h⟩ := ih
    let updated : Rank := fun w => if w = b then j+2 else idx w
    have same (w : Nat) (hw : w ∈ ys) : updated w = idx w :=
      ite_eq_right (show w ≠ b from fun eq => fresh (eq ▸ hw))
    have top : updated b = j+2 := by simp [updated]
    have old (w : Nat) (hw : w ∈ ys) : updated w < updated b := by
      rw [same w hw, top]
      exact Nat.lt_succ_of_le (h.range w hw).2
    refine ⟨updated, List.mem_cons_of_mem _ h.first, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with eq | earlier
      · exact eq.symm ▸ edge.dst
      · exact h.live w earlier
    · intro w hw
      rcases List.mem_cons.mp hw with eq | earlier
      · rw [eq, top]
        omega
      · have bound := h.range w earlier
        rw [same w earlier]
        omega
    · intro x y hx hy eq
      rcases List.mem_cons.mp hx with xb | ox
      · rcases List.mem_cons.mp hy with yb | oy
        · exact xb.trans yb.symm
        · rw [xb] at eq
          exact False.elim (Nat.ne_of_lt (old y oy) eq.symm)
      · rcases List.mem_cons.mp hy with yb | oy
        · rw [yb] at eq
          exact False.elim (Nat.ne_of_lt (old x ox) eq)
        · rw [same x ox, same y oy] at eq
          exact h.inj _ _ ox oy eq
    · intro x hx
      rcases List.mem_cons.mp hx with xb | ox
      · subst x
        exact .inr ⟨a, List.mem_cons_of_mem _ h.last, edge, old a h.last⟩
      · rcases h.lower x ox with eq | ⟨y, oy, step, lt⟩
        · exact .inl eq
        · refine .inr ⟨y, List.mem_cons_of_mem _ oy, step, ?_⟩
          rw [same y oy, same x ox]
          exact lt
    · intro x hx
      rcases List.mem_cons.mp hx with xb | ox
      · exact .inl xb
      · rcases h.higher x ox with eq | ⟨y, oy, step, lt⟩
        · subst x
          exact .inr ⟨b, by simp, edge, old a h.last⟩
        · refine .inr ⟨y, List.mem_cons_of_mem _ oy, step, ?_⟩
          rw [same x ox, same y oy]
          exact lt

/-! ## Inserting a ranked chain into a gap -/

/-- Increase i by width if it exceeds pivot and leave it unchanged otherwise. -/
def shift (pivot width i : Nat) := if i ≤ pivot then i else i+width

private theorem shift_le (pivot width : Nat) (h : x ≤ y) :
    shift pivot width x ≤ shift pivot width y := by
  unfold shift
  split <;> split <;> omega

private theorem shift_lt (pivot width : Nat) (h : x < y) :
    shift pivot width x < shift pivot width y := by
  unfold shift
  split <;> split <;> omega

theorem Ranked.insert (order : Ranked r G X F s t U pos)
    (ha : U a) (hb : U b) (ab : pos a < pos b)
    (chain : Chain r G X F u v W idx k)
    (left : Step r G X F a u) (right : Step r G X F v b)
    (apart : ∀ w, W w → ¬ U w) :
    ∃ newPos, Ranked r G X F s t (fun w => U w ∨ W w) newPos := by
  classical
  let newPos : Rank := fun w =>
    if U w then shift (pos a) k (pos w) else pos a+idx w
  have old (w : Nat) (hw : U w) : newPos w = shift (pos a) k (pos w) := ite_eq_left hw
  have added (w : Nat) (hw : W w) : newPos w = pos a+idx w := ite_eq_right (apart w hw)
  have inc (x y : Nat) (hx : U x) (hy : U y) (lt : pos x < pos y) : newPos x < newPos y := by
    rw [old x hx, old y hy]
    exact shift_lt _ _ lt
  have inside (x y : Nat) (hx : W x) (hy : W y) (lt : idx x < idx y) : newPos x < newPos y := by
    rw [added x hx, added y hy]
    omega
  have lower (x : Nat) (hx : W x) : newPos a < newPos x := by
    rw [old a ha, added x hx, shift, ite_eq_left (Nat.le_refl _)]
    have bound := chain.range x hx
    omega
  have upper (x : Nat) (hx : W x) : newPos x < newPos b := by
    rw [added x hx, old b hb, shift, ite_eq_right (show ¬ pos b ≤ pos a by omega)]
    have bound := chain.range x hx
    omega
  have separate (x y : Nat) (hx : U x) (hy : W y) : newPos x ≠ newPos y := by
    rw [old x hx, added y hy, shift]
    have bound := chain.range y hy
    split <;> omega
  refine ⟨newPos, .inl order.first, .inl order.last, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact order.live _ hx
    · exact chain.live _ hx
  · rintro x y (hx | hx) (hy | hy) eq
    · apply order.inj x y hx hy
      by_cases lt : pos x < pos y
      · exact False.elim (Nat.ne_of_lt (inc x y hx hy lt) eq)
      by_cases gt : pos y < pos x
      · exact False.elim (Nat.ne_of_lt (inc y x hy hx gt) eq.symm)
      omega
    · exact False.elim (separate x y hx hy eq)
    · exact False.elim (separate y x hy hx eq.symm)
    · rw [added x hx, added y hy] at eq
      exact chain.inj x y hx hy (by omega)
  · rintro x (hx | hx) ne
    · exact inc _ _ order.first hx (order.least _ hx ne)
    · have sa : newPos s ≤ newPos a := by
        rw [old s order.first, old a ha]
        exact shift_le _ _ (order.left_le ha)
      exact Nat.lt_of_le_of_lt sa (lower _ hx)
  · rintro x (hx | hx) ne
    · exact inc _ _ hx order.last (order.greatest _ hx ne)
    · have bt : newPos b ≤ newPos t := by
        rw [old b hb, old t order.last]
        exact shift_le _ _ (order.right_le hb)
      exact Nat.lt_of_lt_of_le (upper _ hx) bt
  · rintro x (hx | hx) xs xt
    · obtain ⟨⟨i, hi, first, ilt⟩, ⟨j, hj, last, jlt⟩⟩ := order.inner x hx xs xt
      exact ⟨⟨i, .inl hi, first, inc i x hi hx ilt⟩, ⟨j, .inl hj, last, inc x j hx hj jlt⟩⟩
    · constructor
      · rcases chain.lower x hx with eq | ⟨i, hi, step, lt⟩
        · subst x
          exact ⟨a, .inl ha, left, lower _ hx⟩
        · exact ⟨i, .inr hi, step, inside i x hi hx lt⟩
      · rcases chain.higher x hx with eq | ⟨j, hj, step, lt⟩
        · subst x
          exact ⟨b, .inl hb, right, upper _ hx⟩
        · exact ⟨j, .inr hj, step, inside x j hx hj lt⟩

/-- Either orientation of an ear can be handled without reversing the
underlying Path. Only the local ranks and edge directions are reversed. -/
theorem Ranked.grow (order : Ranked r G X F s t U pos)
    (ha : U a) (hb : U b) (ab : a ≠ b)
    (left : Step r G X F a u) (path : Path r G X F u v vs n) (right : Step r G X F v b)
    (apart : ∀ w, w ∈ vs → ¬ U w) :
    ∃ newPos, Ranked r G X F s t (fun w => U w ∨ w ∈ vs) newPos := by
  obtain ⟨idx, chain⟩ := chain_of_path path
  by_cases lt : pos a < pos b
  · exact order.insert ha hb lt chain left right apart
  · have ne : pos a ≠ pos b := fun eq => ab (order.inj _ _ ha hb eq)
    exact order.insert hb ha (by omega) chain.reverse (symm_step right) (symm_step left) apart

/-! ## Finding an ear while any live vertex remains outside -/

theorem first_hit (path : Path r G X F x y vs n)
    (out : ¬ U x) (hit : ∃ w, w ∈ vs ∧ U w) :
    ∃ u a ys j, Path r G X F x u ys j ∧ (∀ w, w ∈ ys → ¬ U w) ∧
      Step r G X F u a ∧ U a := by
  induction path with
  | start =>
    obtain ⟨w, hw, inside⟩ := hit
    exact False.elim (out (List.mem_singleton.mp hw ▸ inside))
  | @snoc u v ys j prev edge _ ih =>
    by_cases earlier : ∃ w, w ∈ ys ∧ U w
    · exact ih earlier
    have apart (w : Nat) (hw : w ∈ ys) : ¬ U w := fun h => earlier ⟨w, hw, h⟩
    obtain ⟨w, hw, inside⟩ := hit
    have eq := (List.mem_cons.mp hw).resolve_right (fun h => apart _ h inside)
    exact ⟨u, v, ys, j, prev, apart, edge, eq ▸ inside⟩

theorem live_of_forbid (live : Alive r (forbid X z) x) : Alive r X x :=
  ⟨live.1, fun h => live.2 (.inl h)⟩

theorem step_of_forbid (step : Step r G (forbid X z) F u v) : Step r G X F u v :=
  ⟨live_of_forbid step.src, live_of_forbid step.dst, step.edge⟩

/-- First follow a path towards s to find a boundary edge u-a. Then
remove a and start again at u. The next hit b is necessarily different. -/
theorem find_ear (robust : Robust r G X F) (order : Ranked r G X F s t U pos)
    (st : s ≠ t) (live : Alive r X x) (out : ¬ U x) :
    ∃ a b u v vs n, U a ∧ U b ∧ a ≠ b ∧
      Step r G X F a u ∧ Path r G X F u v vs n ∧ Step r G X F v b ∧
      (∀ w, w ∈ vs → ¬ U w) := by
  have ls := order.live s order.first
  obtain ⟨_, _, path⟩ := robust r x s live ls (Nat.ne_of_lt live.1) (Nat.ne_of_lt ls.1)
  obtain ⟨u, a, _, _, prev, apart, boundary, ha⟩ :=
    first_hit path out ⟨s, last_mem path, order.first⟩
  have outside := apart u (last_mem prev)
  have ua : u ≠ a := fun eq => outside (eq.symm ▸ ha)
  have target : ∃ y, U y ∧ y ≠ a := by
    by_cases eq : s = a
    · exact ⟨t, order.last, fun h => st (eq.trans h.symm)⟩
    · exact ⟨s, order.first, eq⟩
  obtain ⟨y, hy, ya⟩ := target
  obtain ⟨_, _, otherPath⟩ :=
    robust a u y (live_of_forbid boundary.src) (order.live _ hy) ua ya
  obtain ⟨v, b, vs, n, middle, clean, exitEdge, hb⟩ :=
    first_hit otherPath outside ⟨y, last_mem otherPath, hy⟩
  have ab : a ≠ b := fun eq => exitEdge.dst.2 (.inr eq.symm)
  exact ⟨a, b, u, v, vs, n, ha, hb, ab, symm_step (step_of_forbid boundary),
    path_transport live_of_forbid (fun _ _ => step_of_forbid) middle,
    step_of_forbid exitEdge, clean⟩

/-- The surviving vertices in range that do not belong to U. -/
def pending (r : Nat) (X U : VSet) : VSet := fun x => Alive r X x ∧ ¬ U x

/-- Every extension adds at least its first internal vertex. No bound on
the sizes of individual gaps in the current order is required. -/
theorem complete_order (robust : Robust r G X F) (st : s ≠ t)
    (order : Ranked r G X F s t U pos) (size : AtMost (pending r X U) n) :
    ∃ full, Ranked r G X F s t (Alive r X) full := by
  induction n generalizing U pos with
  | zero =>
    obtain ⟨_, bound, _⟩ := size
    have eq : U = Alive r X := by
      funext x
      apply propext
      refine ⟨order.live x, ?_⟩
      intro live
      exact Classical.byContradiction (fun out => Nat.not_lt_zero _ (bound x ⟨live, out⟩))
    exact ⟨pos, eq ▸ order⟩
  | succ n ih =>
    by_cases more : ∃ x, pending r X U x
    · obtain ⟨x, live, out⟩ := more
      obtain ⟨a, b, u, v, vs, j, ha, hb, ab, left, path, right, apart⟩ :=
        find_ear robust order st live out
      obtain ⟨newPos, grown⟩ := order.grow ha hb ab left path right apart
      have hu : pending r X U u := ⟨left.dst, apart _ path.source_mem⟩
      have erased : AtMost (fun w => pending r X U w ∧ w ≠ u) n := size.erase hu
      obtain ⟨key, bound, inj⟩ := erased
      have sub (w : Nat) (h : pending r X (fun i => U i ∨ i ∈ vs) w) :
          pending r X U w ∧ w ≠ u :=
        ⟨⟨h.1, fun old => h.2 (.inl old)⟩, fun eq => h.2 (.inr (eq.symm ▸ path.source_mem))⟩
      exact ih grown ⟨key, fun w hw => bound _ (sub w hw),
        fun w y hw hy => inj w y (sub w hw) (sub y hy)⟩
    · have eq : U = Alive r X := by
        funext x
        apply propext
        refine ⟨order.live x, ?_⟩
        intro live
        exact Classical.byContradiction (fun out => more ⟨x, live, out⟩)
      exact ⟨pos, eq ▸ order⟩

theorem order_exists (robust : Robust r G X F)
    (ls : Alive r X s) (lt : Alive r X t) (st : s ≠ t) :
    ∃ full, Ranked r G X F s t (Alive r X) full := by
  let U : VSet := fun x => x = s ∨ x = t
  let pos : Rank := fun x => if x = s then 0 else 1
  have seed : Ranked r G X F s t U pos := by
    refine ⟨.inl rfl, .inr rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x (xs | xt)
      · exact xs.symm ▸ ls
      · exact xt.symm ▸ lt
    · rintro x y (xs | xt) (ys | yt) eq
      · exact xs.trans ys.symm
      · rw [xs, yt] at eq
        simp [pos, Ne.symm st] at eq
      · rw [xt, ys] at eq
        simp [pos, Ne.symm st] at eq
      · exact xt.trans yt.symm
    · intro x _ xs
      simp [pos, xs]
    · intro x hx xt
      have eq : x = s := Or.resolve_right hx xt
      rw [eq]
      simp [pos, Ne.symm st]
    · intro x hx xs xt
      exact False.elim (Or.elim hx xs xt)
  have size : AtMost (pending r X U) r :=
    ⟨id, fun _ h => h.1.1, fun _ _ _ _ eq => eq⟩
  exact complete_order robust st seed size

/-- The graph-only hypothesis isolated in ParityObstruction, with no
residual flow, disjointness, odd-cycle, or ordering assumption. -/
theorem odd_block_paths (r : Nat) (G F : Graph) : OddBlockPaths r G F := by
  intro X robust odd s t ls lt st p bit
  obtain ⟨pos, order⟩ := order_exists robust ls lt st
  exact Classical.byContradiction (fun missing => odd (order.color_of_missing bit missing))

theorem both_iff (robust : Robust r G X F)
    (ls : Alive r X s) (lt : Alive r X t) (st : s ≠ t) :
    (HasParity r G X F s t 0 ∧ HasParity r G X F s t 1) ↔
      ¬ ∃ c, Proper (Step r G X F) c := by
  constructor
  · rintro ⟨zero, one⟩ ⟨c, proper⟩
    have eq := unique_parity proper zero one
    omega
  · intro odd
    have both := odd_block_paths r G F X robust odd s t ls lt st
    exact ⟨both 0 (by omega), both 1 (by omega)⟩

/-! ## Discharging the graph hypothesis in the deletion argument -/

open ParityProject ParityModel

variable {e : Copy}

/-- Non-colorability may be checked on the original vertices and named
edge links. The answers again contain forward vertex and identity lists. -/
theorem network_both {V E : Type} (M : Network V E r) {S D : E → Prop} {Z : V → Prop}
    (robust : Robust r (image M.code S) (image M.num Z) (image M.code D))
    (odd : ¬ ∃ c : V → Bool, ∀ u v d, M.Link S Z D u v d → u ≠ v → c u ≠ c v)
    {i j : V} (hi : ¬ Z i) (hj : ¬ Z j) (ne : i ≠ j) :
    M.Answer S Z D i j 0 ∧ M.Answer S Z D i j 1 := by
  have no : ¬ ∃ c, Proper (Step r (image M.code S) (image M.num Z) (image M.code D)) c := by
    rintro ⟨c, proper⟩
    apply odd
    refine ⟨fun u => c (M.num u), ?_⟩
    intro u v d link diff
    exact proper (M.num u) (M.num v) (Network.step_iff.mpr ⟨d, link⟩)
      (fun eq => diff (M.vinj u v eq))
  have both := (both_iff robust ((M.alive_iff Z i).mpr hi)
    ((M.alive_iff Z j).mpr hj) (fun eq => ne (M.vinj i j eq))).mpr no
  exact ⟨Network.answer_iff.mpr both.1, Network.answer_iff.mpr both.2⟩

theorem insertion (ins : Insertion r G K X F e)
    (closed : AffClosed lab (Step r K X F) e.lo e.hi) (s t p : Nat) :
    HasParity r G X F s t p ↔ HasParity r K X F s t p :=
  insertion_of_odd_blocks (odd_block_paths r K F) ins closed s t p

theorem deletion (bounds : Bounded r G) (sub : ∀ d, K d → G d)
    (legal : Legal r f G X F) (present : K e) (copies : Copies K e m)
    (criterion : Removable r f m K e) :
    ∀ s t p, HasParity r K X F s t p ↔ HasParity r (eraseId K e) X F s t p :=
  deletion_of_odd_blocks (odd_block_paths r (eraseId K e) F)
    bounds sub legal present copies criterion

theorem extend_certificate (bounds : Bounded r G) (cert : Certificate r f G K)
    (present : K e) (copies : Copies K e m) (criterion : Removable r f m K e) :
    Certificate r f G (eraseId K e) :=
  extend_of_odd_blocks (odd_block_paths r (eraseId K e)) bounds cert present copies criterion

theorem network_delete {V E : Type} (M : Network V E r) {S : E → Prop} {d : E}
    (good : M.Good f S) (present : S d) {ds : List E} (nd : ds.Nodup)
    (mem : ∀ h, h ∈ ds ↔ S h ∧ M.Meets h (M.src d) (M.dst d))
    (criterion : Removable r f ds.length (image M.code S) (M.code d)) :
    M.Good f (fun h => S h ∧ h ≠ d) :=
  network_extend M (odd_block_paths r (eraseId (image M.code S) (M.code d)))
    good present nd mem criterion

/-- An arbitrary sequence of valid deletions. Multiplicities and row
tests refer to the current graph at each step. -/
inductive Deletions (r f : Nat) (G : Graph) : Graph → Prop where
  /-- Start with the original graph G and no deletions. -/
  | start : Deletions r f G G
  /-- Remove a present copy that meets the deletion criterion at its current multiplicity. -/
  | remove {K : Graph} {e : Copy} {m : Nat}
      (before : Deletions r f G K) (present : K e) (copies : Copies K e m)
      (criterion : Removable r f m K e) : Deletions r f G (eraseId K e)

theorem Deletions.certificate (history : Deletions r f G K) (bounds : Bounded r G) :
    Certificate r f G K := by
  induction history with
  | start => exact ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | remove _ present copies criterion ih =>
    exact extend_certificate bounds ih present copies criterion

end ParityOddBlock
end
