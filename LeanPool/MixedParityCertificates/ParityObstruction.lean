/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityCover

/-!
# Affine obstructions to deleting a support pair

The closure test forces connectivity even after removing any third
vertex. It restricts to one side of a vertex cut. A two-coloring then
forces opposite colors. On a bipartite surviving graph these facts
already prove the full parity assertion for one deletion.
-/

@[expose] public section
namespace ParityObstruction

open ParityProject ParityForcing ParityCover

variable {H : Rel} {t : Label} {a b z : Nat} {U : VSet}

/-- Membership in U agrees at the two ends of every edge of H. -/
def ConstantOnEdges (H : Rel) (U : VSet) : Prop :=
  ∀ u v, H u v → (U u ↔ U v)

/-- Membership in U agrees at the ends of every edge of H avoiding z. -/
def SeparatedAt (H : Rel) (U : VSet) (z : Nat) : Prop :=
  ∀ u v, H u v → u ≠ z → v ≠ z → (U u ↔ U v)

/-- Restrict H to edges with both endpoints in U. -/
def induced (H : Rel) (U : VSet) : Rel := fun u v => U u ∧ U v ∧ H u v

/-- Coloring constraints apply only to nonloop steps. -/
def Proper (H : Rel) (c : Nat → Bool) : Prop :=
  ∀ u v, H u v → u ≠ v → c u ≠ c v

private theorem nz_mul {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  have square (v : Int) (ne : v ≠ 0) : 0 < v*v := by
    by_cases pos : 0 < v
    · exact Int.mul_pos pos pos
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  intro eq
  have h := Int.mul_pos (square x hx) (square y hy)
  rw [show x*x*(y*y) = x*y*(x*y) by ac_rfl, eq] at h
  omega

/-! ## Three explicit affine tests -/

theorem same_side (closed : AffClosed t H a b) (cut : ConstantOnEdges H U) :
    U a ↔ U b := by
  classical
  let A : Label := fun u => if U u then 1 else 0
  let B : Label := fun _ => 0
  have ok (u v : Nat) (uv : H u v) : AffEq t A B u v := by
    by_cases left : U u
    · have right := (cut u v uv).mp left
      simp [AffEq, A, B, left, right]
    · have right : ¬ U v := fun hv => left ((cut u v uv).mpr hv)
      simp [AffEq, A, B, left, right]
  have eq := closed A B ok
  constructor
  · intro ha
    apply Classical.byContradiction
    intro hb
    simp [AffEq, A, B, ha, hb] at eq
  · intro hb
    apply Classical.byContradiction
    intro ha
    simp [AffEq, A, B, ha, hb] at eq

/-- On U the affine form evaluates to (t_u-t_z)(t_v-t_z). It vanishes
on the complement, and both sides agree automatically on edges through z. -/
theorem same_side_after (closed : AffClosed t H a b) (cut : SeparatedAt H U z)
    (az : t a ≠ t z) (bz : t b ≠ t z) : U a ↔ U b := by
  classical
  let B : Label := fun u => if U u then t u-t z else 0
  let A : Label := fun u => 0-t z*B u
  have value (u v : Nat) : A u + t v*B u =
      if U u then (t u-t z)*(t v-t z) else 0 := by
    have eq : A u+t v*B u = (t v-t z)*B u := by
      unfold A
      rw [Int.sub_mul]
      omega
    rw [eq]
    by_cases side : U u
    · unfold B
      rw [ite_eq_left side, ite_eq_left side, Int.mul_comm]
    · simp [B, side]
  have ok (u v : Nat) (uv : H u v) : AffEq t A B u v := by
    unfold AffEq
    rw [value, value]
    by_cases uz : u = z
    · subst u
      simp
    by_cases vz : v = z
    · subst v
      simp
    have same := cut u v uv uz vz
    by_cases left : U u
    · have right := same.mp left
      rw [ite_eq_left left, ite_eq_left right, Int.mul_comm]
    · have right : ¬ U v := fun h => left (same.mpr h)
      rw [ite_eq_right left, ite_eq_right right]
  have eq := closed A B ok
  unfold AffEq at eq
  rw [value, value, Int.mul_comm (t b-t z) (t a-t z)] at eq
  have ne := nz_mul (show t a-t z ≠ 0 by omega) (show t b-t z ≠ 0 by omega)
  constructor
  · intro ha
    apply Classical.byContradiction
    intro hb
    rw [ite_eq_left ha, ite_eq_right hb] at eq
    exact ne eq
  · intro hb
    apply Classical.byContradiction
    intro ha
    rw [ite_eq_right ha, ite_eq_left hb] at eq
    exact ne eq.symm

/-- Extend any affine assignment on the retained side by its value and
slope at the attachment z. The extension also agrees at z itself. -/
theorem shrink_at (closed : AffClosed t H a b) (cut : SeparatedAt H U z)
    (hz : U z) (ha : U a) (hb : U b) : AffClosed t (induced H U) a b := by
  classical
  intro A B ok
  let C : Label := fun u => if U u then A u else A z+(t u-t z)*B z
  let D : Label := fun u => if U u then B u else B z
  have outside (u : Nat) (guard : U u → u = z) :
      C u = A z+(t u-t z)*B z ∧ D u = B z := by
    by_cases inside : U u
    · have eq := guard inside
      subst u
      simp [C, D, hz]
    · simp [C, D, inside]
  have full (u v : Nat) (uv : H u v) : AffEq t C D u v := by
    by_cases both : U u ∧ U v
    · have pair := ok u v ⟨both.1, both.2, uv⟩
      simpa [AffEq, C, D, both.1, both.2] using pair
    have left : U u → u = z := by
      intro hu
      apply Classical.byContradiction
      intro uz
      have vz : v ≠ z := fun eq => both ⟨hu, eq.symm ▸ hz⟩
      exact both ⟨hu, (cut u v uv uz vz).mp hu⟩
    have right : U v → v = z := by
      intro hv
      apply Classical.byContradiction
      intro vz
      have uz : u ≠ z := fun eq => both ⟨eq.symm ▸ hz, hv⟩
      exact both ⟨(cut u v uv uz vz).mpr hv, hv⟩
    obtain ⟨cu, du⟩ := outside u left
    obtain ⟨cv, dv⟩ := outside v right
    unfold AffEq
    rw [cu, du, cv, dv, Int.sub_mul, Int.sub_mul]
    omega
  have result := closed C D full
  simpa [AffEq, C, D, ha, hb] using result

theorem shrink_component (closed : AffClosed t H a b)
    (cut : ConstantOnEdges H U) (ha : U a) : AffClosed t (induced H U) a b :=
  shrink_at (z := a) closed (fun u v uv _ _ => cut u v uv) ha ha
    ((same_side closed cut).mp ha)

theorem opposite {c : Nat → Bool} (closed : AffClosed t H a b)
    (color : Proper H c) (diff : t a ≠ t b) : c a ≠ c b := by
  let A : Label := fun u => if c u then t u else 0
  let B : Label := fun u => if c u then 0 else 1
  have ok (u v : Nat) (edge : H u v) : AffEq t A B u v := by
    by_cases eq : u = v
    · subst v
      exact Eq.refl _
    have ne := color u v edge eq
    cases hu : c u <;> cases hv : c v
    · exact False.elim (ne (hu.trans hv.symm))
    · simp [AffEq, A, B, hu, hv]
    · simp [AffEq, A, B, hu, hv]
    · exact False.elim (ne (hu.trans hv.symm))
  intro same
  have eq := closed A B ok
  cases hb : c b
  · have ha := same.trans hb
    simp [AffEq, A, B, ha, hb] at eq
    exact diff eq.symm
  · have ha := same.trans hb
    simp [AffEq, A, B, ha, hb] at eq
    exact diff eq

theorem opposite_on_side {c : Nat → Bool} (closed : AffClosed lab H a b)
    (cut : SeparatedAt H U z) (hz : U z) (ha : U a) (hb : U b) (ne : a ≠ b)
    (color : Proper (induced H U) c) : c a ≠ c b :=
  opposite (shrink_at closed cut hz ha hb) color (fun eq => ne (lab_injective a b eq))

/-! ## Connectivity witnessed by actual simple paths -/

variable {r s q u v n f m p : Nat} {G K F : Graph} {X Y : VSet}
  {vs : List Nat} {e : Copy} {c : Nat → Bool}

/-- A simple path from s to q survives the vertex and edge faults. -/
def Reach (r : Nat) (G : Graph) (X : VSet) (F : Graph) (s q : Nat) : Prop :=
  ∃ vs n, Path r G X F s q vs n

theorem reaches_self (alive : Alive r X s) : Reach r G X F s s :=
  ⟨[s], 0, .start alive⟩

theorem last_mem (path : Path r G X F s q vs n) : q ∈ vs := by
  cases path <;> simp

theorem reach_live (reach : Reach r G X F s q) : Alive r X q := by
  obtain ⟨_, _, path⟩ := reach
  cases path with
  | start ok => exact ok
  | snoc _ edge _ => exact edge.dst

theorem prefix_reach (path : Path r G X F s q vs n) (hit : u ∈ vs) :
    Reach r G X F s u := by
  induction path with
  | start ok =>
    have eq := List.mem_singleton.mp hit
    subst u
    exact reaches_self ok
  | snoc prev step fresh ih =>
    rcases List.mem_cons.mp hit with eq | earlier
    · subst u
      exact ⟨_, _, .snoc prev step fresh⟩
    · exact ih earlier

/-- A repeated endpoint is already reached by a prefix. No claim about
the parity of a truncated prefix is made here. -/
theorem reach_step (reach : Reach r G X F s u) (step : Step r G X F u v) :
    Reach r G X F s v := by
  obtain ⟨vs, _, path⟩ := reach
  by_cases hit : v ∈ vs
  · exact prefix_reach path hit
  · exact ⟨_, _, .snoc path step hit⟩

theorem symm_step (step : Step r G X F u v) : Step r G X F v u := by
  obtain ⟨d, kept, live, ends⟩ := step.edge
  refine ⟨step.dst, step.src, d, kept, live, ?_⟩
  rcases ends with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem reach_cut (r : Nat) (G : Graph) (X : VSet) (F : Graph) (s : Nat) :
    ConstantOnEdges (Step r G X F) (Reach r G X F s) := by
  intro u v step
  exact ⟨fun h => reach_step h step, fun h => reach_step h (symm_step step)⟩

theorem connected (closed : AffClosed t (Step r G X F) a b) (alive : Alive r X a) :
    Reach r G X F a b :=
  (same_side closed (reach_cut r G X F a)).mp (reaches_self alive)

/-- Add z to the set of forbidden vertices X. -/
def forbid (X : VSet) (z : Nat) : VSet := fun i => X i ∨ i = z

theorem avoid_step (step : Step r G X F u v) (hu : u ≠ z) (hv : v ≠ z) :
    Step r G (forbid X z) F u v :=
  ⟨⟨step.src.1, fun bad => Or.elim bad step.src.2 hu⟩,
    ⟨step.dst.1, fun bad => Or.elim bad step.dst.2 hv⟩, step.edge⟩

theorem connected_without (closed : AffClosed lab (Step r G X F) a b)
    (alive : Alive r X a) (az : a ≠ z) (bz : b ≠ z) :
    Reach r G (forbid X z) F a b := by
  have cut : SeparatedAt (Step r G X F) (Reach r G (forbid X z) F a) z :=
    fun u v step hu hv => reach_cut r G (forbid X z) F a u v (avoid_step step hu hv)
  have same := same_side_after closed cut (fun eq => az (lab_injective _ _ eq))
    (fun eq => bz (lab_injective _ _ eq))
  exact same.mp (reaches_self ⟨alive.1, fun bad => Or.elim bad alive.2 az⟩)

theorem path_transport (source : Alive r X s → Alive r Y s)
    (sub : ∀ u v, Step r G X F u v → Step r K Y F u v)
    (path : Path r G X F s q vs n) : Path r K Y F s q vs n := by
  induction path with
  | start ok => exact .start (source ok)
  | snoc _ step fresh ih => exact .snoc ih (sub _ _ step) fresh

theorem avoid_path (closed : AffClosed lab (Step r G X F) a b)
    (alive : Alive r X a) (az : a ≠ z) (bz : b ≠ z) :
    ∃ vs n, Path r G X F a b vs n ∧ z ∉ vs := by
  obtain ⟨vs, n, path⟩ := connected_without closed alive az bz
  have alive' (u : Nat) (hu : Alive r (forbid X z) u) : Alive r X u :=
    ⟨hu.1, fun bad => hu.2 (Or.inl bad)⟩
  refine ⟨vs, n, path_transport (alive' a)
    (fun u v edge => ⟨alive' u edge.src, alive' v edge.dst, edge.edge⟩) path, ?_⟩
  intro hit
  exact (reach_live (prefix_reach path hit)).2 (Or.inr rfl)

/-! ## Unique parity on two-colored supports -/

/-- Return zero for equal Boolean values and one for unequal values. -/
def shade (x y : Bool) : Nat := if x = y then 0 else 1

private theorem shade_flip (x y z : Bool) (ne : y ≠ z) :
    shade x y + shade x z = 1 := by
  cases x <;> cases y <;> cases z <;> simp_all [shade]

theorem path_shade (color : Proper (Step r G X F) c) (path : Path r G X F s q vs n) :
    n % 2 = shade (c s) (c q) := by
  induction path with
  | start => simp [shade]
  | snoc prev edge fresh ih =>
    have diff := color _ _ edge (fun eq => fresh (eq ▸ last_mem prev))
    have flip := shade_flip (c s) _ _ diff
    omega

theorem unique_parity {i j : Nat} (color : Proper (Step r G X F) c)
    (left : HasParity r G X F s q i) (right : HasParity r G X F s q j) : i = j := by
  obtain ⟨_, _, p₁, h₁⟩ := left
  obtain ⟨_, _, p₂, h₂⟩ := right
  exact (h₁.symm.trans (path_shade color p₁)).trans ((path_shade color p₂).symm.trans h₂)

/-- The surviving steps of G are those of K together with the unordered endpoint pair of e. -/
def Insertion (r : Nat) (G K : Graph) (X : VSet) (F : Graph) (e : Copy) : Prop :=
  ∀ u v, Step r G X F u v ↔ Step r K X F u v ∨ Ends e u v

theorem proper_insert (changeStep : Insertion r G K X F e)
    (closed : AffClosed lab (Step r K X F) e.lo e.hi)
    (color : Proper (Step r K X F) c) : Proper (Step r G X F) c := by
  intro u v edge ne
  rcases (changeStep _ _).mp edge with old | ⟨left, right⟩ | ⟨left, right⟩
  · exact color _ _ old ne
  · subst u
    subst v
    exact opposite closed color (fun eq => ne (lab_injective _ _ eq))
  · subst u
    subst v
    exact Ne.symm (opposite closed color (fun eq => ne (lab_injective _ _ eq).symm))

/-- A reachability cut from any source cannot separate the inserted ends. -/
theorem recover_reach (changeStep : Insertion r G K X F e)
    (closed : AffClosed lab (Step r K X F) e.lo e.hi)
    (path : Path r G X F s q vs n) : Reach r K X F s q := by
  have same := same_side closed (reach_cut r K X F s)
  induction path with
  | start ok => exact reaches_self ok
  | snoc _ edge _ ih =>
    rcases (changeStep _ _).mp edge with old | ⟨left, right⟩ | ⟨left, right⟩
    · exact reach_step ih old
    · exact right ▸ same.mp (left.symm ▸ ih)
    · exact left ▸ same.mpr (right.symm ▸ ih)

theorem insertion_bipartite (changeStep : Insertion r G K X F e)
    (closed : AffClosed lab (Step r K X F) e.lo e.hi)
    (color : Proper (Step r K X F) c) (s q p : Nat) :
    HasParity r G X F s q p ↔ HasParity r K X F s q p := by
  constructor
  · rintro ⟨_, _, path, eq⟩
    obtain ⟨vs', n', path'⟩ := recover_reach changeStep closed path
    exact ⟨vs', n', path', (path_shade color path').trans
      ((path_shade (proper_insert changeStep closed color) path).symm.trans eq)⟩
  · rintro ⟨vs, n, path, eq⟩
    exact ⟨vs, n, path_transport id (fun u v h => (changeStep u v).mpr (.inl h)) path, eq⟩

/-! ## Simultaneous restriction at all attachments -/

/-- The map fixes U. Each edge with an endpoint outside U lies over one
value of the map. Components disjoint from U may be sent to any one point. -/
structure Attached (H : Rel) (U : VSet) (anchor : Nat → Nat) : Prop where
  /-- Every vertex of U is its own anchor. -/
  fixed : ∀ u, U u → anchor u = u
  /-- Both ends of every edge of H with at least one endpoint outside U have the same anchor. -/
  same : ∀ u v, H u v → ¬ (U u ∧ U v) → anchor u = anchor v

variable {anchor : Nat → Nat}

/-- The formula also works in unrelated components. No matrix division
and no compatibility between different attachments are needed. -/
theorem shrink_attached (closed : AffClosed t H a b) (atU : Attached H U anchor)
    (ha : U a) (hb : U b) : AffClosed t (induced H U) a b := by
  intro A B ok
  let C : Label := fun u => A (anchor u)+(t u-t (anchor u))*B (anchor u)
  let D : Label := fun u => B (anchor u)
  have agree (u v : Nat) (hu : U u) (hv : U v) :
      AffEq t C D u v ↔ AffEq t A B u v := by
    simp [AffEq, C, D, atU.fixed u hu, atU.fixed v hv]
  have full (u v : Nat) (edge : H u v) : AffEq t C D u v := by
    by_cases both : U u ∧ U v
    · exact (agree u v both.1 both.2).mpr (ok u v ⟨both.1, both.2, edge⟩)
    unfold AffEq C D
    rw [atU.same u v edge both, Int.sub_mul, Int.sub_mul]
    omega
  exact (agree a b ha hb).mp (closed C D full)

/-- Mask vertices outside a block. This auxiliary mask has no fault budget. -/
def mask (X U : VSet) : VSet := fun x => X x ∨ ¬ U x

theorem alive_mask : Alive r (mask X U) u ↔ Alive r X u ∧ U u := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun bad => h.2 (Or.inl bad)⟩,
      Classical.byContradiction (fun bad => h.2 (Or.inr bad))⟩
  · rintro ⟨live, hu⟩
    exact ⟨live.1, fun bad => Or.elim bad live.2 (fun outside => outside hu)⟩

theorem step_mask : Step r G (mask X U) F u v ↔ induced (Step r G X F) U u v := by
  constructor
  · intro step
    obtain ⟨lu, hu⟩ := alive_mask.mp step.src
    obtain ⟨lv, hv⟩ := alive_mask.mp step.dst
    exact ⟨hu, hv, lu, lv, step.edge⟩
  · rintro ⟨hu, hv, step⟩
    exact ⟨alive_mask.mpr ⟨step.src, hu⟩, alive_mask.mpr ⟨step.dst, hv⟩, step.edge⟩

theorem block_closed (closed : AffClosed t (Step r K X F) a b)
    (atU : Attached (Step r K X F) U anchor) (ha : U a) (hb : U b) :
    AffClosed t (Step r K (mask X U) F) a b := by
  intro A B ok
  exact shrink_attached closed atU ha hb A B (fun u v edge => ok u v (step_mask.mpr edge))

private theorem ends_inside (lo : U e.lo) (hi : U e.hi) (ends : Ends e u v) :
    U u ∧ U v := by
  rcases ends with ⟨left, right⟩ | ⟨left, right⟩
  · exact ⟨left ▸ lo, right ▸ hi⟩
  · exact ⟨right ▸ hi, left ▸ lo⟩

theorem Insertion.block (ins : Insertion r G K X F e) (lo : U e.lo) (hi : U e.hi) :
    Insertion r G K (mask X U) F e := by
  intro u v
  constructor
  · intro step
    obtain ⟨hu, hv, orig⟩ := step_mask.mp step
    rcases (ins u v).mp orig with old | ends
    · exact .inl (step_mask.mpr ⟨hu, hv, old⟩)
    · exact .inr ends
  · rintro (step | ends)
    · obtain ⟨hu, hv, old⟩ := step_mask.mp step
      exact step_mask.mpr ⟨hu, hv, (ins u v).mpr (.inl old)⟩
    · obtain ⟨hu, hv⟩ := ends_inside lo hi ends
      exact step_mask.mpr ⟨hu, hv, (ins u v).mpr (.inr ends)⟩

theorem Insertion.attached (ins : Insertion r G K X F e)
    (atU : Attached (Step r K X F) U anchor) (lo : U e.lo) (hi : U e.hi) :
    Attached (Step r G X F) U anchor := by
  refine ⟨atU.fixed, ?_⟩
  intro u v step outer
  rcases (ins u v).mp step with old | ends
  · exact atU.same u v old outer
  · exact False.elim (outer (ends_inside lo hi ends))

/-! ## Simple path replacement in an attached block -/

/-- If a simple path has left U, its present attachment has already been
visited. Returning to U along another step would violate freshness. -/
theorem visited_anchor (atU : Attached (Step r G X F) U anchor)
    (path : Path r G X F s q vs n) (out : ¬ U q) (hit : ∃ x, x ∈ vs ∧ U x) :
    anchor q ∈ vs := by
  induction path with
  | start =>
    obtain ⟨x, hx, inside⟩ := hit
    exact False.elim (out (List.mem_singleton.mp hx ▸ inside))
  | @snoc u v ys k prev edge _ ih =>
    have eq := atU.same u v edge (fun both => out both.2)
    apply List.mem_cons_of_mem
    rw [← eq]
    by_cases hu : U u
    · rw [atU.fixed u hu]
      exact last_mem prev
    · apply ih hu
      obtain ⟨x, hx, inside⟩ := hit
      refine ⟨x, ?_, inside⟩
      exact (List.mem_cons.mp hx).resolve_left (fun h => out (h ▸ inside))

theorem before_entry (atU : Attached (Step r G X F) U anchor)
    (prev : Path r G X F s u vs n) (edge : Step r G X F u v) (fresh : v ∉ vs)
    (out : ¬ U u) (inside : U v) : ∀ x, x ∈ vs → ¬ U x := by
  intro x hx hu
  have hit := visited_anchor atU prev out ⟨x, hx, hu⟩
  rw [atU.same u v edge (fun h => out h.1), atU.fixed v inside] at hit
  exact fresh hit

private theorem unchanged_prefix (ins : Insertion r G K X F e) (lo : U e.lo) (hi : U e.hi)
    (path : Path r G X F s q vs n) (out : ∀ x, x ∈ vs → ¬ U x) :
    Path r K X F s q vs n := by
  induction path with
  | start live => exact .start live
  | @snoc u v _ _ _ edge fresh ih =>
    have old := (ins _ _).mp edge
    refine .snoc (ih (fun x hx => out x (List.mem_cons_of_mem _ hx))) ?_ fresh
    exact old.resolve_right (fun ends => out v (by simp) (ends_inside lo hi ends).2)

/-- Decompose a path ending in U into an unchanged prefix meeting U only
at its last vertex, and an entirely internal path (possibly trivial). -/
theorem entry_split (ins : Insertion r G K X F e) (lo : U e.lo) (hi : U e.hi)
    (atU : Attached (Step r G X F) U anchor) (path : Path r G X F s q vs n) (hq : U q) :
    ∃ x ys zs i j, Path r K X F s x ys i ∧ (∀ w, w ∈ ys → U w → w = x) ∧
      Path r G (mask X U) F x q zs j ∧ n = i+j ∧
      (∀ w, w ∈ ys → w ∈ vs) ∧ (∀ w, w ∈ zs → w ∈ vs) := by
  induction path with
  | start live =>
    exact ⟨s, [s], [s], 0, 0, .start live, fun _ hw _ => List.mem_singleton.mp hw,
      .start (alive_mask.mpr ⟨live, hq⟩), rfl, fun _ h => h, fun _ h => h⟩
  | @snoc u v ws k prev edge fresh ih =>
    by_cases hu : U u
    · obtain ⟨x, ys, zs, i, j, first, only, inside, len, sy, sz⟩ := ih hu
      refine ⟨x, ys, v :: zs, i, j+1, first, only,
        .snoc inside (step_mask.mpr ⟨hu, hq, edge⟩) (fun h => fresh (sz _ h)), by omega,
        fun _ h => List.mem_cons_of_mem _ (sy _ h), ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with eq | h
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (sz _ h)
    · have out := before_entry atU prev edge fresh hu hq
      have old := ((ins u v).mp edge).resolve_right (fun ends => hu (ends_inside lo hi ends).1)
      refine ⟨v, v :: ws, [v], k+1, 0,
        .snoc (unchanged_prefix ins lo hi prev out) old fresh, ?_,
        .start (alive_mask.mpr ⟨edge.dst, hq⟩), rfl, fun _ h => h, ?_⟩
      · intro w hw inside
        exact (List.mem_cons.mp hw).resolve_right (fun h => out w h inside)
      · intro w hw
        exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hw))

/-- Joining at x cannot repeat a prefix vertex other than the shared
contact. The resulting path uses no new vertex outside U. -/
theorem append_inside {x i j : Nat} {ys zs : List Nat}
    (first : Path r K X F s x ys i) (only : ∀ w, w ∈ ys → U w → w = x)
    (inside : Path r K (mask X U) F x q zs j) :
    ∃ ws, Path r K X F s q ws (i+j) ∧ (∀ w, w ∈ ws → w ∈ ys ∨ w ∈ zs) := by
  induction inside with
  | start => exact ⟨ys, first, fun _ h => .inl h⟩
  | @snoc u v vs n prev edge fresh ih =>
    obtain ⟨ws, joined, sub⟩ := ih
    obtain ⟨_, hv, old⟩ := step_mask.mp edge
    have new : v ∉ ws := by
      intro hit
      rcases sub v hit with h | h
      · exact fresh ((only v h hv).symm ▸ prev.source_mem)
      · exact fresh h
    refine ⟨v :: ws, .snoc joined old new, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq | h
    · exact .inr (List.mem_cons.mpr (.inl eq))
    · rcases sub w h with h' | h'
      · exact .inl h'
      · exact .inr (List.mem_cons_of_mem _ h')

/-- This premise concerns simple paths in the block only. -/
def LocalRecovery (r : Nat) (G K : Graph) (X U : VSet) (F : Graph) : Prop :=
  ∀ s q p, HasParity r G (mask X U) F s q p → HasParity r K (mask X U) F s q p

theorem recover_inside (ins : Insertion r G K X F e) (lo : U e.lo) (hi : U e.hi)
    (atU : Attached (Step r G X F) U anchor) (recover : LocalRecovery r G K X U F)
    (path : Path r G X F s q vs n) (hq : U q) :
    ∃ ws k, Path r K X F s q ws k ∧ k % 2 = n % 2 ∧ (∀ w, w ∈ ws → ¬ U w → w ∈ vs) := by
  obtain ⟨x, ys, zs, i, j, first, only, inside, len, sy, _⟩ :=
    entry_split ins lo hi atU path hq
  obtain ⟨zs', j', alt, parity⟩ := recover x q (j%2) ⟨zs, j, inside, rfl⟩
  obtain ⟨ws, joined, sub⟩ := append_inside first only alt
  refine ⟨ws, i+j', joined, by omega, ?_⟩
  intro w hw out
  rcases sub w hw with h | h
  · exact sy w h
  · exact False.elim (out (alive_mask.mp (reach_live (prefix_reach alt h))).2)

/-- An external suffix remains fresh after replacing the internal path,
because no new vertex outside U has been used. -/
theorem recover_attached (ins : Insertion r G K X F e) (lo : U e.lo) (hi : U e.hi)
    (atU : Attached (Step r G X F) U anchor) (recover : LocalRecovery r G K X U F)
    (path : Path r G X F s q vs n) :
    ∃ ws k, Path r K X F s q ws k ∧ k % 2 = n % 2 ∧ (∀ w, w ∈ ws → ¬ U w → w ∈ vs) := by
  induction path with
  | start live => exact ⟨[s], 0, .start live, rfl, fun _ h _ => h⟩
  | @snoc u v ys k prev edge fresh ih =>
    by_cases hv : U v
    · exact recover_inside ins lo hi atU recover (.snoc prev edge fresh) hv
    obtain ⟨ws, l, rebuilt, parity, keep⟩ := ih
    have old := ((ins u v).mp edge).resolve_right (fun ends => hv (ends_inside lo hi ends).2)
    refine ⟨v :: ws, l+1, .snoc rebuilt old (fun h => fresh (keep v h hv)), by omega, ?_⟩
    intro w hw out
    rcases List.mem_cons.mp hw with eq | earlier
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (keep w earlier out)

theorem insertion_attached (ins : Insertion r G K X F e) (lo : U e.lo) (hi : U e.hi)
    (atU : Attached (Step r K X F) U anchor) (recover : LocalRecovery r G K X U F)
    (s q p : Nat) : HasParity r G X F s q p ↔ HasParity r K X F s q p := by
  constructor
  · rintro ⟨_, _, path, eq⟩
    obtain ⟨ws, k, rebuilt, parity, _⟩ :=
      recover_attached ins lo hi (ins.attached atU lo hi) recover path
    exact ⟨ws, k, rebuilt, parity.trans eq⟩
  · rintro ⟨vs, n, path, eq⟩
    exact ⟨vs, n, path_transport id (fun u v h => (ins u v).mpr (.inl h)) path, eq⟩

/-- Exterior branches may contain arbitrary odd cycles. -/
theorem insertion_bipartite_block (ins : Insertion r G K X F e)
    (closed : AffClosed lab (Step r K X F) e.lo e.hi)
    (lo : U e.lo) (hi : U e.hi) (atU : Attached (Step r K X F) U anchor)
    (color : Proper (induced (Step r K X F) U) c) (s q p : Nat) :
    HasParity r G X F s q p ↔ HasParity r K X F s q p := by
  refine insertion_attached ins lo hi atU ?_ s q p
  intro x y i
  have proper : Proper (Step r K (mask X U) F) c :=
    fun u v edge => color u v (step_mask.mp edge)
  exact (insertion_bipartite (ins.block lo hi) (block_closed closed atU lo hi)
    proper x y i).mp

/-! ## Extracting a block by finite descent -/

/-- The removed point z may also lie outside U. -/
def NoCut (H : Rel) (U : VSet) : Prop :=
  ∀ z W, SeparatedAt (induced H U) W z →
    ∀ x y, U x → U y → x ≠ z → y ≠ z → W x → W y

/-- Keep the vertices of U that equal z or belong to W. -/
def trim (U W : VSet) (z : Nat) : VSet := fun x => U x ∧ (x = z ∨ W x)

theorem Attached.trimmed {W : VSet} (atU : Attached H U anchor)
    (cut : SeparatedAt (induced H U) W z) :
    ∃ anchor', Attached H (trim U W z) anchor' := by
  classical
  let route := fun x => if W x then x else z
  refine ⟨fun x => route (anchor x), ?_, ?_⟩
  · intro x hx
    change route (anchor x) = x
    rw [atU.fixed x hx.1]
    rcases hx.2 with eq | hw
    · subst x
      simp [route]
    · simp [route, hw]
  · intro u v edge different
    change route (anchor u) = route (anchor v)
    by_cases both : U u ∧ U v
    · rw [atU.fixed u both.1, atU.fixed v both.2]
      have prev := cut u v ⟨both.1, both.2, edge⟩
      have reachZ (x : Nat) (guard : W x → x = z) : route x = z := by
        by_cases h : W x
        · unfold route
          rw [ite_eq_left h]
          exact guard h
        · simp [route, h]
      have left : route u = z := by
        apply reachZ
        intro hu
        apply Classical.byContradiction
        intro uz
        apply different
        refine ⟨⟨both.1, .inr hu⟩, both.2, ?_⟩
        by_cases vz : v = z
        · exact .inl vz
        · exact .inr ((prev uz vz).mp hu)
      have right : route v = z := by
        apply reachZ
        intro hv
        apply Classical.byContradiction
        intro vz
        apply different
        refine ⟨⟨both.1, ?_⟩, both.2, .inr hv⟩
        by_cases uz : u = z
        · exact .inl uz
        · exact .inr ((prev uz vz).mpr hv)
      exact left.trans right.symm
    · rw [atU.same u v edge both]

private theorem find_trim (closed : AffClosed lab (induced H U) a b)
    (ha : U a) (hb : U b) (separates : ¬ NoCut H U) :
    ∃ z W y, SeparatedAt (induced H U) W z ∧ trim U W z a ∧ trim U W z b ∧
      U y ∧ ¬ trim U W z y := by
  apply Classical.byContradiction
  intro impossible
  apply separates
  intro z W cut x y hx hy xz yz wx
  apply Classical.byContradiction
  intro wy
  have same (az : a ≠ z) (bz : b ≠ z) : W a ↔ W b :=
    same_side_after closed cut (fun eq => az (lab_injective _ _ eq))
      (fun eq => bz (lab_injective _ _ eq))
  by_cases keep : (a = z ∨ W a) ∧ (b = z ∨ W b)
  · exact impossible ⟨z, W, y, cut, ⟨ha, keep.1⟩, ⟨hb, keep.2⟩, hy,
      fun h => h.2.elim yz wy⟩
  · have left : a = z ∨ ¬ W a := by
      by_cases az : a = z
      · exact .inl az
      · apply Or.inr
        intro wa
        apply keep
        refine ⟨.inr wa, ?_⟩
        by_cases bz : b = z
        · exact .inl bz
        · exact .inr ((same az bz).mp wa)
    have right : b = z ∨ ¬ W b := by
      by_cases bz : b = z
      · exact .inl bz
      · apply Or.inr
        intro wb
        apply keep
        refine ⟨?_, .inr wb⟩
        by_cases az : a = z
        · exact .inl az
        · exact .inr ((same az bz).mpr wb)
    have cut' : SeparatedAt (induced H U) (fun i => ¬ W i) z :=
      fun u v edge uz vz => not_congr (cut u v edge uz vz)
    exact impossible ⟨z, fun i => ¬ W i, x, cut', ⟨ha, left⟩, ⟨hb, right⟩, hx,
      fun h => h.2.elim xz (fun no => no wx)⟩

/-- Each genuine separation allows us to throw away at least one vertex
while keeping both tested ends and the attachment invariant. -/
theorem extract_core (closed : AffClosed lab H a b) (ha : U a) (hb : U b)
    (atU : Attached H U anchor) (size : AtMost U n) :
    ∃ (W : VSet) (anchor' : Nat → Nat), W a ∧ W b ∧ Attached H W anchor' ∧
      NoCut H W ∧ (∀ x, W x → U x) := by
  induction n generalizing U anchor with
  | zero =>
    obtain ⟨_, small, _⟩ := size
    exact False.elim (Nat.not_lt_zero _ (small a ha))
  | succ n ih =>
    by_cases done : NoCut H U
    · exact ⟨U, anchor, ha, hb, atU, done, fun _ h => h⟩
    obtain ⟨z, W, y, cut, left, right, hy, gone⟩ :=
      find_trim (shrink_attached closed atU ha hb) ha hb done
    obtain ⟨_, atW⟩ := atU.trimmed cut
    have reduced : AtMost (trim U W z) n := by
      have erased : AtMost (fun x => U x ∧ x ≠ y) n := size.erase hy
      obtain ⟨key, bound, inj⟩ := erased
      have sub (x : Nat) (hx : trim U W z x) : U x ∧ x ≠ y :=
        ⟨hx.1, fun eq => gone (eq ▸ hx)⟩
      exact ⟨key, fun x h => bound x (sub x h), fun x u h k => inj x u (sub x h) (sub u k)⟩
    obtain ⟨V, route, va, vb, atV, good, sub⟩ := ih left right atW reduced
    exact ⟨V, route, va, vb, atV, good, fun x hx => (sub x hx).1⟩

/-- A formulation that also tests connectivity without a deletion by
taking z outside the numbered vertex set. -/
def Robust (r : Nat) (K : Graph) (X : VSet) (F : Graph) : Prop :=
  ∀ z s q, Alive r X s → Alive r X q → s ≠ z → q ≠ z → Reach r K (forbid X z) F s q

theorem NoCut.robust (good : NoCut (Step r K X F) U) :
    Robust r K (mask X U) F := by
  intro z s q liveS liveQ sz qz
  let R := Reach r K (forbid (mask X U) z) F s
  have cut : SeparatedAt (induced (Step r K X F) U) R z :=
    fun u v step hu hv => reach_cut r K (forbid (mask X U) z) F s u v
      (avoid_step (step_mask.mpr step) hu hv)
  exact good z R cut s q (alive_mask.mp liveS).2 (alive_mask.mp liveQ).2 sz qz
    (reaches_self ⟨liveS.1, fun bad => Or.elim bad liveS.2 sz⟩)

theorem core_of_closed (closed : AffClosed lab (Step r K X F) a b)
    (left : Alive r X a) (right : Alive r X b) :
    ∃ (U : VSet) (anchor : Nat → Nat), U a ∧ U b ∧ Attached (Step r K X F) U anchor ∧
      Robust r K (mask X U) F ∧ (∀ x, U x → Alive r X x) := by
  have orig : Attached (Step r K X F) (Alive r X) id :=
    ⟨fun _ _ => rfl, fun _ _ step bad => False.elim (bad ⟨step.src, step.dst⟩)⟩
  have size : AtMost (Alive r X) r :=
    ⟨id, fun _ h => h.1, fun _ _ _ _ eq => eq⟩
  obtain ⟨U, route, ha, hb, atU, good, sub⟩ := extract_core closed left right orig size
  exact ⟨U, route, ha, hb, atU, good.robust, sub⟩

/-! ## The remaining purely graph-theoretic implication -/

/-- The second path fact from the insertion argument, stated without an
insertion, dependence, attachment, or affine hypothesis. -/
def OddBlockPaths (r : Nat) (K : Graph) (F : Graph) : Prop :=
  ∀ Y, Robust r K Y F → (¬ ∃ c, Proper (Step r K Y F) c) →
    ∀ x y, Alive r Y x → Alive r Y y → x ≠ y →
      ∀ p, p < 2 → HasParity r K Y F x y p

theorem insertion_of_odd_blocks (fact : OddBlockPaths r K F)
    (ins : Insertion r G K X F e) (closed : AffClosed lab (Step r K X F) e.lo e.hi)
    (s q p : Nat) : HasParity r G X F s q p ↔ HasParity r K X F s q p := by
  have link := (ins e.lo e.hi).mpr (.inr (.inl ⟨rfl, rfl⟩))
  obtain ⟨U, route, lo, hi, atU, robust, _⟩ := core_of_closed closed link.src link.dst
  refine insertion_attached ins lo hi atU ?_ s q p
  intro x y i query
  by_cases colored : ∃ c, Proper (Step r K (mask X U) F) c
  · obtain ⟨c, proper⟩ := colored
    exact (insertion_bipartite (ins.block lo hi) (block_closed closed atU lo hi)
      proper x y i).mp query
  obtain ⟨vs, n, path, eq⟩ := query
  have liveX := reach_live (prefix_reach path path.source_mem)
  have liveY := reach_live (prefix_reach path (last_mem path))
  by_cases same : x = y
  · have zero := path.zero_of_eq same.symm
    subst y
    exact ⟨[x], 0, .start liveX, by omega⟩
  · exact fact _ robust colored x y liveX liveY same i (by omega)

/-- The precise deletion criterion consumed by ParityCover.deletion_cases. -/
def Removable (r f m : Nat) (K : Graph) (e : Copy) : Prop :=
  f+1 < m ∨ ∃ es : List Edge, (∀ d, d ∈ es → other K e d.1 d.2) ∧
    ¬ ParityRankSplit.Independent ((f+3-m)*r) (ParityRankSplit.span (rows r lab es))
      (row r lab (e.lo,e.hi))

theorem bipartite_deletion (bounds : Bounded r G) (sub : ∀ d, K d → G d)
    (legal : Legal r f G X F) (present : K e) (copies : Copies K e m)
    (criterion : Removable r f m K e) (color : Proper (Step r (eraseId K e) X F) c) :
    ∀ s q p, HasParity r K X F s q p ↔ HasParity r (eraseId K e) X F s q p := by
  rcases deletion_cases bounds sub legal present copies criterion with
    ⟨_, preserved⟩ | ⟨_, _, changeStep, closed, _⟩
  · exact preserved
  · exact insertion_bipartite (e := e) changeStep closed color

theorem deletion_of_odd_blocks (fact : OddBlockPaths r (eraseId K e) F)
    (bounds : Bounded r G) (sub : ∀ d, K d → G d)
    (legal : Legal r f G X F) (present : K e) (copies : Copies K e m)
    (criterion : Removable r f m K e) :
    ∀ s q p, HasParity r K X F s q p ↔ HasParity r (eraseId K e) X F s q p := by
  rcases deletion_cases bounds sub legal present copies criterion with
    ⟨_, preserved⟩ | ⟨_, _, changeStep, closed, _⟩
  · exact preserved
  · exact insertion_of_odd_blocks (e := e) fact changeStep closed

theorem extend_bipartite (bounds : Bounded r G) (cert : Certificate r f G K)
    (present : K e) (copies : Copies K e m) (criterion : Removable r f m K e)
    (color : Proper (fun u v => ∃ d, eraseId K e d ∧ Ends d u v) c) :
    Certificate r f G (eraseId K e) := by
  refine ⟨fun d hd => cert.sub d hd.1, ?_⟩
  intro X F legal x y hx hy p
  have restricted : Proper (Step r (eraseId K e) X F) c := by
    intro u v step
    obtain ⟨d, hd, _, ends⟩ := step.edge
    exact color u v ⟨d, hd, ends⟩
  exact (cert.preserve X F legal x y hx hy p).trans
    (bipartite_deletion bounds cert.sub legal present copies criterion restricted x y p)

theorem extend_of_odd_blocks (fact : ∀ F, OddBlockPaths r (eraseId K e) F)
    (bounds : Bounded r G) (cert : Certificate r f G K) (present : K e)
    (copies : Copies K e m) (criterion : Removable r f m K e) :
    Certificate r f G (eraseId K e) := by
  refine ⟨fun d hd => cert.sub d hd.1, ?_⟩
  intro X F legal x y hx hy p
  exact (cert.preserve X F legal x y hx hy p).trans
    (deletion_of_odd_blocks (fact F) bounds cert.sub legal present copies criterion x y p)

/-! ## Actual forward paths and original identity certificates -/

open ParityModel

variable {V E : Type} {S D : E → Prop} {Z : V → Prop} {d : E}

theorem network_avoid (M : Network V E r) (vis : Visible M S Z D d)
    (mixed : Network.Mixed f Z D) {ds : List E} (nd : ds.Nodup)
    (mem : ∀ h, h ∈ ds ↔ S h ∧ M.Meets h (M.src d) (M.dst d))
    {es : List Edge} (listed : ∀ h, h ∈ es → other (image M.code S) (M.code d) h.1 h.2)
    (dep : Dependency r (f+3-ds.length) lab es (M.num (M.src d), M.num (M.dst d)))
    (w : V) (left : M.src d ≠ w) (right : M.dst d ≠ w) :
    ∃ (ys : List V) (hs : List E),
      M.Walk (fun h => S h ∧ h ≠ d) Z D (M.src d) (M.dst d) ys hs ∧
      ys.Nodup ∧ hs.Nodup ∧ w ∉ ys := by
  have closed := network_affine M vis mixed nd mem listed dep
  obtain ⟨vs, n, path, avoids⟩ := avoid_path closed ((M.alive_iff Z _).mpr vis.left)
    (fun eq => left (M.vinj _ w eq)) (fun eq => right (M.vinj _ w eq))
  obtain ⟨ys, hs, walk, simple, fresh, rev, _⟩ := Network.path_iff.mp path
  refine ⟨ys, hs, walk, simple, fresh, ?_⟩
  intro hit
  apply avoids
  rw [← rev]
  exact (Network.reverse_mem w ys).mpr hit

theorem network_extend (M : Network V E r)
    (fact : ∀ F, OddBlockPaths r (eraseId (image M.code S) (M.code d)) F)
    (good : M.Good f S) (present : S d)
    {ds : List E} (nd : ds.Nodup)
    (mem : ∀ h, h ∈ ds ↔ S h ∧ M.Meets h (M.src d) (M.dst d))
    (criterion : Removable r f ds.length (image M.code S) (M.code d)) :
    M.Good f (fun h => S h ∧ h ≠ d) := by
  apply Network.good_iff.mpr
  rw [← erase_image]
  exact extend_of_odd_blocks fact (input_bounds M) (Network.good_iff.mp good)
    ⟨d, present, rfl⟩ (network_copies M nd mem) criterion

end ParityObstruction
end
