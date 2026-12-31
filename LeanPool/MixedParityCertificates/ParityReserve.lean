/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityCommon

/-!
# Redundant common neighborhoods reduce the required parallel copies

If a surviving adjacency disappears, at least q failures concern that
one unordered pair. For any fixed query these failures together block at
most one candidate common neighbor. Each remaining failure blocks at most
one more candidate. Thus t common neighbors suffice when q + t ≥ f + 2.
-/

@[expose] public section
namespace ParityReserve

open ParityRaw ParityCommon

variable {V E : Type} {src dst : E → V} {S T : E → Prop}
  {a b x y z u : V} {X : List V} {out F lost rest : List E} {t q f : Nat}

/-- Each pair has its own list of t or more distinct common neighbors.
Both adjacencies are required before failures, in the indicated support. -/
def Redundant (src dst : E → V) (S : E → Prop) (t : Nat) : Prop :=
  ∀ x y, x ≠ y → ∃ ns : List V, ns.Nodup ∧ t ≤ ns.length ∧
    ∀ z, z ∈ ns → Adj src dst S [] [] x z ∧ Adj src dst S [] [] y z

/-- On each nonloop pair, keep all identities or at least q distinct
ones. Repeating an identity in the output never increases the reserve. -/
def Reserve (src dst : E → V) (out : List E) (q : Nat) : Prop :=
  ∀ x y, x ≠ y →
    (∀ e, Joins src dst e x y → e ∈ out) ∨
    (∃ es : List E, es.Nodup ∧ q ≤ es.length ∧
      ∀ e, e ∈ es → e ∈ out ∧ Joins src dst e x y)

/-- Literal min(m,q) formulation, with complete duplicate-free lists for
the input and retained identities on each unordered nonloop pair. -/
def CountBound (src dst : E → V) (out : List E) (q : Nat) : Prop :=
  ∀ x y, x ≠ y → ∃ all kept : List E,
    all.Nodup ∧ (∀ e, e ∈ all ↔ Joins src dst e x y) ∧
    kept.Nodup ∧ (∀ e, e ∈ kept ↔ e ∈ out ∧ Joins src dst e x y) ∧
    min all.length q ≤ kept.length

private theorem nodup_filter {α : Type} {xs : List α} (pick : α → Bool)
    (nd : xs.Nodup) : (xs.filter pick).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => fresh (List.mem_filter.mp h).1, ih rest⟩
    · exact ih rest

theorem CountBound.reserve (bound : CountBound src dst out q) :
    Reserve src dst out q := by
  intro x y ne
  obtain ⟨all, kept, _, full, nd, mem, enough⟩ := bound x y ne
  by_cases many : q ≤ kept.length
  · exact Or.inr ⟨kept, nd, many, fun e => (mem e).mp⟩
  · refine Or.inl ?_
    intro e he
    apply Classical.byContradiction
    intro missing
    have unique : (e :: kept).Nodup :=
      List.nodup_cons.mpr ⟨fun h => missing ((mem e).mp h).1, nd⟩
    have sub : e :: kept ⊆ all := by
      intro c hc
      apply (full c).mpr
      rcases List.mem_cons.mp hc with eq | tail
      · exact eq.symm ▸ he
      · exact ((mem c).mp tail).2
    have impossible := unique.length_le_of_subset sub
    rw [List.length_cons] at impossible
    omega

theorem Reserve.counts (R : Reserve src dst out q) (finite : FiniteEdges E) :
    CountBound src dst out q := by
  classical
  obtain ⟨es, nd, full⟩ := finite
  intro x y ne
  let all := es.filter (fun e => decide (Joins src dst e x y))
  let kept := all.filter (fun e => decide (e ∈ out))
  have na : all.Nodup := nodup_filter _ nd
  have nk : kept.Nodup := nodup_filter _ na
  have input (e : E) : e ∈ all ↔ Joins src dst e x y := by
    simp [all, full e]
  have output (e : E) : e ∈ kept ↔ e ∈ out ∧ Joins src dst e x y := by
    simp [kept, input, and_comm]
  refine ⟨all, kept, na, input, nk, output, ?_⟩
  rcases R x y ne with every | ⟨ds, unique, size, members⟩
  · have sub : all ⊆ kept := by
      intro e he
      have hit := (input e).mp he
      exact (output e).mpr ⟨every e hit, hit⟩
    have le := na.length_le_of_subset sub
    omega
  · have sub : ds ⊆ kept := by
      intro e he
      exact (output e).mpr (members e he)
    have le := unique.length_le_of_subset sub
    omega

theorem count_iff (finite : FiniteEdges E) :
    CountBound src dst out q ↔ Reserve src dst out q :=
  ⟨CountBound.reserve, fun R => R.counts finite⟩

theorem Redundant.mono (h : Redundant src dst S t) (cover : Covers src dst S T [] []) :
    Redundant src dst T t := by
  intro x y ne
  obtain ⟨ns, nd, size, good⟩ := h x y ne
  refine ⟨ns, nd, size, ?_⟩
  intro z hz
  obtain ⟨l, r⟩ := good z hz
  exact ⟨cover x z l, cover y z r⟩

theorem Reserve.covers (R : Reserve src dst out q) (pos : 0 < q) :
    Covers src dst (fun _ => True) (fun e => e ∈ out) [] [] := by
  intro x y h
  refine ⟨h.left, h.right, h.ne, ?_⟩
  rcases R x y h.ne with every | ⟨es, _, size, keep⟩
  · obtain ⟨e, _, live, ends⟩ := h.edge
    exact ⟨e, every e ends, live, ends⟩
  · cases es with
    | nil =>
      rw [List.length_nil] at size
      omega
    | cons e tail =>
      obtain ⟨present, hit⟩ := keep e (by simp)
      exact ⟨e, present, by simp, hit⟩

theorem one_iff_covers :
    Reserve src dst out 1 ↔ Covers src dst (fun _ => True) (fun e => e ∈ out) [] [] := by
  constructor
  · exact fun R => R.covers (Nat.zero_lt_succ 0)
  · intro cover x y ne
    by_cases existsEdge : ∃ e, Joins src dst e x y
    · obtain ⟨e, hit⟩ := existsEdge
      have orig : Adj src dst (fun _ => True) [] [] x y :=
        ⟨by simp, by simp, ne, e, trivial, by simp, hit⟩
      obtain ⟨g, keep, _, ends⟩ := (cover x y orig).edge
      refine Or.inr ⟨[g], by simp, by simp, ?_⟩
      intro c hc
      have eq := List.mem_singleton.mp hc
      subst c
      exact ⟨keep, ends⟩
    · exact Or.inl (fun e h => False.elim (existsEdge ⟨e, h⟩))

/-! ## Isolating one lost adjacency in the original failure record -/

theorem Reserve.loss (R : Reserve src dst out q)
    (full : Adj src dst (fun _ => True) X F a b)
    (missing : ¬ Adj src dst (fun e => e ∈ out) X F a b) :
    ∃ lost : List E, lost.Nodup ∧ q ≤ lost.length ∧ lost ⊆ F ∧
      ∀ e, e ∈ lost → Joins src dst e a b := by
  rcases R a b full.ne with every | ⟨es, nd, enough, hit⟩
  · obtain ⟨e, _, live, ends⟩ := full.edge
    exact False.elim (missing ⟨full.left, full.right, full.ne, e, every e ends, live, ends⟩)
  · refine ⟨es, nd, enough, ?_, fun e he => (hit e he).2⟩
    intro e he
    obtain ⟨keep, ends⟩ := hit e he
    exact Classical.byContradiction (fun live =>
      missing ⟨full.left, full.right, full.ne, e, keep, live, ends⟩)

/-- Deleting the charged identities from the failure list leaves a
residual list of size at most |F| - q. -/
theorem residual (nf : F.Nodup) (nd : lost.Nodup) (size : q ≤ lost.length)
    (sub : lost ⊆ F) (pair : ∀ e, e ∈ lost → Joins src dst e a b) :
    ∃ rest : List E, q + rest.length ≤ F.length ∧
      ∀ e, e ∈ F → Joins src dst e a b ∨ e ∈ rest := by
  classical
  let tail := F.filter (fun e => decide (e ∉ lost))
  have mem (e : E) : e ∈ tail ↔ e ∈ F ∧ e ∉ lost := by simp [tail]
  have clean : tail.Nodup := nodup_filter _ nf
  have both : (lost ++ tail).Nodup := by
    refine List.nodup_append.mpr ⟨nd, clean, ?_⟩
    intro e he u hu eq
    exact ((mem u).mp hu).2 (eq ▸ he)
  have inside : lost ++ tail ⊆ F := by
    intro e he
    rcases List.mem_append.mp he with old | later
    · exact sub old
    · exact ((mem e).mp later).1
  have le := both.length_le_of_subset inside
  rw [List.length_append] at le
  refine ⟨tail, by omega, ?_⟩
  intro e he
  by_cases hit : e ∈ lost
  · exact Or.inl (pair e hit)
  · exact Or.inr ((mem e).mpr ⟨he, hit⟩)

/-! ## Charging lost edges to candidate common neighbors -/

section Charges

variable [DecidableEq V]

/-- Only used on edges from x or y to a candidate distinct from both.
On such edges either orientation returns the candidate vertex. -/
private def charge (x y a b : V) := if a = x ∨ a = y then b else a

private theorem both_orders {e : E} (side : u = x ∨ u = y) (xz : x ≠ z) (yz : y ≠ z)
    (edge : Joins src dst e u z) :
    charge x y (src e) (dst e) = z ∧ charge x y (dst e) (src e) = z := by
  have other : ¬ (z = x ∨ z = y) := by
    rintro (eq | eq)
    · exact xz eq.symm
    · exact yz eq.symm
  have forward : charge x y u z = z := by unfold charge; rw [ite_eq_left side]
  have backward : charge x y z u = z := by unfold charge; rw [ite_eq_right other]
  rcases edge with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]
    exact ⟨forward, backward⟩
  · rw [l, r]
    exact ⟨backward, forward⟩

private def blocked (src dst : E → V) (X : List V) (rest : List E)
    (x y a b : V) : List V :=
  X ++ (charge x y a b :: rest.map (fun e => charge x y (src e) (dst e)))

private theorem charged {e : E}
    (cover : ∀ c, c ∈ F → Joins src dst c a b ∨ c ∈ rest)
    (side : u = x ∨ u = y) (xz : x ≠ z) (yz : y ≠ z)
    (edge : Joins src dst e u z) (fail : e ∈ F) :
    z ∈ blocked src dst X rest x y a b := by
  obtain ⟨forward, backward⟩ := both_orders side xz yz edge
  unfold blocked
  refine List.mem_append.mpr (Or.inr (List.mem_cons.mpr ?_))
  rcases cover e fail with pair | single
  · apply Or.inl
    rcases pair with ⟨l, r⟩ | ⟨l, r⟩
    · rw [l, r] at forward
      exact forward.symm
    · rw [l, r] at backward
      exact backward.symm
  · exact Or.inr (List.mem_map.mpr ⟨e, single, forward⟩)

end Charges

/-- All failures on one unordered pair cost a single candidate. Each
remaining failed vertex or identity costs at most one candidate. The
charged list itself need not have distinct elements. -/
theorem Redundant.after (h : Redundant src dst S t)
    (small : X.length + 1 + rest.length < t)
    (cover : ∀ e, e ∈ F → Joins src dst e a b ∨ e ∈ rest) :
    Common src dst S X F := by
  classical
  intro x y hx hy ne
  obtain ⟨ns, nd, size, neighbors⟩ := h x y ne
  let avoid := blocked src dst X rest x y a b
  have short : avoid.length < ns.length := by
    unfold avoid blocked
    rw [List.length_append, List.length_cons, List.length_map]
    omega
  have free : ∃ z, z ∈ ns ∧ z ∉ avoid := by
    apply Classical.byContradiction
    intro none
    have sub : ns ⊆ avoid := by
      intro z hz
      exact Classical.byContradiction (fun miss => none ⟨z, hz, miss⟩)
    exact (Nat.not_le_of_lt short) (nd.length_le_of_subset sub)
  obtain ⟨z, hz, fresh⟩ := free
  have live : z ∉ X := by
    intro hit
    apply fresh
    unfold avoid blocked
    exact List.mem_append.mpr (Or.inl hit)
  obtain ⟨xz, yz⟩ := neighbors z hz
  have survives (u : V) (side : u = x ∨ u = y) (hu : u ∉ X)
      (adj : Adj src dst S [] [] u z) : Adj src dst S X F u z := by
    obtain ⟨e, keep, _, ends⟩ := adj.edge
    refine ⟨hu, live, adj.ne, e, keep, ?_, ends⟩
    intro fail
    exact fresh (charged (X := X) cover side xz.ne yz.ne ends fail)
  exact ⟨z, survives x (Or.inl rfl) hx xz, survives y (Or.inr rfl) hy yz⟩

/-! ## Sufficiency for all mixed failure records -/

/-- The counting argument only needs common neighbors in the selected
support before failures. A lost adjacency supplies the charged pair. -/
theorem common_on_loss (R : Reserve src dst out q)
    (shared : Redundant src dst (fun e => e ∈ out) t)
    (trade : f+2 ≤ q+t) (nf : F.Nodup) (budget : X.length + F.length ≤ f)
    (full : Adj src dst (fun _ => True) X F a b)
    (missing : ¬ Adj src dst (fun e => e ∈ out) X F a b) :
    Common src dst (fun e => e ∈ out) X F := by
  obtain ⟨lost, nd, size, sub, pair⟩ := R.loss full missing
  obtain ⟨rest, bound, cover⟩ := residual nf nd size sub pair
  exact shared.after (X := X) (F := F) (rest := rest) (a := a) (b := b) (by omega) cover

theorem good_of_sum (shared : Redundant src dst (fun _ => True) t)
    (R : Reserve src dst out q) (positive : 0 < q) (trade : f+2 ≤ q+t) :
    Good src dst f out := by
  have kept := shared.mono (R.covers positive)
  apply good_on_loss
  intro X F _ nf budget a b full missing
  exact common_on_loss R kept trade nf budget full missing

/-- The proposed reserve f+2-t. The usual range is 1 ≤ t ≤ f+1.
No lower bound is needed for the implication. -/
theorem good_of_reserve (range : t ≤ f+1)
    (shared : Redundant src dst (fun _ => True) t)
    (R : Reserve src dst out (f+2-t)) : Good src dst f out :=
  good_of_sum (f := f) shared R (by omega) (by omega)

theorem good_of_counts (range : t ≤ f+1)
    (shared : Redundant src dst (fun _ => True) t)
    (bound : CountBound src dst out (f+2-t)) : Good src dst f out :=
  good_of_reserve range shared bound.reserve

/-- Clamping the reserve at one keeps every support edge available
before failures, even for t larger than f+1. -/
theorem good_clamped (shared : Redundant src dst (fun _ => True) t)
    (bound : CountBound src dst out (max 1 (f+2-t))) : Good src dst f out :=
  good_of_sum (f := f) shared bound.reserve (by omega) (by omega)

theorem good_of_one (shared : Redundant src dst (fun _ => True) t) (many : f+1 ≤ t)
    (R : Reserve src dst out 1) : Good src dst f out :=
  good_of_sum (f := f) shared R (by omega) (by omega)

theorem good_of_support (shared : Redundant src dst (fun _ => True) t) (many : f+1 ≤ t)
    (cover : Covers src dst (fun _ => True) (fun e => e ∈ out) [] []) :
    Good src dst f out :=
  good_of_one shared many (one_iff_covers.mpr cover)

/-- For t = 1 the reserve is f+1. The stronger direct argument here
works even without a common neighbor in the original graph. -/
theorem good_of_large_reserve (R : Reserve src dst out q) (large : f < q) :
    Good src dst f out := by
  apply good_on_loss
  intro X F _ _ budget a b full missing
  obtain ⟨_, nd, size, sub, _⟩ := R.loss full missing
  have le := nd.length_le_of_subset sub
  omega

end ParityReserve
end
