/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityLoopless

/-!
# Uniform parity-certificate thresholds on finite incidence structures

The graph is given by its types of vertices and identities and two
endpoint functions. Cardinalities, failures and outputs are expressed
by ordinary lists. No ordering or numbering is part of this input.
-/

@[expose] public section
namespace ParityRaw

open ParityModel ParityForcing ParityLayerBound

variable {V E : Type} {r f μ k p : Nat}
  {src dst : E → V} {S : E → Prop} {X : List V} {F out : List E}
  {s t : V} {vs : List V} {es : List E}

/-! ## The statements use only the original vertex and identity types -/

/-- A list of length r contains every vertex exactly once. -/
def Order (V : Type) (r : Nat) : Prop :=
  ∃ vs : List V, vs.Nodup ∧ (∀ v, v ∈ vs) ∧ vs.length = r

/-- A finite list contains every edge identity exactly once. -/
def FiniteEdges (E : Type) : Prop :=
  ∃ es : List E, es.Nodup ∧ ∀ e, e ∈ es

/-- The two endpoint functions assign u and v to e in either order. -/
def Joins (src dst : E → V) (e : E) (u v : V) : Prop :=
  (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

/-- Multiplicity is counted only at pairs of distinct vertices.
Parallel identities in either orientation share one bound. -/
def Cap (src dst : E → V) (μ : Nat) : Prop :=
  ∀ u v, u ≠ v → ∃ ds : List E, ds.Nodup ∧
    (∀ e, e ∈ ds ↔ Joins src dst e u v) ∧ ds.length ≤ μ

/-- Both lists are in traversal order. Every step names a surviving
identity. The simplicity requirement is applied below to the whole walk. -/
inductive Walk (src dst : E → V) (S : E → Prop) (X : List V) (F : List E)
    (s : V) : V → List V → List E → Prop where
  /-- Start a walk at a vertex outside the failure list with no edges traversed. -/
  | start (ok : s ∉ X) : Walk src dst S X F s s [s] []
  /-- Append a retained surviving edge joining the current vertex to a surviving destination. -/
  | extend {u v : V} {ys : List V} {ds : List E} {e : E}
      (prev : Walk src dst S X F s u ys ds)
      (left : u ∉ X) (right : v ∉ X) (kept : S e) (live : e ∉ F)
      (ends : Joins src dst e u v) :
      Walk src dst S X F s v (ys ++ [v]) (ds ++ [e])

/-- A surviving walk in S from s to t repeats no vertex or edge and has length parity p. -/
def Answer (src dst : E → V) (S : E → Prop) (X : List V) (F : List E)
    (s t : V) (p : Nat) : Prop :=
  ∃ (vs : List V) (ds : List E), Walk src dst S X F s t vs ds ∧
    vs.Nodup ∧ ds.Nodup ∧ ds.length % 2 = p

/-- X and F range independently over original vertex and edge lists,
including failed identities that are not retained in out. -/
def Good (src dst : E → V) (f : Nat) (out : List E) : Prop :=
  ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
    ∀ s t, s ∉ X → t ∉ X → ∀ p, p < 2 →
      (Answer src dst (fun _ => True) X F s t p ↔
        Answer src dst (fun e => e ∈ out) X F s t p)

/-- A duplicate-free list of at most k edges is a parity certificate for budget f. -/
def Fits (src dst : E → V) (f k : Nat) : Prop :=
  ∃ out : List E, out.Nodup ∧ Good src dst f out ∧ out.length ≤ k

/-! ## Cardinalities and existence of an auxiliary encoding -/

private theorem range_unique (r : Nat) : (List.range r).Nodup := by
  induction r with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, Network.nodup_last]
    exact ⟨ih, fun hit => Nat.lt_irrefl n (List.mem_range.mp hit)⟩

theorem vertices (M : Network V E r) : Order V r := by
  have small : AtMost (fun _ : V => True) r :=
    ⟨M.num, fun v _ => M.bound v, fun x y _ _ => M.vinj x y⟩
  obtain ⟨vs, nd, mem, le⟩ := slots_list small
  have all (v : V) : v ∈ vs := (mem v).mpr trivial
  have covers : List.range r ⊆ vs.map M.num := by
    intro i hi
    obtain ⟨v, eq⟩ := M.onto i (List.mem_range.mp hi)
    exact List.mem_map.mpr ⟨v, all v, eq⟩
  have lower := (range_unique r).length_le_of_subset covers
  rw [List.length_range, List.length_map] at lower
  exact ⟨vs, nd, all, Nat.le_antisymm le lower⟩

theorem edges (M : Network V E r) : FiniteEdges E := by
  obtain ⟨_, finite⟩ := M.finite
  obtain ⟨ds, nd, mem, _⟩ := slots_list finite
  exact ⟨ds, nd, fun e => (mem e).mpr trivial⟩

/-- A numbering into r slots obtained from a full list cannot miss a
slot. Erasing a missed slot would fit the r distinct vertices into r-1. -/
theorem Order.number (size : Order V r) :
    ∃ num : V → Nat, (∀ v, num v < r) ∧ (∀ x y, num x = num y → x = y) ∧
      ∀ i, i < r → ∃ v, num v = i := by
  obtain ⟨vs, nd, full, len⟩ := size
  obtain ⟨num, low, distinct⟩ := list_slots vs
  have bound (v : V) : num v < r := len ▸ low v (full v)
  have inj (x y : V) : num x = num y → x = y := distinct x y (full x) (full y)
  refine ⟨num, bound, inj, ?_⟩
  intro i hi
  apply Classical.byContradiction
  intro miss
  have slots : AtMost (fun j : Nat => j < r) r :=
    ⟨id, fun _ h => h, fun _ _ _ _ eq => eq⟩
  have smaller : AtMost (fun j => j < r ∧ j ≠ i) (r-1) := slots.erase hi
  have pulled : AtMost (fun v => num v < r ∧ num v ≠ i) (r-1) := slots_pull inj smaller
  have short := Network.slots_lower (P := fun v => num v < r ∧ num v ≠ i) nd
    (fun v _ => ⟨bound v, fun eq => miss ⟨v, eq⟩⟩) pulled
  omega

theorem represent (src dst : E → V) (size : Order V r) (finite : FiniteEdges E) :
    ∃ M : Network V E r, M.src = src ∧ M.dst = dst := by
  obtain ⟨num, bound, inj, onto⟩ := size.number
  obtain ⟨ds, _, all⟩ := finite
  have slots : AtMost (fun _ : E => True) ds.length :=
    slots_of_list (xs := ds) (fun e => ⟨fun _ => trivial, fun _ => all e⟩) (Nat.le_refl _)
  obtain ⟨M, left, right, _⟩ := Network.encode src dst num bound inj onto ⟨_, slots⟩
  exact ⟨M, left, right⟩

/-! ## Equality of the answers for each individual fault record -/

theorem cap_iff (M : Network V E r) :
    Cap M.src M.dst μ ↔ ParityLoopless.NonloopCap M μ := by
  constructor
  · intro h u v ne
    obtain ⟨ds, _, mem, len⟩ := h u v ne
    exact slots_of_list mem len
  · exact fun h u v ne => slots_list (h u v ne)

theorem walk_iff (M : Network V E r) :
    Walk M.src M.dst S X F s t vs es ↔
      M.Walk S (fun x => x ∈ X) (fun e => e ∈ F) s t vs es := by
  constructor
  · intro walk
    induction walk with
    | start ok => exact .start ok
    | extend _ left right kept live ends ih =>
      exact .extend ih ⟨left, right, kept, live, ends⟩
  · intro walk
    induction walk with
    | start ok => exact .start ok
    | extend _ edge ih =>
      exact .extend ih edge.left edge.right edge.kept edge.live edge.joins

theorem answer_iff (M : Network V E r) :
    Answer M.src M.dst S X F s t p ↔ M.Answer S (fun x => x ∈ X) (fun e => e ∈ F) s t p := by
  constructor
  · rintro ⟨ys, ds, walk, nd, _, bit⟩
    exact ⟨ys, ds, (walk_iff M).mp walk, nd, bit⟩
  · rintro ⟨ys, ds, walk, nd, bit⟩
    exact ⟨ys, ds, (walk_iff M).mpr walk, nd, walk.edge_simple nd, bit⟩

theorem answer_lt (h : Answer src dst S X F s t p) : p < 2 := by
  obtain ⟨_, ds, _, _, _, eq⟩ := h
  rw [← eq]
  exact Nat.mod_lt ds.length (by omega)

theorem good_iff (M : Network V E r) :
    Good M.src M.dst f out ↔ M.Good f (fun e => e ∈ out) := by
  constructor
  · intro good Y D mixed s t hs ht p
    obtain ⟨X, F, nx, nf, vx, ef, total⟩ := mixed
    have eqX : (fun x => x ∈ X) = Y := funext fun x => propext (vx x)
    have eqF : (fun e => e ∈ F) = D := funext fun e => propext (ef e)
    rw [← eqX, ← eqF, ← answer_iff M, ← answer_iff M]
    by_cases small : p < 2
    · exact good X F nx nf total s t (fun hx => hs ((vx _).mp hx))
        (fun hx => ht ((vx _).mp hx)) p small
    · exact ⟨fun h => False.elim (small (answer_lt h)), fun h => False.elim (small (answer_lt h))⟩
  · intro good X F nx nf total s t hs ht p _
    rw [answer_iff M, answer_iff M]
    exact good (fun x => x ∈ X) (fun e => e ∈ F)
      ⟨X, F, nx, nf, fun _ => Iff.rfl, fun _ => Iff.rfl, total⟩ s t hs ht p

theorem fits_iff (M : Network V E r) : Fits M.src M.dst f k ↔ M.Fits f k := by
  constructor
  · rintro ⟨ds, _, good, len⟩
    exact ⟨ds, (good_iff M).mp good, len⟩
  · rintro ⟨ds, good, len⟩
    obtain ⟨ys, nd, mem, short⟩ := slots_list (list_slots ds)
    refine ⟨ys, nd, (good_iff M).mpr ?_, Nat.le_trans short len⟩
    have eq : (fun e => e ∈ ys) = (fun e => e ∈ ds) := funext fun e => propext (mem e)
    rw [eq]
    exact good

theorem encoding_independent {q : Nat} (M : Network V E r) (N : Network V E q)
    (left : M.src = N.src) (right : M.dst = N.dst) :
    M.Fits f k ↔ N.Fits f k := by
  rw [← fits_iff M, ← fits_iff N, left, right]

/-! ## An individual input and a family attaining the threshold -/

/-- The output has no repeated identities and no loops. Input loops are
allowed and remain eligible as failures. -/
theorem output (src dst : E → V) (size : Order V r) (finite : FiniteEdges E)
    (cap : Cap src dst μ) (f : Nat) :
    ∃ out : List E, out.Nodup ∧ (∀ e, e ∈ out → src e ≠ dst e) ∧
      Good src dst f out ∧ out.length ≤ ParitySharp.value r f μ := by
  obtain ⟨M, left, right⟩ := represent src dst size finite
  subst src
  subst dst
  obtain ⟨ds, nd, clean, good, len⟩ :=
    ParityLoopless.network_output M f ((cap_iff M).mp cap)
  exact ⟨ds, nd, clean, (good_iff M).mpr good, len⟩

theorem minimum_no_loops (size : Order V r) (finite : FiniteEdges E)
    (good : Good src dst f out) (minimum : ∀ k, Fits src dst f k → out.length ≤ k) :
    ∀ e, e ∈ out → src e ≠ dst e := by
  obtain ⟨M, left, right⟩ := represent src dst size finite
  subst src
  subst dst
  exact ParityLoopless.minimum_no_loops M ((good_iff M).mp good)
    (fun k h => minimum k ((fits_iff M).mpr h))

/-- In the full graph before failures each pair has a simple path of at most two edges. -/
def TwoSteps (src dst : E → V) : Prop :=
  ∀ x y, ∃ vs ds, Walk src dst (fun _ => True) [] [] x y vs ds ∧
    vs.Nodup ∧ ds.Nodup ∧ ds.length ≤ 2

/-- A loopless graph of order r and cap mu forces every edge and attains the sharp bound. -/
structure Attains (src dst : E → V) (r f μ : Nat) : Prop where
  /-- The graph has exactly r vertices. -/
  order : Order V r
  /-- The set of edge identities is finite. -/
  finite : FiniteEdges E
  /-- Each edge has distinct endpoints. -/
  loopless : ∀ e, src e ≠ dst e
  /-- At most mu identities join any two distinct vertices, counting both endpoint orders. -/
  cap : Cap src dst μ
  /-- Before failures each vertex pair has a simple path of at most two edges. -/
  short : TwoSteps src dst
  /-- The number of input edge identities equals the sharp bound for r, f and mu. -/
  edges : ∃ ds : List E, ds.Nodup ∧ (∀ e, e ∈ ds) ∧ ds.length = ParitySharp.value r f μ
  /-- Every list preserving all required parity answers contains every input identity. -/
  necessary : ∀ out, Good src dst f out → ∀ e, e ∈ out
  /-- A certificate of size at most k exists exactly when k reaches or exceeds the sharp bound. -/
  threshold : ∀ k, Fits src dst f k ↔ ParitySharp.value r f μ ≤ k

theorem transfer (M : Network V E r) (h : M.Attains f μ (ParitySharp.value r f μ)) :
    Attains M.src M.dst r f μ := by
  refine ⟨vertices M, edges M, h.loopless, (cap_iff M).mpr (fun u v _ => h.cap u v),
    ?_, h.edges, fun _ good => h.necessary _ ((good_iff M).mp good),
    fun k => (fits_iff M).trans (h.threshold k)⟩
  intro x y
  obtain ⟨ys, ds, walk, nd, clean, len⟩ := h.short x y
  refine ⟨ys, ds, (walk_iff M).mpr ?_, nd, clean, len⟩
  have vx : (fun v : V => v ∈ ([] : List V)) = (fun _ => False) := by
    funext v
    simp
  have ef : (fun e : E => e ∈ ([] : List E)) = (fun _ => False) := by
    funext e
    simp
  rw [vx, ef]
  exact walk

/-- One loopless input with all identities forced, simultaneously for
all certificate budgets. For zero cap the threshold is already zero. -/
theorem witness (r f : Nat) (pos : 0 < μ) :
    ∃ (V E : Type) (src dst : E → V), Attains src dst r f μ := by
  obtain ⟨_, _, actual, _⟩ := ParitySharp.sharp r f pos
  obtain ⟨M, _, attains⟩ := Network.transfer actual.endpoints actual.cap actual.short
    actual.nodup actual.listed actual.length_eq actual.full
  exact ⟨_, _, M.src, M.dst, transfer M attains⟩

/-! ## Exact uniform budgets without a numbering in the hypotheses -/

theorem uniform_iff (r f μ k : Nat) :
    (∀ (V E : Type) (src dst : E → V), Order V r → FiniteEdges E →
      Cap src dst μ → Fits src dst f k) ↔ ParitySharp.value r f μ ≤ k := by
  constructor
  · intro all
    apply (ParityLoopless.network_uniform_iff r f μ k).mp
    intro V E M cap
    exact (fits_iff M).mp (all V E M.src M.dst (vertices M) (edges M) ((cap_iff M).mpr cap))
  · intro le V E src dst size finite cap
    obtain ⟨ds, nd, _, good, len⟩ := output src dst size finite cap f
    exact ⟨ds, nd, good, Nat.le_trans len le⟩

theorem uncapped_iff (r f k : Nat) :
    (∀ (V E : Type) (src dst : E → V), Order V r → FiniteEdges E →
      Fits src dst f k) ↔ optimum r (f+2) (fun i => f+3-i) ≤ k := by
  constructor
  · intro all
    apply (ParityGreedy.network_uncapped_iff r f k).mp
    intro V E M
    exact (fits_iff M).mp (all V E M.src M.dst (vertices M) (edges M))
  · intro le V E src dst size finite
    obtain ⟨M, left, right⟩ := represent src dst size finite
    subst src
    subst dst
    exact (fits_iff M).mpr ((ParityGreedy.network_uncapped_iff r f k).mpr le V E M)

/-- Sharpness persists under both restrictions on the input. -/
theorem two_steps_iff (r f μ k : Nat) :
    (∀ (V E : Type) (src dst : E → V), Order V r → FiniteEdges E →
      (∀ e, src e ≠ dst e) → TwoSteps src dst → Cap src dst μ →
      Fits src dst f k) ↔ ParitySharp.value r f μ ≤ k := by
  constructor
  · intro all
    by_cases pos : 0 < μ
    · obtain ⟨V, E, src, dst, h⟩ := witness r f pos
      exact (h.threshold k).mp (all V E src dst h.order h.finite h.loopless h.short h.cap)
    · rw [show μ = 0 by omega, ParityLoopless.value_zero]
      exact Nat.zero_le _
  · intro le V E src dst size finite _ _ cap
    exact (uniform_iff r f μ k).mpr le V E src dst size finite cap

theorem simple_iff (r f k : Nat) :
    (∀ (V E : Type) (src dst : E → V), Order V r → FiniteEdges E →
      (∀ e, src e ≠ dst e) → Cap src dst 1 → Fits src dst f k) ↔
      volume r (min (f+2) r) ≤ k := by
  have eq : ParitySharp.value r f 1 = volume r (min (f+2) r) := by
    rw [ParitySharp.value, simple_value]
  rw [← eq]
  constructor
  · intro all
    exact (two_steps_iff r f 1 k).mp (fun V E src dst size finite clean _ =>
      all V E src dst size finite clean)
  · intro le V E src dst size finite _ cap
    exact (uniform_iff r f 1 k).mpr le V E src dst size finite cap

end ParityRaw
end
