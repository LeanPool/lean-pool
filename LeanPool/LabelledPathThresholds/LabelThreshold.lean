/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.LabelledPathThresholds.LabelFaults

/-!
# Exact identity quotas at budgets at least n - 2

Keep only two queried vertices to force direct realizations. Conversely,
spend the excess above n - 2 on an initial list of identity failures.
Every direct value remains available after those failures. The existing
low-budget transfer theorem applies to the remaining network.
-/

@[expose] public section
namespace LabelThreshold

open LabelTransversal

universe u v w z

variable {V : Type u} {E : Type v} {A : Type w} {J : Type z}
    {D : Network V E A} {key : E → J} {vs : List V}
    {U : V → Prop} {P : E → Prop} {s t : V} {a : A} {k f q : Nat}

/-- A direct traversal relates the terminal input to the requested output. -/
def Direct (D : Network V E A) (s t : V) (a : A) (e : E) : Prop :=
  D.src e = s ∧ D.dst e = t ∧ D.act e D.terminal a

/-- After up to k names fail, every value is direct for each ordered pair of distinct vertices. -/
def SurvivingDirect (D : Network V E A) (key : E → J) (k : Nat) : Prop :=
  ∀ B : List J, B.length ≤ k →
    ∀ s t : V, s ≠ t → ∀ a : A,
      ∃ e : E, key e ∉ B ∧ Direct D s t a e

/-- Distinct identities are counted once, even if several of their
traversals realize the same ordered query. -/
def IdentityQuota (D : Network V E A) (key : E → J) (q : Nat) : Prop :=
  ∀ s t : V, s ≠ t → ∀ a : A,
    ∃ L : List J, L.Nodup ∧ L.length = q ∧
      ∀ j ∈ L, ∃ e : E, key e = j ∧ Direct D s t a e

/-- In the individual directed-arc model the witnesses are arcs. -/
def ArcQuota (D : Network V E A) (q : Nat) : Prop :=
  ∀ s t : V, s ≠ t → ∀ a : A,
    ∃ es : List E, es.Nodup ∧ es.length = q ∧ ∀ e ∈ es, Direct D s t a e

theorem identity_quota_id : IdentityQuota D id q ↔ ArcQuota D q := by
  constructor
  · intro h s t ne a
    obtain ⟨L, nd, len, vals⟩ := h s t ne a
    refine ⟨L, nd, len, ?_⟩
    intro e he
    obtain ⟨g, eq, direct⟩ := vals e he
    change g = e at eq
    exact eq ▸ direct
  · intro h s t ne a
    obtain ⟨L, nd, len, vals⟩ := h s t ne a
    exact ⟨L, nd, len, fun e he => ⟨e, rfl, vals e he⟩⟩

/-- A fresh realization against every list of cost at most k is
equivalent to k+1 distinct witnesses. No finiteness of J is needed. -/
theorem direct_iff_quota :
    SurvivingDirect D key k ↔ IdentityQuota D key (k+1) := by
  constructor
  · intro survives s t ne a
    have build (m : Nat) (small : m ≤ k+1) :
        ∃ L : List J, L.Nodup ∧ L.length = m ∧
          ∀ j ∈ L, ∃ e : E, key e = j ∧ Direct D s t a e := by
      induction m with
      | zero => exact ⟨[], List.nodup_nil, rfl, by simp⟩
      | succ m ih =>
        obtain ⟨L, nd, len, vals⟩ := ih (by omega)
        obtain ⟨e, fresh, direct⟩ := survives L (by omega) s t ne a
        refine ⟨key e :: L, List.nodup_cons.mpr ⟨fresh, nd⟩, ?_, ?_⟩
        · rw [List.length_cons, len]
        · intro j hj
          rcases List.mem_cons.mp hj with eq | old
          · exact ⟨e, eq.symm, direct⟩
          · exact vals j old
    exact build (k+1) (Nat.le_refl _)
  · intro quota B size s t ne a
    obtain ⟨L, nd, len, vals⟩ := quota s t ne a
    apply Classical.byContradiction
    intro none
    have sub : L ⊆ B := by
      intro j hj
      obtain ⟨e, eq, direct⟩ := vals j hj
      apply Classical.byContradiction
      intro missing
      exact none ⟨e, fun hit => missing (eq ▸ hit), direct⟩
    have impossible := nd.length_le_of_subset sub
    omega

/-! ## Two surviving vertices force a direct traversal -/

theorem Direct.path {e : E} (h : Direct D s t a e)
    (hs : U s) (ht : U t) (ne : s ≠ t) (live : P e) :
    Path D P U s t a := by
  refine Path.prepend (D := D) (P := P) (U := U) (s := s) (t := t)
    (a := a) (b := D.terminal) e hs h.1 live h.2.2 ?_
  rw [h.2.1]
  exact Path.nil ⟨ht, Ne.symm ne⟩

theorem direct_of_two (p : Path D P U s t a) (ne : s ≠ t)
    (ends : ∀ x, U x → x = s ∨ x = t) :
    ∃ e : E, P e ∧ Direct D s t a e := by
  cases p with
  | nil _ => exact False.elim (ne rfl)
  | step e _ live rel tail =>
    have hd := tail.start
    have eq := (ends _ hd.1).resolve_left hd.2
    have terminal := tail.value_at_same eq
    rw [terminal] at rel
    exact ⟨e, live, rfl, eq, rel⟩

theorem keep_pair (table : VertexTable vs) (ne : s ≠ t) :
    ∃ X : List V, X.Nodup ∧ X.length + 2 ≤ vs.length ∧
      Survives X s ∧ Survives X t ∧ ∀ x, Survives X x → x = s ∨ x = t := by
  classical
  let X := vs.filter (fun x => decide (x ≠ s ∧ x ≠ t))
  have mem (x : V) : x ∈ X ↔ x ≠ s ∧ x ≠ t := by
    constructor
    · intro hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro hx
      exact List.mem_filter.mpr ⟨table.2 x, decide_eq_true hx⟩
  have hs : s ∉ X := fun h => ((mem s).mp h).1 rfl
  have ht : t ∉ X := fun h => ((mem t).mp h).2 rfl
  have nd : X.Nodup := List.filter_sublist.nodup table.1
  have unique : (s :: t :: X).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ht, nd⟩⟩
    intro hit
    exact hs ((List.mem_cons.mp hit).resolve_left ne)
  have sub : s :: t :: X ⊆ vs := by
    intro x _
    exact table.2 x
  have le := unique.length_le_of_subset sub
  rw [List.length_cons, List.length_cons] at le
  refine ⟨X, nd, by omega, hs, ht, ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro bad
  exact hx ((mem x).mpr ⟨fun eq => bad (Or.inl eq), fun eq => bad (Or.inr eq)⟩)

/-- Necessity does not require common ends of identities. -/
theorem direct_of_mixed (table : VertexTable vs) (high : vs.length - 2 ≤ f)
    (mixed : MixedIdentityTest D key f) :
    SurvivingDirect D key (f - (vs.length - 2)) := by
  intro B size s t ne a
  obtain ⟨X, _, len, hs, ht, ends⟩ := keep_pair table ne
  have path := mixed X B (by omega) s t hs ht ne a
  exact direct_of_two path ne ends

/-! ## Transfer after deleting the excess identities -/

/-- Restrict the arc type itself so the vertex test on this network
already excludes every identity in the initial list H. -/
def residual (D : Network V E A) (key : E → J) (H : List J) :
    Network V {e : E // key e ∉ H} A where
  src e := D.src e.val
  dst e := D.dst e.val
  act e := D.act e.val
  terminal := D.terminal

/-- Each surviving traversal keeps its original failure name. -/
def residualKey (key : E → J) (H : List J) (e : {g : E // key g ∉ H}) : J :=
  key e.val

theorem residual_common (common : CommonEnds D key) (H : List J) :
    CommonEnds (residual D key H) (residualKey key H) := by
  intro e g eq
  exact common e.val g.val eq

theorem residual_full (direct : SurvivingDirect D key k) (H : List J)
    (size : H.length ≤ k) (U : V → Prop) :
    Full (residual D key H) U (fun _ => True) := by
  intro s t hs ht ne a
  obtain ⟨e, ok, h⟩ := direct H size s t ne a
  have arc : Direct (residual D key H) s t a ⟨e, ok⟩ := h
  exact arc.path (U := U) (P := fun _ => True) hs ht ne True.intro

/-- Forget the subtype proof on each traversal. The first list is
excluded by construction, the second by the residual path predicate. -/
theorem path_back {H T : List J}
    (p : Path (residual D key H) (fun e => residualKey key H e ∉ T) U s t a) :
    Path D (fun e => key e ∉ H ++ T) U s t a := by
  induction p with
  | nil hx => exact Path.nil hx
  | step e hs live rel _ ih =>
    have allowed : key e.val ∉ H ++ T := by
      intro hit
      rcases List.mem_append.mp hit with early | late
      · exact e.property early
      · exact live late
    exact Path.step e.val hs allowed rel ih

private theorem split_failures (B : List J) (k : Nat) (enough : k ≤ B.length) :
    ∃ H T : List J, H.length = k ∧ B = H ++ T := by
  induction k generalizing B with
  | zero => exact ⟨[], B, rfl, rfl⟩
  | succ k ih =>
    cases B with
    | nil => simp at enough
    | cons j B =>
      rw [List.length_cons] at enough
      obtain ⟨H, T, size, eq⟩ := ih B (by omega)
      exact ⟨j :: H, T, by rw [List.length_cons, size], congrArg (List.cons j) eq⟩

theorem mixed_of_direct (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) (direct : SurvivingDirect D key (f - (vs.length - 2))) :
    MixedIdentityTest D key f := by
  intro X B cost
  by_cases small : B.length ≤ f - (vs.length - 2)
  · intro s t hs ht ne a
    obtain ⟨e, live, arc⟩ := direct B small s t ne a
    exact arc.path (U := Survives X) (P := fun g => key g ∉ B) hs ht ne live
  · obtain ⟨H, T, size, rfl⟩ :=
      split_failures B (f - (vs.length - 2)) (by omega)
    have low : vs.length - 2 + 2 ≤ vs.length := by omega
    have rest : X.length + T.length ≤ vs.length - 2 := by
      rw [List.length_append] at cost
      omega
    have tests : VertexTest (residual D key H) (vs.length - 2) := by
      intro Y _ _
      exact residual_full direct H (Nat.le_of_eq size) (Survives Y)
    have mixed := mixed_identities table low tests (residualKey key H)
      (residual_common common H)
    intro s t hs ht ne a
    exact path_back (D := D) (key := key) (H := H) (T := T) (mixed X T rest s t hs ht ne a)

/-! ## The high-budget threshold -/

theorem high_iff_direct (table : VertexTable vs) (two : 2 ≤ vs.length)
    (high : vs.length - 2 ≤ f) (common : CommonEnds D key) :
    MixedIdentityTest D key f ↔ SurvivingDirect D key (f - (vs.length - 2)) :=
  ⟨direct_of_mixed table high, mixed_of_direct table two common⟩

/-- With shared identities the multiplicity counts the names that
realize a value in this orientation, irrespective of other traversals. -/
theorem high_iff_quota (table : VertexTable vs) (two : 2 ≤ vs.length)
    (high : vs.length - 2 ≤ f) (common : CommonEnds D key) :
    MixedIdentityTest D key f ↔ IdentityQuota D key (f + 3 - vs.length) := by
  have size : f - (vs.length - 2) + 1 = f + 3 - vs.length := by omega
  rw [high_iff_direct table two high common, direct_iff_quota, size]

theorem individual_common (D : Network V E A) : CommonEnds D id := by
  intro e g h
  change e = g at h
  subst e
  exact Or.inl ⟨rfl, rfl⟩

/-- For individual directed-arc failures, each ordered query requires
at least f+3-n distinct direct realizations. Exactly that many may be
listed as witnesses, even if there are more or infinitely many. -/
theorem high_iff_arcs (table : VertexTable vs) (two : 2 ≤ vs.length)
    (high : vs.length - 2 ≤ f) :
    MixedIdentityTest D id f ↔ ArcQuota D (f + 3 - vs.length) :=
  (high_iff_quota table two high (individual_common D)).trans identity_quota_id

/-- The low and high tests agree when exactly two vertices remain. -/
theorem boundary (table : VertexTable vs) (two : 2 ≤ vs.length) :
    VertexTest D (vs.length - 2) ↔ ArcQuota D 1 := by
  have low : vs.length - 2 + 2 ≤ vs.length := by omega
  have h := (vertex_iff_mixed_identities table low id (individual_common D)).trans
    (high_iff_arcs table two (Nat.le_refl (vs.length - 2)))
  rw [show vs.length - 2 + 3 - vs.length = 1 by omega] at h
  exact h

/-- A budget-by-budget formulation on a finite vertex list. -/
theorem mixed_iff (table : VertexTable vs) (two : 2 ≤ vs.length) :
    MixedIdentityTest D id f ↔
      if f + 2 ≤ vs.length then VertexTest D f else ArcQuota D (f + 3 - vs.length) := by
  by_cases low : f + 2 ≤ vs.length
  · rw [ite_eq_left low]
    exact (vertex_iff_mixed_identities table low id (individual_common D)).symm
  · rw [ite_eq_right low]
    exact high_iff_arcs table two (by omega)

end LabelThreshold
end
