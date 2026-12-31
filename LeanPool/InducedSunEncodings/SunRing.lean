/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunSelection

/-!
# A ring of junctions after path compression

The branches of segment i run from i to its cyclic successor. We count
incident branches, so parallel branches would contribute separately to
the degree. No global connectivity is assumed in the forward direction.
-/

@[expose] public section
namespace SunRing

universe u
variable {m : Nat} {B : Type u}

/-- The cyclic successor of junction i, wrapping from the last junction to zero. -/
def step (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

theorem step_cases (i : Fin m) :
    (i.val + 1 < m ∧ (step i).val = i.val + 1) ∨
    (i.val + 1 = m ∧ (step i).val = 0) := by
  unfold step
  split
  · exact .inl ⟨by omega, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

theorem step_inj {i j : Fin m} (he : step i = step j) : i = j := by
  have hi := step_cases i
  have hj := step_cases j
  have hv := congrArg Fin.val he
  exact Fin.ext (by omega)

theorem step_ne (hm : 3 ≤ m) (i : Fin m) : step i ≠ i := by
  intro he
  have hi := step_cases i
  have hv := congrArg Fin.val he
  omega

theorem preceding (i : Fin m) : ∃ j : Fin m, step j = i := by
  by_cases h : i.val = 0
  · let j : Fin m := ⟨m - 1, by omega⟩
    have hv : j.val = m - 1 := rfl
    have hj := step_cases j
    exact ⟨j, Fin.ext (by omega)⟩
  · let j : Fin m := ⟨i.val - 1, by omega⟩
    have hv : j.val = i.val - 1 := rfl
    have hj := step_cases j
    exact ⟨j, Fin.ext (by omega)⟩

/-- Successive local equivalences determine one predicate on the entire ring. -/
theorem propagate (P : Fin m → Prop) (h : ∀ i, P i ↔ P (step i))
    {i : Fin m} (hi : P i) : ∀ j, P j := by
  have im := i.isLt
  let z : Fin m := ⟨0, by omega⟩
  have reduce : ∀ n (hn : n < m), P ⟨n, hn⟩ ↔ P z := by
    intro n
    induction n with
    | zero => intro hn; exact Iff.rfl
    | succ n ih =>
      intro hn
      let k : Fin m := ⟨n, by omega⟩
      have hv : k.val = n := rfl
      have hs := step_cases k
      have he : step k = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        change (step k).val = n + 1
        omega
      rw [← he]
      exact (h k).symm.trans (ih k.isLt)
  intro j
  exact (reduce _ j.isLt).mpr ((reduce _ i.isLt).mp hi)

/-- Branch b is selected and junction i is the start or end of its segment. -/
def Incident (seg : B → Fin m) (S : B → Prop) (i : Fin m) (b : B) : Prop :=
  S b ∧ (seg b = i ∨ step (seg b) = i)

/-- At most one selected branch belongs to any given segment. -/
def Exclusive (seg : B → Fin m) (S : B → Prop) : Prop :=
  ∀ b c, S b → S c → seg b = seg c → b = c

/-- At least one selected branch belongs to segment i. -/
def Used (seg : B → Fin m) (S : B → Prop) (i : Fin m) : Prop :=
  ∃ b, S b ∧ seg b = i

/-- Every segment contains at least one selected branch. -/
def Full (seg : B → Fin m) (S : B → Prop) : Prop :=
  ∀ i, Used seg S i

/-- Local degree parity, with neither a degree bound nor a coverage premise. -/
def Even (seg : B → Fin m) (S : B → Prop) : Prop :=
  ∀ i, ∃ L : List B, L.Nodup ∧ (∀ b, b ∈ L ↔ Incident seg S i b) ∧
    ∃ n : Nat, L.length = 2 * n

/-- The weaker local interface needed when contracting paths of a simple cycle. -/
def NoLeaves (seg : B → Fin m) (S : B → Prop) : Prop :=
  ∀ {i b}, Incident seg S i b → ∃ c, Incident seg S i c ∧ c ≠ b

variable {seg : B → Fin m} {S : B → Prop}

theorem another (h : Even seg S) {i : Fin m} {b : B} (hb : Incident seg S i b) :
    ∃ c, Incident seg S i c ∧ c ≠ b := by
  obtain ⟨L, nd, mem, n, len⟩ := h i
  have mb := (mem b).mpr hb
  cases L with
  | nil => simp at mb
  | cons x xs =>
    cases xs with
    | nil =>
      change 1 = 2 * n at len
      omega
    | cons y ys =>
      have xy : x ≠ y := by
        intro he
        exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl he))
      by_cases e : x = b
      · exact ⟨y, (mem y).mp (by simp), fun ey => xy (e.trans ey.symm)⟩
      · exact ⟨x, (mem x).mp (by simp), e⟩

/-- At the common junction only two segments can supply a second branch. -/
theorem used_step (hx : Exclusive seg S) (he : NoLeaves seg S) (i : Fin m) :
    Used seg S i ↔ Used seg S (step i) := by
  constructor
  · rintro ⟨b, hb, eb⟩
    have inc : Incident seg S (step i) b := ⟨hb, .inr (congrArg step eb)⟩
    obtain ⟨c, ⟨hc, ec⟩, ne⟩ := he inc
    rcases ec with out | back
    · exact ⟨c, hc, out⟩
    · exact False.elim (ne (hx c b hc hb ((step_inj back).trans eb.symm)))
  · rintro ⟨b, hb, eb⟩
    have inc : Incident seg S (step i) b := ⟨hb, .inl eb⟩
    obtain ⟨c, ⟨hc, ec⟩, ne⟩ := he inc
    rcases ec with out | back
    · exact False.elim (ne (hx c b hc hb (out.trans eb.symm)))
    · exact ⟨c, hc, step_inj back⟩

theorem full_of_noLeaves (hx : Exclusive seg S) (hne : ∃ b, S b) (he : NoLeaves seg S) :
    Full seg S := by
  obtain ⟨b, hb⟩ := hne
  exact propagate (Used seg S) (used_step hx he) (i := seg b) ⟨b, hb, rfl⟩

theorem full_of_even (hx : Exclusive seg S) (hne : ∃ b, S b) (he : Even seg S) :
    Full seg S := by
  apply full_of_noLeaves hx hne
  intro i b hb
  exact another he hb

/-- A cyclic enumeration of all selected edges. The junction enumeration
    is the identity on Fin m, and the last edge ends at junction zero. -/
structure Circuit (seg : B → Fin m) (S : B → Prop) (e : Fin m → B) : Prop where
  /-- The ring has at least three junctions. -/
  size : 3 ≤ m
  /-- For every index i, the branch listed at i belongs to segment i. -/
  place : ∀ i, seg (e i) = i
  /-- Distinct indices in the enumeration give distinct branches. -/
  simple : ∀ i j, e i = e j → i = j
  /-- A branch is selected exactly when it occurs in the enumeration. -/
  support : ∀ b, S b ↔ ∃ i, e i = b
  /-- The branch listed at i is incident precisely to junction i and its cyclic successor. -/
  endpoints : ∀ i j, Incident seg S j (e i) ↔ j = i ∨ j = step i

theorem circuit_of_full (hm : 3 ≤ m) (hx : Exclusive seg S) (hf : Full seg S) :
    ∃ e, Circuit seg S e := by
  let e : Fin m → B := fun i => Classical.choose (hf i)
  have spec : ∀ i, S (e i) ∧ seg (e i) = i := fun i => Classical.choose_spec (hf i)
  refine ⟨e, ⟨hm, fun i => (spec i).2, ?_, ?_, ?_⟩⟩
  · intro i j hij
    exact (spec i).2.symm.trans ((congrArg seg hij).trans (spec j).2)
  · intro b
    constructor
    · intro hb
      exact ⟨seg b, hx _ b (spec (seg b)).1 hb (spec (seg b)).2⟩
    · rintro ⟨i, rfl⟩
      exact (spec i).1
  · intro i j
    unfold Incident
    rw [(spec i).2]
    constructor
    · rintro ⟨_, h | h⟩
      · exact .inl h.symm
      · exact .inr h.symm
    · intro h
      exact ⟨(spec i).1, h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩

theorem Circuit.full {e : Fin m → B} (h : Circuit seg S e) : Full seg S :=
  fun i => ⟨e i, (h.support _).mpr ⟨i, rfl⟩, h.place i⟩

theorem Circuit.exclusive {e : Fin m → B} (h : Circuit seg S e) : Exclusive seg S := by
  intro b c hb hc he
  obtain ⟨i, rfl⟩ := (h.support _).mp hb
  obtain ⟨j, rfl⟩ := (h.support _).mp hc
  exact congrArg e ((h.place i).symm.trans (he.trans (h.place j)))

theorem Circuit.unique {e f : Fin m → B} (h : Circuit seg S e) (g : Circuit seg S f) :
    e = f := by
  funext i
  exact h.exclusive _ _ ((h.support _).mpr ⟨i, rfl⟩) ((g.support _).mpr ⟨i, rfl⟩)
    ((h.place i).trans (g.place i).symm)

theorem even_of_full (hm : 3 ≤ m) (hx : Exclusive seg S) (hf : Full seg S) :
    Even seg S := by
  intro i
  obtain ⟨j, hj⟩ := preceding i
  obtain ⟨x, sx, ex⟩ := hf i
  obtain ⟨y, sy, ey⟩ := hf j
  have hne : x ≠ y := by
    intro e
    have eq : i = j := ex.symm.trans ((congrArg seg e).trans ey)
    exact step_ne hm j (hj.trans eq)
  refine ⟨[x, y], by simp [hne], ?_, 1, rfl⟩
  intro z
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨sx, .inl ex⟩
    · exact ⟨sy, .inr ((congrArg step ey).trans hj)⟩
  · rintro ⟨sz, h | h⟩
    · exact .inl (hx z x sz sx (h.trans ex.symm))
    · exact .inr (hx z y sz sy ((step_inj (h.trans hj.symm)).trans ey.symm))

theorem even_iff_full (hm : 3 ≤ m) (hx : Exclusive seg S) :
    ((∃ b, S b) ∧ Even seg S) ↔ Full seg S := by
  constructor
  · exact fun h => full_of_even hx h.1 h.2
  · intro hf
    obtain ⟨b, hb, _⟩ := hf ⟨0, by omega⟩
    exact ⟨⟨b, hb⟩, even_of_full hm hx hf⟩

theorem circuit_iff_even (hm : 3 ≤ m) (hx : Exclusive seg S) :
    (∃ e, Circuit seg S e) ↔ (∃ b, S b) ∧ Even seg S := by
  rw [even_iff_full hm hx]
  constructor
  · rintro ⟨e, he⟩
    exact he.full
  · exact circuit_of_full hm hx

/-- Connectivity stated using subsets closed under crossing a selected branch. -/
theorem connected_of_full (hf : Full seg S) (P : Fin m → Prop)
    (closed : ∀ i j b, Incident seg S i b → Incident seg S j b → P i → P j)
    {i : Fin m} (hi : P i) : ∀ j, P j := by
  refine propagate P ?_ hi
  intro j
  obtain ⟨b, hb, he⟩ := hf j
  have h₁ : Incident seg S j b := ⟨hb, .inl he⟩
  have h₂ : Incident seg S (step j) b := ⟨hb, .inr (congrArg step he)⟩
  exact ⟨closed _ _ b h₁ h₂, closed _ _ b h₂ h₁⟩

/-! ## Variable, clause and padding segments of the indexed ban construction -/

open SunFormula SunSelection
variable {q r : Nat}

/-- Number segments in order of variables, then clauses, then the three padding segments. -/
def segment : Branch q r → Fin (q + r + 3)
  | .varPath x _ => ⟨x.val, by omega⟩
  | .clausePath j _ => ⟨q + j.val, by omega⟩
  | .padding k => ⟨q + r + k.val, by omega⟩

/-- The within-segment bans prove exclusivity before any parity argument. -/
theorem exclusive_of_avoids {F : Formula q r} {T : Branch q r → Prop}
    (ha : Avoids F T) : Exclusive segment T := by
  intro b c hb hc he
  have hv := congrArg Fin.val he
  cases b with
  | varPath x v =>
    cases c with
    | varPath y w =>
      change x.val = y.val at hv
      have e : x = y := Fin.ext hv
      subst y
      exact congrArg (Branch.varPath x) (var_unique ha x hb hc)
    | clausePath j _ =>
      change x.val = q + j.val at hv
      omega
    | padding k =>
      change x.val = q + r + k.val at hv
      omega
  | clausePath j i =>
    cases c with
    | varPath x _ =>
      change q + j.val = x.val at hv
      omega
    | clausePath l k =>
      change q + j.val = q + l.val at hv
      have e : j = l := Fin.ext (by omega)
      subst l
      exact congrArg (Branch.clausePath j) (clause_unique ha j hb hc)
    | padding k =>
      change q + j.val = q + r + k.val at hv
      omega
  | padding k =>
    cases c with
    | varPath x _ =>
      change q + r + k.val = x.val at hv
      omega
    | clausePath j _ =>
      change q + r + k.val = q + j.val at hv
      omega
    | padding l =>
      change q + r + k.val = q + r + l.val at hv
      have e : k = l := Fin.ext (by omega)
      exact congrArg Branch.padding e

theorem covers_iff_full (T : Branch q r → Prop) : Covers T ↔ Full segment T := by
  constructor
  · intro hc i
    by_cases h₁ : i.val < q
    · let x : Fin q := ⟨i.val, h₁⟩
      obtain ⟨v, hv⟩ := hc.1 x
      exact ⟨.varPath x v, hv, Fin.ext rfl⟩
    by_cases h₂ : i.val < q + r
    · let j : Fin r := ⟨i.val - q, by omega⟩
      obtain ⟨k, hk⟩ := hc.2.1 j
      refine ⟨.clausePath j k, hk, Fin.ext ?_⟩
      change q + (i.val - q) = i.val
      omega
    · let k : Fin 3 := ⟨i.val - (q + r), by omega⟩
      refine ⟨.padding k, hc.2.2 k, Fin.ext ?_⟩
      change q + r + (i.val - (q + r)) = i.val
      omega
  · intro hf
    refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨b, hb, he⟩ := hf ⟨x.val, by omega⟩
      have hv := congrArg Fin.val he
      cases b with
      | varPath y v =>
        change y.val = x.val at hv
        have e : y = x := Fin.ext hv
        subst y
        exact ⟨v, hb⟩
      | clausePath j _ =>
        change q + j.val = x.val at hv
        omega
      | padding k =>
        change q + r + k.val = x.val at hv
        omega
    · intro j
      obtain ⟨b, hb, he⟩ := hf ⟨q + j.val, by omega⟩
      have hv := congrArg Fin.val he
      cases b with
      | varPath x _ =>
        change x.val = q + j.val at hv
        omega
      | clausePath l k =>
        change q + l.val = q + j.val at hv
        have e : l = j := Fin.ext (by omega)
        subst l
        exact ⟨k, hb⟩
      | padding k =>
        change q + r + k.val = q + j.val at hv
        omega
    · intro k
      obtain ⟨b, hb, he⟩ := hf ⟨q + r + k.val, by omega⟩
      have hv := congrArg Fin.val he
      cases b with
      | varPath x _ =>
        change x.val = q + r + k.val at hv
        omega
      | clausePath j _ =>
        change q + j.val = q + r + k.val at hv
        omega
      | padding l =>
        change q + r + l.val = q + r + k.val at hv
        have e : l = k := Fin.ext (by omega)
        subst l
        exact hb

theorem circuit_of_avoids {F : Formula q r} {T : Branch q r → Prop}
    (ha : Avoids F T) (hne : ∃ b, T b) (he : Even segment T) :
    ∃ e, Circuit segment T e := by
  have hx := exclusive_of_avoids ha
  exact circuit_of_full (by omega) hx (full_of_even hx hne he)

/-- The counting object is the selected set, with no choice of a base point
    or orientation. Clause positions are the canonical first true positions. -/
theorem ring_iff_model (F : Formula q r) (T : Branch q r → Prop) :
    (Avoids F T ∧ (∃ b, T b) ∧ Even segment T) ↔
    ∃ a, Satisfies F a ∧ T = selected a (canonical F a) ∧
      ∀ a', T = selected a' (canonical F a') → a' = a := by
  rw [← selection_iff F T]
  constructor
  · rintro ⟨ha, hn, he⟩
    exact ⟨(covers_iff_full T).mpr (full_of_even (exclusive_of_avoids ha) hn he), ha⟩
  · rintro ⟨hc, ha⟩
    have hx := exclusive_of_avoids ha
    exact ⟨ha, (even_iff_full (by omega) hx).mpr ((covers_iff_full T).mp hc)⟩

theorem model_circuit (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    ∃ e, Circuit segment (selected a (canonical F a)) e := by
  have ha := (selected_iff F a (canonical F a)).mpr ⟨hs, rfl⟩
  have hc : Covers (selected a (canonical F a)) :=
    ⟨fun x => ⟨a x, rfl⟩, fun j => ⟨canonical F a j, rfl⟩, fun _ => True.intro⟩
  exact circuit_of_full (by omega) (exclusive_of_avoids ha) ((covers_iff_full _).mp hc)

end SunRing
end
