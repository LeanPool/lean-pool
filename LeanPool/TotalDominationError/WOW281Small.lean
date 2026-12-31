/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Witness
public import LeanPool.TotalDominationError.WOW281Arithmetic

/-!
# Graph inputs for the upper bound in Written on the Wall II, Problem 281

We use the same parameters as WOW281Witness. Existence of a total
dominating set already supplies a neighbor at every vertex. The small
local independence obstruction therefore works even without connectivity.

The first part constructs a smallest neighborhood cover and a matching
saturating it. The last part isolates the remaining estimates on graphs
with one triangle, two disjoint triangles, or the seven-vertex core.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Small

variable {V : Type}

/-! ## A cover with private neighbors -/

/-- Every vertex in U has a neighbor in Y. -/
def Covers (A : V → V → Prop) (U Y : V → Prop) : Prop :=
  ∀ x, U x → ∃ y, Y y ∧ A x y

/-- Each y in Y is the unique neighbor in Y of some vertex in U. -/
def PrivateNeighbors (A : V → V → Prop) (U Y : V → Prop) : Prop :=
  ∀ y, Y y → ∃ x, U x ∧ A x y ∧ ∀ w, Y w → A x w → w = y

/-- A minimum exists as soon as the feasible collection is nonempty. -/
theorem minimizeSize (L : List V) (P : (V → Prop) → Prop) {N : V → Prop} (h : P N) :
    ∃ Y, P Y ∧ ∀ T, P T → sz L Y ≤ sz L T := by
  have aux : ∀ n : Nat, (∃ T, P T ∧ sz L T = n) →
      ∃ Y, P Y ∧ ∀ T, P T → sz L Y ≤ sz L T := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      obtain ⟨Y, hY, he⟩ := hn
      by_cases hs : ∃ T, P T ∧ sz L T < n
      · obtain ⟨T, hT, ht⟩ := hs
        exact ih (sz L T) ht ⟨T, hT, rfl⟩
      · refine ⟨Y, hY, ?_⟩
        intro T hT
        by_cases ht : sz L T < n
        · exact False.elim (hs ⟨T, hT, ht⟩)
        · omega
  exact aux (sz L N) ⟨N, h, rfl⟩

/-- Every member of a smallest cover has a private neighbor. This
argument needs an exhaustive enumeration to count the removed vertex. -/
theorem minimumCover (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {A : V → V → Prop} {U N : V → Prop} (h : Covers A U N) :
    ∃ Y : V → Prop, (∀ y, Y y → N y) ∧ Covers A U Y ∧ PrivateNeighbors A U Y ∧
      ∀ T : V → Prop, (∀ y, T y → N y) → Covers A U T → sz L Y ≤ sz L T := by
  let P := fun T : V → Prop => (∀ y, T y → N y) ∧ Covers A U T
  obtain ⟨Y, ⟨hsub, hcov⟩, hmin⟩ :=
    minimizeSize L P (N := N) ⟨fun _ hy => hy, h⟩
  refine ⟨Y, hsub, hcov, ?_, fun T ht hT => hmin T ⟨ht, hT⟩⟩
  intro y hy
  have hremove : ¬ Covers A U (fun w => Y w ∧ w ≠ y) := by
    intro hnew
    have hle := hmin (fun w => Y w ∧ w ≠ y) ⟨fun w hw => hsub w hw.1, hnew⟩
    have hpos := sz_pos L hn hc (P := fun w => Y w ∧ w = y) (a := y) ⟨hy, rfl⟩
    have hsum := sz_split L Y (fun w => w = y)
    change sz L (fun w => Y w ∧ w = y) + sz L (fun w => Y w ∧ w ≠ y) = sz L Y at hsum
    omega
  have hmiss : ∃ x, U x ∧ ¬ ∃ w, (Y w ∧ w ≠ y) ∧ A x w := by
    apply Classical.byContradiction
    intro hnone
    exact hremove (fun x hx => Classical.byContradiction (fun hno => hnone ⟨x, hx, hno⟩))
  obtain ⟨x, hx, hno⟩ := hmiss
  have hu : ∀ w, Y w → A x w → w = y := by
    intro w hw he
    exact Classical.byContradiction (fun hne => hno ⟨w, ⟨hw, hne⟩, he⟩)
  obtain ⟨w, hw, he⟩ := hcov x hx
  exact ⟨x, hx, (hu w hw he) ▸ he, hu⟩

/-- Edges are oriented from U to Y. Saturation is stated explicitly
in addition to the size identity so the edges can be reused. -/
structure Saturates (L : List V) (A : V → V → Prop)
    (U Y : V → Prop) (E : List (V × V)) : Prop where
  /-- The listed edges form a matching for A. -/
  valid : matching A E
  /-- The number of edges equals the number of entries of L belonging to Y. -/
  size : E.length = sz L Y
  /-- Each edge starts in U and ends at a vertex of Y listed in L. -/
  sides : ∀ e ∈ E, U e.1 ∧ Y e.2 ∧ e.2 ∈ L
  /-- Every vertex of Y listed in L occurs as the second endpoint of some edge of E. -/
  hits : ∀ y, Y y → y ∈ L → ∃ x, (x, y) ∈ E

theorem endpointCases {E : List (V × V)} {x : V} (hx : x ∈ endpoints E) :
    ∃ e ∈ E, x = e.1 ∨ x = e.2 := by
  unfold endpoints at hx
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hx
  exact ⟨e, he, by simpa using h⟩

/-- Process one cover vertex at a time. A new private neighbor cannot
already occur on an earlier edge since that would give it a second
neighbor in the cover. No choice of a global ordering of U is needed. -/
theorem privateMatching (L : List V) (hn : L.Nodup)
    {A : V → V → Prop} {U Y : V → Prop}
    (hd : ∀ x, U x → ¬ Y x) (hp : PrivateNeighbors A U Y) :
    ∃ E, Saturates L A U Y E := by
  induction L with
  | nil =>
    refine ⟨[], ⟨?_, ?_, ?_, ?_⟩⟩
    · constructor
      · intro e he
        cases he
      · exact List.nodup_nil
    · simp [sz]
    · intro e he
      cases he
    · intro y _ he
      cases he
  | cons y L ih =>
    obtain ⟨hyL, hL⟩ := List.nodup_cons.mp hn
    obtain ⟨E, hE⟩ := ih hL
    by_cases hy : Y y
    · obtain ⟨x, hx, hxy, hu⟩ := hp y hy
      have hne : x ≠ y := by
        intro he
        exact hd x hx (he.symm ▸ hy)
      have hxfree : x ∉ endpoints E := by
        intro hmem
        obtain ⟨e, he, heither⟩ := endpointCases hmem
        obtain ⟨_, hright, hrL⟩ := hE.sides e he
        rcases heither with hleft | hright'
        · have hedge : A x e.2 := by
            rw [hleft]
            exact hE.valid.1 e he
          exact hyL ((hu e.2 hright hedge) ▸ hrL)
        · exact hd x hx (hright'.symm ▸ hright)
      have hyfree : y ∉ endpoints E := by
        intro hmem
        obtain ⟨e, he, heither⟩ := endpointCases hmem
        obtain ⟨hleft, _, hrL⟩ := hE.sides e he
        rcases heither with hl | hr
        · exact hd y (hl.symm ▸ hleft) hy
        · exact hyL (hr.symm ▸ hrL)
      refine ⟨(x,y) :: E, ⟨?_, ?_, ?_, ?_⟩⟩
      · constructor
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst e
            exact hxy
          · exact hE.valid.1 e he
        · change (x :: y :: endpoints E).Nodup
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hyfree, hE.valid.2⟩⟩
          intro hmem
          exact (List.mem_cons.mp hmem).elim hne hxfree
      · rw [List.length_cons, hE.size]
        unfold sz
        rw [tot_cons, gate_yes hy, Nat.add_comm]
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · subst e
          exact ⟨hx, hy, List.mem_cons.mpr (.inl rfl)⟩
        · obtain ⟨ha, hb, hc⟩ := hE.sides e he
          exact ⟨ha, hb, List.mem_cons.mpr (.inr hc)⟩
      · intro w hw hmem
        rcases List.mem_cons.mp hmem with he | he
        · subst w
          exact ⟨x, List.mem_cons.mpr (.inl rfl)⟩
        · obtain ⟨u, hu'⟩ := hE.hits w hw he
          exact ⟨u, List.mem_cons.mpr (.inr hu')⟩
    · refine ⟨E, ⟨hE.valid, ?_, ?_, ?_⟩⟩
      · rw [hE.size]
        unfold sz
        rw [tot_cons, gate_no hy, Nat.zero_add]
      · intro e he
        obtain ⟨ha, hb, hc⟩ := hE.sides e he
        exact ⟨ha, hb, List.mem_cons.mpr (.inr hc)⟩
      · intro w hw hmem
        rcases List.mem_cons.mp hmem with he | he
        · subst w
          exact False.elim (hy hw)
        · exact hE.hits w hw he

/-! ## Local independence at most one -/

variable {L : List V} {A : V → V → Prop} {gamma mu ell f : Nat}

theorem noIsolates (hg : hasTotalDomination L A gamma) (x : V) : ∃ y, A x y := by
  obtain ⟨S, hS, _⟩ := hg.1
  obtain ⟨y, _, he⟩ := hS x
  exact ⟨y, he⟩

theorem totalLeOrder (hg : hasTotalDomination L A gamma) : gamma ≤ L.length := by
  obtain ⟨S, _, he⟩ := hg.1
  rw [← he]
  exact sz_le_length L S

theorem frequencyPositive (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hf : hasMinFrequency L A ell f) : 1 ≤ f := by
  obtain ⟨val, _, ⟨z, hz⟩, _, he⟩ := hf
  rw [← he]
  exact sz_pos L hn hc (P := fun v => val v = ell) (a := z) hz

theorem zeroUniversal (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {z : V} (hz : hasLocalAlpha L A z 0) (x : V) (hne : x ≠ z) : A z x := by
  apply Classical.byContradiction
  intro hno
  have hloc : localIndependent A z (fun u => u = x) := by
    constructor
    · intro u hu
      subst u
      exact ⟨Ne.symm hne, hno⟩
    · intro u v hu hv he
      exact he.1 (hu.trans hv.symm)
  have hsize := hz.2 _ hloc
  rw [sz_singleton L hn hc x] at hsize
  omega

theorem universalBounds (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hg : hasTotalDomination L A gamma) (hm : hasMatchingNumber A mu)
    {z : V} (hz : hasLocalAlpha L A z 0) : gamma ≤ 2 ∧ 1 ≤ mu := by
  obtain ⟨y, hy⟩ := noIsolates hg z
  have hne : z ≠ y := by
    intro he
    subst y
    exact hi z hy
  have hdom : totalDominating A (fun x => x = z ∨ x = y) := by
    intro x
    by_cases hx : x = z
    · subst x
      exact ⟨y, .inr rfl, hy⟩
    · exact ⟨z, .inl rfl, hs z x (zeroUniversal hn hc hz x hx)⟩
  have hbound := hg.2 _ hdom
  rw [sz_pairPoints L hn hc hne] at hbound
  have hedge : matching A [(z,y)] := by
    constructor
    · intro e he
      have eq : e = (z,y) := by simpa using he
      subst e
      exact hy
    · change [z,y].Nodup
      simp [hne]
  exact ⟨hbound, hm.2 _ hedge⟩

theorem oneOutside {z : V} (hz : hasLocalAlpha L A z 1) : ∃ x, complAdj A z x := by
  obtain ⟨S, hS, he⟩ := hz.1
  apply Classical.byContradiction
  intro hnone
  have hle := sz_mono L (P := S) (Q := fun _ => False)
    (fun x hx => hnone ⟨x, hS.1 x hx⟩)
  rw [sz_empty, he] at hle
  omega

/-- An original edge outside N[z] would be an independent pair in the
open complement-neighborhood, contradicting alpha = 1. -/
theorem oneIndependent (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    {z : V} (hz : hasLocalAlpha L A z 1) : independent A (complAdj A z) := by
  intro x y hx hy he
  have hne : x ≠ y := by
    intro eq
    subst y
    exact hi x he
  have hpair : localIndependent A z (fun v => v = x ∨ v = y) := by
    constructor
    · intro v hv
      rcases hv with hv | hv
      · subst v
        exact hx
      · subst v
        exact hy
    · intro u v hu hv hbad
      rcases hu with hu | hu <;> subst u <;> rcases hv with hv | hv <;> subst v
      · exact hbad.1 rfl
      · exact hbad.2 he
      · exact hbad.2 (hs x y he)
      · exact hbad.1 rfl
  have hle := hz.2 _ hpair
  rw [sz_pairPoints L hn hc hne] at hle
  omega

theorem neighborhoodCover (hs : ∀ x y, A x y → A y x)
    (hg : hasTotalDomination L A gamma) {z : V}
    (hi : independent A (complAdj A z)) : Covers A (complAdj A z) (A z) := by
  intro x hx
  obtain ⟨y, he⟩ := noIsolates hg x
  refine ⟨y, ?_, he⟩
  apply Classical.byContradiction
  intro hno
  have hne : z ≠ y := by
    intro eq
    subst y
    exact hx.2 (hs x z he)
  exact hi x y hx ⟨hne, hno⟩ he

theorem addCenter (hs : ∀ x y, A x y → A y x)
    {z : V} {Y : V → Prop} (hsub : ∀ y, Y y → A z y)
    (hcov : Covers A (complAdj A z) Y) (hne : ∃ y, Y y) :
    totalDominating A (fun x => Y x ∨ x = z) := by
  intro x
  by_cases hx : x = z
  · subst x
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, .inl hy, hsub y hy⟩
  by_cases he : A z x
  · exact ⟨z, .inr rfl, hs z x he⟩
  · obtain ⟨y, hy, hxy⟩ := hcov x ⟨Ne.symm hx, he⟩
    exact ⟨y, .inl hy, hxy⟩

theorem oneWitnesses (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hg : hasTotalDomination L A gamma) {z : V} (hz : hasLocalAlpha L A z 1) :
    ∃ (Y : V → Prop) (E : List (V × V)),
      Saturates L A (complAdj A z) Y E ∧
      totalDominating A (fun x => Y x ∨ x = z) ∧
      sz L (fun x => Y x ∨ x = z) = E.length + 1 := by
  have hcov := neighborhoodCover hs hg (oneIndependent hn hc hs hi hz)
  obtain ⟨Y, hsub, hcover, hprivate, _⟩ := minimumCover L hn hc hcov
  have hd : ∀ x, complAdj A z x → ¬ Y x := fun x hx hy => hx.2 (hsub x hy)
  obtain ⟨E, hE⟩ := privateMatching L hn hd hprivate
  obtain ⟨x, hx⟩ := oneOutside hz
  obtain ⟨y, hy, _⟩ := hcover x hx
  refine ⟨Y, E, hE, addCenter hs hsub hcover ⟨y, hy⟩, ?_⟩
  have hdis : ∀ w, Y w → ¬ w = z := by
    intro w hw he
    subst w
    exact hi z (hsub z hw)
  rw [sz_or L Y (fun w => w = z) hdis, sz_singleton L hn hc z, hE.size]

theorem oneBound (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hg : hasTotalDomination L A gamma) (hm : hasMatchingNumber A mu)
    {z : V} (hz : hasLocalAlpha L A z 1) : gamma ≤ mu + 1 := by
  obtain ⟨Y, E, hE, hdom, hsize⟩ := oneWitnesses hn hc hs hi hg hz
  have ht := hg.2 _ hdom
  have hmatch := hm.2 E hE.valid
  omega

theorem smallBound (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hg : hasTotalDomination L A gamma) (hm : hasMatchingNumber A mu)
    (hf : hasMinFrequency L A ell f) (he : ell ≤ 1) : gamma ≤ mu + 1 := by
  obtain ⟨val, halpha, ⟨z, hz⟩, _, _⟩ := hf
  have h := halpha z
  rw [hz] at h
  rcases (show ell = 0 ∨ ell = 1 by omega) with rfl | rfl
  · obtain ⟨hg', hm'⟩ := universalBounds hn hc hs hi hg hm h
    omega
  · exact oneBound hn hc hs hi hg hm h

theorem smallObstruction (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hg : hasTotalDomination L A gamma) (hm : hasMatchingNumber A mu)
    (hf : hasMinFrequency L A ell f) (he : ell ≤ 1) : gamma ≤ mu + f := by
  have h := smallBound hn hc hs hi hg hm hf he
  have hp := frequencyPositive hn hc hf
  omega

/-! ## Extract the large cliques used by the upper bound

A set independent in the complement is a clique of the original
graph. Keeping the whole set allows each of the two triangles in the
core to be chosen through a prescribed neighbor of its center.
-/

/-- The set S is independent in the complement and has size at least three as counted by L. -/
def LargeClique (L : List V) (A : V → V → Prop) (S : V → Prop) : Prop :=
  independent (complAdj A) S ∧ 3 ≤ sz L S

/-- Two disjoint cliques S and T, each of size at least three as counted by L. -/
structure CliquePair (L : List V) (A : V → V → Prop) (S T : V → Prop) : Prop where
  /-- The set S is a clique of size at least three as counted by L. -/
  left : LargeClique L A S
  /-- The set T is a clique of size at least three as counted by L. -/
  right : LargeClique L A T
  /-- No vertex belongs to both S and T. -/
  disjoint : ∀ x, S x → ¬ T x

/-- A common external neighbor of two disjoint cliques, with no
restriction on the other edges between the parts. -/
structure JoinedPair (L : List V) (A : V → V → Prop)
    (z : V) (S T : V → Prop) : Prop where
  /-- The sets S and T are disjoint cliques of size at least three as counted by L. -/
  pair : CliquePair L A S T
  /-- The vertex z is outside S. -/
  outLeft : ¬ S z
  /-- The vertex z is outside T. -/
  outRight : ¬ T z
  /-- The vertex z has a neighbor in S. -/
  touchesLeft : ∃ x, S x ∧ A z x
  /-- The vertex z has a neighbor in T. -/
  touchesRight : ∃ y, T y ∧ A z y

theorem aboveOn {val : V → Nat} (hmin : ∀ x, ell ≤ val x)
    (hsize : sz L (fun x => val x = ell) = f)
    (S : V → Prop) (hbig : f < sz L S) : ∃ x, S x ∧ ell < val x := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ x, S x → val x = ell := by
    intro x hx
    have hle := hmin x
    have hnot : ¬ ell < val x := fun h => hno ⟨x, hx, h⟩
    omega
  have h := sz_mono L (P := S) (Q := fun x => val x = ell) hsub
  omega

theorem largeOutside (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {u : V} {a : Nat} (ha : hasLocalAlpha L A u a) (hbig : 3 ≤ a) :
    4 ≤ L.length ∧ ∃ S, localIndependent A u S ∧ LargeClique L A S := by
  obtain ⟨S, hS, hs⟩ := ha.1
  have hsub := sz_mono L (P := S) (Q := fun y => ¬ y = u)
    (fun y hy => Ne.symm (hS.1 y hy).1)
  have hsum := sz_compl L (fun y => y = u)
  rw [sz_singleton L hn hc u] at hsum
  exact ⟨by omega, S, hS, hS.2, by omega⟩

theorem firstClique (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hf : hasMinFrequency L A ell f) (he : 2 ≤ ell) (hfn : f < L.length) :
    4 ≤ L.length ∧ ∃ S, LargeClique L A S := by
  obtain ⟨val, halpha, _, hmin, hsize⟩ := hf
  obtain ⟨x, _, hx⟩ := aboveOn hmin hsize (fun _ => True) (by rw [sz_univ]; exact hfn)
  obtain ⟨hn4, S, _, hS⟩ := largeOutside hn hc (halpha x) (by omega)
  exact ⟨hn4, S, hS⟩

theorem secondClique (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hf : hasMinFrequency L A ell f) (he : 2 ≤ ell) (hfn : f < L.length)
    (hf' : f ≤ 2) : ∃ S T, CliquePair L A S T := by
  obtain ⟨S, hS⟩ := (firstClique hn hc hf he hfn).2
  obtain ⟨val, halpha, _, hmin, hsize⟩ := hf
  have hbig := hS.2
  obtain ⟨x, hx, hval⟩ := aboveOn hmin hsize S (by omega)
  obtain ⟨_, T, hl, hT⟩ := largeOutside hn hc (halpha x) (by omega)
  exact ⟨S, T, ⟨hS, hT, fun y hy hy' => hS.1 x y hx hy (hl.1 y hy')⟩⟩

/-- A larger clique excluding a minimizer must meet its neighborhood. -/
theorem touches {z : V} (hz : hasLocalAlpha L A z ell)
    {S : V → Prop} (hS : independent (complAdj A) S)
    (hbig : ell < sz L S) (hout : ¬ S z) : ∃ x, S x ∧ A z x := by
  apply Classical.byContradiction
  intro hno
  have hloc : localIndependent A z S := by
    refine ⟨?_, hS⟩
    intro x hx
    exact ⟨fun he => hout (he.symm ▸ hx), fun he => hno ⟨x, hx, he⟩⟩
  exact Nat.not_le_of_lt hbig (hz.2 S hloc)

/-- Every unique minimizer of local value at least two supplies a
seven-vertex core. The center is outside both large cliques. -/
theorem uniqueCore (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hg : hasTotalDomination L A gamma) (hf : hasMinFrequency L A ell 1)
    (he : 2 ≤ ell) : ∃ z S T, hasLocalAlpha L A z ell ∧ JoinedPair L A z S T := by
  obtain ⟨val, halpha, ⟨z, hz⟩, hmin, hsize⟩ := hf
  have hcenter := halpha z
  rw [hz] at hcenter
  have hstrict : ∀ u, u ≠ z → ell < val u := by
    intro u hne
    have hle := hmin u
    by_cases heq : val u = ell
    · have hsub : ∀ v, v = u ∨ v = z → val v = ell := by
        intro v hv
        rcases hv with hv | hv
        · subst v
          exact heq
        · subst v
          exact hz
      have hbound := sz_mono L (P := fun v => v = u ∨ v = z)
        (Q := fun v => val v = ell) hsub
      rw [sz_pairPoints L hn hc hne, hsize] at hbound
      omega
    · omega
  have step : ∀ u, A z u → ∃ S, localIndependent A u S ∧ LargeClique L A S ∧
      ¬ S z ∧ ∃ x, S x ∧ A z x := by
    intro u hu
    have hne : u ≠ z := by
      intro eq
      subst u
      exact hi z hu
    have hgt := hstrict u hne
    obtain ⟨S, hS, hcard⟩ := (halpha u).1
    have hout : ¬ S z := fun h => (hS.1 z h).2 (hs z u hu)
    exact ⟨S, hS, ⟨hS.2, by omega⟩, hout, touches hcenter hS.2 (by omega) hout⟩
  obtain ⟨u, hu⟩ := noIsolates hg z
  obtain ⟨S, _, hS, hsz, a, ha, hza⟩ := step u hu
  obtain ⟨T, hl, hT, htz, ht⟩ := step a hza
  have hd : ∀ x, S x → ¬ T x := fun x hx hx' => hS.1 a x ha hx (hl.1 x hx')
  exact ⟨z, S, T, hcenter, ⟨⟨hS, hT, hd⟩, hsz, htz, ⟨a, ha, hza⟩, ht⟩⟩

/-! ## Interface to the arithmetic theorem

The graph must supply the deficit estimates. No such estimate is
needed when the minimum is at most one. The parameter k can be a
maximum packing size or a certified lower bound on that size.
-/

/-- A finite simple graph with its vertex list, three attained extrema and a frequency. -/
structure GraphData (L : List V) (A : V → V → Prop) (gamma mu ell f : Nat) : Prop where
  /-- No vertex occurs twice in L. -/
  nodup : L.Nodup
  /-- Every vertex occurs in L. -/
  cover : ∀ x, x ∈ L
  /-- Adjacency is symmetric. -/
  symm : ∀ x y, A x y → A y x
  /-- No vertex is adjacent to itself. -/
  irreflexive : ∀ x, ¬ A x x
  /-- The minimum size of a total dominating set is gamma. -/
  total : hasTotalDomination L A gamma
  /-- The maximum number of edges in a matching is mu. -/
  matchNum : hasMatchingNumber A mu
  /-- The minimum local independence number in the complement is ell with frequency f. -/
  localFreq : hasMinFrequency L A ell f

namespace GraphData

theorem inputs (G : GraphData L A gamma mu ell f) (k : Nat)
    (h₁ : (∃ S, LargeClique L A S) → 1 ≤ k)
    (h₂ : (∃ S T, CliquePair L A S T) → 2 ≤ k)
    (h₇ : (∃ z S T, JoinedPair L A z S T) → 7 ≤ Arithmetic.deficit L.length gamma mu)
    (hpack : 4 ≤ L.length → 1 ≤ k →
      8 * (k : Int) ≤ 3 * Arithmetic.deficit L.length gamma mu) :
    Arithmetic.Inputs L.length gamma mu ell f k := by
  refine ⟨totalLeOrder G.total, frequencyPositive G.nodup G.cover G.localFreq,
    smallBound G.nodup G.cover G.symm G.irreflexive G.total G.matchNum G.localFreq,
    ?_, ?_, ?_, hpack⟩
  · intro he hfn
    obtain ⟨hn4, hcl⟩ := firstClique G.nodup G.cover G.localFreq he hfn
    exact ⟨hn4, h₁ hcl⟩
  · intro he hfn hf
    exact h₂ (secondClique G.nodup G.cover G.localFreq he hfn (by omega))
  · intro he _ hf
    have hlocal := G.localFreq
    rw [hf] at hlocal
    obtain ⟨z, S, T, _, hp⟩ := uniqueCore G.nodup G.cover G.symm G.irreflexive
      G.total hlocal he
    exact ⟨h₂ ⟨S, T, hp.pair⟩, h₇ ⟨z, S, T, hp⟩⟩

/-- Only three graph estimates are needed for the general upper bound.
A maximum packing need not be constructed for this application. -/
theorem upper (G : GraphData L A gamma mu ell f)
    (h₃ : 4 ≤ L.length → (∃ S, LargeClique L A S) →
      3 ≤ Arithmetic.deficit L.length gamma mu)
    (h₆ : 4 ≤ L.length → (∃ S T, CliquePair L A S T) →
      6 ≤ Arithmetic.deficit L.length gamma mu)
    (h₇ : (∃ z S T, JoinedPair L A z S T) →
      7 ≤ Arithmetic.deficit L.length gamma mu) :
    gamma ≤ mu + f + Arithmetic.cap L.length := by
  by_cases hpair : ∃ S T, CliquePair L A S T
  · have I := G.inputs 2 (fun _ => by decide) (fun _ => by decide) h₇
      (by
        intro hn _
        have := h₆ hn hpair
        omega)
    exact I.upper
  by_cases hone : ∃ S, LargeClique L A S
  · have I := G.inputs 1 (fun _ => by decide) (fun h => False.elim (hpair h)) h₇
      (by
        intro hn _
        have := h₃ hn hone
        omega)
    exact I.upper
  · have I := G.inputs 0 (fun h => False.elim (hone h))
      (fun h => False.elim (hpair h)) h₇ (by intro _ h; omega)
    exact I.upper

end GraphData

end TotalDominationError.WOW281.Small
