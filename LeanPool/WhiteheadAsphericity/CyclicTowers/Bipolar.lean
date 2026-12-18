/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CombinatoricsImports

/-!
# Simultaneous bipolar orders on nested finite graphs (Whitehead preprint, Lemma 5.2)

A proof by successive removal, not using an ear decomposition. Among the
remaining vertices choose a smallest nonempty subset with at most one
external neighbour. No vertex of such a set cuts the remaining graph.
A deeper component that has already been visited may force the choice of
the next vertex. Its intersection with this set still has at most one
external neighbour, so we can recurse. At each step every previously
visited component supplies an earlier neighbour and its remainder stays
connected. All graph conditions are on finite cuts.
-/

@[expose] public section

open Finset
namespace CyclicTowers.Bipolar

variable {D : Type*} [DecidableEq D]
variable {G : D → D → Prop} {T S F P R : Finset D}

/-- Connected in the induced graph, with the empty case allowed. -/
def Connected (G : D → D → Prop) (T : Finset D) : Prop :=
  ∀ A : Finset D, A ⊆ T → A.Nonempty →
    (∀ x ∈ A, ∀ y ∈ T, G x y → y ∈ A) → T ⊆ A

/-- All neighbours of F in T outside of F are equal to one single vertex, if any. -/
def Thin (G : D → D → Prop) (T F : Finset D) : Prop :=
  ∃ b, ∀ x ∈ F, ∀ y ∈ T, G x y → y ∉ F → y = b

omit [DecidableEq D] in
theorem componentAway (symm : ∀ x y, G x y → G y x)
    (bad : ¬ Connected G T) (b : D) :
    ∃ W : Finset D, W ⊆ T ∧ W.Nonempty ∧ b ∉ W ∧
      (∀ x ∈ W, ∀ y ∈ T, G x y → y ∈ W) := by
  classical
  unfold Connected at bad
  push Not at bad
  obtain ⟨A, hA, ne, closed, hn⟩ := bad
  by_cases hb : b ∈ A
  · have hs : ¬ (∀ i ∈ T, i ∈ A) := fun h => hn (fun i hi => h i hi)
    push Not at hs
    obtain ⟨i, hi, hni⟩ := hs
    refine ⟨T \ A, sdiff_subset, ⟨i, mem_sdiff.mpr ⟨hi,hni⟩⟩,
      fun h => (mem_sdiff.mp h).2 hb, ?_⟩
    intro x hx y hy hxy
    exact mem_sdiff.mpr ⟨hy, fun hya =>
      (mem_sdiff.mp hx).2 (closed _ hya _ (mem_sdiff.mp hx).1 (symm _ _ hxy))⟩
  · exact ⟨A,hA,ne,hb,closed⟩

private theorem minimalThin (symm : ∀ x y, G x y → G y x)
    (conn : Connected G T) (hS : S ⊆ T) (ne : S.Nonempty) (thin : Thin G T S) :
    ∃ F : Finset D, F ⊆ S ∧ F.Nonempty ∧ Thin G T F ∧
      ∀ v ∈ F, Connected G (T.erase v) := by
  classical
  let choices := S.powerset.filter fun A => A.Nonempty ∧ Thin G T A
  have sm : S ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),ne,thin⟩
  obtain ⟨F, hf, small⟩ := choices.exists_min_image card ⟨_,sm⟩
  obtain ⟨hf',neF,thinF⟩ := mem_filter.mp hf
  have fs := mem_powerset.mp hf'
  refine ⟨F,fs,neF,thinF,?_⟩
  intro v hv
  obtain ⟨b,hb⟩ := thinF
  by_contra bad
  obtain ⟨W,hw,nw,bw,closed⟩ := componentAway symm bad b
  have ws : W ⊆ T := fun i hi => (mem_erase.mp (hw hi)).2
  have vw : v ∉ W := fun h => (mem_erase.mp (hw h)).1 rfl
  have contact : (W ∩ F).Nonempty := by
    by_contra hn
    apply vw
    apply conn W ws nw _ (hS (fs hv))
    intro x hx y hy hxy
    by_cases h : y = v
    · subst y
      have xf : x ∉ F := fun h => hn ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
      exact False.elim (bw ((hb v hv x (ws hx) (symm _ _ hxy) xf) ▸ hx))
    · exact closed x hx y (mem_erase.mpr ⟨h,hy⟩) hxy
  have thinner : Thin G T (W ∩ F) := by
    refine ⟨v,?_⟩
    intro x hx y hy hxy hny
    by_contra h
    obtain ⟨xw,xf⟩ := mem_inter.mp hx
    have yw := closed x xw y (mem_erase.mpr ⟨h,hy⟩) hxy
    apply hny
    refine mem_inter.mpr ⟨yw,?_⟩
    by_contra yf
    exact bw ((hb x xf y hy hxy yf) ▸ yw)
  have ss : W ∩ F ⊆ F := inter_subset_right
  have le := small _ (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans ss fs),contact,thinner⟩)
  exact (not_lt_of_ge le) (card_lt_card ⟨ss, fun h => vw (mem_inter.mp (h hv)).1⟩)

/-- At the frontier of an already visited component, a thin set must
have an edge back to the visited vertices (otherwise its only exit cuts P). -/
private theorem frontier (allc : Connected G P)
    (del : ∀ b, Connected G (P.erase b))
    (hF : F ⊆ P ∩ R) (ne : F.Nonempty) (thin : Thin G (P ∩ R) F)
    (started : ¬ P ⊆ R) :
    ∃ x ∈ F, ∃ y ∈ P, y ∉ R ∧ G x y := by
  obtain ⟨b,hb⟩ := thin
  have fp : F ⊆ P := fun i hi => (mem_inter.mp (hF hi)).1
  have fr : F ⊆ R := fun i hi => (mem_inter.mp (hF hi)).2
  by_contra hn
  have exit : ∀ x ∈ F, ∀ y ∈ P, G x y → y ∉ F → y = b ∧ y ∈ R := by
    intro x hx y hy hxy hny
    have yr : y ∈ R := by
      by_contra h
      exact hn ⟨x,hx,y,hy,h,hxy⟩
    exact ⟨hb x hx y (mem_inter.mpr ⟨hy,yr⟩) hxy hny,yr⟩
  have outside : ∃ x ∈ F, ∃ y ∈ P, G x y ∧ y ∉ F := by
    by_contra no
    apply started
    apply Subset.trans _ fr
    apply allc F fp ne
    intro x hx y hy hxy
    by_contra h
    exact no ⟨x,hx,y,hy,hxy,h⟩
  obtain ⟨x,hx,y,hy,e,ny⟩ := outside
  obtain ⟨rfl,yr⟩ := exit x hx y hy e ny
  have ft : F ⊆ P.erase y := fun i hi =>
    mem_erase.mpr ⟨fun h => ny (h ▸ hi),fp hi⟩
  have incl : P.erase y ⊆ F := by
    apply del y F ft ne
    intro i hi j hj hij
    by_contra h
    exact (mem_erase.mp hj).1 (exit i hi j (mem_erase.mp hj).2 hij h).1
  apply started
  intro i hi
  by_cases h : i = y
  · exact h ▸ yr
  · exact fr (incl (mem_erase.mpr ⟨h,hi⟩))

variable {M : ℕ} {cs : ℕ → Finset (Finset D)} {E : ℕ → D → D → Prop}

/-- Finite components of nested graphs, given by vertex sets and adjacency.
Singletons and empty components cause no difficulties. -/
structure Family (M : ℕ) (cs : ℕ → Finset (Finset D)) (E : ℕ → D → D → Prop) : Prop where
  symm : ∀ d ∈ Icc 1 M, ∀ x y, E d x y → E d y x
  unique : ∀ d ∈ Icc 1 M, ∀ P ∈ cs d, ∀ Q ∈ cs d, ∀ x ∈ P, x ∈ Q → P = Q
  connected : ∀ d ∈ Icc 1 M, ∀ P ∈ cs d, Connected (E d) P
  noCut : ∀ d ∈ Icc 1 M, ∀ P ∈ cs d, ∀ x, Connected (E d) (P.erase x)
  parent : ∀ d ∈ Icc 1 M, ∀ e ∈ Icc 1 M, d ≤ e → ∀ Q ∈ cs e, ∃ P ∈ cs d, Q ⊆ P
  mono : ∀ d ∈ Icc 1 M, ∀ e ∈ Icc 1 M, d ≤ e → ∀ x y, E e x y → E d x y

/-- The remaining vertices in each component induce a connected graph. -/
def Remains (M : ℕ) (cs : ℕ → Finset (Finset D)) (E : ℕ → D → D → Prop)
    (R : Finset D) : Prop :=
  ∀ d ∈ Icc 1 M, ∀ P ∈ cs d, Connected (E d) (P ∩ R)

/-- Removing the vertex preserves connectivity, and the vertex touches the removed set whenever it
is nonempty. -/
def Step (G : D → D → Prop) (P R : Finset D) (v : D) : Prop :=
  Connected G ((P ∩ R).erase v) ∧ (¬ P ⊆ R → ∃ w ∈ P, w ∉ R ∧ G v w)

theorem Family.subset (H : Family M cs E)
    {d e : ℕ} (hd : d ∈ Icc 1 M) (he : e ∈ Icc 1 M) (de : d ≤ e)
    {P Q : Finset D} (hp : P ∈ cs d) (hq : Q ∈ cs e) {x : D}
    (xp : x ∈ P) (xq : x ∈ Q) : Q ⊆ P := by
  obtain ⟨A,ha,s⟩ := H.parent d hd e he de Q hq
  exact H.unique d hd A ha P hp x (s xq) xp ▸ s

private theorem fresh (H : Family M cs E)
    {e : ℕ} (he : e ∈ Icc 1 M) {Q : Finset D} (hq : Q ∈ cs e)
    (sub : Q ⊆ R) (v : D) : Step (E e) Q R v := by
  refine ⟨?_,fun no => False.elim (no sub)⟩
  rw [inter_eq_left.mpr sub]
  exact H.noCut e he Q hq v

/-- Selection inside a visited component. Recursion is only on the levels. -/
theorem Family.select (H : Family M cs E) (rem : Remains M cs E R)
    {d : ℕ} {P S : Finset D} (hd : d ∈ Icc 1 M) (hp : P ∈ cs d) (started : ¬ P ⊆ R)
    (hs : S ⊆ P ∩ R) (ne : S.Nonempty) (thin : Thin (E d) (P ∩ R) S) :
    ∃ v ∈ S, ∀ e ∈ Icc 1 M, d ≤ e → ∀ Q ∈ cs e, v ∈ Q → Step (E e) Q R v := by
  classical
  obtain ⟨F,fs,nf,tf,safe⟩ := minimalThin (H.symm d hd) (rem d hd P hp) hs ne thin
  have fp : F ⊆ P ∩ R := Subset.trans fs hs
  by_cases child : ∃ Q ∈ cs (d+1), d+1 ≤ M ∧ ¬ Q ⊆ R ∧ (F ∩ Q).Nonempty
  · obtain ⟨Q,hq,le,visit,w⟩ := child
    have nd : d+1 ∈ Icc 1 M := mem_Icc.mpr ⟨by omega,le⟩
    obtain ⟨x,hx⟩ := w
    have qp := H.subset hd nd (Nat.le_succ d) hp hq
      (mem_inter.mp (fp (mem_inter.mp hx).1)).1 (mem_inter.mp hx).2
    have sub : F ∩ Q ⊆ Q ∩ R := by
      intro i hi
      exact mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp (fp (mem_inter.mp hi).1)).2⟩
    have nanos : Thin (E (d+1)) (Q ∩ R) (F ∩ Q) := by
      obtain ⟨b,hb⟩ := tf
      refine ⟨b,?_⟩
      intro i hi j hj hij jn
      obtain ⟨jq,jr⟩ := mem_inter.mp hj
      exact hb i (mem_inter.mp hi).1 j (mem_inter.mpr ⟨qp jq,jr⟩)
        (H.mono d hd _ nd (Nat.le_succ d) i j hij) (fun h => jn (mem_inter.mpr ⟨h,jq⟩))
    obtain ⟨v,hv,deep⟩ := Family.select H rem nd hq visit sub ⟨x,hx⟩ nanos
    obtain ⟨vf,vq⟩ := mem_inter.mp hv
    refine ⟨v, fs vf, ?_⟩
    intro e he de U hu vu
    rcases de.eq_or_lt with rfl | lt
    · have eq := H.unique d hd U hu P hp v vu (mem_inter.mp (fp vf)).1
      subst U
      obtain ⟨y,yq,yr,edge⟩ := (deep _ nd le_rfl Q hq vq).2 visit
      exact ⟨safe v vf,fun _ => ⟨y,qp yq,yr,H.mono d hd _ nd (Nat.le_succ d) _ _ edge⟩⟩
    · exact deep e he lt U hu vu
  · obtain ⟨v,vf,y,yp,yr,edge⟩ := frontier (H.connected d hd P hp) (H.noCut d hd P hp)
      fp nf tf started
    refine ⟨v,fs vf,?_⟩
    intro e he de U hu vu
    rcases de.eq_or_lt with rfl | lt
    · have eq := H.unique d hd U hu P hp v vu (mem_inter.mp (fp vf)).1
      subst U
      exact ⟨safe v vf,fun _ => ⟨y,yp,yr,edge⟩⟩
    · have le := (mem_Icc.mp he).2
      have nd : d+1 ∈ Icc 1 M := mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨Q,hq,uq⟩ := H.parent _ nd e he lt U hu
      apply fresh H he hu _ v
      by_contra un
      exact child ⟨Q,hq,(mem_Icc.mp nd).2,fun qr => un (Subset.trans uq qr),
        v,mem_inter.mpr ⟨vf,uq vu⟩⟩
termination_by M - d
decreasing_by omega

/-- A component may have a specified first and last vertex. -/
def Pins (cs : ℕ → Finset (Finset D)) (spec : Finset D → Option (D × D)) : Prop :=
  ∀ P ∈ cs 1, ∀ s t, spec P = some (s,t) → s ∈ P ∧ t ∈ P ∧ s ≠ t

variable {spec : Finset D → Option (D × D)}

/-- A direction can be taken next at the prescribed endpoints of its component. -/
def AtEnds (spec : Finset D → Option (D × D)) (P R : Finset D) (v : D) : Prop :=
  ∀ s t, spec P = some (s,t) → (P ⊆ R → v = s) ∧ (v = t → ∀ y ∈ P ∩ R, y = t)

private theorem chooseRoot (H : Family M cs E) (rem : Remains M cs E R)
    (pins : Pins cs spec) (one : 1 ∈ Icc 1 M) (hp : P ∈ cs 1)
    {a : D} (ap : a ∈ P) (ar : a ∈ R) :
    ∃ v ∈ P ∩ R, AtEnds spec P R v ∧
      ∀ e ∈ Icc 1 M, ∀ Q ∈ cs e, v ∈ Q → Step (E e) Q R v := by
  classical
  by_cases freshP : P ⊆ R
  · have pick : ∃ v ∈ P, AtEnds spec P R v := by
      cases h : spec P with
      | none => exact ⟨a,ap,by simp [AtEnds,h]⟩
      | some st =>
        obtain ⟨s,t⟩ := st
        obtain ⟨sp,_,ne⟩ := pins P hp _ _ h
        exact ⟨s,sp,by simp [AtEnds,h,ne]⟩
    obtain ⟨v,vp,ends⟩ := pick
    refine ⟨v,mem_inter.mpr ⟨vp,freshP vp⟩,ends,?_⟩
    intro e he Q hq vq
    exact fresh H he hq (Subset.trans (H.subset one he (mem_Icc.mp he).1 hp hq vp vq) freshP) v
  · let t := ((spec P).getD (a,a)).2
    let T := P ∩ R
    have tn : T.Nonempty := ⟨a,mem_inter.mpr ⟨ap,ar⟩⟩
    have pick : ∃ S : Finset D, S ⊆ T ∧ S.Nonempty ∧ Thin (E 1) T S ∧
        ∀ v ∈ S, v = t → ∀ y ∈ T, y = t := by
      by_cases existsOther : (T.erase t).Nonempty
      · refine ⟨T.erase t,erase_subset _ _,existsOther,⟨t,?_⟩,?_⟩
        · intro x _ y hy _ ny
          by_contra yn
          exact ny (mem_erase.mpr ⟨yn,hy⟩)
        · exact fun v hv h => False.elim ((mem_erase.mp hv).1 h)
      · exact ⟨T,Subset.refl T,tn,⟨t,fun _ _ _ hy _ nh => False.elim (nh hy)⟩,
          fun _ _ _ y hy => by
            by_contra yn
            exact existsOther ⟨y,mem_erase.mpr ⟨yn,hy⟩⟩⟩
    obtain ⟨S,hs,ns,thin,avoid⟩ := pick
    obtain ⟨v,hv,step⟩ := H.select rem one hp freshP hs ns thin
    refine ⟨v,hs hv,?_,fun e he => step e he (mem_Icc.mp he).1⟩
    intro s u eq
    have tu : t = u := by simp [t,eq]
    subst u
    exact ⟨fun h => False.elim (freshP h),avoid v hv⟩

private theorem nextVertex (H : Family M cs E) (rem : Remains M cs E R)
    (pins : Pins cs spec) (nr : R.Nonempty) :
    ∃ v ∈ R, (∀ P ∈ cs 1, 1 ≤ M → v ∈ P → AtEnds spec P R v) ∧
      ∀ e ∈ Icc 1 M, ∀ Q ∈ cs e, v ∈ Q → Step (E e) Q R v := by
  obtain ⟨a,ar⟩ := nr
  by_cases ins : ∃ P ∈ cs 1, 1 ≤ M ∧ a ∈ P
  · obtain ⟨P,hp,le,ap⟩ := ins
    have one : 1 ∈ Icc 1 M := mem_Icc.mpr ⟨le_rfl, le⟩
    obtain ⟨v,hv,ends,ok⟩ := chooseRoot H rem pins one hp ap ar
    refine ⟨v,(mem_inter.mp hv).2,?_,ok⟩
    intro Q hq _ vq
    have eq := H.unique 1 one Q hq P hp v vq (mem_inter.mp hv).1
    exact eq.symm ▸ ends
  · refine ⟨a,ar,fun P hp le ap => False.elim (ins ⟨P,hp,le,ap⟩),?_⟩
    intro e he Q hq aq
    obtain ⟨l,u⟩ := mem_Icc.mp he
    obtain ⟨P,hp,sub⟩ := H.parent 1 (mem_Icc.mpr ⟨le_rfl,l.trans u⟩) e he l Q hq
    exact False.elim (ins ⟨P,hp,l.trans u,sub aq⟩)

private theorem nextRemains (rem : Remains M cs E R) (v : D)
    (ok : ∀ e ∈ Icc 1 M, ∀ Q ∈ cs e, v ∈ Q → Step (E e) Q R v) :
    Remains M cs E (R.erase v) := by
  intro d hd P hp
  have eq : P ∩ R.erase v = (P ∩ R).erase v := by ext; simp; tauto
  rw [eq]
  by_cases vp : v ∈ P
  · exact (ok d hd P hp vp).1
  · rw [erase_eq_of_notMem (by simp [vp])]
    exact rem d hd P hp

/-- The first vertex was removed already or has smaller rank than the second. -/
def Before (R : Finset D) (f : D → ℕ) (x y : D) : Prop :=
  x ∉ R ∨ f x < f y

/-- The vertices in the current remainder whose rank is greater than the indicated rank. -/
def Later (R : Finset D) (f : D → ℕ) (x y : D) : Prop :=
  y ∈ R ∧ f x < f y

/-- The admissible rank order for removing directions from the components at each stage. -/
def Valid (M : ℕ) (cs : ℕ → Finset (Finset D)) (E : ℕ → D → D → Prop)
    (R : Finset D) (f : D → ℕ) : Prop :=
  ∀ d ∈ Icc 1 M, ∀ P ∈ cs d, ∀ x ∈ P, x ∈ R →
    ((∃ y ∈ P, Before R f y x) → ∃ z ∈ P, E d x z ∧ Before R f z x) ∧
    ((∃ y ∈ P, Later R f x y) → ∃ z ∈ P, E d x z ∧ Later R f x z)

/-- The rank order also follows the specified first and last directions of each component. -/
def Respects (M : ℕ) (cs : ℕ → Finset (Finset D)) (spec : Finset D → Option (D × D))
    (R : Finset D) (f : D → ℕ) : Prop :=
  ∀ P ∈ cs 1, 1 ≤ M → ∀ s t, spec P = some (s,t) →
    ∀ x ∈ P ∩ R, (P ⊆ R → f s ≤ f x) ∧ (t ∈ R → f x ≤ f t)

private def prepend (v : D) (f : D → ℕ) (x : D) := if x = v then 0 else f x + 1

private theorem validPrepend {v : D} (rem : Remains M cs E R)
    (ok : ∀ e ∈ Icc 1 M, ∀ Q ∈ cs e, v ∈ Q → Step (E e) Q R v)
    (vr : v ∈ R) {f : D → ℕ} (h : Valid M cs E (R.erase v) f) :
    Valid M cs E R (prepend v f) := by
  intro d hd P hp x xp xr
  by_cases xv : x = v
  · subst x
    constructor
    · rintro ⟨y,yp,early⟩
      have ny : y ∉ R := by simpa [Before,prepend] using early
      obtain ⟨z,zp,zn,edge⟩ := (ok d hd P hp xp).2 (fun sub => ny (sub yp))
      exact ⟨z,zp,edge,Or.inl zn⟩
    · rintro ⟨y,yp,yr,late⟩
      by_contra no
      have s : ({v} : Finset D) ⊆ P ∩ R := singleton_subset_iff.mpr (mem_inter.mpr ⟨xp,vr⟩)
      have all : P ∩ R ⊆ ({v} : Finset D) := by
        apply rem d hd P hp _ s (singleton_nonempty v)
        intro i hi z hz e
        have ii := mem_singleton.mp hi
        subst i
        by_contra hzn
        obtain ⟨zp,zr⟩ := mem_inter.mp hz
        exact no ⟨z,zp,e,zr,by simp [prepend,mem_singleton.not.mp hzn]⟩
      have yv := mem_singleton.mp (all (mem_inter.mpr ⟨yp,yr⟩))
      simp [yv] at late
  · have bef : ∀ i, Before R (prepend v f) i x ↔ Before (R.erase v) f i x := by
      intro i
      by_cases iv : i = v
      · simp [Before,prepend,iv,xv]
      · simp [Before,prepend,iv,xv]
    have lat : ∀ i, Later R (prepend v f) x i ↔ Later (R.erase v) f x i := by
      intro i
      by_cases iv : i = v
      · simp [Later,prepend,iv,xv]
      · simp [Later,prepend,iv,xv]
    simp only [bef,lat]
    exact h d hd P hp x xp (mem_erase.mpr ⟨xv,xr⟩)

private theorem respectsPrepend (pins : Pins cs spec) {v : D}
    (ends : ∀ P ∈ cs 1, 1 ≤ M → v ∈ P → AtEnds spec P R v)
    {f : D → ℕ} (h : Respects M cs spec (R.erase v) f) :
    Respects M cs spec R (prepend v f) := by
  intro P hp le s t st x hx
  obtain ⟨xp,xr⟩ := mem_inter.mp hx
  obtain ⟨sp,tp,_⟩ := pins P hp _ _ st
  constructor
  · intro pr
    by_cases vp : v ∈ P
    · have eq := (ends P hp le vp s t st).1 pr
      simp [prepend,eq]
    · have pe : P ⊆ R.erase v := fun i hi =>
        mem_erase.mpr ⟨fun iv => vp (iv ▸ hi),pr hi⟩
      have a := (h P hp le _ _ st x (mem_inter.mpr ⟨xp,pe xp⟩)).1 pe
      simpa [prepend, (mem_erase.mp (pe sp)).1,(mem_erase.mp (pe xp)).1] using a
  · intro tr
    by_cases xv : x = v
    · simp [prepend,xv]
    by_cases tv : t = v
    · subst v
      exact False.elim (xv ((ends P hp le tp s t st).2 rfl x hx))
    · have a := (h P hp le _ _ st x
        (mem_inter.mpr ⟨xp,mem_erase.mpr ⟨xv,xr⟩⟩)).2 (mem_erase.mpr ⟨tv,tr⟩)
      simpa [prepend,xv,tv] using a

private theorem orderRem (H : Family M cs E) (pins : Pins cs spec)
    (R : Finset D) (rem : Remains M cs E R) :
    ∃ f : D → ℕ, Set.InjOn f (↑R : Set D) ∧ Valid M cs E R f ∧ Respects M cs spec R f := by
  by_cases ne : R.Nonempty
  · obtain ⟨v,hv,ends,step⟩ := nextVertex H rem pins ne
    obtain ⟨f,inj,hf,hr⟩ := orderRem H pins (R.erase v) (nextRemains rem v step)
    refine ⟨prepend v f,?_,validPrepend rem step hv hf,respectsPrepend pins ends hr⟩
    intro x hx y hy eq
    by_cases xv : x = v
    · by_cases yv : y = v
      · exact xv.trans yv.symm
      · simp [prepend,xv,yv] at eq
    by_cases yv : y = v
    · simp [prepend,xv,yv] at eq
    exact inj (mem_erase.mpr ⟨xv,hx⟩) (mem_erase.mpr ⟨yv,hy⟩)
      (by simpa [prepend,xv,yv] using eq)
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => 0, by simp, by simp [Valid], by simp [Respects]⟩
termination_by R.card
decreasing_by exact card_erase_lt_of_mem hv

/-- Simultaneous ordering as in Lemma 5.2 of the Whitehead preprint,
with optional prescribed extremes and witnesses in the same component. -/
theorem simultaneous [Finite D] (H : Family M cs E) (pins : Pins cs spec) :
    ∃ f : D → ℕ, Function.Injective f ∧
    (∀ d ∈ Icc 1 M, ∀ C ∈ cs d, ∀ i ∈ C,
      ((∃ j ∈ C, f j < f i) → ∃ j ∈ C, E d i j ∧ f j < f i) ∧
      ((∃ j ∈ C, f i < f j) → ∃ j ∈ C, E d i j ∧ f i < f j)) ∧
    (∀ C ∈ cs 1, 1 ≤ M → ∀ s t, spec C = some (s,t) →
      ∀ x ∈ C, f s ≤ f x ∧ f x ≤ f t) := by
  let := Fintype.ofFinite D
  have rem : Remains M cs E univ := by
    intro d hd P hp
    simpa using H.connected d hd P hp
  obtain ⟨f,inj,hf,hr⟩ := orderRem H pins univ rem
  refine ⟨f,fun a b eq => inj (mem_univ _) (mem_univ _) eq,?_,?_⟩
  · intro d hd C hc i hi
    simpa [Before,Later] using hf d hd C hc i hi (mem_univ i)
  · intro C hc le s t eq x hx
    simpa using hr C hc le s t eq x (by simpa using hx)

/-- The unpinned version in the exact form used by the direction count. -/
theorem common_order [Finite D] (H : Family M cs E) :
    ∃ f : D → ℕ, Function.Injective f ∧
      ∀ d ∈ Icc 1 M, ∀ C ∈ cs d, ∀ i ∈ C,
      ((∃ j ∈ C, f j < f i) ∧ (∃ k ∈ C, f i < f k)) →
      ((∃ j, E d i j ∧ f j < f i) ∧ (∃ k, E d i k ∧ f i < f k)) := by
  have pins : Pins cs (fun _ => none) := by simp [Pins]
  obtain ⟨f,inj,ok,_⟩ := simultaneous H pins
  refine ⟨f,inj,?_⟩
  intro d hd C hc i hi h
  obtain ⟨j,_,hj⟩ := (ok d hd C hc i hi).1 h.1
  obtain ⟨k,_,hk⟩ := (ok d hd C hc i hi).2 h.2
  exact ⟨⟨j,hj⟩,⟨k,hk⟩⟩

end CyclicTowers.Bipolar
