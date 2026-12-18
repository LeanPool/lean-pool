/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.PresentationClause
public import LeanPool.AbstractElementaryCategoricity.Section5.TermTemplate

/-!
# Finite supports for the fixed-support template (proof of Proposition 5.7)

Paper (proof of Prop 5.7): "In the presentations `F (J + H)` name the terms representing `c` on
`J`. Regard this as a template in the variable order `H`: any term using positions from both
parts becomes a label recording its original label and its finitely many fixed positions from
`J`, applied to its remaining positions from `H`."

A split label at `v` is an original label `a`, a count `k ≤ arity a` and an increasing list
`p : Fin k → J` of fixed positions; its arity is `arity a - k`. The full position list on
`J ⊕ₗ H` is `p` followed by the `H`-positions (`splitPos`).
-/

@[expose] public section

namespace AEC
section

universe u

open Sum

/-- Split labels: an original label, the number `k` of fixed positions and the increasing list
of fixed positions in `J`. -/
structure SplitLabel (Lab : Type u) (arity : Lab → ℕ) (J : Type u) [LinearOrder J] where
  /-- The original term label whose positions are split. -/
  label : Lab
  /-- The number of arguments fixed in the parameter order. -/
  k : ℕ
  hk : k ≤ arity label
  /-- The ordered list of fixed arguments in the parameter order. -/
  fixed : Fin k → J
  fixed_mono : StrictMono fixed

/-- Remaining arity of a split label. -/
def SplitLabel.arity' {Lab : Type u} {arity : Lab → ℕ} {J : Type u} [LinearOrder J]
    (b : SplitLabel Lab arity J) : ℕ :=
  arity b.label - b.k

/-- Full position list on `J ⊕ₗ H`: the fixed `J`-positions followed by the `H`-positions. -/
def splitPos {Lab : Type u} {arity : Lab → ℕ} {J H : Type u} [LinearOrder J]
    (b : SplitLabel Lab arity J) (q : Fin b.arity' → H) : Fin (arity b.label) → J ⊕ₗ H :=
  fun i => if h : i.val < b.k then inlₗ (b.fixed ⟨i, h⟩)
    else inrₗ (q ⟨i - b.k, by unfold SplitLabel.arity'; omega⟩)

theorem splitPos_strictMono {Lab : Type u} {arity : Lab → ℕ} {J H : Type u} [LinearOrder J]
    [LinearOrder H] (b : SplitLabel Lab arity J) {q : Fin b.arity' → H} (hq : StrictMono q) :
    StrictMono (splitPos b q) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  unfold splitPos
  by_cases hi : i.val < b.k <;> by_cases hj : j.val < b.k
  · simp only [hi, hj, dite_true]
    exact Lex.inl_strictMono (b.fixed_mono (Fin.mk_lt_mk.2 hij'))
  · simp only [hi, hj, dite_true, dite_false]
    exact Lex.inl_lt_inr _ _
  · omega
  · simp only [hi, hj, dite_false]
    exact Lex.inr_strictMono (hq (Fin.mk_lt_mk.2 (by omega)))

theorem sumLexEmbedRight_splitPos {Lab : Type u} {arity : Lab → ℕ} {J H H' : Type u}
    [LinearOrder J] [LinearOrder H] [LinearOrder H'] (f : H ↪o H')
    (b : SplitLabel Lab arity J) (q : Fin b.arity' → H) :
    sumLexEmbedRight (J := J) f ∘ splitPos b q = splitPos b (f ∘ q) := by
  funext i
  unfold splitPos
  by_cases hi : i.val < b.k
  · simp only [Function.comp_apply, hi, dite_true, sumLexEmbedRight_apply_inl]
  · simp only [Function.comp_apply, hi, dite_false, sumLexEmbedRight_apply_inr]

/-- Every increasing list on `J ⊕ₗ H` splits as fixed `J`-positions followed by `H`-positions. -/
theorem exists_split {Lab : Type u} {arity : Lab → ℕ} {J H : Type u} [LinearOrder J]
    [LinearOrder H] (a : Lab) (pos : Fin (arity a) → J ⊕ₗ H) (hpos : StrictMono pos) :
    ∃ (b : SplitLabel Lab arity J) (q : Fin b.arity' → H) (hb : b.label = a),
      StrictMono q ∧ ∀ i, pos i = splitPos b q (Fin.cast (congrArg arity hb.symm) i) := by
  classical
  let L : Fin (arity a) → Prop := fun i => (ofLex (pos i)).isLeft = true
  have down : ∀ i j : Fin (arity a), i < j → L j → L i := by
    intro i j hij hj
    by_contra hi
    have hi' : (ofLex (pos i)).isRight = true := by simpa [L] using hi
    have e1 : pos i = toLex (inr ((ofLex (pos i)).getRight hi')) := by simp
    have e2 : pos j = toLex (inl ((ofLex (pos j)).getLeft hj)) := by simp
    have := hpos hij
    rw [e1, e2] at this
    exact Lex.not_inr_lt_inl this
  let P : ℕ → Prop := fun m => ∃ hm : m < arity a, ¬ L ⟨m, hm⟩
  let k : ℕ := if h : ∃ m, P m then Nat.find h else arity a
  have hk : k ≤ arity a := by
    simp only [k]; split_ifs with h
    · exact (Nat.find_spec h).1.le
    · exact le_rfl
  have hseg : ∀ i : Fin (arity a), L i ↔ i.val < k := by
    intro i
    constructor
    · intro hi
      simp only [k]; split_ifs with h
      · by_contra hlt
        push Not at hlt
        obtain ⟨hm, hnot⟩ := Nat.find_spec h
        rcases hlt.lt_or_eq with hlt | heq
        · exact hnot (down ⟨_, hm⟩ i hlt hi)
        · have equalIndex : (⟨Nat.find h, hm⟩ : Fin (arity a)) = i := Fin.ext heq
          exact hnot (equalIndex.symm ▸ hi)
      · exact i.2
    · intro hi
      simp only [k] at hi; split_ifs at hi with h
      · have := Nat.find_min h hi
        by_contra hL
        exact this ⟨i.2, hL⟩
      · by_contra hL
        exact h ⟨i, i.2, hL⟩
  have hLm : ∀ (m : ℕ) (hm : m < k), L ⟨m, lt_of_lt_of_le hm hk⟩ := fun m hm => (hseg _).2 hm
  have hRm : ∀ (m : ℕ) (hm : m < arity a) (_ : k ≤ m),
      (ofLex (pos ⟨m, hm⟩)).isRight = true := by
    intro m hm hkm
    have : ¬ L ⟨m, hm⟩ := fun h => absurd ((hseg _).1 h) (by simp; omega)
    simpa [L] using this
  let b : SplitLabel _ arity J :=
    { label := a, k := k, hk := hk
      fixed := fun j => (ofLex (pos ⟨j, lt_of_lt_of_le j.2 hk⟩)).getLeft (hLm j j.2)
      fixed_mono := by
        intro j j' hjj
        have e1 := Sum.inl_getLeft _ (hLm j j.2)
        have e2 := Sum.inl_getLeft _ (hLm j' j'.2)
        have h := hpos (show (⟨j, lt_of_lt_of_le j.2 hk⟩ : Fin (arity a)) < ⟨j',
          lt_of_lt_of_le j'.2 hk⟩
          from hjj)
        rw [← toLex_ofLex (pos _), ← toLex_ofLex (pos ⟨j', _⟩), ← e1, ← e2] at h
        exact Lex.inl_lt_inl_iff.1 h }
  have hqlt : ∀ j : Fin b.arity', j.val + k < arity a := fun j => by
    have := j.2; simp only [SplitLabel.arity', b] at this; omega
  let q : Fin b.arity' → H := fun j =>
    (ofLex (pos ⟨j + k, hqlt j⟩)).getRight (hRm _ (hqlt j) (by omega))
  have hposR : ∀ (m : ℕ) (hm : m < arity a) (hkm : k ≤ m) (i : Fin (arity a)), i.val = m →
      pos i = toLex (inr ((ofLex (pos ⟨m, hm⟩)).getRight (hRm m hm hkm))) := by
    intro m hm hkm i hi
    obtain rfl : i = ⟨m, hm⟩ := Fin.ext hi
    simp
  have hposL : ∀ (m : ℕ) (hm : m < k) (i : Fin (arity a)), i.val = m →
      pos i = toLex (inl ((ofLex (pos ⟨m, lt_of_lt_of_le hm hk⟩)).getLeft (hLm m hm))) := by
    intro m hm i hi
    obtain rfl : i = ⟨m, lt_of_lt_of_le hm hk⟩ := Fin.ext hi
    simp
  refine ⟨b, q, rfl, ?_, ?_⟩
  · intro j j' hjj
    have h := hpos (show (⟨j + k, hqlt j⟩ : Fin (arity a)) < ⟨j' + k, hqlt j'⟩ from by
      simp only [Fin.mk_lt_mk]; have : j.val < j'.val := hjj; omega)
    have e1 : pos ⟨j + k, hqlt j⟩ = toLex (inr (q j)) := by simp only [q, Sum.inr_getRight,
      toLex_ofLex]
    have e2 : pos ⟨j' + k, hqlt j'⟩ = toLex (inr (q j')) := by simp only [q, Sum.inr_getRight,
      toLex_ofLex]
    rw [e1, e2] at h
    exact Lex.inr_lt_inr_iff.1 h
  · intro i
    unfold splitPos
    by_cases hi : i.val < k
    · have hi' : (Fin.cast (congrArg arity (rfl : b.label = a).symm) i).val < b.k := hi
      rw [dite_eq_left hi']
      exact hposL _ hi _ rfl
    · have hi' : ¬ (Fin.cast (congrArg arity (rfl : b.label = a).symm) i).val < b.k := hi
      rw [dite_eq_right hi']
      refine (hposR _ (hqlt _) (by omega) _ ?_)
      simp only [Fin.val_cast, b]; omega

/-- Split-label realization in `F (J ⊕ₗ H)`: realize the original label on the full list. -/
def splitRealize {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {F : TermTemplate K S}
    (Φ : F.FiniteSupport) (J : Type u) [LinearOrder J] {H : Type u} [LinearOrder H]
    [Nonempty H] (v : S.Vertex) (t : SupportTerm (SplitLabel (Φ.Lab v)
      (Φ.arity v) J) SplitLabel.arity' H) :
    ((F.withFixedSupport J).present H).obj v |>.carrier :=
  Φ.realize (I := J ⊕ₗ H) v ⟨t.label.label, splitPos t.label t.pos,
    splitPos_strictMono t.label t.increasing⟩

theorem splitRealize_surjective {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S} (Φ : F.FiniteSupport) (J : Type u) [LinearOrder J] [Nonempty J]
    {H : Type u} [LinearOrder H] [Nonempty H] (v : S.Vertex) :
    Function.Surjective (splitRealize Φ J (H := H) v) := by
  intro x
  obtain ⟨t0, rfl⟩ := Φ.realize_surjective (I := J ⊕ₗ H) v x
  obtain ⟨b, q, hb, hq, heq⟩ := exists_split (arity := Φ.arity v) t0.label t0.pos t0.increasing
  refine ⟨⟨b, q, hq⟩, ?_⟩
  unfold splitRealize
  congr 1
  exact (SupportTerm.ext_of_label_eq hb.symm heq).symm

theorem splitRealize_map {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S} (Φ : F.FiniteSupport) (J : Type u) [LinearOrder J] [Nonempty J]
    {H H' : Type u} [LinearOrder H] [LinearOrder H'] [Nonempty H] [Nonempty H']
    (f : H ↪o H') (v : S.Vertex)
    (t : SupportTerm (SplitLabel (Φ.Lab v) (Φ.arity v) J) SplitLabel.arity' H) :
    ((F.withFixedSupport J).onOrder f).onVertex v (splitRealize Φ J v t) =
      splitRealize Φ J v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩ := by
  unfold splitRealize
  change (F.onOrder (sumLexEmbedRight (J := J) f)).onVertex v _ = _
  rw [Φ.realize_map]
  congr 1
  exact SupportTerm.ext_of_label_eq rfl (fun i =>
    congrFun (sumLexEmbedRight_splitPos f t.label t.pos) i)

theorem splitPos_pair {Lab : Type u} {arity : Lab → ℕ} {J H : Type u} [LinearOrder J]
    {b b' : SplitLabel Lab arity J} (h : b = b')
    (q : Fin b.arity' → H) (q' : Fin b'.arity' → H) (a : Fin (arity b.label)) :
    (∃ x : J, splitPos b q a = toLex (inl x) ∧
        splitPos b' q' (Fin.cast (congrArg arity (congrArg SplitLabel.label h)) a) =
          toLex (inl x)) ∨
      (∃ c : Fin b.arity', splitPos b q a = toLex (inr (q c)) ∧
        splitPos b' q' (Fin.cast (congrArg arity (congrArg SplitLabel.label h)) a) =
          toLex (inr (q' (Fin.cast (congrArg SplitLabel.arity' h) c)))) := by
  subst h
  unfold splitPos
  by_cases ha : a.val < b.k
  · left
    exact ⟨b.fixed ⟨a, ha⟩, by simp [ha], by simp [ha]⟩
  · right
    refine ⟨⟨a - b.k, by unfold SplitLabel.arity'; omega⟩, by simp [ha], by simp [ha]⟩

/-- Pattern evaluation for split labels: same split labels and the same pattern of the
`H`-positions give the same pattern of the full lists on `J ⊕ₗ H`. -/
theorem splitPattern {Lab : Type u} {arity : Lab → ℕ} {J H : Type u} [LinearOrder J]
    [LinearOrder H] {n : ℕ} (t s : Fin n → SupportTerm (SplitLabel Lab arity J)
      SplitLabel.arity' H)
    (hlabel : ∀ i, (t i).label = (s i).label)
    (heq : ∀ i j (a : Fin (t i).label.arity') (b : Fin (t j).label.arity'),
      (t i).pos a = (t j).pos b ↔
        (s i).pos (Fin.cast (congrArg SplitLabel.arity' (hlabel i)) a) =
          (s j).pos (Fin.cast (congrArg SplitLabel.arity' (hlabel j)) b))
    (hlt : ∀ i j (a : Fin (t i).label.arity') (b : Fin (t j).label.arity'),
      (t i).pos a < (t j).pos b ↔
        (s i).pos (Fin.cast (congrArg SplitLabel.arity' (hlabel i)) a) <
          (s j).pos (Fin.cast (congrArg SplitLabel.arity' (hlabel j)) b))
    (i j : Fin n) (a : Fin (arity (t i).label.label)) (b : Fin (arity (t j).label.label)) :
    (splitPos (t i).label (t i).pos a = splitPos (t j).label (t j).pos b ↔
      splitPos (s i).label (s i).pos
          (Fin.cast (congrArg arity (congrArg SplitLabel.label (hlabel i))) a) =
        splitPos (s j).label (s j).pos
          (Fin.cast (congrArg arity (congrArg SplitLabel.label (hlabel j))) b)) ∧
    (splitPos (t i).label (t i).pos a < splitPos (t j).label (t j).pos b ↔
      splitPos (s i).label (s i).pos
          (Fin.cast (congrArg arity (congrArg SplitLabel.label (hlabel i))) a) <
        splitPos (s j).label (s j).pos
          (Fin.cast (congrArg arity (congrArg SplitLabel.label (hlabel j))) b)) := by
  rcases splitPos_pair (hlabel i) (t i).pos (s i).pos a with ⟨x, h1, h2⟩ | ⟨c, h1, h2⟩ <;>
    rcases splitPos_pair (hlabel j) (t j).pos (s j).pos b with ⟨y, h3, h4⟩ | ⟨d, h3, h4⟩ <;>
    rw [h1, h2, h3, h4]
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · simp
  · simp
  · simp only [toLex_inj, Sum.inr.injEq, Lex.inr_lt_inr_iff]
    exact ⟨heq i j c d, hlt i j c d⟩

/-- Full support term on `J ⊕ₗ H` of a split term. -/
def SupportTerm.unsplit {Lab : Type u} {arity : Lab → ℕ} {J H : Type u} [LinearOrder J]
    [LinearOrder H] (t : SupportTerm (SplitLabel Lab arity J) SplitLabel.arity' H) :
    SupportTerm Lab arity (J ⊕ₗ H) :=
  ⟨t.label.label, splitPos t.label t.pos, splitPos_strictMono t.label t.increasing⟩

/-- **Finite supports of the fixed-support template** (proof of Proposition 5.7): split labels
over `J` make `H ↦ F (J ⊕ₗ H)` a finite-support term template. -/
def TermTemplate.FiniteSupport.withFixedSupport {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {F : TermTemplate K S} (Φ : F.FiniteSupport) (J : Type u)
    [LinearOrder J] [Nonempty J] : (F.withFixedSupport J).FiniteSupport where
  Lab v := SplitLabel (Φ.Lab v) (Φ.arity v) J
  arity _ := SplitLabel.arity'
  realize v t := splitRealize Φ J v t
  realize_surjective v := splitRealize_surjective Φ J v
  realize_map f v t := splitRealize_map Φ J f v t
  pattern_vertex v _ t s hlabel heq hlt :=
    Φ.pattern_vertex (I := J ⊕ₗ _) v (fun i => (t i).unsplit) (fun i => (s i).unsplit)
      (fun i => congrArg SplitLabel.label (hlabel i))
      (fun i j a b => (splitPattern t s hlabel heq hlt i j a b).1)
      (fun i j a b => (splitPattern t s hlabel heq hlt i j a b).2)
  pattern_edge h a b p p' q q' hp hp' hq hq' hpat := by
    refine Φ.pattern_edge (I := J ⊕ₗ _) h a.label b.label (splitPos a p) (splitPos a p')
      (splitPos b q) (splitPos b q') (splitPos_strictMono a hp) (splitPos_strictMono a hp')
      (splitPos_strictMono b hq) (splitPos_strictMono b hq') ?_
    intro x y
    rcases splitPos_pair (rfl : a = a) p p' x with ⟨u, h1, h2⟩ | ⟨c, h1, h2⟩ <;>
      rcases splitPos_pair (rfl : b = b) q q' y with ⟨w, h3, h4⟩ | ⟨d, h3, h4⟩ <;>
      simp only [Fin.cast_eq_self] at h2 h4 <;> rw [h1, h2, h3, h4]
    · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · simp
    · simp
    · simp only [toLex_inj, Sum.inr.injEq, Lex.inr_lt_inr_iff]
      exact hpat c d

end
end AEC
