/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.Homotopy.Basic
public import LeanPool.MandelbrotLocalConnectivity.WalksB
public import Aesop

/-!
# Alignment and linear amplification

This completes Section 4 of the primitive-copies paper.

Proves the hypothesis `hupper` of `Walks.amplification_of_upper`, and with it Theorem 3.1
(`amplification`) for all
data `Base`, `Cover` (Section 3) and `Align` (this file).

Arcs of the superstable model are homotopy classes of actual paths in a topological space `S` (the
sphere). Holes are
closed sets, and ends slide on them. So Lemmas 4.3 and 4.4 are proved about paths, not postulated.

Hypotheses are fields of three structures, each with its source:
* `Sys`: the model polynomial, its basins, the Hubbard tree (definitions);
* `Kahn`: covering theory, and statements of [Kah06] about the model. All `ACCEPTED`. The paper
  changes nothing in them, as the model is Kahn's;
* `Align`: the comparison with the model (Theorem 2.5 and Lemma 2.6), the time-`t` segments of
  Section 3.3 and the
  canonical weights. `NEW` where marked.

What the paper changes in [Kah06] and is PROVED here from these: realization by concatenations
that are not embedded
(`Kahn.lemma_4_3`, for [Kah06, 5.3]), alignment (`Kahn.lemma_4_4`, for [Kah06, 5.4]), the weight
inequality for
dilatation `κ` (`Align.proj_le`), Lemmas 4.1 and 4.2 with time `8p = 3p + 5p`, and the count of
Section 4.4.

PREPRINT, other authors: Section 4 uses 2.3(d) only through `Arcs.inc_le`, that is `X|K_i ≤ w_i`,
which the paper
quotes from [KL26, Theorem 3.9] (2026). This half of 2.3(d) also follows from the proof of Lemma
3.2 (disjoint
intervals of length at least `u_j` on a circle of length `a`). The other half, `Arcs.err`, is used
in Section 3 only,
and does depend on [KL26] and [KKL26].

Constants: `upper` has the threshold `w₁ = 100 / c`, so it depends on neither `p`, `κ`, `w` nor
the map. The dilatation
enters the final bound as the factor `κ` in `3 κ p w / 16`. The contradiction hypothesis (`w > n`,
`W_out/(pw) < 1/n`)
is not used in this file: it is replaced by "for `w ≥ w₁`" and by the error term in
`Walks.prop_3_11`.
-/

@[expose] public section

open Set MeasureTheory ENNReal unitInterval
open scoped Finset

noncomputable section
namespace MLC.AmpFinal

open MLC.Walks (Base Cover Flow Retained)

/-! ## Proper paths and their homotopy classes -/

section Paths
variable {S : Type*} [TopologicalSpace S]

/--
A path that has its ends in the closed set `F` (the holes) and is otherwise disjoint from `F`: a
proper path of
the surface `S \ F`, with its ends added. -/
def Proper (F : Set S) (a : C(I, S)) : Prop :=
  a 0 ∈ F ∧ a 1 ∈ F ∧ ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ F

/-- Proper homotopy: the ends slide on the holes. Its classes are the classes of Section 2.3. -/
def Hom (F : Set S) (a b : C(I, S)) : Prop := ContinuousMap.HomotopicWith a b (Proper F)

lemma hom_iff {F : Set S} {a b : C(I, S)} : Hom F a b ↔ ∃ H : C(I × I, S), (∀ t, H (0, t) = a t) ∧
    (∀ t, H (1, t) = b t) ∧ ∀ s, Proper F (H.curry s) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap, H.map_zero_left, H.map_one_left, H.prop'⟩
  · rintro ⟨H, h0, h1, h2⟩
    exact ⟨⟨⟨H, h0, h1⟩, h2⟩⟩

lemma Hom.refl {F : Set S} {a : C(I, S)} (h : Proper F a) : Hom F a a :=
  ContinuousMap.HomotopicWith.refl a h
lemma Hom.symm {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Hom F b a :=
  ContinuousMap.HomotopicWith.symm h
lemma Hom.trans {F : Set S} {a b c : C(I, S)} (h : Hom F a b) (h' : Hom F b c) : Hom F a c :=
  ContinuousMap.HomotopicWith.trans h h'

lemma Hom.left {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Proper F a := by
  obtain ⟨H, h0, -, h2⟩ := hom_iff.1 h
  have : H.curry 0 = a := ContinuousMap.ext h0
  exact this ▸ h2 0

lemma Hom.right {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Proper F b := h.symm.left

/-- A preconnected set in the union of two disjoint closed sets lies in the one it meets. -/
lemma stay {A B s : Set S} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hs : IsPreconnected s) (h : s ⊆ A ∪ B) (hm : (s ∩ A).Nonempty) : s ⊆ A :=
  by
  intro x hx
  rcases h hx with h1 | h1
  · exact h1
  · obtain ⟨y, hy⟩ := (isPreconnected_closed_iff.1 hs) A B hA hB h hm ⟨x, hx, h1⟩
    exact absurd hy.2.2 (Set.disjoint_left.1 hd hy.2.1)

lemma range_pre (g : C(I, S)) : IsPreconnected (range g) := isPreconnected_range g.continuous

/-- The path run backwards. -/
def revp (a : C(I, S)) : C(I, S) := a.comp ⟨σ, continuous_symm⟩

@[simp] lemma revp_apply (a : C(I, S)) (t : I) : revp a t = a (σ t) := rfl
@[simp] lemma revp_revp (a : C(I, S)) : revp (revp a) = a := by ext t; simp

lemma range_revp (a : C(I, S)) : range (revp a) = range a := by
  ext x; constructor
  · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨σ t, by simp⟩

lemma Proper.revp {F : Set S} {a : C(I, S)} (h : Proper F a) : Proper F (revp a) := by
  refine ⟨by simpa using h.2.1, by simpa using h.1, fun t h0 h1 => h.2.2 _ ?_ ?_⟩
  · intro h; exact h1 (by simpa using congrArg σ h)
  · intro h; exact h0 (by simpa using congrArg σ h)

lemma Hom.revp {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Hom F (revp a) (revp b) :=
  by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
  refine
    hom_iff.2
      ⟨H.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩, fun t => h0 _, fun t => h1 _, fun s =>
        ?_⟩
  exact (h2 s).revp

/-- Homotopic up to orientation. -/
def HomU (F : Set S) (a b : C(I, S)) : Prop := Hom F a b ∨ Hom F a (AmpFinal.revp b)

lemma Hom.map {S' : Type*} [TopologicalSpace S'] {F : Set S'} (g : C(S, S')) {a b : C(I, S)}
    (h : Hom (g ⁻¹' F) a b) : Hom F (g.comp a) (g.comp b) := by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
  exact hom_iff.2 ⟨g.comp H, fun t => congrArg g (h0 t), fun t => congrArg g (h1 t), fun s => h2 s⟩

/--
`⟨a, c⟩ = 0`: the classes have disjoint representatives. The paper takes embedded ones; geodesic
representatives
show that this is the same (`ACCEPTED`, end of the proof of Lemma 4.3), so nothing is lost.
-/
def Dj (F : Set S) (a c : C(I, S)) : Prop :=
  ∃ a' c', Hom F a a' ∧ Hom F c c' ∧ Disjoint (range a') (range c')

lemma Dj.congr {F : Set S} {a b c d : C(I, S)} (h : Dj F a c) (h1 : Hom F b a)
    (h2 : Hom F d c) : Dj F b d :=
  by
  obtain ⟨a', c', e1, e2, e3⟩ := h
  exact ⟨a', c', h1.trans e1, h2.trans e2, e3⟩

lemma Dj.revp {F : Set S} {a c : C(I, S)} (h : Dj F a c) : Dj F (revp a) c := by
  obtain ⟨a', c', e1, e2, e3⟩ := h
  exact ⟨AmpFinal.revp a', c', e1.revp, e2, by rwa [range_revp]⟩

/-- The path can be pushed into the holes. -/
def Trivial (F : Set S) (a : C(I, S)) : Prop :=
  ∃ H : C(I × I, S), (∀ t, H (0, t) = a t) ∧ (∀ s, s ≠ 1 → Proper F (H.curry s)) ∧ ∀ t, H (1, t) ∈ F

/-- a path that is homotopic to a trivial one is trivial -/
lemma triv_congr {S : Type*} [TopologicalSpace S] {F : Set S} {x y : C(I, S)}
    (h : Hom F x y) (hy : Trivial F y) : Trivial F x :=
  by
  obtain ⟨H, h0, h1, h2⟩ := AmpFinal.hom_iff.1 h
  obtain ⟨K, k0, k1, k2⟩ := hy
  let H₁ : ContinuousMap.Homotopy x y := ⟨H, h0, h1⟩
  let H₂ : ContinuousMap.Homotopy y (K.curry 1) := ⟨K, k0, fun t => rfl⟩
  have key :
    ∀ s : I,
      (∃ s' : I, ∀ t, (H₁.trans H₂) (s, t) = H (s', t)) ∨
        ∃ s' : I, (s ≠ 1 → s' ≠ 1) ∧ ∀ t, (H₁.trans H₂) (s, t) = K (s', t) :=
    fun s => by
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · exact
        Or.inl
          ⟨⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩, fun t => by
            rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left hs]; rfl⟩
    · refine
        Or.inr
          ⟨⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩⟩,
            fun h h' => h ?_, fun t => by
            rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right hs]; rfl⟩
      have h' : 2 * (s : ℝ) - 1 = 1 := congrArg Subtype.val h'
      exact Subtype.ext (show (s : ℝ) = 1 by linarith)
  refine
    ⟨(H₁.trans H₂).toContinuousMap, fun t => (H₁.trans H₂).apply_zero t, fun s hs => ?_,
      fun t => ?_⟩
  · rcases key s with ⟨s', h'⟩ | ⟨s', h3, h'⟩
    · have e : (H₁.trans H₂).toContinuousMap.curry s = H.curry s' := ContinuousMap.ext h'
      rw [e]; exact h2 s'
    · have e : (H₁.trans H₂).toContinuousMap.curry s = K.curry s' := ContinuousMap.ext h'
      rw [e]; exact k1 s' (h3 hs)
  · have e : (H₁.trans H₂) (1, t) = K (1, t) := (H₁.trans H₂).apply_one t
    change (H₁.trans H₂) (1, t) ∈ F
    rw [e]; exact k2 t

/-! ### Concatenation -/

/-- `a` on `[-1,0]`, `e` on `[0,1]`, `b` on `[1,2]`, constant outside. -/
def g3 (a e b : I → S) (x : ℝ) : S :=
  if x ≤ 0 then a (projIcc 0 1 zero_le_one (x + 1)) else
    if x ≤ 1 then e (projIcc 0 1 zero_le_one x) else b (projIcc 0 1 zero_le_one (x - 1))

lemma g3_cont {Y : Type*} [TopologicalSpace Y] {a e b : Y × I → S} (ha : Continuous a)
    (he : Continuous e) (hb : Continuous b) (h1 : ∀ y, a (y, 1) = e (y, 0))
    (h2 : ∀ y, e (y, 1) = b (y, 0)) :
    Continuous fun z : Y × ℝ =>
      g3 (fun t => a (z.1, t)) (fun t => e (z.1, t)) (fun t => b (z.1, t)) z.2 :=
  by
  have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  unfold g3
  refine
    Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_)
      (by fun_prop) (by fun_prop) ?_
  · rintro ⟨y, x⟩ (rfl : x = 1)
    simp [h2]
  · rintro ⟨y, x⟩ (rfl : x = 0)
    simp [h1]

omit [TopologicalSpace S] in
lemma g3_neg {a e b : I → S} (s : I) : g3 a e b (-(s : ℝ)) = a (σ s) := by
  unfold g3
  rw [ite_eq_left (by linarith [s.property.1])]
  congr 1; apply Subtype.ext
  rw [projIcc_of_mem _ (⟨by linarith [s.property.2],
      by linarith [s.property.1]⟩ : -(s : ℝ) + 1 ∈ Icc (0 : ℝ) 1)]
  simp; ring

omit [TopologicalSpace S] in
lemma g3_mid {a e b : I → S} (s : I) (h : a 1 = e 0) : g3 a e b (s : ℝ) = e s := by
  unfold g3
  rcases eq_or_lt_of_le s.property.1 with h0 | h0
  · have : s = 0 := Subtype.ext h0.symm
    subst this; simp [h]
  · rw [ite_eq_right (not_le.2 h0), ite_eq_left s.property.2, projIcc_val]

omit [TopologicalSpace S] in
lemma g3_pos {a e b : I → S} (s : I) (h : e 1 = b 0) : g3 a e b (1 + (s : ℝ)) = b s := by
  unfold g3
  rw [ite_eq_right (by linarith [s.property.1])]
  rcases eq_or_lt_of_le s.property.1 with h0 | h0
  · have : s = 0 := Subtype.ext h0.symm
    subst this; simp [h]
  · rw [ite_eq_right (by linarith)]
    congr 1; apply Subtype.ext; simp

omit [TopologicalSpace S] in
/-- Every value of `g3` on `[-1, 2]`. -/
lemma g3_cases {a e b : I → S} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 2) (h : a 1 = e 0) (h' : e 1 = b 0) :
    (∃ u : I, x = -(u : ℝ) ∧ g3 a e b x = a (σ u)) ∨ (∃ u : I, x = u ∧ g3 a e b x = e u) ∨
      ∃ u : I, x = 1 + u ∧ g3 a e b x = b u := by
  rcases le_total x 0 with h0 | h0
  · refine Or.inl ⟨⟨-x, by linarith, by linarith [hx.1]⟩, by simp, ?_⟩
    rw [← g3_neg (a := a) (e := e) (b := b)]; simp
  · rcases le_total x 1 with h1 | h1
    · exact Or.inr (Or.inl ⟨⟨x, h0, h1⟩, rfl, g3_mid ⟨x, h0, h1⟩ h⟩)
    · refine Or.inr (Or.inr ⟨⟨x - 1, by linarith, by linarith [hx.2]⟩, by simp, ?_⟩)
      rw [← g3_pos (a := a) _ h']; simp

lemma range3 (t : I) : 3 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 2 :=
  ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

/-- The path `a`, then `e`, then `b`. -/
def glue (a e b : C(I, S)) (h1 : a 1 = e 0) (h2 : e 1 = b 0) : C(I, S) :=
  ⟨fun t => g3 a e b (3 * (t : ℝ) - 1),
    by
    have :=
      g3_cont (Y := Unit) (a := fun z => a z.2) (e := fun z => e z.2) (b := fun z => b z.2)
        (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => h1) fun _ => h2
    exact
      this.comp (g := fun z : Unit × ℝ => _) (f := fun t : I => ((), 3 * (t : ℝ) - 1))
        (by fun_prop)⟩

lemma glue_zero {a e b : C(I, S)} (h1 : a 1 = e 0) (h2 : e 1 = b 0) : glue a e b h1 h2 0 = a 0 := by
  have := g3_neg (a := a) (e := e) (b := b) 1
  simpa [glue] using this

lemma glue_one {a e b : C(I, S)} (h1 : a 1 = e 0) (h2 : e 1 = b 0) : glue a e b h1 h2 1 = b 1 := by
  have := g3_pos (a := a) (e := e) (b := b) 1 h2
  have h3 : 3 * ((1:I):ℝ) - 1 = 1 + ((1:I):ℝ) := by norm_num
  change g3 a e b (3 * ((1:I):ℝ) - 1) = _
  rw [h3, this]

lemma glue_cases {a e b : C(I, S)} (h1 : a 1 = e 0) (h2 : e 1 = b 0) (t : I) :
    (∃ u, glue a e b h1 h2 t = a u ∧ (t ≠ 0 → u ≠ 0)) ∨
      (∃ u, glue a e b h1 h2 t = e u) ∨ ∃ u, glue a e b h1 h2 t = b u ∧ (t ≠ 1 → u ≠ 1) :=
  by
  rcases g3_cases (a := a) (e := e) (b := b) (range3 t) h1 h2 with ⟨u, h, h'⟩ | ⟨u, -, h'⟩ |
    ⟨u, h, h'⟩
  · refine Or.inl ⟨σ u, h', fun h0 h3 => h0 ?_⟩
    have : u = 1 := by simpa using congrArg σ h3
    subst this
    have h : 3 * (t : ℝ) - 1 = -1 := h
    exact Subtype.ext (show (t : ℝ) = 0 by linarith)
  · exact Or.inr (Or.inl ⟨u, h'⟩)
  · refine Or.inr (Or.inr ⟨u, h', fun h0 h3 => h0 ?_⟩)
    subst h3
    have h : 3 * (t : ℝ) - 1 = 1 + 1 := h
    exact Subtype.ext (show (t : ℝ) = 1 by linarith)

/--
`Conc J L b`: `b` is the concatenation of the paths of `L`, in order, consecutive ends joined by
paths
inside `J`. It need not be embedded. -/
inductive Conc (J : Set S) : List C(I, S) → C(I, S) → Prop
  | single (a : C(I, S)) : Conc J [a] a
  |
  cons (a e b : C(I, S)) (L : List C(I, S)) (h1 : a 1 = e 0) (h2 : e 1 = b 0)
    (he : ∀ t, e t ∈ J) (hb : Conc J L b) : Conc J (a :: L) (glue a e b h1 h2)

lemma Conc.ne_nil {J : Set S} {L : List C(I, S)} {b : C(I, S)} (h : Conc J L b) : L ≠ [] := by
  cases h <;> simp

/-- Interior points of a concatenation avoid `F₀` if those of the pieces do and `J` does. -/
lemma Conc.interior {J F₀ F₁ : Set S} (hJ : Disjoint J F₀) (hF : F₀ ⊆ F₁) {L : List C(I, S)}
    {b : C(I, S)} (h : Conc J L b) :
    (∀ a ∈ L, Proper F₁ a) → ∀ t, t ≠ 0 → t ≠ 1 → b t ∉ F₀ := by
  induction h with
  | single a => intro hL t h0 h1 h; exact (hL a (by simp)).2.2 t h0 h1 (hF h)
  | cons a e b L h1 h2 he hb ih =>
    intro hL t h0 h1'
    have ih' := ih fun x hx => hL x (by simp [hx])
    have hJ' : ∀ u, e u ∉ F₀ := fun u h => Set.disjoint_left.1 hJ (he u) h
    rcases glue_cases h1 h2 t with ⟨u, h, hu⟩ | ⟨u, h⟩ | ⟨u, h, hu⟩ <;> rw [h]
    · by_cases hu1 : u = 1
      · rw [hu1, h1]; exact hJ' 0
      · exact fun h => (hL a (by simp)).2.2 u (hu h0) hu1 (hF h)
    · exact hJ' u
    · by_cases hu0 : u = 0
      · rw [hu0, ← h2]; exact hJ' 1
      · exact ih' u hu0 (hu h1')

lemma Conc.range_disj {J : Set S} {A : Set S} (hJ : Disjoint J A) {L : List C(I, S)} {b : C(I, S)}
    (h : Conc J L b) : (∀ a ∈ L, Disjoint (range a) A) → Disjoint (range b) A := by
  induction h with
  | single a => intro h; exact h a (by simp)
  | cons a e b L h1 h2 he hb ih =>
    intro hL
    have ih' := ih fun x hx => hL x (by simp [hx])
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    rcases glue_cases h1 h2 t with ⟨u, h, -⟩ | ⟨u, h⟩ | ⟨u, h, -⟩ <;> rw [h]
    · exact Set.disjoint_left.1 (hL a (by simp)) ⟨u, rfl⟩
    · exact Set.disjoint_left.1 hJ (he u)
    · exact Set.disjoint_left.1 ih' ⟨u, rfl⟩

lemma Conc.map {S' : Type*} [TopologicalSpace S'] (g : C(S, S')) {J : Set S} {J' : Set S'}
    (hJ : MapsTo g J J') {L : List C(I, S)} {b : C(I, S)} (h : Conc J L b) :
    Conc J' (L.map g.comp) (g.comp b) := by
  induction h with
  | single a => exact .single _
  | cons a e b L h1 h2 he hb
    ih =>
    have h :=
      Conc.cons (g.comp a) (g.comp e) (g.comp b) _ (congrArg g h1) (congrArg g h2)
        (fun t => hJ (he t)) ih
    have h3 :
      g.comp (glue a e b h1 h2) =
        glue (g.comp a) (g.comp e) (g.comp b) (congrArg g h1) (congrArg g h2) :=
      by
      ext t
      change g (g3 _ _ _ _) = g3 _ _ _ _
      unfold g3
      split_ifs <;> rfl
    rw [List.map_cons, h3]; exact h

/-- Joins can follow moving ends: the square retracts onto three of its sides. -/
lemma join_family (u v e : C(I, S)) (h0 : u 0 = e 0) (h1 : v 0 = e 1) :
    ∃ E : C(I × I, S),
      (∀ t, E (0, t) = e t) ∧
        (∀ s, E (s, 0) = u s) ∧
          (∀ s, E (s, 1) = v s) ∧
            ∀ J : Set S, (∀ t, u t ∈ J) → (∀ t, v t ∈ J) → (∀ t, e t ∈ J) → ∀ z, E z ∈ J :=
  by
  have h0' : revp u 1 = e 0 := by simpa using h0
  have hc : Continuous fun z : Unit × ℝ => g3 (revp u) e v z.2 :=
    g3_cont (Y := Unit) (a := fun z => revp u z.2) (e := fun z => e z.2) (b := fun z =>
      v z.2) (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => h0') fun _ => h1.symm
  have hmem : ∀ z : I × I, -(z.1 : ℝ) + z.2 * (1 + 2 * z.1) ∈ Icc (-1 : ℝ) 2 :=
    by
    rintro ⟨⟨s, h1, h2⟩, ⟨t, h3, h4⟩⟩
    constructor <;> simp only <;>
      nlinarith [mul_nonneg h1 h3, mul_nonneg h1 (sub_nonneg.2 h4)]
  refine
    ⟨⟨fun z => g3 (revp u) e v (-(z.1 : ℝ) + z.2 * (1 + 2 * z.1)),
        hc.comp (f := fun z : I × I => ((), -(z.1 : ℝ) + z.2 * (1 + 2 * z.1)))
          (by fun_prop)⟩,
      fun t => ?_, fun s => ?_, fun s => ?_, fun J hu hv he z => ?_⟩
  · have := g3_mid (a := revp u) (e := e) (b := v) t h0'
    simpa using this
  · have := g3_neg (a := revp u) (e := e) (b := v) s
    simpa using this
  · have := g3_pos (a := revp u) (e := e) (b := v) s h1.symm
    have h3 : -(s : ℝ) + ((1 : I) : ℝ) * (1 + 2 * s) = 1 + s := by simp; ring
    change g3 _ _ _ (-(s : ℝ) + ((1 : I) : ℝ) * (1 + 2 * s)) = _
    rw [h3, this]
  · change g3 _ _ _ _ ∈ J
    rcases g3_cases (a := revp u) (e := e) (b := v) (hmem z) h0' h1.symm with ⟨w, -, h⟩ |
        ⟨w, -, h⟩ | ⟨w, -, h⟩ <;>
      rw [h]
    exacts [hu _, he _, hv _]

/--
A concatenation follows homotopies of its pieces. `F₁` is the union of the closed sets `J` and `F₁
\ J`.
-/
lemma Conc.family {J F₁ : Set S} (hJ : IsClosed J) (hJ' : IsClosed (F₁ \ J)) :
    ∀ (Hs : List C(I × I, S)),
      (∀ H ∈ Hs, ∀ s, Proper F₁ (H.curry s)) →
        ∀ b,
          Conc J (Hs.map fun H => H.curry 0) b →
            ∃ K : C(I × I, S),
              K.curry 0 = b ∧ ∀ s, Conc J (Hs.map fun H => H.curry s) (K.curry s) :=
  by
  classical
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ F₁) → g 0 ∈ J → ∀ s, g s ∈ J := fun g hg h0 s =>
    stay hJ hJ' disjoint_sdiff_right (range_pre g)
      (by rintro _ ⟨t, rfl⟩; by_cases h : g t ∈ J; exacts [Or.inl h, Or.inr ⟨hg t, h⟩])
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  intro Hs
  induction Hs with
  | nil => intro _ b h; exact absurd rfl h.ne_nil
  | cons H Hs ih =>
    intro hP b hb
    rw [List.map_cons] at hb
    generalize hLe : (Hs.map fun H => H.curry 0) = L at hb
    generalize hae : H.curry 0 = a at hb
    cases hb with
    | single =>
      have : Hs = [] := by simpa using hLe
      subst this
      exact ⟨H, hae, fun s => .single _⟩
    | cons _ e b' _ h1 h2 he hb' =>
      subst hLe; subst hae
      obtain ⟨K, hK0, hK⟩ := ih (fun H' h => hP H' (by simp [h])) b' hb'
      have hstart : ∀ s, K.curry s 0 ∈ F₁ := by
        intro s
        have := hK s
        generalize hL : (Hs.map fun H => H.curry s) = L at this
        have hLP : ∀ x ∈ L, Proper F₁ x := by
          rw [← hL]; intro x hx
          obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
          exact hP H' (by simp [h1]) s
        generalize K.curry s = k at this ⊢
        cases this with
        | single => exact (hLP _ (by simp)).1
        | cons a e b L h1 h2 => rw [glue_zero]; exact (hLP a (by simp)).1
      let u : C(I, S) := ⟨fun s => H (s, 1), by fun_prop⟩
      let v : C(I, S) := ⟨fun s => K (s, 0), by fun_prop⟩
      have hu0 : u 0 = e 0 := h1
      have hv0 : v 0 = e 1 := by rw [h2, ← hK0]; rfl
      have hu : ∀ s, u s ∈ J := hstay u (fun s => (hP H (by simp) s).2.1) (hu0 ▸ he 0)
      have hv : ∀ s, v s ∈ J := hstay v hstart (hv0 ▸ he 1)
      obtain ⟨E, hE0, hE1, hE2, hE3⟩ := join_family u v e hu0 hv0
      have e1 : ∀ s, H.curry s 1 = E.curry s 0 := fun s => (hE1 s).symm
      have e2 : ∀ s, E.curry s 1 = K.curry s 0 := fun s => hE2 s
      have hc := g3_cont (Y := I) H.continuous E.continuous K.continuous e1 e2
      refine
        ⟨⟨fun z => g3 (H.curry z.1) (E.curry z.1) (K.curry z.1) (3 * (z.2 : ℝ) - 1),
            hc.comp (f := fun z : I × I => (z.1, 3 * (z.2 : ℝ) - 1)) (by fun_prop)⟩,
          ?_, fun s => ?_⟩
      · have hE0' : E.curry 0 = e := ContinuousMap.ext hE0
        subst hK0; subst hE0'; rfl
      · exact
          .cons (H.curry s) (E.curry s) (K.curry s) _ (e1 s) (e2 s)
            (fun t => hE3 J hu hv he _) (hK s)

lemma exists_homs {F : Set S} {L L' : List C(I, S)} (h : List.Forall₂ (Hom F) L L') :
    ∃ Hs : List C(I × I, S),
      (∀ H ∈ Hs, ∀ s, Proper F (H.curry s)) ∧
        (Hs.map fun H => H.curry 0) = L ∧ (Hs.map fun H => H.curry 1) = L' :=
  by
  induction h with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
    obtain ⟨Hs, e0, e1, e2⟩ := ih
    refine ⟨H :: Hs, ?_, ?_, ?_⟩
    · intro H' h'
      rcases List.mem_cons.1 h' with rfl | h'
      exacts [h2, e0 H' h']
    · rw [List.map_cons, e1]; congr 1; exact ContinuousMap.ext h0
    · rw [List.map_cons, e2]; congr 1; exact ContinuousMap.ext h1

/--
**The class of a concatenation depends only on the classes of its pieces**, up to the choice of
the joins.
-/
theorem Conc.congr {J F₀ F₁ : Set S} (hJ : IsClosed J) (hF₀ : IsClosed F₀)
    (hd : Disjoint J F₀) (hF : F₁ = J ∪ F₀) {L L' : List C(I, S)}
    (hL : List.Forall₂ (Hom F₁) L L') {b : C(I, S)} (h : Conc J L b) (hb : Proper F₀ b) :
    ∃ b', Conc J L' b' ∧ Hom F₀ b b' :=
  by
  have hsd : F₁ \ J = F₀ := by rw [hF, union_sdiff_left]; exact hd.symm.sdiff_eq_left
  obtain ⟨Hs, hP, rfl, rfl⟩ := exists_homs hL
  obtain ⟨K, hK0, hK⟩ := Conc.family hJ (hsd ▸ hF₀) Hs hP b h
  refine
    ⟨K.curry 1, hK 1, hom_iff.2 ⟨K, fun t => by rw [← hK0]; rfl, fun t => rfl, fun s => ?_⟩⟩
  have hends : ∀ s, K.curry s 0 ∈ F₁ ∧ K.curry s 1 ∈ F₁ :=
    by
    intro s
    have key :
      ∀ (L : List C(I, S)) c, Conc J L c → (∀ x ∈ L, Proper F₁ x) → c 0 ∈ F₁ ∧ c 1 ∈ F₁ :=
      by
      intro L c hc
      induction hc with
      | single a => intro h; exact ⟨(h a (by simp)).1, (h a (by simp)).2.1⟩
      | cons a e b L h1 h2 he hb ih =>
        intro h
        rw [glue_zero, glue_one]
        exact ⟨(h a (by simp)).1, (ih fun x hx => h x (by simp [hx])).2⟩
    refine key _ _ (hK s) fun x hx => ?_
    obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
    exact hP H' h1 s
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ F₁) → g 0 ∈ F₀ → ∀ s, g s ∈ F₀ := fun g hg h0 s =>
    stay hF₀ hJ hd.symm (range_pre g)
      (by rintro _ ⟨t, rfl⟩; have := hg t; rw [hF] at this; exact this.symm)
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  refine
    ⟨hstay ⟨fun s => K (s, 0), by fun_prop⟩ (fun s => (hends s).1) ?_ s,
      hstay ⟨fun s => K (s, 1), by fun_prop⟩ (fun s => (hends s).2) ?_ s, ?_⟩
  · change K.curry 0 0 ∈ F₀; rw [hK0]; exact hb.1
  · change K.curry 0 1 ∈ F₀; rw [hK0]; exact hb.2.1
  · refine (hK s).interior hd (hF ▸ subset_union_right) fun x hx => ?_
    obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
    exact hP H' h1 s

/-- Homotopies keep the ends in the piece of the holes where they start. -/
lemma Hom.stay {J F₀ : Set S} (hJ : IsClosed J) (hF₀ : IsClosed F₀) (hd : Disjoint J F₀)
    {a b : C(I, S)} (h : Hom (J ∪ F₀) a b) :
    (a 0 ∈ F₀ → b 0 ∈ F₀) ∧ (a 1 ∈ F₀ → b 1 ∈ F₀) ∧ (a 0 ∈ F₀ → a 1 ∈ F₀ → Hom F₀ a b) :=
  by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ J ∪ F₀) → g 0 ∈ F₀ → ∀ s, g s ∈ F₀ :=
    fun g hg h0 s =>
    AmpFinal.stay hF₀ hJ hd.symm (range_pre g) (by rintro _ ⟨t, rfl⟩; exact (hg t).symm)
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  have e0 : a 0 ∈ F₀ → ∀ s, H (s, 0) ∈ F₀ := fun h =>
    hstay ⟨fun s => H (s, 0), by fun_prop⟩ (fun s => (h2 s).1)
      (by change H (0, 0) ∈ F₀; rwa [h0])
  have e1 : a 1 ∈ F₀ → ∀ s, H (s, 1) ∈ F₀ := fun h =>
    hstay ⟨fun s => H (s, 1), by fun_prop⟩ (fun s => (h2 s).2.1)
      (by change H (0, 1) ∈ F₀; rwa [h0])
  exact
    ⟨fun h => h1 0 ▸ e0 h 1, fun h => h1 1 ▸ e1 h 1, fun h h' =>
      hom_iff.2
        ⟨H, h0, h1, fun s =>
          ⟨e0 h s, e1 h' s, fun t ht ht' hm => (h2 s).2.2 t ht ht' (Or.inr hm)⟩⟩⟩

end Paths

/-! ## The superstable model (Sections 2.4 to 2.6) -/

/--
The topological data of the superstable model: `S` is the sphere, `f` the polynomial `P`, `D j`
the closed
immediate basins, `Out = {∞}`, `T` the Hubbard tree. The fields are obvious for these. -/
structure Sys (p : ℕ) [NeZero p] where
  /-- the sphere -/
  S : Type
  /-- its topology -/
  [top : TopologicalSpace S]
  /-- the map `P` -/
  f : C(S, S)
  /-- the closed immediate basins `D_0, …, D_{p-1}` -/
  D : ZMod p → Set S
  /-- the outer end -/
  Out : Set S
  /-- the Hubbard tree -/
  T : Set S
  /-- the `D_j` are closed. `ACCEPTED` [Kah06, 4.1] -/
  D_closed : ∀ j, IsClosed (D j)
  /-- the `D_j` are pairwise disjoint. `ACCEPTED` [Kah06, 4.1] -/
  D_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j)
  /-- `∞` is closed -/
  Out_closed : IsClosed Out
  /-- the basins are bounded -/
  D_Out : ∀ j, Disjoint (D j) Out
  /-- `P(D_j) ⊆ D_{j+1}` -/
  f_D : ∀ j, MapsTo f (D j) (D (j + 1))
  /-- `P⁻¹(∞) = ∞` -/
  f_Out : f ⁻¹' Out = Out
  /--
  the components of `P⁻¹(D)` other than the `D_j` have a closed union: there are finitely many
  components
  -/
  iso : IsClosed ((f ⁻¹' ⋃ j, D j) \ ⋃ j, D j)

attribute [instance] Sys.top

namespace Sys
variable {p : ℕ} [NeZero p] (M : Sys p)

/-- `P^l`. -/
def it (l : ℕ) : C(M.S, M.S) := ⟨M.f^[l], M.f.continuous.iterate l⟩

/-- `D^l = P^{-l}(D)`. -/
def Dl (l : ℕ) : Set M.S := M.f^[l] ⁻¹' ⋃ j, M.D j

/-- The holes of `ℂ \ P^{-l}(D)`, the outer one included. -/
def Fl (l : ℕ) : Set M.S := M.Dl l ∪ M.Out

lemma mem_D0 {x : M.S} : x ∈ M.Dl 0 ↔ ∃ j, x ∈ M.D j := by simp [Dl]

lemma f_Dl0 {x : M.S} (h : x ∈ M.Dl 0) : M.f x ∈ M.Dl 0 := by
  obtain ⟨j, h⟩ := M.mem_D0.1 h; exact M.mem_D0.2 ⟨_, M.f_D j h⟩

lemma Dl_add (t l : ℕ) : M.Dl (l + t) = M.it t ⁻¹' M.Dl l := by
  ext x; simp only [Dl, it, mem_preimage, ContinuousMap.coe_mk, Function.iterate_add_apply]

lemma Dl_mono_add (l : ℕ) : ∀ t, M.Dl l ⊆ M.Dl (l + t)
  | 0 => subset_rfl
  | t + 1 => (Dl_mono_add l t).trans fun x hx => by
      change M.f^[l + t + 1] x ∈ ⋃ j, M.D j
      rw [Function.iterate_succ_apply']; exact M.f_Dl0 hx

lemma Dl_mono {l l' : ℕ} (h : l ≤ l') : M.Dl l ⊆ M.Dl l' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h; exact M.Dl_mono_add l t

lemma it_Out (t : ℕ) : M.it t ⁻¹' M.Out = M.Out := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : M.it (t + 1) ⁻¹' M.Out = M.f ⁻¹' (M.it t ⁻¹' M.Out) := by
      ext x; simp only [it, mem_preimage, ContinuousMap.coe_mk, Function.iterate_succ_apply]
    rw [this, ih, M.f_Out]

lemma Fl_add (t l : ℕ) : M.Fl (l + t) = M.it t ⁻¹' M.Fl l := by
  rw [Fl, Fl, preimage_union, M.it_Out, M.Dl_add]

lemma Fl_succ (l : ℕ) : M.Fl (l + 1) = M.f ⁻¹' M.Fl l := M.Fl_add 1 l

lemma D0_closed : IsClosed (M.Dl 0) := isClosed_iUnion_of_finite M.D_closed
lemma F0_closed : IsClosed (M.Fl 0) := M.D0_closed.union M.Out_closed

lemma D0_Out : Disjoint (M.Dl 0) M.Out := Set.disjoint_left.2 fun x h h' => by
  obtain ⟨j, h⟩ := M.mem_D0.1 h; exact Set.disjoint_left.1 (M.D_Out j) h h'

lemma Dl_Out (l : ℕ) : Disjoint (M.Dl l) M.Out := by
  have h1 := M.Dl_add l 0
  have h2 := M.it_Out l
  rw [zero_add] at h1
  have h3 : Disjoint (M.it l ⁻¹' M.Dl 0) (M.it l ⁻¹' M.Out) := M.D0_Out.preimage _
  rwa [← h1, h2] at h3

/-- The components of `P⁻¹(D)` other than the `D_j`, inside which arcs may be joined. -/
def J1 : Set M.S := M.Dl 1 \ M.Dl 0

lemma J1_closed : IsClosed M.J1 := M.iso
lemma J1_F0 : Disjoint M.J1 (M.Fl 0) := by
  rw [Fl, disjoint_union_right]
  exact ⟨disjoint_sdiff_left, (M.Dl_Out 1).mono_left sdiff_subset⟩
lemma F1_eq : M.Fl 1 = M.J1 ∪ M.Fl 0 := by
  rw [Fl, Fl, J1, ← union_assoc, sdiff_union_self,
    union_eq_self_of_subset_right (M.Dl_mono zero_le_one)]

/-- Horizontal arc of `ℂ \ P^{-l}(D)`: a non-trivial class with an embedded representative. -/
def HArc (l : ℕ) (a : C(I, M.S)) : Prop :=
  Proper (M.Fl l) a ∧ a 0 ∈ M.Dl l ∧ a 1 ∈ M.Dl l ∧ ¬ Trivial (M.Fl l) a ∧
    ∃ a', Hom (M.Fl l) a a' ∧ Function.Injective a'

/-- Vertical arc of `ℂ \ P^{-l}(D)` that lands on `D`. -/
def VArc (l : ℕ) (c : C(I, M.S)) : Prop :=
  Proper (M.Fl l) c ∧ c 0 ∈ M.Dl 0 ∧ c 1 ∈ M.Out ∧ ∃ c', Hom (M.Fl l) c c' ∧ Function.Injective c'

/--
Aligned with `T^l = P^{-l}(T)`: the class has a representative that runs in `T^l` (so in one
component of
`T^l \ D^l`, being connected and disjoint from `D^l` between its ends). -/
def Aligned (l : ℕ) (a : C(I, M.S)) : Prop :=
  ∃ a', Hom (M.Fl l) a a' ∧ ∀ t, t ≠ 0 → t ≠ 1 → a' t ∈ M.it l ⁻¹' M.T

/-- The disk of level `l` that contains `x`. -/
def comp (l : ℕ) (x : M.S) : Set M.S := connectedComponentIn (M.Dl l) x

/--
The graph `ℋ_l` of the arcs aligned with `T^l`; its vertices are the disks of level `l` (all other
sets are
isolated vertices). -/
def H (l : ℕ) : SimpleGraph (Set M.S)
    where
  Adj u
    v :=
    u ≠ v ∧ ∃ a, M.HArc l a ∧ M.Aligned l a ∧ s(u, v) = s(M.comp l (a 0), M.comp l (a 1))
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/--
`b` is realized from the set `E` of arcs of `ℂ \ P⁻¹(D)` (end of Section 2.4): it is represented
by a
concatenation, not necessarily embedded, of representatives, joined inside components of `P⁻¹(D) \
D`.
-/
def Realized (E : C(I, M.S) → Prop) (b : C(I, M.S)) : Prop :=
  ∃ L b', (∀ a ∈ L, E a) ∧ Conc M.J1 L b' ∧ Hom (M.Fl 0) b' b

/--
Iterated lifts of a vertical arc. A lift is a vertical arc of `ℂ \ P⁻¹(D)` landing on `D`; it is
then read in
`ℂ \ D`, the other components of `P⁻¹(D)` being filled. -/
inductive Iter (γ₀ : C(I, M.S)) : C(I, M.S) → Prop
  | base (γ : C(I, M.S)) (h : Hom (M.Fl 0) γ γ₀) : Iter γ₀ γ
  |
  step (γ γ' : C(I, M.S)) (h : Iter γ₀ γ) (h1 : M.VArc 1 γ')
    (h2 : Hom (M.Fl 0) (M.f.comp γ') γ) : Iter γ₀ γ'
  | hom (γ γ' : C(I, M.S)) (h : Iter γ₀ γ) (h1 : Hom (M.Fl 0) γ' γ) : Iter γ₀ γ'

end Sys

/--
What is used about the model beyond its definition. Every field is `ACCEPTED`: textbook topology
of surfaces and
coverings, or a statement of [Kah06] about the superstable polynomial itself, for which the paper
changes nothing.
-/
structure Kahn {p : ℕ} [NeZero p] (M : Sys p) where
  /--
  homotopy lifting for the covering `P : ℂ \ P^{-l-1}(D) → ℂ \ P^{-l}(D)`; at the ends it extends
  to the circles
    `∂P^{-l-1}(D)` and to `∞`. `ACCEPTED` (textbook) -/
  lift_hom :
    ∀ l a a₀,
      Proper (M.Fl (l + 1)) a →
        Hom (M.Fl l) (M.f.comp a) a₀ → ∃ a', Hom (M.Fl (l + 1)) a a' ∧ M.f.comp a' = a₀
  /--
  finitely many embedded arcs between the disks, any two disjoint or with the same range, leave
  room for a vertical arc: the unbounded component of the complement meets `D`.
    PROVED for the model (`PlaneArcs.outerArc`); first step of the proof of [Kah06, Lemma 5.4]
  -/
  outer :
    ∀ L : List C(I, M.S),
      (∀ a ∈ L, Proper (M.Fl 0) a ∧ a 0 ∈ M.Dl 0 ∧ a 1 ∈ M.Dl 0 ∧ Function.Injective a) →
        (∀ a ∈ L, ∀ b ∈ L, range a = range b ∨ Disjoint (range a) (range b)) →
          ∃ γ, M.VArc 0 γ ∧ ∀ a ∈ L, Disjoint (range a) (range γ)
  /--
  the iterated lifts of any vertical arc include every vertical arc that does not meet `T`.
  `ACCEPTED`
    [Kah06, Lemma 4.11] -/
  vert : ∀ γ₀ γ, M.VArc 0 γ₀ → M.VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.T) → M.Iter γ₀ γ
  /--
  a horizontal arc that meets no vertical arc of the complement of `T` is aligned. `ACCEPTED`
  (last step of the
    proof of [Kah06, Lemma 5.4]) -/
  last :
    ∀ b,
      M.HArc 0 b →
        (∀ γ, M.VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.T) → Dj (M.Fl 0) b γ) →
          M.Aligned 0 b
  /--
  a component of `T^l \ D^l` meets each disk in at most one point, so aligned arcs join distinct
  disks.
    `ACCEPTED` [Kah06, 4.2, 4.3] -/
  ends_ne : ∀ l a, M.HArc l a → M.Aligned l a → M.comp l (a 0) ≠ M.comp l (a 1)
  /-- `ℋ_l` is a tree of complete graphs. `ACCEPTED` [Kah06, 4.3, 4.7] -/
  blocks : ∀ l, Amp.Blocks.{0, 0} (M.H l)
  /--
  `P^l` is injective on each flag of `ℋ_l`, whose elements are arcs. `ACCEPTED` [Kah06, 4.7]
  -/
  flag_inj :
    ∀ l (Q : (blocks l).B) a a',
      M.HArc l a →
        M.Aligned l a →
          M.HArc l a' →
            M.Aligned l a' →
              M.comp l (a 0) = M.comp l (a' 0) →
                M.comp l (a 0) ∈ (blocks l).verts Q →
                  M.comp l (a 1) ∈ (blocks l).verts Q →
                    M.comp l (a' 1) ∈ (blocks l).verts Q →
                      Hom (M.Fl 0) ((M.it l).comp a) ((M.it l).comp a') → Hom (M.Fl l) a a'
  /--
  (2.2): the ends of an arc of `ℋ` have distance at least `2^l` in `ℋ_{pl}`. `ACCEPTED` [Kah06,
  Cor. 4.10]
  -/
  dist :
    ∀ l,
      1 ≤ l →
        ∀ a,
          M.HArc 0 a →
            M.Aligned 0 a →
              2 ^ l ≤ (M.H (p * l)).dist (M.comp (p * l) (a 0)) (M.comp (p * l) (a 1))

namespace Kahn
variable {p : ℕ} [NeZero p] {M : Sys p} (K : Kahn M)
include K

/-- Homotopy lifting for `P^l`. -/
lemma lift_it : ∀ l a a₀, Proper (M.Fl l) a → Hom (M.Fl 0) ((M.it l).comp a) a₀ →
    ∃ a', Hom (M.Fl l) a a' ∧ (M.it l).comp a' = a₀
  | 0, a, a₀, _, h => ⟨a₀, h, rfl⟩
  | l + 1, a, a₀, ha, h => by
    have h1 : Proper (M.Fl l) (M.f.comp a) := by rw [M.Fl_succ] at ha; exact ha
    obtain ⟨c, hc, hc'⟩ := lift_it l (M.f.comp a) a₀ h1 h
    obtain ⟨a', h2, h3⟩ := K.lift_hom l a c ha hc
    exact ⟨a', h2, by rw [← hc', ← h3]; rfl⟩

omit K in
/--
**Lemma 4.3.** If `b` is realized from a set `E` of arcs, and the representative `c₁` of the
vertical arc `c`, landing on `D`, is disjoint from a representative of each arc of `E`, then `c₁`
is disjoint from a representative of `b`. The paper has "the class of `c` is disjoint from each
class of `E`" instead, and finds `c₁` by minimal position; in Lemma 4.4 the induction provides
`c₁`.
-/
theorem lemma_4_3 {E : C(I, M.S) → Prop} {b c c₁ : C(I, M.S)} (hb : M.Realized E b)
    (hc : M.VArc 1 c) (h2 : Hom (M.Fl 1) c c₁)
    (h : ∀ a, E a → ∃ a₁, Hom (M.Fl 1) a a₁ ∧ Disjoint (range a₁) (range c₁)) :
    Hom (M.Fl 0) c c₁ ∧ ∃ b₁, Hom (M.Fl 0) b b₁ ∧ Disjoint (range b₁) (range c₁) :=
  by
  obtain ⟨L, b', hL, hL', hb'⟩ := hb
  choose! g hg1 hg2 using h
  have h1 : List.Forall₂ (Hom (M.Fl 1)) L (L.map g) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun a ha => hg1 a (hL a ha)
  have h3 : ∀ a ∈ L.map g, Disjoint (range a) (range c₁) := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hg2 a (hL a ha)
  obtain ⟨b₁, h4, h5⟩ := Conc.congr M.J1_closed M.F0_closed M.J1_F0 M.F1_eq h1 hL' hb'.left
  have h2' := h2
  rw [M.F1_eq] at h2'
  obtain ⟨e0, e1, e2⟩ := h2'.stay M.J1_closed M.F0_closed M.J1_F0
  have hc0 : c 0 ∈ M.Fl 0 := Or.inl hc.2.1
  have hc1 : c 1 ∈ M.Fl 0 := Or.inr hc.2.2.1
  refine ⟨e2 hc0 hc1, b₁, hb'.symm.trans h5, h4.range_disj ?_ h3⟩
  rw [Set.disjoint_left]
  rintro _ hx ⟨t, rfl⟩
  by_cases ht0 : t = 0
  · subst ht0; exact Set.disjoint_left.1 M.J1_F0 hx (e0 hc0)
  by_cases ht1 : t = 1
  · subst ht1; exact Set.disjoint_left.1 M.J1_F0 hx (e1 hc1)
  exact h2.right.2.2 t ht0 ht1 (Or.inl hx.1)

/-- The arcs of `ℂ \ P⁻¹(D)` that are lifts of arcs of `L`: `P^* L`. -/
def _root_.MLC.AmpFinal.Sys.Pull (M : Sys p) (L : C(I, M.S) → Prop) (a : C(I, M.S)) : Prop :=
  Proper (M.Fl 1) a ∧ ∃ b, L b ∧ Hom (M.Fl 0) (M.f.comp a) b

omit K in
/-- The pieces of a realization may be replaced by homotopic ones. -/
lemma realized_congr {E E' : C(I, M.S) → Prop} {b : C(I, M.S)} (h : M.Realized E b)
    (hE : ∀ a, E a → ∃ a', E' a' ∧ Hom (M.Fl 1) a a') : M.Realized E' b := by
  obtain ⟨L, b', hL, h1, h2⟩ := h
  choose! g hg1 hg2 using hE
  have hF : List.Forall₂ (Hom (M.Fl 1)) L (L.map g) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun a ha => hg2 a (hL a ha)
  obtain ⟨b₁, h4, h5⟩ := Conc.congr M.J1_closed M.F0_closed M.J1_F0 M.F1_eq hF h1 h2.left
  refine ⟨_, b₁, fun a ha => ?_, h4, h5.symm.trans h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact hg1 x (hL x hx)

/--
**Lemma 4.4**, for any finite set `L` of horizontal arcs that are realized by embedded arcs `R a`,
any two of them disjoint or with the same range, and each of which, in one of its orientations, is
realized from `P^* L`: all of them are aligned with `T`. The induction hypothesis is stronger than
in the paper: ONE representative of the vertical arc is disjoint from a representative of each arc
of
`L`. It passes to lifts, so minimal position is not needed. -/
theorem lemma_4_4 (L : List C(I, M.S)) (hL : ∀ a ∈ L, M.HArc 0 a)
    (R : C(I, M.S) → C(I, M.S))
    (hR : ∀ a ∈ L, Hom (M.Fl 0) a (R a) ∧ Function.Injective (R a))
    (hd :
      ∀ a ∈ L, ∀ b ∈ L, range (R a) = range (R b) ∨ Disjoint (range (R a)) (range (R b)))
    (hinv : ∀ b ∈ L, ∃ b' ∈ L, HomU (M.Fl 0) b b' ∧ M.Realized (M.Pull (· ∈ L)) b') :
    ∀ b ∈ L, M.Aligned 0 b :=
  by
  have hq : ∀ {P : C(I, M.S) → Prop}, (∀ a ∈ L, P (R a)) → ∀ x ∈ L.map R, P x :=
    fun h x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha
  obtain ⟨γ₀, hγ₀, h₀⟩ :=
    K.outer (L.map R)
      (hq fun a ha => by
        obtain ⟨-, h0, h1, -⟩ := hL a ha
        have h2 := (hR a ha).1
        have h3 := M.F0_closed
        have h4 : Hom (M.Out ∪ M.Dl 0) a (R a) := by rw [union_comm]; exact h2
        obtain ⟨e0, e1, -⟩ := h4.stay M.Out_closed M.D0_closed M.D0_Out.symm
        exact ⟨h2.right, e0 h0, e1 h1, (hR a ha).2⟩)
      (hq fun a ha => hq fun b hb => hd a ha b hb)
  have key :
    ∀ γ,
      M.Iter γ₀ γ →
        ∃ c,
          Hom (M.Fl 0) γ c ∧
            ∀ b ∈ L, ∃ b₁, Hom (M.Fl 0) b b₁ ∧ Disjoint (range b₁) (range c) :=
    by
    intro γ h
    induction h with
    | base γ h =>
      exact ⟨γ₀, h, fun b hb => ⟨R b, (hR b hb).1, h₀ _ (List.mem_map_of_mem hb)⟩⟩
    | hom γ γ' _ h1 ih => obtain ⟨c, h2, h3⟩ := ih; exact ⟨c, h1.trans h2, h3⟩
    | step γ γ' _ h1 h2 ih =>
      obtain ⟨c, h3, h4⟩ := ih
      obtain ⟨c', h5, h6⟩ :=
        K.lift_hom 0 γ' c h1.1
          (h2.trans h3)
            -- the lifts of the arcs of `L` avoid the lift `c'`
      have h7 :
        ∀ a, M.Pull (· ∈ L) a → ∃ a₁, Hom (M.Fl 1) a a₁ ∧ Disjoint (range a₁) (range c') :=
        by
        rintro a ⟨ha, x, hx, hax⟩
        obtain ⟨x₁, h8, h9⟩ := h4 x hx
        obtain ⟨a', e1, e2⟩ := K.lift_hom 0 a x₁ ha (hax.trans h8)
        refine ⟨a', e1, Set.disjoint_left.2 ?_⟩
        rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
        exact Set.disjoint_left.1 h9 ⟨t, rfl⟩ ⟨s, by rw [← e2, ← h6]; exact congrArg M.f hs⟩
      have h8 :
        ∀ b ∈ L,
          Hom (M.Fl 0) γ' c' ∧ ∃ b₁, Hom (M.Fl 0) b b₁ ∧ Disjoint (range b₁) (range c') :=
        fun b hb => by
        obtain ⟨b', -, hbb, hr⟩ := hinv b hb
        obtain ⟨e0, b₁, e1, e2⟩ := lemma_4_3 hr h1 h5 h7
        rcases hbb with hbb | hbb
        · exact ⟨e0, b₁, hbb.trans e1, e2⟩
        · exact ⟨e0, revp b₁, hbb.trans e1.revp, by rwa [range_revp]⟩
      refine ⟨c', ?_, fun b hb => (h8 b hb).2⟩
      have h9 := h5
      rw [M.F1_eq] at h9
      exact (h9.stay M.J1_closed M.F0_closed M.J1_F0).2.2 (Or.inl h1.2.1) (Or.inr h1.2.2.1)
  refine fun b hb => K.last b (hL b hb) fun γ hγ hT => ?_
  obtain ⟨c, h1, h2⟩ := key γ (K.vert γ₀ γ hγ₀ hγ hT)
  obtain ⟨b₁, h3, h4⟩ := h2 b hb
  exact ⟨b₁, c, h3, h1, h4⟩

end Kahn

/-! ## Lemma 2.8 with the base points of the flags -/

/--
**Lemma 2.8**, as `Amp.Blocks.exists_flags`, with the extra information that the base point of
each flag lies
in its block. The proof is the same. -/
theorem exists_flags' {V : Type*} {G : SimpleGraph V} (T : Amp.Blocks G) {v v' : V}
    (hr : G.Reachable v v') (hvv : v ≠ v') :
    ∃ (x : ℕ → V) (Q : ℕ → T.B),
      (∀ i < G.dist v v', x i ∈ T.verts (Q i)) ∧
        (∀ i < G.dist v v',
            ∀ j < G.dist v v', i ≠ j → Disjoint (T.flag (x i) (Q i)) (T.flag (x j) (Q j))) ∧
          ∀ w : G.Walk v v', ∀ i < G.dist v v', ∃ e ∈ w.edges, e ∈ T.flag (x i) (Q i) :=
  by
  classical
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  set q := G.dist v v'
  set x : ℕ → V := p.getVert
  have hx0 : x 0 = v := p.getVert_zero
  have hxq : x q = v' := by rw [← hp]; exact p.getVert_length
  have hadj : ∀ i < q, G.Adj (x i) (x (i + 1)) := fun i hi =>
    p.adj_getVert_succ
      (hp ▸ hi)
        -- sub-walks of the geodesic
  have hsub :
    ∀ i j,
      i ≤ j →
        j ≤ q →
          ∃ w : G.Walk (x i) (x j),
            w.length = j - i ∧ ∀ u ∈ w.support, ∃ k, i ≤ k ∧ k ≤ j ∧ u = x k :=
    by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact ⟨.nil, by simp, fun u hu => ⟨i, le_rfl, le_rfl, by simpa using hu⟩⟩
    | succ j hij ih =>
      intro hj
      obtain ⟨w, hw, hs⟩ := ih (by omega)
      refine
        ⟨w.concat (hadj j (by omega)), by rw [SimpleGraph.Walk.length_concat]; omega, ?_⟩
      intro u hu
      rw [SimpleGraph.Walk.support_concat, List.mem_append] at hu
      rcases hu with hu | hu
      · obtain ⟨k, h1, h2, h3⟩ := hs u hu; exact ⟨k, h1, by omega, h3⟩
      · exact ⟨j + 1, by omega, le_rfl, by simpa using hu⟩
  have hdist : ∀ i j, i ≤ j → j ≤ q → ∀ w : G.Walk (x i) (x j), j - i ≤ w.length :=
    by
    intro i j hij hj w
    obtain ⟨w1, h1, -⟩ := hsub 0 i (Nat.zero_le _) (by omega)
    obtain ⟨w2, h2, -⟩ := hsub j q hj le_rfl
    have := SimpleGraph.dist_le (((w1.append w).append w2).copy hx0 hxq)
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append] at this
    change q ≤ _ at this
    omega
  have hne : ∀ i j, i < j → j ≤ q → x i ≠ x j :=
    by
    intro i j hij hj he
    have := hdist i j hij.le hj (SimpleGraph.Walk.nil.copy rfl he)
    simp at this; omega
  have hnadj : ∀ i j, i + 1 < j → j ≤ q → ¬G.Adj (x i) (x j) :=
    by
    intro i j hij hj ha
    have := hdist i j (by omega) hj ha.toWalk
    simp at this; omega
  have hq0 : 0 < q := hr.pos_dist_of_ne hvv
  have : Nonempty T.B := ⟨(T.cover (hadj 0 hq0)).choose⟩
  choose! Q hQ1 hQ2 using fun i (hi : i < q) => T.cover (hadj i hi)
  have hQne : ∀ i, i + 1 < q → Q i ≠ Q (i + 1) :=
    by
    intro i hi he
    exact
      hnadj i (i + 2) (by omega) (by omega)
        (T.complete (Q i) _ (hQ1 i (by omega)) _ (he ▸ hQ2 (i + 1) hi)
          (hne _ _ (by omega) (by omega)))
  have hdis : ∀ i j, i < j → j < q → Disjoint (T.flag (x i) (Q i)) (T.flag (x j) (Q j)) :=
    by
    intro i j hij hj
    rw [Set.disjoint_left]
    rintro e ⟨u, hu, hune, rfl⟩ ⟨u', hu', hune', he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hne i j hij hj.le h1
    · rw [h2] at hu
      rw [← h1] at hu'
      have hQQ : Q i = Q j :=
        T.edge_unique (hne i j hij hj.le) (hQ1 i (by omega)) hu hu' (hQ1 j hj)
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact
          hnadj i j h hj.le (T.complete (Q i) _ (hQ1 i (by omega)) _ hu (hne i j hij hj.le))
      · obtain rfl : j = i + 1 := by omega
        exact hQne i hj hQQ
  refine ⟨x, Q, hQ1, fun i hi j hj hij => ?_, fun w i hi => ?_⟩
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hdis i j h hj
    · exact (hdis j i h hi).symm
  · -- the walk visits `x i`
    obtain ⟨w2, -, hs2⟩ := hsub (i + 1) q (by omega) le_rfl
    have hav2 : x i ∉ w2.support := fun hm => by
      obtain ⟨k, h1, h2, h3⟩ := hs2 _ hm
      exact hne i k (by omega) h2 h3
    have hvis : x i ∈ w.support := by
      by_contra hnot
      obtain ⟨w1, hav1⟩ : ∃ w1 : G.Walk (x 0) (x (i - 1)), 0 < i → x i ∉ w1.support :=
        by
        obtain ⟨w1, -, hs1⟩ := hsub 0 (i - 1) (Nat.zero_le _) (by omega)
        refine ⟨w1, fun h0 hm => ?_⟩
        obtain ⟨k, h1, h2, h3⟩ := hs1 _ hm
        exact hne k i (by omega) (by omega) h3.symm
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exact hnot (by rw [h0, hx0]; exact w.start_mem_support)
      · have hi1 : i - 1 + 1 = i := by omega
        have h2 : x i ∈ T.verts (Q (i - 1)) := by
          have := hQ2 (i - 1) (by omega)
          rwa [hi1] at this
        have hQ' : Q (i - 1) = Q i :=
          T.sep h2 (hQ1 i hi) (hQ1 (i - 1) (by omega)) (hQ2 i hi)
            (hne _ _ (by omega) (by omega)) (hne _ _ (by omega) (by omega)).symm
            ⟨(w1.reverse.append (w.copy hx0.symm hxq.symm)).append w2.reverse,
              by
              simp only [SimpleGraph.Walk.mem_support_append_iff,
                SimpleGraph.Walk.support_reverse, List.mem_reverse,
                SimpleGraph.Walk.support_copy, not_or]
              exact ⟨⟨hav1 h0, hnot⟩, hav2⟩⟩
        have := hQne (i - 1) (by omega)
        rw [hi1] at this
        exact this hQ'
    obtain ⟨u, hau, hue, w', hw'⟩ :=
      Amp.Blocks.exists_last_exit w hvis (hxq ▸ (hne i q hi le_rfl).symm)
    obtain ⟨Q', h1, h2⟩ := T.cover hau
    have hQ' : Q' = Q i :=
      T.sep h1 (hQ1 i hi) h2 (hQ2 i hi) hau.ne' (hne _ _ (by omega) hi).symm
        ⟨(w'.copy rfl hxq.symm).append w2.reverse,
          by
          simp only [SimpleGraph.Walk.mem_support_append_iff,
            SimpleGraph.Walk.support_reverse, List.mem_reverse,
            SimpleGraph.Walk.support_copy, not_or]
          exact ⟨hw', hav2⟩⟩
    exact ⟨_, hue, u, hQ' ▸ h2, hau.ne', rfl⟩

/-! ## The walk of a retained leaf in `ℋ_l` -/

namespace Sys
variable {p : ℕ} [NeZero p] (M : Sys p)

lemma comp_eq_of_conn {l : ℕ} {s : Set M.S} (hs : IsPreconnected s) (h : s ⊆ M.Dl l)
    {x y : M.S} (hx : x ∈ s) (hy : y ∈ s) : M.comp l x = M.comp l y :=
  connectedComponentIn_eq (hs.subset_connectedComponentIn hx h hy)

lemma mem_comp {l : ℕ} {x : M.S} (h : x ∈ M.Dl l) : x ∈ M.comp l x := mem_connectedComponentIn h

/-- Homotopic arcs of `ℂ \ D` have their ends in the same disks. -/
lemma comp_hom {l : ℕ} {a b : C(I, M.S)} (h : Hom (M.Fl 0) a b) (h0 : a 0 ∈ M.Dl 0)
    (h1 : a 1 ∈ M.Dl 0) :
    M.comp l (a 0) = M.comp l (b 0) ∧ M.comp l (a 1) = M.comp l (b 1) :=
  by
  obtain ⟨H, e0, e1, e2⟩ := hom_iff.1 h
  have key :
    ∀ g : C(I, M.S), (∀ s, g s ∈ M.Fl 0) → g 0 ∈ M.Dl 0 → M.comp l (g 0) = M.comp l (g 1) :=
    by
    intro g hg h0
    refine M.comp_eq_of_conn (range_pre g) ?_ ⟨0, rfl⟩ ⟨1, rfl⟩
    exact
      (stay M.D0_closed M.Out_closed M.D0_Out (range_pre g)
            (by rintro _ ⟨t, rfl⟩; exact hg t) ⟨g 0, ⟨0, rfl⟩, h0⟩).trans
        (M.Dl_mono (Nat.zero_le l))
  have k0 :=
    key ⟨fun s => H (s, 0), by fun_prop⟩ (fun s => (e2 s).1)
      (by change H (0, 0) ∈ _; rwa [e0])
  have k1 :=
    key ⟨fun s => H (s, 1), by fun_prop⟩ (fun s => (e2 s).2.1)
      (by change H (0, 1) ∈ _; rwa [e0])
  change M.comp l (H (0, 0)) = M.comp l (H (1, 0)) at k0
  change M.comp l (H (0, 1)) = M.comp l (H (1, 1)) at k1
  rw [e0, e1] at k0 k1
  exact ⟨k0, k1⟩

/-- A preconnected subset of `D` lies in one `D_j`. -/
lemma conn_D {s : Set M.S} (hs : IsPreconnected s) (h : s ⊆ M.Dl 0) {x : M.S} {j : ZMod p}
    (hx : x ∈ s) (hj : x ∈ M.D j) : s ⊆ M.D j :=
  by
  refine
    stay (M.D_closed j) (B := ⋃ i ∈ {i | i ≠ j}, M.D i)
      ((Set.toFinite _).isClosed_biUnion fun i _ => M.D_closed i) ?_ hs (fun y hy => ?_)
      ⟨x, hx, hj⟩
  · rw [Set.disjoint_left]; intro y hy hy'
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hy'
    exact Set.disjoint_left.1 (M.D_disj i j hi) h hy
  · obtain ⟨i, hi⟩ := M.mem_D0.1 (h hy)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩)

lemma D_index {i j : ZMod p} {x : M.S} (hi : x ∈ M.D i) (hj : x ∈ M.D j) : i = j := by
  by_contra h; exact Set.disjoint_left.1 (M.D_disj i j h) hi hj

/-- The start of a homotopic arc of `ℂ \ D` is in the same `D_j`. -/
lemma hom_D {a b : C(I, M.S)} (h : Hom (M.Fl 0) a b) {j : ZMod p} (hj : a 0 ∈ M.D j) :
    b 0 ∈ M.D j := by
  obtain ⟨H, e0, e1, e2⟩ := hom_iff.1 h
  let g : C(I, M.S) := ⟨fun s => H (s, 0), by fun_prop⟩
  have h0 : g 0 = a 0 := e0 0
  have h1 : g 1 = b 0 := e1 0
  have h2 : range g ⊆ M.Dl 0 :=
    stay M.D0_closed M.Out_closed M.D0_Out (range_pre g)
      (by rintro _ ⟨t, rfl⟩; exact (e2 t).1) ⟨g 0, ⟨0, rfl⟩, h0 ▸ M.mem_D0.2 ⟨j, hj⟩⟩
  rw [← h1]; exact M.conn_D (range_pre g) h2 ⟨0, rfl⟩ (h0 ▸ hj) ⟨1, rfl⟩

variable {M} in
lemma HArc.revp {l : ℕ} {a : C(I, M.S)} (h : M.HArc l a) : M.HArc l (revp a) :=
  by
  obtain ⟨h1, h2, h3, h4, a', h5, h6⟩ := h
  refine
    ⟨h1.revp, by simpa using h3, by simpa using h2, ?_, AmpFinal.revp a', h5.revp,
      fun x y hxy => ?_⟩
  · rintro ⟨H, e0, e1, e2⟩
    refine
      h4
        ⟨H.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩, fun t => ?_, fun s hs =>
          (e1 s hs).revp, fun t => e2 _⟩
    exact (e0 _).trans (by simp)
  · exact symm_bijective.injective (h6 hxy)

variable {M} in
lemma Aligned.revp {l : ℕ} {a : C(I, M.S)} (h : M.Aligned l a) : M.Aligned l (revp a) := by
  obtain ⟨a', h1, h2⟩ := h
  refine ⟨AmpFinal.revp a', h1.revp, fun t h0 h1 => h2 _ ?_ ?_⟩
  · intro h; exact h1 (by simpa using congrArg σ h)
  · intro h; exact h0 (by simpa using congrArg σ h)

end Sys

/-- A lift of an arc aligned with `T` is aligned with `T^l`. -/
lemma Kahn.aligned_lift {p : ℕ} [NeZero p] {M : Sys p} (K : Kahn M) {l : ℕ} {a : C(I, M.S)}
    (ha : Proper (M.Fl l) a) (h : M.Aligned 0 ((M.it l).comp a)) : M.Aligned l a := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨a', h3, h4⟩ := K.lift_it l a b ha h1
  exact ⟨a', h3, fun t h0 h1 => by have := h2 t h0 h1; rw [← h4] at this; exact this⟩

/--
A concatenation of aligned arcs of level `l`, joined inside disks of level `l`, is a walk in `ℋ_l`.
-/
lemma Kahn.exists_walk {p : ℕ} [NeZero p] {M : Sys p} (K : Kahn M) {l : ℕ} {J : Set M.S}
    (hJ : J ⊆ M.Dl l) {L : List C(I, M.S)} {b : C(I, M.S)} (h : Conc J L b) :
    (∀ a ∈ L, M.HArc l a ∧ M.Aligned l a) →
      b 0 ∈ M.Dl l ∧
        ∃ w : (M.H l).Walk (M.comp l (b 0)) (M.comp l (b 1)),
          ∀ e ∈ w.edges, ∃ a ∈ L, e = s(M.comp l (a 0), M.comp l (a 1)) :=
  by
  have hadj :
    ∀ a, M.HArc l a ∧ M.Aligned l a → (M.H l).Adj (M.comp l (a 0)) (M.comp l (a 1)) :=
    fun a h => ⟨K.ends_ne l a h.1 h.2, a, h.1, h.2, rfl⟩
  induction h with
  | single a =>
    intro h
    have ha := h a (by simp)
    exact ⟨ha.1.2.1, (hadj a ha).toWalk, fun e he => ⟨a, by simp, by simpa using he⟩⟩
  | cons a e b L h1 h2 he hb ih =>
    intro h
    have ha := h a (by simp)
    obtain ⟨h0, w, hw⟩ := ih fun x hx => h x (by simp [hx])
    have hc : M.comp l (a 1) = M.comp l (b 0) :=
      by
      rw [h1, ← h2]
      exact
        M.comp_eq_of_conn (range_pre e) (by rintro _ ⟨t, rfl⟩; exact hJ (he t)) ⟨0, rfl⟩
          ⟨1, rfl⟩
    rw [glue_zero, glue_one]
    refine ⟨ha.1.2.1, .cons (hc ▸ hadj a ha) w, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a, by simp, by rw [hc]⟩
    · obtain ⟨y, hy, h⟩ := hw x hx
      exact ⟨y, by simp [hy], h⟩

/-! ## The time-`t` segments of the lifted leaves (Sections 3.3 and 4.1) -/

/-- The lift of `ℓ` does not escape. -/
def Hor {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (B : Base p κ w Wout Cerr) (ℓ : B.Leaf) : Prop :=
  ∃ i, B.sTgt (B.seg ℓ (B.slen ℓ - 1)) = some (B.prim i)

/--
The comparison of the pullbacks with the model, and the time-`t` segments. Here `N = 8p`. Arcs of
`U \ K` are
read in `ℂ \ D` through the marking `h` of Theorem 2.5, and arcs of `U_N \ A_t` in `ℂ \ P^{-t}(D)`
through the
homeomorphism `h_{N,t}` of Lemma 2.6, so `f^t` becomes `P^t`. That all this exists for a map as in
Theorem 3.1 is
`NEW`: it is the hypothesis "marked by `P` up to time `8p`", with Lemma 2.6 and the paragraph
after it. The marks
below concern what each field adds to that. -/
structure Align {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (B : Base p κ w Wout Cerr) where
  /-- the superstable model -/
  M : Sys p
  /-- its properties, all `ACCEPTED` -/
  K : Kahn M
  /-- an arc is not homotopic to its reverse. `ACCEPTED` (textbook) -/
  rev_ne : ∀ α, B.rev α ≠ α
  /-- a representative in `ℂ \ D` of the image of `α` under the marking -/
  mark : B.Arc → C(I, M.S)
  /-- arcs go to arcs -/
  mark_arc : ∀ α, M.HArc 0 (mark α)
  /-- the end `K_i` goes to `D_i` -/
  mark_src : ∀ α, mark α 0 ∈ M.D (B.asrc α)
  /-- the marking respects reversal -/
  mark_rev : ∀ α, Hom (M.Fl 0) (mark (B.rev α)) (revp (mark α))
  /--
  arcs of positive canonical weight have embedded, pairwise disjoint representatives: leaves of
  their canonical rectangles. PROVED (`AlignM.exists_mark`)
  -/
  mark_disj :
    ∃ R : B.Arc → C(I, M.S),
      (∀ α, Hom (M.Fl 0) (mark α) (R α) ∧ Function.Injective (R α)) ∧
        (∀ α, range (R (B.rev α)) = range (R α)) ∧
          ∀ α α', α' ≠ α → α' ≠ B.rev α → Disjoint (range (R α)) (range (R α'))
  /-- the arc whose canonical rectangle contains the leaf -/
  arc : B.Leaf → B.Arc
  /-- the leaves of a rectangle are oriented in one direction (Section 2.3) -/
  arc_or : ∀ ℓ ℓ', arc ℓ' ≠ B.rev (arc ℓ)
  /-- number of non-trivial time-`t` segments -/
  tlen : ℕ → B.Leaf → ℕ
  /-- representative in `ℂ \ P^{-t}(D)` of the `n`-th non-trivial time-`t` segment -/
  tseg : ℕ → B.Leaf → ℕ → C(I, M.S)
  /-- heights over which it runs -/
  tpiece : ℕ → B.Leaf → ℕ → Set ℝ
  /-- measurability -/
  tpiece_meas : ∀ t ℓ n, MeasurableSet (tpiece t ℓ n)
  /-- heights lie in `(0,1)` -/
  tpiece_sub : ∀ t ℓ n, tpiece t ℓ n ⊆ Ioo 0 1
  /-- distinct time-`t` segments have disjoint interiors -/
  tpiece_disj :
    ∀ t ℓ n n',
      n < tlen t ℓ → n' < tlen t ℓ → n ≠ n' → Disjoint (tpiece t ℓ n) (tpiece t ℓ n')
  /--
  time-`t` segments are embedded and non-trivial, and horizontal if the lift does not escape.
  `NEW` (Section 3.3),
    a definition -/
  tseg_arc : ∀ t ≤ 8 * p, ∀ ℓ, Hor B ℓ → ∀ n < tlen t ℓ, M.HArc t (tseg t ℓ n)
  /--
  the walk determines the classes of the time-`t` segments. `NEW` (Section 3.3): trivial segments
  can be pushed
    into their disks, and the disks are simply connected -/
  same :
    ∀ t ≤ 8 * p,
      ∀ ℓ ℓ',
        Hor B ℓ →
          B.walk ℓ' = B.walk ℓ →
            tlen t ℓ' = tlen t ℓ ∧ ∀ n < tlen t ℓ, Hom (M.Fl t) (tseg t ℓ' n) (tseg t ℓ n)
  /--
  the disks of `A_{t+1}` that are not disks of `A_t` cut a time-`t` segment into time-`(t+1)`
  segments and trivial
    pieces, which can be pushed into the disks. `NEW` (first half of the proof of Lemma 4.1), for
    the identifications
    `h_{N,t}` and `h_{N,t+1}`, which are homotopic in `U_N \ A_t` by Lemma 2.6 -/
  cut :
    ∀ t < 8 * p,
      ∀ ℓ,
        Hor B ℓ →
          ∀ n < tlen t ℓ,
            ∃ L b,
              (∀ a ∈ L, ∃ i < tlen (t + 1) ℓ, a = tseg (t + 1) ℓ i) ∧
                Conc (M.Dl (t + 1) \ M.Dl t) L b ∧ Hom (M.Fl t) b (tseg t ℓ n)
  /--
  the whole lift, with all disks filled that are not primary, represents the arc of `ℓ` (Section
  3.3, end), and it
    is the concatenation of all its time-`t` segments. `NEW`, as `cut` -/
  whole :
    ∀ t ≤ 8 * p,
      ∀ ℓ,
        Hor B ℓ →
          ∃ b,
            Conc (M.Dl t \ M.Dl 0) ((List.range (tlen t ℓ)).map (tseg t ℓ)) b ∧
              Hom (M.Fl 0) b (mark (arc ℓ))
  /-- canonical weight in `U_N \ A_t`, before smoothing, of the class of `tseg t ℓ n` -/
  W : ℕ → B.Leaf → ℕ → ℝ
  /-- weights are not negative -/
  W_nonneg : ∀ t ℓ n, 0 ≤ W t ℓ n
  /--
  2.3(a) with the smoothing, which changes widths by a factor at most `1.1`: the width of a class
  is at most
    `1.1 (W + 2)`, and it is an infimum of areas. `ACCEPTED` [Kah06, Lemma 2.4]; the factor is
    `NEW` (Section 3.2,
    textbook) -/
  test :
    ∀ t ≤ 8 * p,
      ∀ ℓ,
        Hor B ℓ →
          ∀ n < tlen t ℓ,
            ∀ ε : ℝ,
              0 < ε →
                ∃ ρ : B.UN → ℝ≥0∞,
                  Measurable ρ ∧
                    ∫⁻ y, ρ y ^ 2 ∂B.AN ≤ ENNReal.ofReal (1.1 * (W t ℓ n + 2) + ε) ∧
                      ∀ ℓ' n',
                        Hor B ℓ' →
                          n' < tlen t ℓ' →
                            HomU (M.Fl t) (tseg t ℓ' n') (tseg t ℓ n) →
                              1 ≤ B.flow.len ρ ℓ' (tpiece t ℓ' n')
  /--
  A class of positive weight projects by `f^t` to an arc of `U_{N-t} \ K_{(N-t)}` of the same
  weight:
    `ACCEPTED` [Kah06, Lemma 2.5]. Let `a` be the width of its quadrilateral for `σ_{N-t}` and
    `a'` that for the
    structure pulled back by `ι_{N-t}`. Then `a ≤ κ a'` as the identity is `κ`-quasiconformal:
    `ACCEPTED` (textbook).
    And `max a' 2 ≤ W' + 2`, with `W'` the weight of the image under `ι_{N-t}` in `U \ K`:
    `ACCEPTED` [Kah06,
    Lemma 2.6], as `ι_{N-t}` is homotopic to a homeomorphism (Theorem 2.5, `NEW`). Either the
    image is one of the
    arcs `α` and `W' = X α`, or `W' = 0`. The conclusion for dilatation `κ` is proved in
    `Align.proj_le`
  -/
  proj :
    ∀ t ≤ 8 * p,
      ∀ ℓ,
        Hor B ℓ →
          ∀ n < tlen t ℓ,
            0 < W t ℓ n →
              ∃ a a' : ℝ,
                W t ℓ n + 2 = max a 2 ∧
                  a ≤ κ * a' ∧
                    ((∃ α,
                        Hom (M.Fl 0) ((M.it t).comp (tseg t ℓ n)) (mark α) ∧
                          max a' 2 ≤ B.X α + 2) ∨
                      max a' 2 ≤ 0 + 2)

namespace Align
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} {B : Base p κ w Wout Cerr} (A : Align B)

/-! ### Unoriented arcs -/

/-- Forget the orientation. -/
def ori : Setoid B.Arc where
  r α β := β = α ∨ β = B.rev α
  iseqv := ⟨fun α => Or.inl rfl, fun {α β} h => by
    rcases h with rfl | rfl
    exacts [Or.inl rfl, Or.inr (B.rev_rev _).symm], fun {α β γ} h h' => by
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (B.rev_rev _)]⟩

/-- The set `𝒮` of unoriented arcs. -/
abbrev Un (B : Base p κ w Wout Cerr) := Quotient (ori (B := B))

/-- The unoriented arc of `α`. -/
def un (α : B.Arc) : Un B := Quotient.mk ori α

lemma un_eq {α β : B.Arc} : un α = un β ↔ β = α ∨ β = B.rev α := Quotient.eq (r := ori)

include A in
open scoped Classical in
/-- `𝒮` has at most `3p` elements. -/
lemma card_un : Fintype.card (Un B) ≤ 3 * p :=
  by
  have h1 : Fintype.card B.Arc = ∑ u : Un B, #{α | un α = u} := by
    rw [← Finset.card_univ];
    exact
      Finset.card_eq_sum_card_fiberwise fun _ _ =>
        Finset.mem_coe.2 (Finset.mem_univ _)
  have h2 : ∀ u : Un B, 2 ≤ #{α | un α = u} :=
    by
    intro u
    obtain ⟨α, rfl⟩ := Quotient.exists_rep u
    have : ({α, B.rev α} : Finset B.Arc) ⊆ Finset.univ.filter fun β => un β = un α :=
      by
      intro β hβ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (un_eq.2 ?_).symm⟩
      simpa using hβ
    calc
      2 = #({α, B.rev α} : Finset B.Arc) := (Finset.card_pair (A.rev_ne α).symm).symm
      _ ≤ _ := Finset.card_le_card this
  have h3 :=
    Finset.card_nsmul_le_sum Finset.univ (fun u : Un B => #{α | un α = u}) 2
      fun u _ => h2 u
  rw [Finset.card_univ, smul_eq_mul] at h3
  have := B.card_arc
  omega

lemma HomU_mark {α β : B.Arc} (h : un α = un β) : HomU (A.M.Fl 0) (A.mark α) (A.mark β) := by
  rcases un_eq.1 h with rfl | rfl
  · exact Or.inl (Hom.refl (A.mark_arc _).1)
  · refine Or.inr ?_
    have := (A.mark_rev α).revp
    rw [revp_revp] at this; exact this.symm

/-! ### Lemmas 4.1 and 4.2 -/

/-- The operator `ℛ` of Section 4 on sets of arcs of `𝒮`. -/
def Rop (E : Set (Un B)) : Set (Un B) :=
  {u | ∃ α, un α = u ∧ A.M.Realized (A.M.Pull fun b => ∃ β, un β ∈ E ∧ b = A.mark β) (A.mark α)}

lemma Rop_mono : Monotone A.Rop := by
  rintro E E' h u ⟨α, hα, L, b, h1, h2⟩
  refine ⟨α, hα, L, b, fun a ha => ?_, h2⟩
  obtain ⟨h3, b', ⟨β, h4, h5⟩, h6⟩ := h1 a ha
  exact ⟨h3, b', ⟨β, h h4, h5⟩, h6⟩

/-- The set `𝒳_t` of the walk of `ℓ`. -/
def Xt (ℓ : B.Leaf) (t : ℕ) : Set (Un B) :=
  {u | ∃ α, un α = u ∧ ∃ n < A.tlen t ℓ, Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)}

/--
**Lemma 4.1**: `𝒳_t ⊆ ℛ(𝒳_{t+1})`. The hypothesis `hS` says that the time-`(t+1)` arcs lie in `𝒮`;
it is proved
for retained walks in `proj_mark`. -/
theorem lemma_4_1 {ℓ : B.Leaf} (hℓ : Hor B ℓ) {t : ℕ} (ht : t < 8 * p)
    (hS :
      ∀ n < A.tlen (t + 1) ℓ,
        ∃ α, Hom (A.M.Fl 0) ((A.M.it (t + 1)).comp (A.tseg (t + 1) ℓ n)) (A.mark α)) :
    A.Xt ℓ t ⊆ A.Rop (A.Xt ℓ (t + 1)) :=
  by
  rintro u ⟨α, hα, n, hn, h⟩
  obtain ⟨L, b, hL, hb, hb'⟩ := A.cut t ht ℓ hℓ n hn
  refine ⟨α, hα, L.map (A.M.it t).comp, (A.M.it t).comp b, fun a ha => ?_, hb.map _ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, hi, rfl⟩ := hL x hx
    obtain ⟨β, hβ⟩ := hS i hi
    have h1 := (A.tseg_arc (t + 1) (by omega) ℓ hℓ i hi).1
    have h2 :
      A.M.f.comp ((A.M.it t).comp (A.tseg (t + 1) ℓ i)) =
        (A.M.it (t + 1)).comp (A.tseg (t + 1) ℓ i) :=
      by
      ext s
      exact (Function.iterate_succ_apply' A.M.f t _).symm
    refine ⟨?_, A.mark β, ⟨β, ⟨β, rfl, i, hi, hβ⟩, rfl⟩, h2 ▸ hβ⟩
    have e : A.M.Fl (t + 1) = A.M.it t ⁻¹' A.M.Fl 1 := by rw [add_comm t 1]; exact A.M.Fl_add t 1
    rw [e] at h1
    exact h1
  · rintro x ⟨h1, h2⟩
    have e1 := A.M.Dl_add t 1
    have e2 := A.M.Dl_add t 0
    rw [add_comm] at e1; rw [zero_add] at e2
    rw [e1] at h1; rw [e2] at h2
    exact ⟨h1, h2⟩
  · have e2 := A.M.Fl_add t 0
    rw [zero_add] at e2; rw [e2] at hb'
    exact hb'.map.trans h

/-- The invariant set `𝒮_{k₀}`. -/
def Inv (k : ℕ) : Set (Un B) := Amp.prune A.Rop univ k

/-- **Lemma 4.2**: some `k₀ ≤ 3p` has `𝒮_{k₀} ⊆ ℛ(𝒮_{k₀})`, and `𝒳_t ⊆ 𝒮_{k₀}` for `t ≤ 5p`.
-/
theorem lemma_4_2 :
    ∃ k ≤ 3 * p,
      A.Inv k ⊆ A.Rop (A.Inv k) ∧
        ∀ ℓ,
          Hor B ℓ →
            (∀ t ≤ 8 * p,
                ∀ n < A.tlen t ℓ,
                  ∃ α, Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)) →
              ∀ t ≤ 5 * p, A.Xt ℓ t ⊆ A.Inv k :=
  by
  classical
  obtain ⟨k, hk, -, h⟩ := Amp.prune_stable A.Rop univ (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hk
  have hk' := hk.trans A.card_un
  refine ⟨k, hk', h, fun ℓ hℓ hS t ht => ?_⟩
  exact
    Amp.subset_prune A.Rop univ A.Rop_mono (X := A.Xt ℓ) (N := 8 * p)
      (fun _ => subset_univ _) (fun t ht => A.lemma_4_1 hℓ ht (hS (t + 1) ht)) k t
      (by omega)

/-- **Lemma 4.4** for `𝒮_{k₀}`. -/
theorem inv_aligned {k : ℕ} (h : A.Inv k ⊆ A.Rop (A.Inv k)) {α : B.Arc} (hα : un α ∈ A.Inv k) :
    A.M.Aligned 0 (A.mark α) := by
  classical
  let L : List C(I, A.M.S) := ((Finset.univ.filter fun α => un α ∈ A.Inv k).toList).map A.mark
  have hL : ∀ {b}, b ∈ L ↔ ∃ α, un α ∈ A.Inv k ∧ A.mark α = b := by simp [L]
  obtain ⟨R, r1, r2, r3⟩ := A.mark_disj
  have : Nonempty B.Arc := ⟨α⟩
  choose! g _ hg using fun a (ha : a ∈ L) => hL.1 ha
  refine A.K.lemma_4_4 L ?_ (fun a => R (g a)) (fun a ha => ?_) ?_ ?_ _ (hL.2 ⟨α, hα, rfl⟩)
  · intro a ha; obtain ⟨β, -, rfl⟩ := hL.1 ha; exact A.mark_arc β
  · have h1 := r1 (g a)
    rwa [hg a ha] at h1
  · intro a _ b _
    by_cases h1 : g b = g a
    · exact Or.inl (by rw [h1])
    by_cases h2 : g b = B.rev (g a)
    · exact Or.inl (by rw [h2, r2])
    exact Or.inr (r3 _ _ h1 h2)
  · intro b hb
    obtain ⟨β, hβ, rfl⟩ := hL.1 hb
    obtain ⟨γ, h1, h2⟩ := h hβ
    refine ⟨A.mark γ, hL.2 ⟨γ, h1 ▸ hβ, rfl⟩, A.HomU_mark h1.symm, Kahn.realized_congr h2 ?_⟩
    rintro a ⟨h3, b, ⟨δ, h4, rfl⟩, h5⟩
    exact ⟨a, ⟨h3, _, hL.2 ⟨δ, h4, rfl⟩, h5⟩, Hom.refl h3⟩

/-! ### Weights (Section 4.1) -/

/-- **2.3(c) for dilatation `κ`**: `W + 2 ≤ κ (W' + 2)`. -/
theorem proj_le {t : ℕ} (ht : t ≤ 8 * p) {ℓ : B.Leaf} (hℓ : Hor B ℓ) {n : ℕ}
    (hn : n < A.tlen t ℓ) (hW : 0 < A.W t ℓ n) :
    (∃ α,
        Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α) ∧
          A.W t ℓ n + 2 ≤ κ * (B.X α + 2)) ∨
      A.W t ℓ n + 2 ≤ κ * 2 :=
  by
  obtain ⟨a, a', h1, h2, h3⟩ := A.proj t ht ℓ hℓ n hn hW
  have hκ := B.κ_ge
  have key : ∀ x : ℝ, max a' 2 ≤ x → A.W t ℓ n + 2 ≤ κ * x :=
    by
    intro x hx
    rw [h1]
    refine (max_le ?_ ?_).trans (mul_le_mul_of_nonneg_left hx (by linarith))
    · exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
    · nlinarith [le_max_right a' (2 : ℝ)]
  rcases h3 with ⟨α, h3, h4⟩ | h3
  · exact Or.inl ⟨α, h3, key _ h4⟩
  · exact Or.inr (key _ (by simpa using h3))

variable {C' r : ℕ} {c am : ℝ} {R : Set B.Leaf}

lemma hor_congr {ℓ ℓ' : B.Leaf} (h : B.walk ℓ' = B.walk ℓ) (hℓ : Hor B ℓ) : Hor B ℓ' := by
  obtain ⟨h1, h2⟩ := B.walk_eq h
  obtain ⟨i, hi⟩ := hℓ
  have := B.slen_pos ℓ'
  exact ⟨i, by rw [h2 _ (by omega), h1]; exact hi⟩

/-- Length-area on the leaves of one walk. -/
lemma weight_ge (hR : Retained B C' r c am R) {ℓ : B.Leaf} (hℓ : ℓ ∈ R) {t : ℕ}
    (ht : t ≤ 8 * p) {n : ℕ} (hn : n < A.tlen t ℓ) :
    c * w ≤ κ * (1.1 * (A.W t ℓ n + 2) + 1) :=
  by
  have hh := hR.ends ℓ hℓ
  obtain ⟨ρ, h1, h2, h3⟩ := A.test t ht ℓ hh n hn 1 one_pos
  have h4 :=
    B.flow.length_area h1 (S := {ℓ' | B.walk ℓ' = B.walk ℓ}) (L := 1)
      (by
        intro ℓ' hℓ'
        obtain ⟨e1, e2⟩ := A.same t ht ℓ ℓ' hh hℓ'
        exact
          (h3 ℓ' n (hor_congr hℓ' hh) (e1 ▸ hn) (Or.inl (e2 n hn))).trans
            (B.flow.len_mono_set (A.tpiece_sub _ _ _)))
  rw [one_pow, one_mul] at h4
  have hκ := B.κ_ge
  have h5 := h4.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (by linarith)] at h5
  refine (hR.mass ℓ hℓ).trans (ENNReal.toReal_le_of_le_ofReal ?_ h5)
  have := A.W_nonneg t ℓ n
  positivity

/--
Section 4.1: each time-`t` arc of a retained walk is an arc of `𝒮`, of weight at least `c w / 3`.
-/
theorem proj_mark (hR : Retained B C' r c am R) (hw : 100 ≤ c * w) {ℓ : B.Leaf} (hℓ : ℓ ∈ R)
    {t : ℕ} (ht : t ≤ 8 * p) {n : ℕ} (hn : n < A.tlen t ℓ) :
    ∃ α,
      Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α) ∧
        A.W t ℓ n + 2 ≤ κ * (B.X α + 2) ∧ c * w / 3 ≤ B.X α :=
  by
  have hκ := B.κ_ge
  have hκ' := B.κ_le
  have h2 : 50 ≤ A.W t ℓ n := by
    by_contra hcon
    rw [not_le] at hcon
    have := A.weight_ge hR hℓ ht hn
    nlinarith
  have h1 := A.weight_ge hR hℓ ht hn
  rcases A.proj_le ht (hR.ends ℓ hℓ) hn (by linarith) with ⟨α, h3, h4⟩ | h3
  · refine ⟨α, h3, h4, ?_⟩
    have hX := B.X_nonneg α
    nlinarith
  · nlinarith

/-- One metric for finitely many. -/
lemma exists_sup_metric {Y ι : Type*} [MeasurableSpace Y] {A : Measure Y} (s : Finset ι)
    (ρ : ι → Y → ℝ≥0∞) (hρ : ∀ i ∈ s, Measurable (ρ i)) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, ∫⁻ y, ρ i y ^ 2 ∂A ≤ ENNReal.ofReal (b i)) :
    ∃ ρ' : Y → ℝ≥0∞,
      Measurable ρ' ∧
        ∫⁻ y, ρ' y ^ 2 ∂A ≤ ENNReal.ofReal (∑ i ∈ s, b i) ∧ ∀ i ∈ s, ∀ y, ρ i y ≤ ρ' y :=
  by
  refine ⟨fun y => (∑ i ∈ s, ρ i y ^ 2) ^ (1 / 2 : ℝ), ?_, ?_, fun i hi y => ?_⟩
  · exact (Finset.measurable_fun_sum s fun i hi => (hρ i hi).pow_const 2).pow_const _
  · have h1 : ∀ y, ((∑ i ∈ s, ρ i y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ∑ i ∈ s, ρ i y ^ 2 := fun y =>
      by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp only [h1]
    rw [lintegral_finsetSum' _ fun i hi => ((hρ i hi).pow_const 2).aemeasurable,
      ENNReal.ofReal_sum_of_nonneg hb]
    exact Finset.sum_le_sum h
  · calc
      ρ i y = (ρ i y ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ :=
        ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun i => ρ i y ^ 2) (fun _ _ => bot_le) hi)
          (by norm_num)

/-! ### Section 4.4 -/

/-- The endpoints of a time-`5p` segment, as an edge of `ℋ_{5p}`. -/
def edge (l : ℕ) (ℓ : B.Leaf) (n : ℕ) : Sym2 (Set A.M.S) :=
  s(A.M.comp l (A.tseg l ℓ n 0), A.M.comp l (A.tseg l ℓ n 1))

/--
One flag of `ℋ_l` is tested by one metric of area at most `2w` (Section 4.4). At most `3κ/c`
classes of the flag
are used, since their images are distinct arcs at one end `K_j`, of weight at least `c w / 3`.
-/
theorem flag_metric (hR : Retained B C' r c am R) (hc : 0 < c) (hw : 100 ≤ c * w) {l : ℕ}
    (hl : l ≤ 8 * p) (hal : ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, A.M.Aligned l (A.tseg l ℓ n))
    (v₀ : Set A.M.S) (Q : (A.K.blocks l).B) (hv : v₀ ∈ (A.K.blocks l).verts Q) :
    ∃ ρ : B.UN → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂B.AN ≤ ENNReal.ofReal (2 * w) ∧
          ∀ ℓ ∈ R,
            ∀ n < A.tlen l ℓ,
              A.edge l ℓ n ∈ (A.K.blocks l).flag v₀ Q →
                1 ≤ B.flow.len ρ ℓ (A.tpiece l ℓ n) :=
  by
  classical
  have hκ := B.κ_ge
  have hκ' := B.κ_le
  have hw0 := B.w_pos
  rcases R.eq_empty_or_nonempty with h | ⟨ℓ₀, -⟩
  · exact
      ⟨0, measurable_const, by simp, fun ℓ hℓ => by
        rw [h] at hℓ
        exact absurd hℓ (notMem_empty _)⟩
  have : Nonempty B.Leaf := ⟨ℓ₀⟩
  have : Nonempty C(I, A.M.S) := ⟨A.tseg 0 ℓ₀ 0⟩
  have hharc : ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, A.M.HArc l (A.tseg l ℓ n) := fun ℓ hℓ n hn =>
    A.tseg_arc l hl ℓ (hR.ends ℓ hℓ) n hn
  let Good : B.Arc → B.Leaf → ℕ → C(I, A.M.S) → Prop := fun α ℓ n a =>
    ℓ ∈ R ∧
      n < A.tlen l ℓ ∧
        (a = A.tseg l ℓ n ∨ a = revp (A.tseg l ℓ n)) ∧
          A.M.comp l (a 0) = v₀ ∧
            A.M.comp l (a 1) ∈ (A.K.blocks l).verts Q ∧
              Hom (A.M.Fl 0) ((A.M.it l).comp a) (A.mark α) ∧
                A.W l ℓ n + 2 ≤ κ * (B.X α + 2) ∧ c * w / 3 ≤ B.X α
  have hgood :
    ∀ ℓ ∈ R,
      ∀ n < A.tlen l ℓ, A.edge l ℓ n ∈ (A.K.blocks l).flag v₀ Q → ∃ α a, Good α ℓ n a :=
    by
    rintro ℓ hℓ n hn ⟨u, hu, -, he⟩
    obtain ⟨α, h1, h2, h3⟩ := A.proj_mark hR hw hℓ hl hn
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨α, _, hℓ, hn, Or.inl rfl, e1, e2 ▸ hu, h1, h2, h3⟩
    · refine
        ⟨B.rev α, _, hℓ, hn, Or.inr rfl, by simpa using e2, by simpa [e1] using hu, ?_, ?_,
          ?_⟩
      · exact h1.revp.trans (A.mark_rev α).symm
      · rwa [B.X_rev]
      · rwa [B.X_rev]
  have hG : ∀ {α ℓ n a}, Good α ℓ n a → A.M.HArc l a ∧ A.M.Aligned l a :=
    by
    rintro α ℓ n a ⟨h1, h2, h3, -⟩
    rcases h3 with rfl | rfl
    · exact ⟨hharc ℓ h1 n h2, hal ℓ h1 n h2⟩
    · exact ⟨(hharc ℓ h1 n h2).revp, (hal ℓ h1 n h2).revp⟩
  let F : Finset B.Arc := Finset.univ.filter fun α => ∃ ℓ n a, Good α ℓ n a
  have hF : ∀ α ∈ F, ∃ ℓ n a, Good α ℓ n a := fun α hα =>
    (Finset.mem_filter.1 hα).2
      -- the images start at one end
  have hsrc : ∀ α ∈ F, ∀ β ∈ F, B.asrc α = B.asrc β :=
    by
    intro α hα β hβ
    obtain ⟨ℓ, n, a, hg⟩ := hF α hα
    obtain ⟨ℓ', n', a', hg'⟩ := hF β hβ
    have ha := (hG hg).1.2.1
    have ha' := (hG hg').1.2.1
    have m1 := A.M.mem_comp ha
    have m2 := A.M.mem_comp ha'
    have hD : A.M.Dl l = A.M.it l ⁻¹' A.M.Dl 0 := by have := A.M.Dl_add l 0; rwa [zero_add] at this
    rw [hg.2.2.2.1] at m1
    rw [hg'.2.2.2.1] at m2
    have hpre : IsPreconnected (A.M.it l '' v₀) :=
      by
      rw [← hg.2.2.2.1]
      exact isPreconnected_connectedComponentIn.image _ (A.M.it l).continuous.continuousOn
    have hsub : A.M.it l '' v₀ ⊆ A.M.Dl 0 := by
      rw [← hg.2.2.2.1, image_subset_iff, ← hD]
      exact connectedComponentIn_subset _ _
    obtain ⟨j, hj⟩ := A.M.mem_D0.1 (hsub (mem_image_of_mem _ m1))
    have hj' := A.M.conn_D hpre hsub (mem_image_of_mem _ m1) hj (mem_image_of_mem _ m2)
    have e1 := A.M.D_index (A.M.hom_D hg.2.2.2.2.2.1 hj) (A.mark_src α)
    have e2 := A.M.D_index (A.M.hom_D hg'.2.2.2.2.2.1 hj') (A.mark_src β)
    exact e1.symm.trans e2
  have hsum : ∑ α ∈ F, B.X α ≤ κ * w :=
    by
    rcases F.eq_empty_or_nonempty with h | ⟨β, hβ⟩
    · rw [h, Finset.sum_empty]; positivity
    · refine
        (Finset.sum_le_sum_of_subset_of_nonneg (t :=
              Finset.univ.filter fun α => B.asrc α = B.asrc β)
              (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsrc α hα β hβ⟩)
              fun α _ _ => B.X_nonneg α).trans
          ?_
      have h1 := B.inc_le (B.asrc β)
      have h2 := B.lw_le (B.asrc β)
      have h3 := B.V_nonneg (B.asrc β)
      linarith
  have hcard : (#F : ℝ) * c ≤ 3.15 :=
    by
    have h1 : (#F : ℝ) * (c * w / 3) ≤ ∑ α ∈ F, B.X α :=
      by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun α hα => ?_
      obtain ⟨ℓ, n, a, hg⟩ := hF α hα
      exact hg.2.2.2.2.2.2.2
    have h2 : ((#F : ℝ) * c) * w ≤ 3.15 * w := by nlinarith
    exact le_of_mul_le_mul_right h2 hw0
  have hcard' : (#F : ℝ) ≤ 0.0315 * w :=
    by
    have h1 : ((#F : ℝ)) * 100 ≤ (#F : ℝ) * (c * w) :=
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    have h2 : (#F : ℝ) * c * w ≤ 3.15 * w := mul_le_mul_of_nonneg_right hcard hw0.le
    nlinarith
  choose! ℓ₁ n₁ a₁ hg₁ using hF
  choose! ρ h1 h2 h3 using fun α (hα : α ∈ F) =>
    A.test l hl (ℓ₁ α) (hR.ends _ (hg₁ α hα).1) (n₁ α) (hg₁ α hα).2.1 1 one_pos
  obtain ⟨ρ', h4, h5, h6⟩ :=
    exists_sup_metric F ρ h1 (fun α => 1.1 * (A.W l (ℓ₁ α) (n₁ α) + 2) + 1)
      (fun α _ => by have := A.W_nonneg l (ℓ₁ α) (n₁ α); positivity) h2
  refine ⟨ρ', h4, h5.trans (ENNReal.ofReal_le_ofReal ?_), fun ℓ hℓ n hn he => ?_⟩
  · calc
      ∑ α ∈ F, (1.1 * (A.W l (ℓ₁ α) (n₁ α) + 2) + 1) ≤
          ∑ α ∈ F, (1.1 * (κ * (B.X α + 2)) + 1) :=
        Finset.sum_le_sum fun α hα => by linarith [(hg₁ α hα).2.2.2.2.2.2.1]
      _ = 1.1 * κ * ∑ α ∈ F, B.X α + (2.2 * κ + 1) * #F :=
        by
        rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : ∀ α, 1.1 * (κ * (B.X α + 2)) = 1.1 * κ * B.X α + 2.2 * κ := fun α => by ring
        simp only [this]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1.1 * κ * (κ * w) + (2.2 * κ + 1) * (0.0315 * w) := by gcongr
      _ ≤ 2 * w := by
        have : κ * κ ≤ 1.1025 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hw0.le,
          mul_le_mul_of_nonneg_right hκ' hw0.le]
  · obtain ⟨α, a, hg⟩ := hgood ℓ hℓ n hn he
    have hα : α ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, ℓ, n, a, hg⟩
    have hg' := hg₁ α hα
    have hh : Hom (A.M.Fl l) a (a₁ α) :=
      A.K.flag_inj l Q a (a₁ α) (hG hg).1 (hG hg).2 (hG hg').1 (hG hg').2
        (hg.2.2.2.1.trans hg'.2.2.2.1.symm) (hg.2.2.2.1 ▸ hv) hg.2.2.2.2.1 hg'.2.2.2.2.1
        (hg.2.2.2.2.2.1.trans hg'.2.2.2.2.2.1.symm)
    have hU : HomU (A.M.Fl l) (A.tseg l ℓ n) (A.tseg l (ℓ₁ α) (n₁ α)) :=
      by
      rcases hg.2.2.1 with e | e <;> rcases hg'.2.2.1 with e' | e' <;> rw [e, e'] at hh
      · exact Or.inl hh
      · exact Or.inr hh
      · have := hh.revp; rw [revp_revp] at this; exact Or.inr this
      · have := hh.revp; rw [revp_revp, revp_revp] at this; exact Or.inl this
    exact (h3 α hα ℓ n (hR.ends ℓ hℓ) hn hU).trans (B.flow.len_mono fun y => h6 α hα y)

/-- Section 4.4 for one arc: the retained leaves along `β` have mass at most `κ w / 16`. -/
theorem mass_arc_le (hR : Retained B C' r c am R) (hc : 0 < c) (hw : 100 ≤ c * w) (β : B.Arc) :
    B.μ.real {ℓ ∈ R | A.arc ℓ = β} ≤ κ * w / 16 := by
  have hκ := B.κ_ge
  have hw0 := B.w_pos
  rcases {ℓ ∈ R | A.arc ℓ = β}.eq_empty_or_nonempty with h | ⟨ℓ₀, hℓ₀, h₀⟩
  · rw [h]; simp only [measureReal_empty]; positivity
  obtain ⟨k, -, hinv, hX⟩ := A.lemma_4_2
  have hproj : ∀ ℓ ∈ R, ∀ t ≤ 8 * p, ∀ n < A.tlen t ℓ,
      ∃ α, Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α) := fun ℓ hℓ t ht n hn =>
    (A.proj_mark hR hw hℓ ht hn).imp fun α h => h.1
  set l := p * 5 with hl
  have hl8 : l ≤ 8 * p := by omega
  -- the time-`5p` segments are aligned
  have hal : ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, A.M.Aligned l (A.tseg l ℓ n) := by
    intro ℓ hℓ n hn
    have hh := hR.ends ℓ hℓ
    obtain ⟨α, hα⟩ := hproj ℓ hℓ l hl8 n hn
    have h1 : un α ∈ A.Inv k := hX ℓ hh (hproj ℓ hℓ) l (by omega) ⟨α, rfl, n, hn, hα⟩
    obtain ⟨a', h2, h3⟩ := A.inv_aligned hinv h1
    exact A.K.aligned_lift (A.tseg_arc l hl8 ℓ hh n hn).1 ⟨a', hα.trans h2, h3⟩
  -- `β` is an edge of `ℋ`
  have hβ : A.M.Aligned 0 (A.mark β) := by
    have hh := hR.ends ℓ₀ hℓ₀
    refine A.inv_aligned hinv (hX ℓ₀ hh (hproj ℓ₀ hℓ₀) 0 (by omega) ⟨β, rfl, ?_⟩)
    obtain ⟨b, h1, h2⟩ := A.whole 0 (by omega) ℓ₀ hh
    rw [h₀] at h2
    generalize hL : (List.range (A.tlen 0 ℓ₀)).map (A.tseg 0 ℓ₀) = L at h1
    cases h1 with
    | single =>
      have h3 : b ∈ (List.range (A.tlen 0 ℓ₀)).map (A.tseg 0 ℓ₀) := by rw [hL]; simp
      obtain ⟨n, hn, h4⟩ := List.mem_map.1 h3
      exact ⟨n, List.mem_range.1 hn, by rw [h4]; exact h2⟩
    | cons a e b L h1 h2 he => exact absurd (he 0) (by simp)
  have hβa := A.mark_arc β
  have hdist := A.K.dist 5 (by norm_num) (A.mark β) hβa hβ
  rw [← hl] at hdist
  set v := A.M.comp l (A.mark β 0)
  set v' := A.M.comp l (A.mark β 1)
  set q := (A.M.H l).dist v v' with hq
  have hq32 : 32 ≤ q := by simpa using hdist
  have hdr := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.1 (show (A.M.H l).dist v v' ≠ 0 by
      omega)
  obtain ⟨x, Q, hQ, hdisj, hflag⟩ := exists_flags' (A.K.blocks l) hdr.2 hdr.1
  have hwalk : ∀ ℓ ∈ R, A.arc ℓ = β → ∀ i < q, ∃ n < A.tlen l ℓ, A.edge l ℓ n ∈ (A.K.blocks
      l).flag (x i) (Q i) := by
    intro ℓ hℓ hℓβ i hi
    have hh := hR.ends ℓ hℓ
    obtain ⟨b, h1, h2⟩ := A.whole l hl8 ℓ hh
    rw [hℓβ] at h2
    obtain ⟨-, u, hu⟩ := A.K.exists_walk (l := l) sdiff_subset h1 (fun a ha => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
      exact ⟨A.tseg_arc l hl8 ℓ hh n (List.mem_range.1 hn), hal ℓ hℓ n (List.mem_range.1 hn)⟩)
    obtain ⟨e0, e1⟩ := A.M.comp_hom (l := l) h2.symm hβa.2.1 hβa.2.2.1
    obtain ⟨e, he, he'⟩ := hflag (u.copy e0.symm e1.symm) i hi
    rw [SimpleGraph.Walk.edges_copy] at he
    obtain ⟨a, ha, rfl⟩ := hu e he
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    exact ⟨n, List.mem_range.1 hn, he'⟩
  choose! ρ h1 h2 h3 using fun i (hi : i ∈ Finset.range q) =>
    A.flag_metric hR hc hw hl8 hal (x i) (Q i) (hQ i (Finset.mem_range.1 hi))
  obtain ⟨ρ', h4, h5, h6⟩ := exists_sup_metric (Finset.range q) ρ h1 (fun _ => 2 * w)
      (fun _ _ => by positivity) h2
  have hlen : ∀ ℓ ∈ {ℓ ∈ R | A.arc ℓ = β}, (q : ℝ≥0∞) ≤ B.flow.len ρ' ℓ (Ioo 0 1) := by
    rintro ℓ ⟨hℓ, hℓβ⟩
    choose! n hn hn' using hwalk ℓ hℓ hℓβ
    calc (q : ℝ≥0∞) = ∑ _i ∈ Finset.range q, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range q, B.flow.len ρ' ℓ (A.tpiece l ℓ (n i)) := Finset.sum_le_sum fun i hi
          =>
          (h3 i hi ℓ hℓ (n i) (hn i (Finset.mem_range.1 hi)) (hn' i (Finset.mem_range.1 hi))).trans
            (B.flow.len_mono fun y => h6 i hi y)
      _ ≤ _ := B.flow.sum_len_le _ (fun i _ => A.tpiece_meas _ _ _) (fun i hi j hj hij => by
          have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
          have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
          refine A.tpiece_disj l ℓ _ _ (hn i hi') (hn j hj') fun he => ?_
          have := hn' i hi'
          rw [he] at this
          exact Set.disjoint_left.1 (hdisj i hi' j hj' hij) this (hn' j hj')) fun i _ =>
              A.tpiece_sub _ _ _
  have hmain := (B.flow.length_area h4 hlen).trans (mul_le_mul_right h5 _)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_mul (by linarith)]
      at hmain
  have h7 : (q : ℝ) ^ 2 * B.μ.real {ℓ ∈ R | A.arc ℓ = β} ≤ κ * (q * (2 * w)) := by
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hmain
    simpa [ENNReal.toReal_mul, Measure.real] using this
  have h8 : (q : ℝ) * B.μ.real {ℓ ∈ R | A.arc ℓ = β} ≤ 2 * κ * w := by
    refine le_of_mul_le_mul_left ?_ hq0
    linarith [h7]
  have h9 : (32 : ℝ) ≤ q := by exact_mod_cast hq32
  have h10 : 0 ≤ B.μ.real {ℓ ∈ R | A.arc ℓ = β} := measureReal_nonneg
  nlinarith

include A in
/-- **Section 4.4**: the retained leaves have mass at most `3 κ p w / 16` once `c w ≥ 100`. -/
theorem mass_retained_le (hR : Retained B C' r c am R) (hc : 0 < c) (hw : 100 ≤ c * w) :
    B.μ.real R ≤ 3 * κ * (p * w) / 16 := by
  classical
  have hκ := B.κ_ge
  have hw0 := B.w_pos
  let U : Finset B.Arc := Finset.univ.filter fun β => ∃ ℓ, A.arc ℓ = β
  have hU : (#U : ℝ) ≤ 3 * p := by
    have h1 : #U ≤ Fintype.card (Un B) := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn un (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro α hα β hβ h
      obtain ⟨ℓ, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hα)).2
      obtain ⟨ℓ', rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hβ)).2
      rcases un_eq.1 h with h | h
      exacts [h.symm, absurd h (A.arc_or ℓ ℓ')]
    exact_mod_cast h1.trans A.card_un
  have hcov : R ⊆ ⋃ β ∈ U, {ℓ ∈ R | A.arc ℓ = β} := fun ℓ hℓ =>
    mem_iUnion₂.2 ⟨A.arc ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ℓ, rfl⟩, hℓ, rfl⟩
  calc B.μ.real R ≤ B.μ.real (⋃ β ∈ U, {ℓ ∈ R | A.arc ℓ = β}) :=
      measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ β ∈ U, B.μ.real {ℓ ∈ R | A.arc ℓ = β} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _β ∈ U, κ * w / 16 := Finset.sum_le_sum fun β _ => A.mass_arc_le hR hc hw β
    _ = #U * (κ * w / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * p * (κ * w / 16) := by gcongr
    _ = _ := by ring

end Align

/--
**The hypothesis `hupper` of `Walks.amplification_of_upper`**, for data with an `Align`: the
threshold `w₁ = 100/c`
depends only on `c`. -/
theorem upper {Cerr : ℝ} (C' r : ℕ) (c am : ℝ) (hc : 0 < c) :
    ∃ w₁ : ℝ,
      ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p κ w Wout Cerr),
        Nonempty (Align B) →
          w₁ ≤ w → ∀ R, Retained B C' r c am R → B.μ.real R ≤ 3 * κ * (p * w) / 16 :=
  by
  refine ⟨100 / c, fun p _ κ w Wout B ⟨A⟩ hw R hR => A.mass_retained_le hR hc ?_⟩
  rw [div_le_iff₀ hc] at hw; linarith

/-- **Theorem 3.1 (linear amplification)** for all data with a Galois closure (`Cover`, Section 3)
and a comparison
with the superstable model (`Align`, Section 4). The constant depends only on `T` and `Cerr`: not
on the period `p`,
on `w`, on `κ ∈ [1, 1.05]` or on the map. `Wout` is `1/mod(𝔸)`. -/
theorem amplification (T : ℕ → ℕ → ℕ → ℕ) {Cerr : ℝ} (hCerr : 0 ≤ Cerr) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p κ w Wout Cerr),
        Cover B T → Align B →
      c₀ * (p * w) - p ≤ Wout := by
  obtain ⟨c₀, h0, h⟩ := Walks.amplification_of_upper T hCerr
    (fun p _ κ w Wout B => Nonempty (Cover B T) ∧ Nonempty (Align B)) (fun p _ κ w Wout B h => h.1)
    fun C' r c am hc _ => by
      obtain ⟨w₁, h1⟩ := upper (Cerr := Cerr) C' r c am hc
      exact ⟨w₁, fun p _ κ w Wout B h => h1 p κ w Wout B h.2⟩
  exact ⟨c₀, h0, fun p _ κ w Wout B C A => h p κ w Wout B ⟨⟨C⟩, ⟨A⟩⟩⟩

/-! ## The hypotheses are satisfiable

A degenerate instance for every `p` and `w`: no horizontal arcs, all the weight in the vertical
ones, so
`Wout = p w`. The model space is a union of `p` intervals permuted by the map. It shows that
`Base`, `Cover`, `Sys`,
`Kahn` and `Align` are consistent together (`exists_data`), but the fields about horizontal arcs
hold in it vacuously. An instance
with horizontal arcs would need an actual superstable polynomial. -/

namespace Model
variable (p : ℕ) [NeZero p]

/-- `p` intervals. -/
abbrev Sp := ZMod p × I

/-- The rotation of the intervals. -/
def rot : C(Sp p, Sp p) := ⟨fun x => (x.1 + 1, x.2), by fun_prop⟩

/-- The model system. -/
def sys : Sys p where
  S := Sp p
  f := rot p
  D := fun j => {x | x.1 = j ∧ x.2 = 0}
  Out := {x | x.2 = 1}
  T := {x | x.2 = 0}
  D_closed := fun j =>
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  D_disj := fun i j h => Set.disjoint_left.2 fun x h1 h2 => h (h1.1.symm.trans h2.1)
  Out_closed := isClosed_eq continuous_snd continuous_const
  D_Out := fun j => Set.disjoint_left.2 fun x h1 h2 => zero_ne_one (h1.2.symm.trans h2)
  f_D := fun j x h => ⟨by change x.1 + 1 = _; rw [h.1], h.2⟩
  f_Out := rfl
  iso :=
    by
    have :
      (rot p ⁻¹' ⋃ j, {x : Sp p | x.1 = j ∧ x.2 = 0}) \
          ⋃ j, {x : Sp p | x.1 = j ∧ x.2 = 0} =
        ∅ :=
      by
      rw [Set.sdiff_eq_empty]
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨x.1, by simp, hj.2⟩
    rw [this]; exact isClosed_empty

variable (w : ℝ)

/-- No horizontal arcs; vertical arcs of weight `w` at each end. -/
def arcs (hw : 0 < w) : Walks.Arcs p 1 w (p * w) 0 where
  Arc := Empty
  rev := id
  asrc := Empty.elim
  atgt := Empty.elim
  X := Empty.elim
  V := fun _ => w
  lw := fun _ => w
  rev_rev := fun α => α.elim
  asrc_rev := fun α => α.elim
  X_rev := fun α => α.elim
  X_nonneg := fun α => α.elim
  V_nonneg := fun _ => hw.le
  card_arc := by simp
  w_pos := hw
  κ_ge := le_rfl
  κ_le := by norm_num
  inc_le := fun i => by simp
  lw_le := fun _ => by simp
  lw_ge := fun _ => by linarith
  err := by simp
  vert := by simp [ZMod.card]

/-- The pullback, with no leaves. -/
def base (hw : 0 < w) : Base p 1 w (p * w) 0 where
  toArcs := arcs p w hw
  tower := Walks.Model.tw p
  Sheet := Walks.Model.Sh
  loop := Walks.Model.lp
  trans := (Walks.Model.base p w hw).trans
  Disk := ZMod p
  ov := id
  dk := fun i _ => i
  over_dk := fun _ _ => rfl
  dk_surj := fun _ => ⟨0, rfl⟩
  dk_eq := (Walks.Model.base p w hw).dk_eq
  comp := id
  comp_deg := (Walks.Model.base p w hw).comp_deg
  prim := id
  over_prim := fun _ => rfl
  comp_prim := fun _ => rfl
  Seg := Empty
  sSrc := Empty.elim
  sTgt := Empty.elim
  proj := Empty.elim
  proj_src := fun s => s.elim
  proj_tgt := fun s => s.elim
  lift_card := fun Y α => α.elim
  Leaf := Empty
  μ := 0
  noatom := fun ℓ => ℓ.elim
  mass_ge := by
    have : ∑ α, (arcs p w hw).X α = 0 := Finset.sum_eq_zero fun α _ => Empty.elim α
    rw [this]; simp
  start := Empty.elim
  slen := Empty.elim
  slen_pos := fun ℓ => ℓ.elim
  seg := Empty.elim
  seg_start := fun ℓ => ℓ.elim
  chain := fun ℓ => ℓ.elim
  trim := fun ℓ => ℓ.elim
  ends := fun ℓ => ℓ.elim
  piece := Empty.elim
  piece_meas := fun ℓ => ℓ.elim
  piece_sub := fun ℓ => ℓ.elim
  piece_disj := fun ℓ => ℓ.elim
  UN := Unit
  AN := 0
  flow :=
    { pos := fun _ => ()
      speed := fun _ => 0
      pos_meas := measurable_const
      speed_meas := measurable_const
      area_le := fun S _ => by simp }
  end_metric := fun Y F _ => ⟨0, measurable_const, by simp, fun ℓ => ℓ.elim⟩
  test_metric := fun s => s.elim

open scoped Classical in
/-- The Galois closure, with no leaves. -/
def cover (hw : 0 < w) : Cover (base p w hw) (fun _ _ _ => 1) where
  x₀ := (0 : ZMod 256)
  e := 1
  e_eq := (Walks.Model.cover p w hw).e_eq
  Isl := ZMod p
  isl := fun i _ => i
  isl_eq := (Walks.Model.cover p w hw).isl_eq
  isl_surj := fun J => ⟨J, 1, rfl⟩
  actIsl := { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  smul_isl := fun _ _ _ => rfl
  down := id
  down_isl := fun _ _ => rfl
  USeg := Empty
  actUSeg := { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  rev := id
  smul_rev := fun _ _ => rfl
  uSrc := Empty.elim
  uTgt := Empty.elim
  sdown := id
  uSrc_down := fun s => s.elim
  uTgt_down := fun s => s.elim
  lift_card_up := fun _ α => α.elim
  useg := fun ℓ => ℓ.1.elim
  useg_down := fun ℓ => ℓ.1.elim
  uchain := fun ℓ => ℓ.1.elim
  borelLeaf := inferInstanceAs (StandardBorelSpace Empty)
  Sg := Unit
  actSg := { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  smul_meas := fun _ => measurable_id
  AS := 0
  Us := Unit
  AU := 0
  G := id
  G_meas := measurable_id
  G_smul := fun _ _ => rfl
  G_trans := fun _ _ _ => ⟨1, rfl⟩
  area_eq := fun S _ => by simp
  uflow :=
    { pos := fun _ => ()
      speed := fun _ => 0
      pos_meas := measurable_const
      speed_meas := measurable_const
      area_le := fun S _ => by simp }
  udom := fun _ => ∅
  piece_udom := fun ℓ => ℓ.1.elim
  uinj := fun z => z.1.1.elim
  utest := fun α => α.elim
  grad := fun _ _ => 0
  grad_meas := fun _ _ => measurable_const
  grad_energy := fun _ _ => by simp
  coarea := fun L L' _ _ γ => by
    refine le_of_eq_of_le (b := 0) ?_ bot_le
    refine measure_mono_null (fun z _ => z.1.1.elim) (measure_empty (μ := _))
  Cls := Unit
  pcls := fun _ _ => ()
  lcls := fun _ _ => ()
  coord := fun _ => 0
  coord_meas := measurable_const
  coord_inj := fun _ _ ℓ => ℓ.1.elim
  meas_label := fun m a I₀ h c c' => by
    convert MeasurableSet.empty
    rename_i ℓ; exact ℓ.1.elim
  meas_term := fun m a k _ _ => by
    convert MeasurableSet.empty
    rename_i z; exact z.1.1.elim
  topo := fun m a I₀ h P V E D _ _ j _ _ =>
    ⟨Finset.card_le_one.2 fun _ _ _ _ => rfl, Finset.card_le_one.2 fun _ _ _ _ => rfl⟩
  crossing := fun _ _ _ _ f => f.1.elim

end Model

end MLC.AmpFinal
