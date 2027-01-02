/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Ranked rings and ring-valued labels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology

open scoped Classical in
/-- Rank (not necessarily normalized). -/
def rr {R : Type*} [MetricSpace R] [Zero R] (x : R) : ℝ := dist x 0

open scoped Classical in
/-- A metric ring whose rank `rr` gives the distance, does not increase under multiplication, and is
additive on orthogonal idempotents. -/
class RankedRing (R : Type*) [Ring R] [MetricSpace R] : Prop where
  rr_sub_eq_dist (x y : R) : rr (x - y) = dist x y
  rr_mul_le_left (x y : R) : rr (x * y) ≤ rr x
  rr_mul_le_right (x y : R) : rr (x * y) ≤ rr y
  rr_add_of_orthogonal {x y : R} : IsIdempotentElem x → IsIdempotentElem y →
    x * y = 0 → y * x = 0 → rr (x + y) = rr x + rr y

export RankedRing (rr_sub_eq_dist rr_mul_le_left rr_mul_le_right rr_add_of_orthogonal)

open scoped Classical in
/-- A projector-valued Boolean homomorphism on the events such that rank gives a measure.
Usually the ring is an endomorphism ring. -/
structure Label (R α : Type*) [Ring R] [MetricSpace R] [MeasurableSpace α] where
  /-- Projector of a measurable event (and zero on non-measurable sets by convention). -/
  event : Set α → R
  /-- Unnormalized law. -/
  law : Measure α
  event_univ : event univ = 1
  event_compl {s} : MeasurableSet s → event sᶜ = 1 - event s
  event_inter {s t} : MeasurableSet s → MeasurableSet t → event (s ∩ t) = event s * event t
  event_nonmeas {s} : ¬MeasurableSet s → event s = 0
  law_apply {s} : MeasurableSet s → law s = ENNReal.ofReal (rr (event s))

variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

section

open scoped Classical in
@[simp] lemma rr_zero : rr (0 : R) = 0 := dist_self _
open scoped Classical in
lemma rr_nonneg (x : R) : 0 ≤ rr x := dist_nonneg
open scoped Classical in
@[simp] lemma rr_eq_zero {x : R} : rr x = 0 ↔ x = 0 := dist_eq_zero

end

namespace Label

open scoped Classical in
attribute [simp] event_univ

variable (L : Label R α) {s t : Set α}

open scoped Classical in
instance : IsFiniteMeasure L.law where
  measure_univ_lt_top := by rw [L.law_apply .univ]; exact ENNReal.ofReal_lt_top

open scoped Classical in
/-- Normalized law (zero in mass zero case). -/
def prob : Measure α := (L.law univ)⁻¹ • L.law

open scoped Classical in
@[simp] lemma law_univ : L.law univ = ENNReal.ofReal (rr (1 : R)) := by
  rw [L.law_apply .univ, L.event_univ]

open scoped Classical in
lemma law_real (hs : MeasurableSet s) : L.law.real s = rr (L.event s) := by
  rw [Measure.real, L.law_apply hs, ENNReal.toReal_ofReal (rr_nonneg _)]

open scoped Classical in
@[simp] lemma law_real_univ : L.law.real univ = rr (1 : R) := by
  rw [L.law_real .univ, L.event_univ]

open scoped Classical in
@[ext (iff := false)] lemma ext {L M : Label R α}
    (h : ∀ s, MeasurableSet s → L.event s = M.event s) : L = M := by
  have h₁ : L.event = M.event := by
    ext s
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [L.event_nonmeas hs, M.event_nonmeas hs]
  have h₂ : L.law = M.law := by
    ext s hs
    rw [L.law_apply hs, M.law_apply hs, h₁]
  cases L; cases M; cases h₁; cases h₂; rfl

open scoped Classical in
instance [Subsingleton R] : Subsingleton (Label R α) :=
  ⟨fun _ _ ↦ ext fun _ _ ↦ Subsingleton.elim _ _⟩

open scoped Classical in
@[simp] lemma event_empty : L.event ∅ = 0 := by
  simpa using L.event_compl .univ

open scoped Classical in
@[simp] lemma event_mul_self (s) : L.event s * L.event s = L.event s := by
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs hs, inter_self]
  · rw [L.event_nonmeas hs, mul_zero]

open scoped Classical in
lemma event_idem (s) : IsIdempotentElem (L.event s) := L.event_mul_self s

open scoped Classical in
lemma event_commute (s t) : Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, inter_comm]
    · rw [L.event_nonmeas ht]; exact .zero_right _
  · rw [L.event_nonmeas hs]; exact .zero_left _

open scoped Classical in
/-- Event projectors commute between the labels. -/
def Commutes (M : Label R β) : Prop :=
  ∀ s t, Commute (L.event s) (M.event t)

open scoped Classical in
@[simp] lemma Commutes.refl : L.Commutes L := L.event_commute

open scoped Classical in
@[symm] lemma Commutes.symm {L : Label R α} {M : Label R β}
    (h : L.Commutes M) : M.Commutes L := fun _ _ ↦ (h _ _).symm

open scoped Classical in
lemma mkCommutes {L : Label R α} {M : Label R β}
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → Commute (L.event s) (M.event t)) :
    L.Commutes M := by
  intro s t
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · exact h s t hs ht
    · rw [M.event_nonmeas ht]; exact .zero_right _
  · rw [L.event_nonmeas hs]; exact .zero_left _

open scoped Classical in
/-- Construct from Projector/Law data on measurable sets only. -/
def ofEvent (e : Set α → R) (μ : Measure α) (h1 : e univ = 1)
    (hc : ∀ {s}, MeasurableSet s → e sᶜ = 1 - e s)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → e (s ∩ t) = e s * e t)
    (hm : ∀ {s}, MeasurableSet s → μ s = ENNReal.ofReal (rr (e s))) : Label R α where
  event s := if MeasurableSet s then e s else 0
  law := μ
  event_univ := by rw [ite_eq_left .univ, h1]
  event_compl hs := by rw [ite_eq_left hs.compl, ite_eq_left hs, hc hs]
  event_inter hs ht := by rw [ite_eq_left (hs.inter ht), ite_eq_left hs, ite_eq_left ht, hi hs ht]
  event_nonmeas hs := ite_eq_right hs
  law_apply hs := by rw [ite_eq_left hs]; exact hm hs

open scoped Classical in
lemma event_ofEvent {e : Set α → R} {μ : Measure α} (hs : MeasurableSet s)
    {h1 hc hi hm} : (ofEvent e μ h1 hc hi hm).event s = e s := ite_eq_left hs

open scoped Classical in
/-- The pushforward of a label along a measurable map `f`, assigning to `s` the event of the
preimage of `s`. -/
def mapMeasurable (f : α → β) (hf : Measurable f) : Label R β :=
  ofEvent (fun s ↦ L.event (f ⁻¹' s)) (L.law.map f) L.event_univ
    (fun hs ↦ L.event_compl (hf hs)) (fun hs ht ↦ L.event_inter (hf hs) (hf ht))
    (fun hs ↦ (Measure.map_apply hf hs).trans (L.law_apply (hf hs)))

open scoped Classical in
/-- Map by a measurable function (otherwise unspecified). -/
def map (f : α → β) : Label R β :=
  if h : Measurable f then L.mapMeasurable f h else by
    have ne : Nonempty α := by
      by_contra! hn
      exact h (.of_discrete)
    exact L.mapMeasurable (fun _ ↦ f ne.some) measurable_const

open scoped Classical in
lemma event_map {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  rw [map, dite_eq_left hf]
  exact event_ofEvent hs

open scoped Classical in
lemma law_map {f : α → β} (hf : Measurable f) :
    (L.map f).law = L.law.map f := by
  rw [map, dite_eq_left hf]
  rfl

open scoped Classical in
@[simp] lemma map_id : L.map id = L := ext fun _ hs ↦ L.event_map measurable_id hs

open scoped Classical in
lemma map_map {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  ext fun _ hs ↦ by rw [event_map _ hg hs, L.event_map hf (hg hs),
    L.event_map (hg.comp hf) hs, preimage_comp]

open scoped Classical in
lemma event_map_mem (f : α → β) (s : Set β) : (L.map f).event s ∈ range L.event := by
  by_cases hs : MeasurableSet s
  · rw [map]
    split
    · exact ⟨f ⁻¹' s, Eq.symm (by exact event_ofEvent hs)⟩
    · exact ⟨_, Eq.symm (by exact event_ofEvent hs)⟩
  · exact ⟨∅, by rw [event_empty, event_nonmeas _ hs]⟩

open scoped Classical in
lemma Commutes.map_left {L : Label R α} {M : Label R β}
    (h : L.Commutes M) (f : α → γ) : (L.map f).Commutes M := by
  intro s t
  obtain ⟨_, he⟩ := L.event_map_mem f s
  rw [← he]
  exact h _ _

open scoped Classical in
lemma Commutes.map_right {L : Label R α} {M : Label R β}
    (h : L.Commutes M) (f : β → γ) : L.Commutes (M.map f) :=
  (h.symm.map_left f).symm

open scoped Classical in
lemma commutes_map (f : α → β) (g : α → γ) : (L.map f).Commutes (L.map g) :=
  ((Commutes.refl L).map_left f).map_right g

open scoped Classical in
/-- The marginal of a joint label along the first projection. -/
def fst (J : Label R (α × β)) : Label R α := J.map Prod.fst
open scoped Classical in
/-- The marginal of a joint label along the second projection. -/
def snd (J : Label R (α × β)) : Label R β := J.map Prod.snd

section Prod
variable (J : Label R (α × β))

open scoped Classical in
lemma commutes_fst_snd : J.fst.Commutes J.snd := J.commutes_map _ _

open scoped Classical in
lemma event_fst {s : Set α} (hs : MeasurableSet s) :
    J.fst.event s = J.event (Prod.fst ⁻¹' s) := J.event_map measurable_fst hs

open scoped Classical in
lemma event_snd {s : Set β} (hs : MeasurableSet s) :
    J.snd.event s = J.event (Prod.snd ⁻¹' s) := J.event_map measurable_snd hs

open scoped Classical in
lemma event_prod {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.event (s ×ˢ t) = J.fst.event s * J.snd.event t := by
  rw [J.event_fst hs, J.event_snd ht]
  exact J.event_inter (measurable_fst hs) (measurable_snd ht)

open scoped Classical in
@[simp] lemma law_fst : J.fst.law = J.law.map Prod.fst := J.law_map measurable_fst
open scoped Classical in
@[simp] lemma law_snd : J.snd.law = J.law.map Prod.snd := J.law_map measurable_snd

end Prod

open scoped Classical in
variable (R) in
/-- The constant label at `x`: the event is `1` if `x` is in the set and `0` otherwise, with law a
scaled Dirac measure. -/
def const (x : α) : Label R α :=
  ofEvent (fun s ↦ if x ∈ s then 1 else 0)
    (ENNReal.ofReal (rr (1 : R)) • Measure.dirac x) (by simp)
    (fun {s} _ ↦ by by_cases x ∈ s <;> simp [*])
    (fun {s t} _ _ ↦ by by_cases x ∈ s <;> by_cases x ∈ t <;> simp [*])
    (fun {s} hs ↦ by
      rw [smul_apply, Measure.dirac_apply' _ hs]; by_cases x ∈ s <;> simp [*])

open scoped Classical in
lemma event_const (x : α) (hs : MeasurableSet s) :
    (const R x).event s = if x ∈ s then 1 else 0 := by rw [const, event_ofEvent hs]

open scoped Classical in
lemma law_const (x : α) :
    (const R x).law = ENNReal.ofReal (rr (1 : R)) • Measure.dirac x := rfl

open scoped Classical in
instance [Nonempty α] : Nonempty (Label R α) :=
  ⟨const R (Classical.arbitrary _)⟩

open scoped Classical in
instance [Subsingleton R] : Nonempty (Label R α) :=
  ⟨{ event := fun _ ↦ 0
     law := 0
     event_univ := Subsingleton.elim _ _
     event_compl := fun _ ↦ Subsingleton.elim _ _
     event_inter := fun _ _ ↦ Subsingleton.elim _ _
     event_nonmeas := fun _ ↦ rfl
     law_apply := fun _ ↦ by simp }⟩

open scoped Classical in
lemma nonempty_of_nontrivial (h : Nontrivial R) (L : Label R α) : Nonempty α := by
  by_contra! hn
  apply (zero_ne_one' R)
  rw [← L.event_univ, univ_eq_empty_iff.mpr hn, event_empty]

open scoped Classical in
/-- Choice helper for totalized operations. -/
def pick (p : Label R α → Prop) (ne : Nontrivial R → Nonempty α) : Label R α :=
  if h : ∃ x, p x then h.choose else Classical.choice (by
    rcases subsingleton_or_nontrivial R with h'|h'
    · infer_instance
    · have := ne h'; infer_instance)

open scoped Classical in
lemma pick_spec {p : Label R α → Prop} {ne} (h : ∃ x, p x) : p (pick p ne) := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

open scoped Classical in
/-- Postcompose events by a continuous ring hom. Unspecified if impossible. -/
def post (f : R →+* S) : Label S α :=
  pick (fun J ↦ ∀ s, J.event s = f (L.event s))
    (fun _ ↦ L.nonempty_of_nontrivial f.domain_nontrivial)

open scoped Classical in
/-- Joint pair. Unspecified if impossible.
Exists for commuting labels into complete ranked rings on standard Borel spaces. -/
def pair (M : Label R β) : Label R (α × β) :=
  pick (fun J ↦ J.fst = L ∧ J.snd = M)
    (fun h ↦ (L.nonempty_of_nontrivial h).elim fun x ↦
      (M.nonempty_of_nontrivial h).elim fun y ↦ ⟨(x, y)⟩)

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

open scoped Classical in
/-- The marginal of a label on a product at the coordinate `i`. -/
def coord (J : Label R (∀ i, X i)) (i : ι) : Label R (X i) := J.map (fun x ↦ x i)

open scoped Classical in
/-- Joint family. Unspecified if impossible.
Exists in particular for countably many pairwise commuting labels into complete ranked rings
on standard Borel spaces. -/
def pi (M : ∀ i, Label R (X i)) : Label R (∀ i, X i) :=
  pick (fun J ↦ ∀ i, J.coord i = M i)
    (fun h ↦ ⟨fun i ↦ ((M i).nonempty_of_nontrivial h).some⟩)

end Label
end OAI.NumberTheory.BSD.RADCOM
