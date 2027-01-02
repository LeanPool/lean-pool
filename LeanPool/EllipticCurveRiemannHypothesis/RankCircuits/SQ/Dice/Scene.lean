/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Dice.Stage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tighten
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Full
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-!
# Switching scenes

Switching between two profiles on a subset of cards, and its effect under the draw.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (a : Game k I)
namespace Flip

open scoped Classical in
/-- The predicate `s` extended by the index `i`. -/
def add (i : I) (s : I → Prop) (j : I) := j = i ∨ s j

open scoped Classical in
theorem steps (S : Finset I) :
    ∃ prior : I → I → Prop, (∀ i, ¬ prior i i) ∧
      ∀ (K : Type) [AddCommGroup K] (F : (I → Prop) → K),
      F (fun i => i ∈ S) - F (fun _ => False) =
        ∑ i ∈ S, (F (add i (prior i)) - F (prior i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => False, by simp⟩
  | @insert j S n ih =>
    obtain ⟨r,h,c⟩ := ih
    let p i := if i = j then fun t => t ∈ S else r i
    refine ⟨p,fun i => ?_,fun K _ F => ?_⟩
    · unfold p
      by_cases e : i = j
      · subst i; simpa
      · simpa [e] using h i
    · rw [Finset.sum_insert n]
      have eq : p j = fun t => t ∈ S := ite_eq_left rfl
      simp only [Finset.mem_insert]
      rw [eq]
      change F (add j _) - _ = _
      rw [← sub_add_sub_cancel (F (add j _)) (F fun t => t ∈ S), c]
      apply congrArg
      exact Finset.sum_congr rfl fun i hi => by
        rw [show p i = r i from ite_eq_right (fun (e : i = j) => n (e ▸ hi))]

open scoped Classical in
/-- A relation on `I` chosen from `steps .univ`. -/
def prior : I → I → Prop := (steps .univ).choose

open scoped Classical in
@[legal] theorem legal_prior : Legal (prior (I := I)) := legal_all _

open scoped Classical in
@[simp] theorem not_prior (i : I) : ¬ prior i i := (steps .univ).choose_spec.1 i

open scoped Classical in
theorem telescope {K : Type} [AddCommGroup K] (F : (I → Prop) → K) :
    F (fun _ => True) - F (fun _ => False) =
      ∑ i, (F (add i (prior i)) - F (prior i)) := by
  rw [show (fun _ : I => True) = (fun i => i ∈ (Finset.univ : Finset I)) by simp]
  exact (steps .univ).choose_spec.2 K F

end Flip

open Flip

variable (g f : a.Profile)

open scoped Classical in
/-- Switch from g to f on a subset of cards. -/
def blend (s : I → Prop) : a.Profile where
  gate i := if s i then f.gate i else g.gate i
  ok := Deck.legal_pi fun i => by split <;> legal
  best i o := by
    split
    · exact f.best i o
    · exact g.best i o

open scoped Classical in
@[legal] theorem legal_blend : Legal a.blend := by unfold blend; legal

open scoped Classical in
/-- Scene at card i: previous cards switched; leave the whole current
group open. -/
def scene (i : I) (d : a.D) : a.b.State :=
  fun j => if a.group j = a.group i then ⊤ else a.state (a.blend g f (prior i)) d j

open scoped Classical in
@[legal] theorem legal_scene : Legal a.scene := by unfold scene; legal

open scoped Classical in
theorem blend_mono {g f g' f'} (hg : g ≤ g') (hf : f ≤ f') (s) :
    a.blend g f s ≤ a.blend g' f' s := by
  intro i
  simp only [blend]
  split
  · exact hf i
  · exact hg i

open scoped Classical in
@[simp] theorem blend_false : a.blend g f (fun _ => False) = g :=
  Profile.ext (by simp [blend])

open scoped Classical in
@[simp] theorem blend_true : a.blend g f (fun _ => True) = f :=
  Profile.ext (by simp [blend])

open scoped Classical in
theorem scene_mono {g f g' f'} (hg : g ≤ g') (hf : f ≤ f') (i d) :
    a.scene g f i d ≤ a.scene g' f' i d := by
  intro j; unfold scene; split
  · exact le_rfl
  · exact a.state_mono (a.blend_mono hg hf _) d j

open scoped Classical in
@[simp] theorem scene_here (i d) : a.scene g f i d i = ⊤ := ite_eq_left rfl

open scoped Classical in
/-- Other active groups present gates at least as strict as g's. -/
theorem scene_other (le : f ≤ g) {i j d} (apart : a.group j ≠ a.group i)
    (h : a.active j d) :
    a.scene g f i d j ≤ g.gate j (a.pick j d) := by
  simp only [scene, apart, ↓reduceIte, state, h, blend]
  split
  · exact le _ _
  · exact le_rfl

open scoped Classical in
theorem blend_tune (hg : a.Tune g) (hf : a.Tune f) (s) : a.Tune (a.blend g f s) := by
  intro i o
  simp only [blend]
  split
  · exact hf i o
  · exact hg i o

open scoped Classical in
theorem scene_tuned (hg : a.Tune g) (hf : a.Tune f) (i d) : a.b.Tuned (a.scene g f i d) := by
  intro j; unfold scene; split
  · exact sound_top _
  · exact a.tuned _ (a.blend_tune g f hg hf _) d j

open scoped Classical in
theorem scene_support (i d) :
    ∃ S, i ∈ S ∧ a.b.Apart S ∧ a.b.Off S (a.scene g f i d) := by
  let u := a.force i (a.pick i d) d
  refine ⟨a.set u,(a.mem_set ..).mpr (a.active_force ..),a.apart_set u,?_⟩
  intro j n; unfold scene; split
  · rfl
  next ne =>
    exact a.state_off _ (by simpa [u,a.active_other ne] using n)

open scoped Classical in
/-- Preview: read through the scene with open gate. -/
def preview (Z : k.space.Sub) (i d) := a.b.see (a.scene g f i d) Z i

open scoped Classical in
@[legal] theorem legal_preview : Legal a.preview := by unfold preview; legal

open scoped Classical in
theorem preview_top (i d) : a.preview g f ⊤ i d = ⊤ := by
  obtain ⟨S,h,r,s⟩ := a.scene_support g f i d
  rw [preview,Bank.see_full r s h,scene_here]; rfl

open scoped Classical in
theorem preview_bot (i d) : a.preview g f ⊥ i d = ⊥ := Bank.see_bot ..

open scoped Classical in
theorem preview_depicts (hg : a.Tune g) (hf : a.Tune f) {Z C} (r : k.Clean C Z) (i d) :
    k.Depicts (a.b.s i) Z (a.preview g f Z i d) := by
  obtain ⟨S,h,u,s⟩ := a.scene_support g f i d
  exact Bank.depict r u s (a.scene_tuned g f hg hf i d) h (a.scene_here ..)

open scoped Classical in
theorem preview_mono {g f g' f'} (hg : g ≤ g') (hf : f ≤ f') {Z Z'} (le : Z ≤ Z') (i d) :
    a.preview g f Z i d ≤ a.preview g' f' Z' i d :=
  a.b.see_mono (a.scene_mono hg hf i d) le i

open scoped Classical in
/-- Install a gate on the scene. -/
def showAt (i d) (x : a.b.Gate i) := a.b.put i x (a.scene g f i d)

open scoped Classical in
@[legal] theorem legal_showAt : Legal a.showAt := by unfold showAt; legal

open scoped Classical in
@[simp] theorem show_here (i d x) : a.showAt g f i d x i = x := a.b.put_here ..

open scoped Classical in
theorem show_other {i j} (ne : j ≠ i) (d x) :
    a.showAt g f i d x j = a.scene g f i d j := a.b.put_elsewhere ne ..

open scoped Classical in
theorem show_change {i} {l h} (le : l ≤ h) (d) :
    a.b.Change i (a.showAt g f i d l) (a.showAt g f i d h) :=
  ⟨a.b.put_mono i le le_rfl, fun ne => by rw [a.show_other g f ne,a.show_other g f ne]⟩

open scoped Classical in
theorem show_see (Z i d x) :
    a.b.see (a.showAt g f i d x) Z i = a.preview g f Z i d ⊓ x.1 := by
  have c : a.b.Change i (a.showAt g f i d x) (a.scene g f i d) :=
    a.b.change_put (by rw [scene_here]; exact le_top)
  rw [Bank.see,← c.stop,show_here,Hom.stop,Hom.image_inf_preimage]
  rfl

/-! ## Switching under the draw -/

open scoped Classical in
private theorem same {i j} (ne : j ≠ i) (d) :
    a.state (a.blend g f (add i (prior i))) d j =
      a.state (a.blend g f (prior i)) d j := by
  have eq : add i (prior i) j = prior i j := propext (or_iff_right ne)
  simp only [state,blend,eq]

open scoped Classical in
theorem same_inactive {i d} (h : ¬ a.active i d) :
    a.state (a.blend g f (add i (prior i))) d = a.state (a.blend g f (prior i)) d := by
  funext j; by_cases e : j = i
  · subst j; rw [a.state_off _ h,a.state_off _ h]
  · exact a.same g f e d

open scoped Classical in
theorem before (i o d) :
    a.state (a.blend g f (prior i)) (a.force i o d) =
      a.showAt g f i d (g.gate i o) := by
  funext j; by_cases e : j = i
  · subst j; simp [blend]
  rw [a.show_other g f e,scene]
  split
  next h => exact a.state_off _ (fun hj => e (a.unique hj (a.active_force ..) h))
  next h => simp only [state, a.active_other h, a.pick_other e]

open scoped Classical in
theorem after (i o d) :
    a.state (a.blend g f (add i (prior i))) (a.force i o d) =
      a.showAt g f i d (f.gate i o) := by
  funext j; by_cases e : j = i
  · subst j; simp [blend,add]
  rw [a.same g f e,a.before,a.show_other g f e,a.show_other g f e]

open scoped Classical in
/-- Expected change of any statistic of the state. -/
theorem switch (F : a.b.State → z.G.R) (l : Legal F := by legal) :
    a.avg (fun d => F (a.state f d)) - a.avg (fun d => F (a.state g d)) =
    ∑ i, a.avg (fun d => a.p i * a.mean i (fun o =>
      F (a.showAt g f i d (f.gate i o)) - F (a.showAt g f i d (g.gate i o)))) := by
  have tel := telescope (fun s => a.avg fun d => F (a.state (a.blend g f s) d))
  rw [blend_true,blend_false] at tel
  rw [tel]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ ((a.born i (fun d =>
      F (a.state (a.blend g f (add i (prior i))) d) - F (a.state (a.blend g f (prior i)) d))
      (fun d h => by rw [a.same_inactive g f h,sub_self])).trans ?_)
  · focus_sum; exact fun _ => rfl
  · simp only [before,after]
    focus_sum; exact fun _ => rfl

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
