/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Currency
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Gates, states and state changes of a bank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Bank

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (b : Bank k I)
open scoped Classical in
/-- A pair of a subobject of the slot object and a mask in its screen. -/
abbrev Gate (i : I) :=
  (z.X (b.s i)).Sub × (k.screen (b.s i)).Sub

open scoped Classical in
/-- A gate for every index of the bank. -/
abbrev State := ∀ i, b.Gate i

open scoped Classical in
/-- The masks of a state, taken from the second component of each gate. -/
def mask (L : b.State) : b.Masks := fun i => (L i).2

open scoped Classical in
/-- Every gate of the state is `Sound` for its slot. -/
def Tuned (L : b.State) := ∀ i, Sound (b.good i) (L i).1 (L i).2

open scoped Classical in
/-- All gates outside `S` are `⊤`. -/
def Off (S : Finset I) (L : b.State) := ∀ ⦃i⦄, i ∉ S → L i = ⊤

open scoped Classical in
/-- The state equal to `⊥` on `S` and `⊤` elsewhere. -/
def mute (S : Finset I) : b.State := fun i => if i ∈ S then ⊥ else ⊤

open scoped Classical in
/-- The through cut. -/
def run (L : b.State) (Z : k.space.Sub) :=
  k.source k.W.v Z ⊓ Finset.univ.inf (fun i => (k.enter (b.s i)).preimage (L i).1)

open scoped Classical in
/-- The image of the run of `Z` in state `L` under the entry map of slot `i`. -/
def see (L : b.State) (Z : k.space.Sub) (i) :=
  (k.enter (b.s i)).image (b.run L Z)

open scoped Classical in
/-- Through potential. -/
def pot (L : b.State) (c : z.G.R) (Z : k.space.Sub) :=
  b.income (b.mask L) c (b.run L Z) - k.corr.c * b.pay (b.mask L) c Z

section

open scoped Classical in
@[legal] theorem legal_mask : Legal b.mask := by unfold mask; legal

open scoped Classical in
@[legal] theorem legal_run : Legal b.run := by
  have law (s : Finset I) : Legal (fun f : I → (z.V k.W.v).Sub => s.inf f) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.inf_empty]; legal
    | @insert i s _ ih =>
      simp only [Finset.inf_insert]
      have : Legal (fun f : I → (z.V k.W.v).Sub => s.inf f) := ih
      legal
  have : Legal (Finset.univ.inf (α := (z.V k.W.v).Sub) (β := I)) := law _
  unfold run; legal

open scoped Classical in
@[legal] theorem legal_see : Legal b.see := by unfold see; legal
open scoped Classical in
@[legal] theorem legal_pot : Legal b.pot := by unfold pot; legal

open scoped Classical in
@[simp] theorem mask_top : b.mask ⊤ = ⊤ := rfl

open scoped Classical in
theorem mask_mono : Monotone b.mask := fun _ _ le i => (le i).2

open scoped Classical in
theorem mask_mute (S) : b.mask (b.mute S) = b.shut S := by
  funext i; unfold mask mute shut; split <;> rfl

open scoped Classical in
theorem le_run {U} {L} {Z} :
    U ≤ b.run L Z ↔ U ≤ k.source k.W.v Z ∧
    ∀ i, (k.enter (b.s i)).image U ≤ (L i).1 := by
  simp only [run, le_inf_iff, Finset.le_inf_iff, Finset.mem_univ,true_implies,Hom.image_le]

open scoped Classical in
theorem sub (L Z) : b.run L Z ≤ k.source k.W.v Z := inf_le_left

open scoped Classical in
theorem reach (L Z) : (z.ev k.B k.W.v).image (b.run L Z) ≤ Z :=
  Hom.image_le.mpr (b.sub L Z)

open scoped Classical in
theorem meet (L Z i) : b.see L Z i ≤ (L i).1 := (b.le_run.mp le_rfl).2 i

open scoped Classical in
theorem run_mono {L H} (lh : L ≤ H) {Z P} (le : Z ≤ P) : b.run L Z ≤ b.run H P :=
  b.le_run.mpr ⟨(b.sub L Z).trans (k.source_mono _ le), fun i =>
    (b.meet L Z i).trans (lh i).1⟩

open scoped Classical in
theorem see_mono {L H} (lh : L ≤ H) {Z P} (le : Z ≤ P) (i) :
    b.see L Z i ≤ b.see H P i :=
  Hom.image_mono _ (b.run_mono lh le)

open scoped Classical in
@[simp] theorem run_top (Z) : b.run ⊤ Z = k.source k.W.v Z :=
  (b.sub ..).antisymm (b.le_run.mpr ⟨le_rfl,fun _ => le_top⟩)

open scoped Classical in
theorem see_top (Z i) : b.see ⊤ Z i = k.loose (b.s i) Z := by rw [see,run_top,loose]

open scoped Classical in
theorem run_bot (L) : b.run L ⊥ = ⊥ :=
  bot_unique ((b.sub L ⊥).trans (k.source_bot k.exp_width (by trop)).le)

open scoped Classical in
theorem see_bot (L i) : b.see L ⊥ i = ⊥ := by rw [see, run_bot]; simp

open scoped Classical in
theorem pot_bot (L c) : b.pot L c ⊥ = 0 := by
    rw [pot, run_bot, income_bot, pay_bot, mul_zero, sub_zero]

open scoped Classical in
theorem pot_tilt (L c e Z) : b.pot L e Z = b.pot L c Z +
    (c-e) * (k.corr.c * Z.dim - (b.run L Z).dim) := by
  unfold pot; rw [b.pay_tilt _ c e,b.income_tilt _ c e]; ring

open scoped Classical in
@[simp] theorem pot_top (Z) : b.pot ⊤ 0 Z =
    (z.sec k.W.v).d (k.source k.W.v Z) - k.corr.c * k.sky.d Z := by simp [pot]

variable {b} {S : Finset I} {L H : b.State}

open scoped Classical in
theorem Off.support (l : b.Off S L) (h : b.Apart S) : b.Support S (b.mask L) :=
  ⟨h,fun _ hi => congrArg Prod.snd (l hi)⟩

open scoped Classical in
theorem Off.mono (l : b.Off S L) (le : L ≤ H) : b.Off S H :=
  fun i hi => top_unique ((l hi).ge.trans (le i))

open scoped Classical in
theorem Off.lower (l : b.Off S L) : b.mute S ≤ L := by
  intro i; unfold mute; split
  · exact bot_le
  · exact (l ‹_›).ge

end

open scoped Classical in
theorem tuned_top : b.Tuned ⊤ := fun i => sound_top (b.good i)

open scoped Classical in
theorem tuned_mute (S) : b.Tuned (b.mute S) := by
  intro i; unfold mute; split
  · exact sound_bot (b.good i)
  · exact sound_top (b.good i)

open scoped Classical in
theorem Tuned.quiet {b : Bank k I} {L} (h : b.Tuned L) : b.Quiet (b.mask L) :=
  fun i => (h i).quiet

open scoped Classical in
/-- The state `L` with the gate at `i` replaced by `g`. -/
def put (i : I) (g : b.Gate i) (L : b.State) : b.State :=
  Function.update L i g

open scoped Classical in
/-- `H` lies above `L` and agrees with it except possibly at index `i`. -/
structure Change (i : I) (L H : b.State) : Prop where
  le : L ≤ H
  same {j} : j ≠ i → L j = H j

section

open scoped Classical in
@[simp] theorem put_here (i g L) : b.put i g L i = g := Function.update_self ..

open scoped Classical in
theorem put_elsewhere {i j} (ne : j ≠ i) (g L) : b.put i g L j = L j :=
  Function.update_of_ne ne ..

open scoped Classical in
theorem put_mono (i) {l h} (lh : l ≤ h) {L H} (le : L ≤ H) :
    b.put i l L ≤ b.put i h H := by
  intro j; by_cases e : j = i
  · subst j; rw [put_here,put_here]; exact lh
  rw [b.put_elsewhere e,b.put_elsewhere e]; exact le j

open scoped Classical in
@[legal] theorem legal_put : Legal b.put := by
  legal_intro P i hi g hg L hL j hj
  have t : Plot (fun p => j p = i p) := by legal
  obtain ⟨q,eq⟩ := (plot_prop _).mp t
  apply plot_locality q
  · intro r hr
    unfold Plot
    have e : (fun p => Law.code (b.put (i (r p)) (g (r p)) (L (r p)) (j (r p)))) =
        fun p => Law.code (g (r p)) := by
      funext p
      rw [(eq _).mpr (hr p),put_here]
    rw [e]
    exact hg.reindex r
  · intro r hr
    have e (p) : j (r p) ≠ i (r p) := fun h => hr p ((eq _).mp h)
    simp only [b.put_elsewhere (e _)]
    exact (hL.app hj).reindex r

open scoped Classical in
theorem change_put {i L} {g} (le : g ≤ L i) : b.Change i (b.put i g L) L where
  same ne := b.put_elsewhere ne ..
  le j := by
    by_cases h : j = i
    · subst j; rw [put_here]; exact le
    · exact (b.put_elsewhere h ..).le

variable {b} {L H : b.State} {i : I}

open scoped Classical in
theorem Change.stop (c : b.Change i L H) (Z) :
    (k.enter (b.s i)).stop (b.run H Z) (L i).1 = b.run L Z := by
  apply le_antisymm
  · exact b.le_run.mpr ⟨inf_le_left.trans (b.sub ..),fun j => by
      by_cases e : j = i
      · subst j; exact Hom.image_stop ..
      · rw [c.same e]
        exact (Hom.image_mono _ inf_le_left).trans (b.meet ..)⟩
  · exact le_inf (b.run_mono c.le le_rfl) (Hom.image_le.mp (b.meet ..))

end

variable {b} {L H : b.State}

open scoped Classical in
theorem Tuned.put (h : b.Tuned L) {i} {g : b.Gate i}
    (s : Sound (b.good i) g.1 g.2) : b.Tuned (b.put i g L) := by
  intro j
  by_cases e : j = i
  · subst j; rw [put_here]; exact s
  · rw [b.put_elsewhere e]; exact h j

open scoped Classical in
/-- Descend from loose to tight gates, one card at a time. -/
theorem tunnel (S : Finset I) (l : b.Tuned L) (h : b.Tuned H)
    (le : L ≤ H) (off : ∀ i ∉ S, L i = H i)
    (P : b.State → Prop) (start : P H)
    (step : ∀ i ∈ S, ∀ A B, b.Tuned A → b.Tuned B → b.Change i A B → P B → P A) :
    P L := by
  induction S using Finset.induction_on generalizing H with
  | empty =>
    rwa [show L = H from funext fun i => off i (Finset.notMem_empty _)]
  | @insert i S _ ih =>
    have c := b.change_put (le i)
    have t := h.put (l i)
    refine ih t (fun j => ?_) (fun j hj => ?_)
      (step i (Finset.mem_insert_self ..) _ _ t h c start)
      (fun j hj => step j (Finset.mem_insert_of_mem hj))
    · by_cases e : j = i
      · subst j; rw [put_here]
      · rw [c.same e]; exact le j
    · by_cases e : j = i
      · subst j; rw [put_here]
      · rw [c.same e]; exact off _ (by simp [e,hj])

open scoped Classical in
theorem Tuned.safe {C Z} (r : k.Regular C Z) (l : b.Tuned L) :
    z.r.Mod ((z.sec k.W.v).d (b.run L Z)) := by
  apply tunnel Finset.univ l b.tuned_top le_top (by simp)
    (fun J => z.r.Mod ((z.sec k.W.v).d (b.run J Z)))
  · rw [run_top]
    xtrop only [r.source_mod k.short_W]
  · intro i _ A B a _ c safe
    rw [← c.stop]
    exact (k.enter_safe (b.good i) safe (a i).paid.safe).1

open scoped Classical in
/-- Intersecting slot constraints can lose no more than the codimensions. -/
theorem Tuned.size (l : b.Tuned L) (Z) :
    (k.source k.W.v Z).dim ≤ (b.run L Z).dim +
      ∑ i, (b.μ i - (L i).1.dim) := by
  apply tunnel Finset.univ l b.tuned_top le_top (by simp)
    (fun J => (k.source k.W.v Z).dim ≤ (b.run J Z).dim +
      ∑ i, (b.μ i - (J i).1.dim))
  · rw [run_top, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [show ((⊤ : b.State) i).1 = ⊤ from rfl, Sub.dim_top, μ,
      z.dim_X (by trop only [b.good i]), sub_self]
  intro i _ A B _ _ c ih
  have pass : (k.enter (b.s i)).pass (b.run B Z) (A i).1 ≤ (B i).1 :=
    sup_le (b.meet ..) (c.le i).1
  have d := (k.enter (b.s i)).dim_stop_pass (b.run B Z) (A i).1
  rw [c.stop] at d
  have e : (∑ j, (b.μ j - (A j).1.dim)) - (∑ j, (b.μ j - (B j).1.dim)) =
      (B i).1.dim - (A i).1.dim := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · ring
    · intro j _ ne; rw [c.same ne,sub_self]
  cash only [Sub.dim_mono pass,d,e,ih]

open scoped Classical in
/-- The sum of `μ i` over the bank. -/
def total (b : Bank k I) := ∑ i, b.μ i

open scoped Classical in
theorem mod_total (b : Bank k I) : k.f.Mod (b.total) := by
  unfold total
  vfocus_sum
  exact fun i => (b.μ_bounds i).2.1

open scoped Classical in
theorem Tuned.delta (l : b.Tuned L) (Z) : (k.source k.W.v Z).delta (b.run L Z) ≤ b.total := by
  rw [Sub.delta_eq,sup_eq_left.mpr (b.sub ..),inf_eq_right.mpr (b.sub ..)]
  have cost : ∑ i, (b.μ i - (L i).1.dim) ≤ b.total := by
    unfold total; focus_sum
    exact fun i => sub_le_self _ (Sub.dim_nonneg _)
  cash only [cost,l.size Z]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Bank
