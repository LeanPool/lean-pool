/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Echo
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Raise.Atom

/-!
# The loss function for a fixed comparison pattern

Targets: a fixed Cue m with extra argument x tensored on.
Tests: a fixed Broadcast z with variable tester Cue q tensored on.
We use the precise wiring of Fixed.Compares (shared rows for z,m;
additional rows for m,q; additional rows for q,x).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Topology

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
  {X Y : Mark.frame F τ}

open scoped Classical in
/-- A comparison pattern: a test difference `Δ`, frames `A` and `B`, a broadcast `z`, a cue `m` and
a time `t > 0`. -/
structure Focus (d : Ink r) where
  /-- The real linear test difference on functions of `σ`. -/
  Δ : (σ → ℝ) →ₗ[ℝ] ℝ
  hd : TestDiff Δ
  /-- The frame `A` of the comparison pattern. -/
  A : F
  /-- The frame `B` of the comparison pattern. -/
  B : F
  /-- The broadcast on `A` used as the test. -/
  z : Broadcast S A
  /-- The cue on the joined frame `A ▣ B` serving as the target. -/
  m : Cue (A ▣ B)
  /-- The positive time of the comparison. -/
  t : ℝ
  ht : 0 < t

namespace Focus
variable {d : Ink r} (f : Focus d)

open scoped Classical in
/-- Tester input. -/
structure Test (X : Mark.frame F τ) where
  /-- The tester cue on `f.B` joined with the register of `X`. -/
  cue : Cue (f.B ▣ X.1)

open scoped Classical in
/-- The product frame `f.A ▣ f.B`. -/
abbrev M := f.A ▣ f.B

open scoped Classical in
/-- The marked frame `(f.M ▣ X.1) ⌢ₘ X.2`. -/
abbrev wire (X : Mark.frame F τ) :=
  (f.M ▣ X.1) ⌢ₘ X.2

open scoped Classical in
/-- The cue `f.m` run at time `f.t` from the base origin. -/
abbrev baseTarget (a) :=
  f.m.run (base (r a).W) f.t

open scoped Classical in
/-- The target family obtained by pasting the base target with `x`. -/
def target (x : Family r X) : Family r (f.wire X) :=
  fun a => paste (f.baseTarget a) (x a)

open scoped Classical in
/-- The morphism reassociating `f.A ▣ f.B ▣ X` into the wired frame. -/
abbrev bendIn (X : Mark.frame F τ) :
    ((f.A ▣ f.B ▣ X.1) ⌢ₘ X.2) ⟶ᵍ f.wire X :=
  rowOnly (F.assoc ..)⁻¹ᵍ _

open scoped Classical in
/-- The broadcast `f.z` run at time `s` in component `a`. -/
abbrev baseRay (a s) := f.z.run (r a).play s

open scoped Classical in
/-- The tester ray: the broadcast ray pasted with the padded tester cue, both at time `s`. -/
def ray (q : f.Test X) (a) (s : ℝ) : (r a).W (f.wire X) :=
  f.bendIn X ▷ᵍ paste (f.baseRay a s) (pad X.2 (q.cue.run (base (r a).W) s))

open scoped Classical in
/-- `Δ` applied to the ray pairings of the test ray of `q` with the target of `x`. -/
def loss (x : Family r X) (q : f.Test X) : ℝ :=
  f.Δ (fun a => rayPair (f.ray q a) (f.target x a))

open scoped Classical in
lemma ray_eq (q : f.Test X) (a) :
    f.ray q a = fun s => pad X.2
      ((F.assoc ..)⁻¹ᵍ ▷ᵍ (f.z.ten (.cue q.cue)).run (r a).play s) := by
  funext s
  rw [Broadcast.run, Broadcast.run, ← pad_act _ (.refl _), pad_paste]
  rfl

open scoped Classical in
lemma loss_eq (x : Family r X) (q : f.Test X) :
    f.loss x q = f.Δ (fun a =>
      (r a).boxPair (.ten f.z (.cue q.cue)) (F.assoc ..)⁻¹ᵍ f.m f.t (x a)) :=
  congrArg f.Δ (funext fun a => congrArg (rayPair · _) (f.ray_eq q a))

open scoped Classical in
lemma sound (q : f.Test X) : Sound (f.ray q) := by
  rw [funext (f.ray_eq q)]
  exact sound_pad _ (Sound.act _ (Broadcast.sound d.clear _))

open scoped Classical in
lemma baseTarget_len (a b) : len (f.baseTarget a) = len (f.baseTarget b) := by
  have h := f.m.sound (fun a => base (r a).W)
  exact (h.len_apply a f.ht.le).trans ((congrArg (_ * ·) (h.len_eq a b)).trans
    (h.len_apply b f.ht.le).symm)

open scoped Classical in
/-- Transports a test along a morphism of the extra frame. -/
def move (g : X ⟶ᵍ Y) (q : f.Test X) : f.Test Y :=
  ⟨.act (F.id _ ⊠ᵍ g.1) q.cue⟩

open scoped Classical in
lemma ray_move (g : X ⟶ᵍ Y) (q : f.Test X) (a s) :
    f.ray (f.move g q) a s = ((F.id _ ⊠ᵍ g.1) ⌣ₘ g.2) ▷ᵍ f.ray q a s := by
  unfold ray
  simp only [move, Cue.run]
  rw [← pad_act _ g.2, ← paste_act_right, ← act_seq, ← act_seq]
  congr 1
  mark_chase [bendIn, wire, M]

open scoped Classical in
lemma loss_move (g : X ⟶ᵍ Y) (x : Family r X) (q : f.Test X) :
    f.loss (fun a => g ▷ᵍ x a) (f.move g q) = f.loss x q := by
  refine congrArg f.Δ (funext fun a => ?_)
  change rayPair (f.ray (f.move g q) a) (paste (f.baseTarget a) ((g.1 ⌣ₘ g.2) ▷ᵍ x a)) = _
  rw [← paste_act_right, funext (f.ray_move g q a), rayPair_act]
  rfl

open scoped Classical in
lemma loss_atom {c : ℝ} (h : ComparesBoxes r d.pt f.Δ c)
    {x : Family r X} (hx : Atom d x) (q : f.Test X) :
    f.loss x q ≤ c * f.z.cost := by
  obtain ⟨I,g,p,hp,rfl⟩ := hx
  rw [← f.loss_move (rowOnly g X.2)⁻¹ᵍ _ q]
  simp only [inv_act]
  rw [loss_eq]
  apply (h _ _ _ f.ht _ _ _ _ hp).trans
  rw [Broadcast.cost, Broadcast.cost, add_zero]

open scoped Classical in
/-- Extends a test from `X` to `X ▣ Y` by tensoring its cue with the anchor. -/
def first (Y : Mark.frame F τ) (q : f.Test X) : f.Test (X ▣ Y) :=
  ⟨.act (F.assoc ..) (.ten q.cue (.anchor _ 0))⟩

open scoped Classical in
/-- The morphism reassociating `f.wire X ▣ Y` into `f.wire (X ▣ Y)`. -/
abbrev joinRight (X Y : Mark.frame F τ) :
    (f.wire X ▣ Y) ⟶ᵍ f.wire (X ▣ Y) :=
  rowOnly (F.assoc ..) _

open scoped Classical in
lemma target_right (x : Family r X) (y : Family r Y) (a) :
    f.target (fun b => x b ⊗ᵍ y b) a =
      f.joinRight X Y ▷ᵍ (f.target x a ⊗ᵍ y a) := by
  unfold target
  symm
  route_paste
  mark_via ((Mark.frame F τ).assoc ..) using [joinRight,wire]
  exact act_assoc ..

open scoped Classical in
lemma ray_right (Y : Mark.frame F τ) (q : f.Test X) (a s) :
    f.ray (f.first Y q) a s = f.joinRight X Y ▷ᵍ (f.ray q a s ⊗ᵍ (0 : (r a).W Y)) := by
  unfold ray
  simp only [first, Cue.run, mul_zero, anchor_zero]
  erw [← pad_act _ (.refl (X.2.append Y.2)), pad_ten, pad_zero]
  simp only [paste_eq]
  symm
  route
  mark_via ((Mark.frame F τ).assoc ..) using [joinRight,bendIn,wire,M]
  exact act_assoc ..

open scoped Classical in
lemma loss_first [Nonempty σ] (x : Family r X) (y : Family r Y)
    (hy : ∀ a b, len (y a) = len (y b))
    (q : f.Test X) :
    f.loss (fun a => x a ⊗ᵍ y a) (f.first Y q) = f.loss x q := by
  let _ := d.center
  have h (a) :
      rayPair (f.ray (f.first Y q) a) (f.target (fun b => x b ⊗ᵍ y b) a) -
        rayPair (f.ray q a) (f.target x a) =
        len (f.ray q a 1) * len (y a) := by
    rw [funext (f.ray_right Y q a), target_right, rayPair_act,
      rayPair_ten (f.sound q) (sound_zero ..), rayPair_zero_left, len_zero]
    ring
  refine f.hd.same (fun a b => ?_)
  rw [h, h, hy a b, (f.sound q).len_eq a b]

open scoped Classical in
/-- Extends a test on `Y` to `X ▣ Y` using `first` followed by the swap. -/
def second (X : Mark.frame F τ) (q : f.Test Y) : f.Test (X ▣ Y) :=
  f.move ((Mark.frame F τ).swap ..) (f.first X q)

open scoped Classical in
lemma loss_second [Nonempty σ] (x : Family r X) (y : Family r Y)
    (hx : ∀ a b, len (x a) = len (x b))
    (q : f.Test Y) :
    f.loss (fun a => x a ⊗ᵍ y a) (f.second X q) = f.loss y q := by
  rw [← f.loss_first y x hx q, ← f.loss_move ((Mark.frame F τ).swap ..)
    (fun a => y a ⊗ᵍ x a)]
  simp only [second, act_swap]

open scoped Classical in
/-- The test on `I ⊟ X` obtained by stacking a family of tests. -/
def stack (I : Slots) (qs : I → f.Test X) : f.Test (I ⊟ X) :=
  ⟨.act (cross ..)⁻¹ᵍ (.stack I (fun i => (qs i).cue))⟩

open scoped Classical in
/-- The morphism moving the `I`-array index of the extra frame outside the wired frame. -/
abbrev spread (I : Slots) (X : Mark.frame F τ) :
    f.wire (I ⊟ X) ⟶ᵍ (I ⊟ f.wire X) :=
  behind I f.M X.1 X.2

open scoped Classical in
lemma ray_stack (I : Slots) (qs : I → f.Test X) (a s) :
    f.spread I X ▷ᵍ f.ray (f.stack I qs) a s =
      lstk I (fun i => f.ray (qs i) a s) := by
  unfold ray
  simp only [stack, Cue.run]
  rw [← pad_act _ (.refl _), ← paste_act_right, pad_stack, ← act_lstk,
    ← paste_stack, ← act_seq, ← act_seq, ← act_seq]
  congr 1
  mark_chase [spread,bendIn,behind,wire,cross,M]

open scoped Classical in
/-- The test with its cue tensored with an anchor at level `k`. -/
def liftBy (q : f.Test X) (k : ℝ) : f.Test X :=
  ⟨.act (F.unitor _) (.ten q.cue (.anchor _ k))⟩

open scoped Classical in
lemma ray_liftBy (q : f.Test X) (k : ℝ) (a s) :
    f.ray (f.liftBy q k) a s = shift (f.ray q a s) (s*k) := by
  unfold ray
  simp only [liftBy, Cue.run, anchor, ten_shift, act_shift, act_unitor, pad_shift, paste_shift]

end Focus
end OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise
