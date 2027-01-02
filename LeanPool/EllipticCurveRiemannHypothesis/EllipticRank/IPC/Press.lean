/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Patch
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Arm

/-! # Presses: scores, losses, stamps and cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g}

open scoped Classical in
lemma loss_nn (w : P.Wallet) (A : Cold P) (n : ℕ) : 0 ≤ w.loss A n := le_max_left ..

open scoped Classical in
lemma fines_nn (w : P.Wallet) (a : Bundle P.W (K.prod I)) (img n) :
    0 ≤ w.fines a img n := by
  unfold fines
  pay [loss_nn w (blueprint a img) n, we_nn a]

open scoped Classical in
/-- A batch press for production of siblings. -/
structure Press (D : Expedition E P) (a : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) where
  /-- The draw of tickets for `n` copies of the slots of the bundle `a`. -/
  x : D.Draw (.pi fun _ : Fin n => a.slots)
  /-- The serial number of the press. -/
  serial : ℕ
  /-- Reference wallet prices. -/
  market : D.Stage

namespace Press
variable {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}
    (A : D.Press a img n)

open scoped Classical in
/-- The projection of the market's price data to the bundle `a`. -/
def b := A.market.wallet.q.proj a
open scoped Classical in
/-- The cold value of the blueprint block in the market wallet. -/
def score := A.market.wallet.cold (blueprint a img)
open scoped Classical in
/-- The cold value of `n` copies of the blueprint block. -/
def full := A.market.wallet.cold ((blueprint a img).copies n)
open scoped Classical in
/-- The loss of the market wallet for `n` copies of the blueprint. -/
def loss := A.market.wallet.loss (blueprint a img) n

open scoped Classical in
/-- The non-hero stamp of the press, with rate depending on `img` and error given by the fines. -/
def stamp : P.Stamp where
  id := A.serial
  hero := false
  source := none
  rate := if img then A.b else wr a - A.b
  err := A.market.wallet.fines a img n
  nn := fines_nn ..

open scoped Classical in
/-- The port on `I` or `K`, according to `img`, with the press stamp. -/
def port : P.Port := ⟨if img then I else K, A.stamp⟩

open scoped Classical in
/-- The left or right component of a product signal, according to the boolean. -/
def part (x : E.Ω → (K.prod I).Label) : (i : Bool) → (E.Ω → (if i then I else K).Label)
  | false => left x
  | true => right x

variable (i : Fin n)
open scoped Classical in
/-- The signal of the `i`-th component of the draw. -/
def src := (A.x.nth i).beam a
open scoped Classical in
/-- The frozen tap of the source: all of it with weight `-1` if `img`, else its right part with
weight `1`. -/
def freeze : Exact E.Ω := if img then tap (A.src i) (-1) else tap (right (A.src i)) 1
open scoped Classical in
/-- The part of the `i`-th source selected by `img`. -/
def out := part (A.src i) img
open scoped Classical in
/-- The frozen tap of component `i` plus the tap of its output with weight `d`. -/
def tile (d : ℝ := 0) := A.freeze i + tap (A.out i) d
open scoped Classical in
/-- The film of the blueprint on the `i`-th component of the draw. -/
def film := (A.x.nth i).film (blueprint a img)
open scoped Classical in
/-- The tag on the press port with the `i`-th output signal. -/
def tag : D.Tag (.key A.port) := ⟨A.out i,D.y,i⟩
open scoped Classical in
/-- The ticket of the `i`-th tag. -/
abbrev ticket := (A.tag i).ticket
open scoped Classical in
/-- The bundle of a single slot with the press stamp. -/
abbrev one := A.stamp.one (if img then I else K)
open scoped Classical in
/-- The draw consisting of the `i`-th tag. -/
def solo : D.Draw A.one.slots := .single (A.tag i)
open scoped Classical in
lemma solo_beam : (A.solo i).beam A.one = A.out i := Draw.solo_beam (A.tag i)

open scoped Classical in
/-- The cut that takes the box of `x`, gives the `n` new tickets and freezes the sum of the freezes.
-/
def cut : D.Cut where
  take := A.x.box
  give := Finset.univ.image A.ticket
  prop := ∅
  freeze := ∑ i, A.freeze i

open scoped Classical in
lemma inj : Function.Injective A.ticket :=
  fun _ _ e => Fin.ext (congrArg (fun x => x.tag.num) e)

open scoped Classical in
lemma mem : A.ticket i ∈ A.cut.give :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

open scoped Classical in
lemma mem_iff {y} : y ∈ A.cut.give ↔ ∃ i, A.ticket i = y := by simp [cut]

open scoped Classical in
lemma solo_sub : (A.solo i).box ⊆ A.cut.give := by
  change (Draw.single (A.tag i)).box ⊆ _
  simpa using A.mem i

open scoped Classical in
lemma stock_give : stock A.cut.give (.key A.port) = n := by
  rw [stock, Finset.filter_true_of_mem (by
    intro t m; obtain ⟨j,rfl⟩ := A.mem_iff.mp m; rfl)]
  simp [cut, Finset.card_image_of_injective _ A.inj]

open scoped Classical in
lemma freeze_tray : A.cut.freeze + tray A.cut.give = ∑ i, A.tile i := by
  simp only [cut,tray,Finset.sum_image A.inj.injOn,tile,Finset.sum_add_distrib]
  rfl

open scoped Classical in
lemma fines : A.loss + 5 * we a + P.s.dust ≤ A.stamp.err := by
  change _ ≤ P.s.G * (A.loss + we a + P.s.dust)
  pay [show 0 ≤ A.loss from loss_nn .., we_nn a]

open scoped Classical in
lemma loss_nn : 0 ≤ A.loss := Expedition.loss_nn ..

variable (T : D.Stage)

open scoped Classical in
lemma foyer : A.cut.foyer T = T.τ := by simp [Cut.foyer,cut]

open scoped Classical in
lemma tape :
    A.cut.tape T = T.base A.x.box + ∑ i, A.tile i := by
  rw [Cut.tape,Cut.hold,add_left_comm,A.freeze_tray]
  rfl

open scoped Classical in
/-- The stage after applying the press cut to `T`. -/
abbrev post := A.cut.post T

open scoped Classical in
lemma step : (A.post T).τ = T.τ.step A.cut.freeze (A.cut.hold T) := by
  rw [← A.foyer T]; rfl

open scoped Classical in
/-- The panel of the blueprint over all components other than `i`. -/
def rest := A.x.panel (blueprint a img) T (Finset.univ.erase i)

open scoped Classical in
/-- The conditions for the press to run on `T`: a model, freshness, non-hero labels, size and `2 ≤
n`. -/
structure Fit : Prop where
  model : A.market.Model T
  sub : A.x.box ⊆ T.box
  fresh : ∀ y ∈ T.box, y.slot ≠ .key A.port
  nh : a.l.All fun t => t.stamp.hero = false
  size : (K.prod I).vol ≤ P.s.M
  hn : 2 ≤ n

end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
