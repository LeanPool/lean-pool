/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: Observation via recoding charts at output rows.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Wave

/-! # Pilots and shades -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

namespace Wire
open EC
open Equiv (Perm)
open Igneous.Rack (observe)

variable {E : Env} {r : Rack} {u : Job E}

/-- The header of the drum of the packet `x`. -/
def pilot (x : r.Packet u) : Wire.Header r u := header (drum x)

/--
A cell permutation transfers coarse source information to reservoir header.
Hypothesis for the mask estimate, adaptable per lens place.
-/
def Shades (a : StdDuet r) (P : Perm (r.Cell u)) : Prop :=
  ∃ Q : Note u a → Wire.Header r u,
    (∀ x y, Q (x + r.step u^12 • y) = Q x) ∧
    (∀ s : Perm (Wire.Header r u), ∃ t : Perm (Note u a), ∀ x, Q (t x) = s (Q x)) ∧
    ∀ ρ, ∃ σ, ∃ p : Perm (r.Packet u), (∀ x, pilot (p x) = Q (Wire.note a x)) ∧
      ∀ c, (P c).1 = ρ → c.1 = σ ∧ observe (P c) = Rack.hearPod p (observe c)

lemma invert_rows {X Y : Type} [Finite X] [Nonempty Y] (P : Perm (X × Y))
    (h : ∀ x y, x.1 = y.1 → (P x).1 = (P y).1) (b : X) :
    ∃ a, ∀ x, (P x).1 = b → x.1 = a := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let f a := (P (a,y)).1
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨x,hx⟩ := P.surjective (i,y)
    exact ⟨x.1,(h (x.1,y) x rfl).trans (by rw [hx])⟩
  obtain ⟨a,ha⟩ := surj b
  exact ⟨a,fun x hx => Finite.injective_iff_surjective.mpr surj
    ((h (x.1,y) x rfl).trans (hx.trans ha.symm))⟩

lemma shades_vaulter {a b : StdDuet r} {h : a.Next b}
    {U : Duo u →+ Duo u} {w : Perm (Note u a)}
    (hu : Unravels h U w) (f : AddAut (Duo u)) :
    Shades a (vault h U w * Wire.spin a f) := by
  refine ⟨fun x => nub h (w (dimNote a f x)), ?_, ?_, ?_⟩
  · intro x y; dsimp only; rw [map_add, map_nsmul, hu.blind]
  · intro s
    let e := ((dimNote a f).toEquiv.trans w).trans
      ((slicer h u).trans ((packDrum r u).prodCongr (Equiv.refl _)))
    refine ⟨(e.trans ((s.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))).trans e.symm,
      fun x => ?_⟩
    change (e (e.symm _)).1.1 = _
    rw [e.apply_symm_apply]; rfl
  · intro ρ
    obtain ⟨σ,e⟩ := invert_rows (vault h U w * Wire.spin a f) (by
      intro x y e
      simp only [Equiv.Perm.mul_apply]
      apply vault_fst
      simp [e]) ρ
    refine ⟨σ, code h U w (block b (twirl a f σ)) * playNote a f, ?_, ?_⟩
    · intro x
      rw [pilot,Equiv.Perm.mul_apply]
      refine (code_also hu _ _).tag.trans ?_
      rw [drum_sw, warp_note, playNote, warp_note]
      rfl
    · intro c hc; refine ⟨e _ hc,?_⟩
      rw [Equiv.Perm.mul_apply,vault_obs,spin_obs,map_mul,Equiv.Perm.mul_apply,
        tick,spin_fst,e _ hc]

end Wire

/-- The finite type `HFin (stepN E ^ 12)`. -/
abbrev Panel (E : EC.Env) := HFin (stepN E ^ 12)

/-- The map from packets of `E` to panels given by the wire pilot. -/
@[internal] def pilot (E : EC.Env) : Packet E ⟶ᵢ Panel E := ★(Wire.pilot)

/-- The predicate that the cell permutation `P` shades the duet `a`, lifted from `Wire.Shades`. -/
@[internal] def Shades {E : EC.Env} (a : Duet) (P : HPerm (Cell E)) : Prop :=
  ★(Wire.Shades a P)

end OAI.NumberTheory.RankCircuits.Crystal.Deck
