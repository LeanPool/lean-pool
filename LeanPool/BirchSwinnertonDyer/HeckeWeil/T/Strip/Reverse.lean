/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Strip.Archipelago

/-!
# Reverse the axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {K R : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {r : ℝ}

namespace Price

variable (P : Price Site C) (r)

open scoped Classical in
/-- Reflect across cloud plane. -/
def mirror (x : Site) : Site := WithLp.toLp 2 (-x.fst, x.snd)

open scoped Classical in
lemma iso_mirror : Isometry mirror := by
  refine isometry_iff_dist_eq.mpr fun x y => ?_
  simp [WithLp.prod_dist_eq_of_L2, mirror]

open scoped Classical in
/-- Price via reflection. -/
def flip : Price Site C := P.pull iso_mirror

open scoped Classical in
lemma flip_flip : P.flip.flip = P := by
  apply injective_book
  apply Book.ext
  intro X _ L T
  change P.val ((L.map mirror).map mirror) T = _
  have hmm : mirror ∘ mirror = id := by
    funext x
    exact congrArg (fun u => WithLp.toLp 2 (u, x.snd)) (neg_neg x.fst)
  rw [← Layout.map_comp, hmm, Layout.map_id]
  rfl

open scoped Classical in
lemma reversed (g : Gen K R) (J : ℝ) :
    P.hubPrice r g (-J) = P.flip.hubPrice r g J := by
  rw [hubPrice, hubPrice, ← P.sc_pull P.flip (f := mirror) (fun _ _ => rfl) (Ctx.sc_place ..)]
  unfold Gen.place
  rw [View.map_prod, View.map_atom, View.map_map,
    show mirror ∘ cloud r = cloud r by funext; simp [mirror, cloud]]
  rfl

end Price

open scoped Classical in
/-- Backing survives reflection. -/
def Backing.flip {P : Price Site C} (B : Backing P) : Backing P.flip where
  F := B.F
  Q := B.Q.flip
  e := B.e
  bound L M A T := by
    have h := B.bound (L.map Price.mirror) (M.map Price.mirror) A T
    rw [Price.choi_layout, ← Layout.map_prod] at h
    rw [Price.choi_layout]
    exact h

end OAI.NumberTheory.HeckeWeil.T
