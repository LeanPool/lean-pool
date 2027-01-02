/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Box
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Fray

/-! # Frets, radix ports and their vanishing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
variable (z : Archive)

open Pas Freeze

open scoped Classical in
/-- The internal port given by the fourth component of `z.main.L`, a `Radix` coordinate. -/
@[internal] def radixPort : HP z.main.L Radix :=
  ★(Pas.Port.snd.sub (Pas.Port.snd.sub Pas.Port.snd))

open scoped Classical in
theorem lightLift {A} (h : NF.OK A ∧ NF.ht A ≤ 0) :
    z.main.OK (z.digitLift A) ∧ z.main.ht (z.digitLift A) ≤ 0 ∧
      z.main.Cheap (z.digitLift A) := by
  obtain ⟨i,t⟩ := z.lift_ht h
  have u : z.main.ht (z.digitLift A) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg t (by trop)
  exact ⟨i,u,by trop [z.main.price_le i]⟩

open scoped Classical in
/-- Internal radix power. -/
abbrev fret (t : ℕˢ) := units z.k z.scope.radix t

open scoped Classical in
theorem fret_whole (t : ℕˢ) : NF.Whole (z.fret t) := by
  standardize; exact (isIntegral_natCast _).pow _

open scoped Classical in
/-- Acts by shift (internal powering upstairs, not powering in HX). -/
theorem fret_root (t : ℕˢ) :
    z.chords.root (z.fret t) = z.main.ver hiSlot (z.digitLift (z.higher t)) := by
  obtain ⟨i,h,_⟩ := z.lightLift (z.higher_ok t)
  change z.ukeSpool.run (z.mainLift _) = _
  rw [← z.run_ver_full i h,z.mainLift_clone.scalar]
  refine z.ukeSpool.run_chain (z.main.ok_scalar (z.fret_whole t)) i ?_
  rw [← z.reels_finger t]
  exact chain_pow _ z.finger_ht.1 t

open scoped Classical in
theorem fret_silent : z.chords.root (z.fret radixCopies) = 0 := by
  rw [fret_root,← z.reels_finger,z.reels_done,z.main.ver_zero (by trop)]

open scoped Classical in
private theorem radix_slight : Camp.main.G.Mod (hlog (hcard Radix)) := by
  rw [hcard_hFin]
  have m : 1 ≤ (radixCopies : ℝˢ) := by trop
  have i := radixCopies_bounds.2
  have b : 0 ≤ hlog radixCopies ∧ hlog radixCopies ≤ hlog (Cloud 649999989) := by
    standardize with m i
    exact ⟨Real.log_nonneg m,Real.log_le_log (by linarith) i⟩
  trop

open scoped Classical in
private theorem slides (t : ℕˢ) (h : (t : ℝˢ) ≺ₐ[Camp.main.G.v] radixCopies) :
    Camp.main.G.res (density (toggle (lastRows radixCopies t))) = 1 := by
  rw [density_toggle,density_lastRows (by
      exact_mod_cast
        (show (t : ℝˢ) ≤ radixCopies by trop))]
  rtrop

open scoped Classical in
/-- Backward shift gives left inverse: strip lost at end weighs negligibly. -/
theorem fret_unit (t : ℕˢ) (h : (t : ℝˢ) ≺ₐ[z.main.G.v] radixCopies) :
    IsUnit (z.chords.root (z.fret t)) := by
  rw [fret_root,Hom.isUnit_iff]
  have l : z.main.Live hiSlot := by trop
  have u := (z.lightLift (z.higher_ok t)).2.2
  have v := (z.lightLift (z.lower_ok t)).2.2
  have e : (z.main.ver hiSlot (z.digitLift (z.lower t))).comp
      (z.main.ver hiSlot (z.digitLift (z.higher t))) = Hom.id _ := by
    rw [← z.main.ver_mul l v u,← z.main.ver_one l]
    refine Fray.congr_cold l ((z.main.cheapB_vert _).mpr (v.mul u)) ?_ ?_ z.radixPort
      (toggle (lastRows radixCopies t)) ?_ ?_
    · exact (z.main.cheapB_vert _).mpr (by trop only [])
    · exact radix_slight
    · exact slides t h
    · intro j g σ i
      rw [Params.vert_apply,Params.vert_apply]
      apply z.finger_reverse
      standardize with g
      change (!decide (_ ≤ j.2.2.2.val)) = true at g
      simp at g; omega
  apply Hom.Injective.bijective _ le_rfl
  intro _ x y g
  rw [← Hom.id_apply x, ← Hom.id_apply y, ← e, Hom.comp_apply,g,Hom.comp_apply]

end OAI.NumberTheory.RankCircuits.Archive
