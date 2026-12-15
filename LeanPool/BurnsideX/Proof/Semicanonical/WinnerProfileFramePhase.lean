/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # The literal period at the fixed core of an actual signed profile -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two actual profile words sharing a sixteen-period core have the same
literal period when rotated to that core's starting cut. The cap lengths
therefore retain the phase information needed for cyclic endpoint lifts. -/
theorem rank_period_rotations_eq_of_shared_profile_core (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (P Q S T core : List (Fin m × Bool)) (K J : ℕ)
    (hu : P ++ core ++ Q <+: (List.replicate K a.toWord).flatten)
    (hv : S ++ core ++ T <+: (List.replicate J b.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ core.length) :
    a.toWord.rotate P.length = b.toWord.rotate S.length := by
  have hP : P <+: (List.replicate K a.toWord).flatten :=
    (show P <+: P ++ core ++ Q from ⟨core ++ Q, by simp only [List.append_assoc]⟩).trans hu
  have hS : S <+: (List.replicate J b.toWord).flatten :=
    (show S <+: S ++ core ++ T from ⟨core ++ T, by simp only [List.append_assoc]⟩).trans hv
  obtain ⟨c, hc, hclen, hcoreC, hconjC⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    a ha P core K ((List.prefix_append (P ++ core) Q).trans hu)
  obtain ⟨d, hd, _, hcoreD, hconjD⟩ := exists_rank_period_at_cut m n hm hn hbound r hr hprev
    b hb S core J ((List.prefix_append (S ++ core) T).trans hv)
  have hcd : c = d := eq_of_aligned_rank_periods_long n r (by omega) hr c d hc hd core K J
    hcoreC hcoreD (by simpa only [hclen] using hlong)
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hbcyc := (root_properties_of_pow_mem_relators n r (by omega) hr b hb).2
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  have hbne : b.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  have hceq : c = FreeGroup.mk (a.toWord.rotate P.length) := by
    have hfirst := hconjC 1
    have hsecond := conjugate_pow_by_periodic_prefix a hane P K hP 1
    simpa only [pow_one] using hfirst.symm.trans hsecond
  have hdeq : d = FreeGroup.mk (b.toWord.rotate S.length) := by
    have hfirst := hconjD 1
    have hsecond := conjugate_pow_by_periodic_prefix b hbne S J hS 1
    simpa only [pow_one] using hfirst.symm.trans hsecond
  have hcword : c.toWord = a.toWord.rotate P.length := by
    rw [hceq, FreeGroup.toWord_mk, (cyclicallyReduced_rotate _ hacyc _).isReduced.reduce_eq]
  have hdword : d.toWord = b.toWord.rotate S.length := by
    rw [hdeq, FreeGroup.toWord_mk, (cyclicallyReduced_rotate _ hbcyc _).isReduced.reduce_eq]
  simpa only [hcword, hdword] using congrArg (fun x : FreeGroup (Fin m) => x.toWord) hcd

/-- Any two actual corners with the same own orientation have their
periods aligned by the SAME protected core. This applies directly to
chosen minimizing corners and does not assume an abstract cyclic phase. -/
theorem rank_signed_profile_core_period_rotation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (U V : Finset (Fin N)) (j : Fin N) (hbit : j ∈ U ↔ j ∈ V) :
    (signedRoots U j).toWord.rotate (signedLeft U j).length =
      (signedRoots V j).toWord.rotate (signedLeft V j).length := by
  obtain ⟨K, hu⟩ := (hSigned.side U j).fractional
  obtain ⟨J, hv⟩ := (hSigned.side V j).fractional
  have hcore : (if j ∈ U then true else false) = (if j ∈ V then true else false) := by simp only
      [hbit]
  have hlong : 16 * (signedRoots U j).toWord.length ≤
      (sideCores j (if j ∈ U then true else false)).length := by
    rw [(hSigned.side U j).period_length]
    exact hSigned.core_long j _
  exact rank_period_rotations_eq_of_shared_profile_core m n hm hn hbound r hr hprev
    (signedRoots U j) (signedRoots V j) (hSigned.side U j).relator (hSigned.side V j).relator
    (signedLeft U j) (signedRight U j) (signedLeft V j) (signedRight V j)
    (sideCores j (if j ∈ U then true else false)) K J
    (by simpa only [hSigned.core_decomposition U j] using hu)
    (by simpa only [hSigned.core_decomposition V j, ← hcore] using hv) hlong

end BurnsideX.Proof
