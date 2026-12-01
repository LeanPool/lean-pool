/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PartialCancellation
public import LeanPool.BurnsideX.ART.Word.PeriodCuts
public import Mathlib.Data.Nat.Find

/-! # A longest cyclic periodic prefix and its free left boundary

The period is allowed only the cyclic rotations of the supplied marker.
The maximum is taken over lengths bounded by the containing cyclic word.
-/

@[expose] public section

namespace ART

/-- Select a longest fractional prefix over all cyclic starting points of
the containing word and of the fixed period. The original marker supplies
the lower bound; no maximal-occurrence selector is assumed. -/
theorem exists_longest_cyclic_periodic_prefix {α : Type*}
    (C a : List α) (d : ℕ)
    (hmarker : ∃ phase : ℕ, (List.replicate d a).flatten <:+: C.rotate phase) :
    ∃ block period w M : List α, ∃ K : ℕ,
      List.IsRotated block C ∧ List.IsRotated period a ∧ block = w ++ M ∧
      d * a.length ≤ w.length ∧ w <+: (List.replicate K period).flatten ∧
      ∀ block' period' w' M' : List α, ∀ K' : ℕ,
        List.IsRotated block' C → List.IsRotated period' a → block' = w' ++ M' →
          w' <+: (List.replicate K' period').flatten → w'.length ≤ w.length := by
  classical
  let P (len : ℕ) : Prop := ∃ block period w M : List α, ∃ K : ℕ,
    List.IsRotated block C ∧ List.IsRotated period a ∧ block = w ++ M ∧
      w.length = len ∧ w <+: (List.replicate K period).flatten
  obtain ⟨phase, U, V, hcut⟩ := hmarker
  have hbase : P (d * a.length) := by
    refine ⟨(List.replicate d a).flatten ++ V ++ U, a,
      (List.replicate d a).flatten, V ++ U, d, ?_, List.IsRotated.refl _,
      by simp only [List.append_assoc], ?_, List.prefix_refl _⟩
    · have hrot : List.IsRotated
          ((List.replicate d a).flatten ++ V ++ U) (C.rotate phase) := by
        rw [← hcut]
        simpa only [List.append_assoc] using
          (List.isRotated_append (l := U) (l' := (List.replicate d a).flatten ++ V)).symm
      exact hrot.trans (show List.IsRotated (C.rotate phase) C from
        (show List.IsRotated C (C.rotate phase) from ⟨phase, rfl⟩).symm)
    · exact PowerRemainder.length_flatten_replicate a d
  have hbaseBound : d * a.length ≤ C.length := by
    have h := (show (List.replicate d a).flatten <:+: C.rotate phase from ⟨U, V, hcut⟩).length_le
    simpa only [PowerRemainder.length_flatten_replicate, List.length_rotate] using h
  obtain ⟨block, period, w, M, K, hblock, hperiod, hword, hwlen, hw⟩ :=
    Nat.findGreatest_spec hbaseBound hbase
  refine ⟨block, period, w, M, K, hblock, hperiod, hword, ?_, hw, ?_⟩
  · rw [hwlen]
    exact Nat.le_findGreatest hbaseBound hbase
  · intro block' period' w' M' K' hblock' hperiod' hword' hw'
    have hbound : w'.length ≤ C.length := by
      have h := hblock'.perm.length_eq
      rw [hword', List.length_append] at h
      omega
    have hP : P w'.length := ⟨block', period', w', M', K', hblock', hperiod', hword', rfl, hw'⟩
    rw [hwlen]
    exact Nat.le_findGreatest hbound hP

/-- A longest cyclic fractional prefix cannot be prolonged to the left
across a nonempty remainder. Cancelling a common suffix would exhibit a
strictly longer prefix at another allowed cyclic starting point. -/
theorem isReduced_left_boundary_of_longest_cyclic_periodic_prefix
    {α : Type*} (C a block period w M : List (α × Bool))
    (hCcyc : FreeGroup.IsCyclicallyReduced C)
    (hacyc : FreeGroup.IsCyclicallyReduced a)
    (hblock : List.IsRotated block C) (hperiod : List.IsRotated period a)
    (hword : block = w ++ M) (K : ℕ) (hw : w <+: (List.replicate K period).flatten)
    (hmax : ∀ block' period' w' M' : List (α × Bool), ∀ K' : ℕ,
      List.IsRotated block' C → List.IsRotated period' a → block' = w' ++ M' →
        w' <+: (List.replicate K' period').flatten → w'.length ≤ w.length) :
    FreeGroup.IsReduced (M ++ FreeGroup.invRev period) := by
  classical
  have hblockcyc : FreeGroup.IsCyclicallyReduced block := by
    obtain ⟨i, hi⟩ := hblock.symm
    rw [← hi]
    exact cyclicallyReduced_rotate C hCcyc i
  have hperiodcyc : FreeGroup.IsCyclicallyReduced period := by
    obtain ⟨i, hi⟩ := hperiod.symm
    rw [← hi]
    exact cyclicallyReduced_rotate a hacyc i
  have hMred : FreeGroup.IsReduced M := by
    rw [hword] at hblockcyc
    exact hblockcyc.isReduced.right_of_append
  have hperiodinvred : FreeGroup.IsReduced (FreeGroup.invRev period) := by
    apply FreeGroup.isReduced_iff_reduce_eq.mpr
    rw [FreeGroup.reduce_invRev, hperiodcyc.isReduced.reduce_eq]
  obtain ⟨M', Q, Z, hM, hperiodinv, hred⟩ :=
    exists_reduced_mul_decomposition M (FreeGroup.invRev period) hMred hperiodinvred
  by_cases hZ : Z = []
  · rw [hM, hperiodinv]
    simpa only [hZ, List.append_nil, FreeGroup.invRev_empty, List.nil_append] using hred
  have hperiod' : period = FreeGroup.invRev Q ++ Z := by
    have h := congrArg FreeGroup.invRev hperiodinv
    simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using h
  have hnewblock : List.IsRotated (Z ++ w ++ M') C := by
    have hrot : List.IsRotated (Z ++ w ++ M') block := by
      rw [hword, hM]
      simpa only [List.append_assoc] using
        (List.isRotated_append (l := w ++ M') (l' := Z)).symm
    exact hrot.trans hblock
  have hnewperiod : List.IsRotated (Z ++ FreeGroup.invRev Q) a := by
    have hrot : List.IsRotated (Z ++ FreeGroup.invRev Q) period := by
      rw [hperiod']
      exact List.isRotated_append
    exact hrot.trans hperiod
  have hnewprefix : Z ++ w <+:
      (List.replicate (K + 1) (Z ++ FreeGroup.invRev Q)).flatten := by
    have hpre : Z ++ w <+: Z ++ (List.replicate K period).flatten :=
      (List.prefix_append_right_inj Z).mpr hw
    rw [hperiod', append_flatten_replicate_swap] at hpre
    apply hpre.trans
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)
  exfalso
  have hlong := hmax (Z ++ w ++ M') (Z ++ FreeGroup.invRev Q) (Z ++ w) M' (K + 1)
    hnewblock hnewperiod rfl hnewprefix
  simp only [List.length_append] at hlong
  exact (List.length_pos_iff.mpr hZ).not_ge (by omega)

/-- The same maximum prevents prolongation to the right, with the period
rotated to the actual endpoint of the selected prefix. -/
theorem isReduced_right_boundary_of_longest_cyclic_periodic_prefix
    {α : Type*} (C a block period w M : List (α × Bool))
    (hCcyc : FreeGroup.IsCyclicallyReduced C)
    (hacyc : FreeGroup.IsCyclicallyReduced a) (hane : a ≠ [])
    (hblock : List.IsRotated block C) (hperiod : List.IsRotated period a)
    (hword : block = w ++ M) (K : ℕ) (hw : w <+: (List.replicate K period).flatten)
    (hmax : ∀ block' period' w' M' : List (α × Bool), ∀ K' : ℕ,
      List.IsRotated block' C → List.IsRotated period' a → block' = w' ++ M' →
        w' <+: (List.replicate K' period').flatten → w'.length ≤ w.length) :
    FreeGroup.IsReduced (FreeGroup.invRev (period.rotate w.length) ++ M) := by
  classical
  have hblockcyc : FreeGroup.IsCyclicallyReduced block := by
    obtain ⟨i, hi⟩ := hblock.symm
    rw [← hi]
    exact cyclicallyReduced_rotate C hCcyc i
  have hperiodcyc : FreeGroup.IsCyclicallyReduced period := by
    obtain ⟨i, hi⟩ := hperiod.symm
    rw [← hi]
    exact cyclicallyReduced_rotate a hacyc i
  have hMred : FreeGroup.IsReduced M := by
    rw [hword] at hblockcyc
    exact hblockcyc.isReduced.right_of_append
  have hperiodne : period ≠ [] := by
    intro hz
    have h := hperiod.perm.length_eq
    rw [hz, List.length_nil] at h
    exact hane (List.length_eq_zero_iff.mp h.symm)
  have hinvred : FreeGroup.IsReduced (FreeGroup.invRev (period.rotate w.length)) := by
    apply FreeGroup.isReduced_iff_reduce_eq.mpr
    rw [FreeGroup.reduce_invRev, (cyclicallyReduced_rotate period hperiodcyc
        w.length).isReduced.reduce_eq]
  obtain ⟨P, Q, X, hperiodinv, hM, hred⟩ :=
    exists_reduced_mul_decomposition (FreeGroup.invRev (period.rotate w.length)) M hinvred hMred
  by_cases hX : X = []
  · rw [hperiodinv, hM]
    simpa only [hX, List.append_nil, FreeGroup.invRev_empty, List.nil_append] using hred
  have hXprefix : FreeGroup.invRev X <+: period.rotate w.length := by
    have h := congrArg FreeGroup.invRev hperiodinv
    simp only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at h
    exact ⟨FreeGroup.invRev P, h.symm⟩
  have hXpower : FreeGroup.invRev X <+:
      (List.replicate 1 (period.rotate w.length)).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using hXprefix
  obtain ⟨J, hnewprefix⟩ := append_prefix_rotated_power_of_prefix_power period w
    (FreeGroup.invRev X) hperiodne K 1 hw hXpower
  have hlong := hmax block period (w ++ FreeGroup.invRev X) Q J hblock hperiod
    (by rw [hword, hM, List.append_assoc]) hnewprefix
  simp only [List.length_append, FreeGroup.invRev_length] at hlong
  exfalso
  exact (List.length_pos_iff.mpr hX).not_ge (by omega)

end ART
