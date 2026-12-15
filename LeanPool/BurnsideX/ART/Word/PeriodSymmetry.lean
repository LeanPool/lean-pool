/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodGluing

/-! # Reversing and comparing words with a fixed period -/

@[expose] public section

namespace ART

/-- Mapping the letters of a word preserves each period. -/
theorem hasPeriod_map {α β : Type*} (f : α → β) (w : List α) (p : ℕ)
    (hper : List.HasPeriod w p) : List.HasPeriod (w.map f) p := by
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  rw [List.length_map] at hi
  simpa only [List.getElem?_map] using
    congrArg (Option.map f) (List.hasPeriod_iff_getElem?.mp hper i hi)

/-- Reversing a finite word preserves each of its periods. -/
theorem hasPeriod_reverse {α : Type*} (w : List α) (p : ℕ)
    (hper : List.HasPeriod w p) : List.HasPeriod w.reverse p := by
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  rw [List.length_reverse] at hi
  have h := List.hasPeriod_iff_getElem?.mp hper (w.length - 1 - (i + p)) (by omega)
  rw [show w.length - 1 - (i + p) + p = w.length - 1 - i by omega] at h
  calc
    w.reverse[i]? = w[w.length - 1 - i]? := List.getElem?_reverse (by omega)
    _ = w[w.length - 1 - (i + p)]? := h.symm
    _ = w.reverse[i + p]? := (List.getElem?_reverse (by omega)).symm

/-- Inverse reversal preserves periods of signed-letter words. -/
theorem hasPeriod_invRev {α : Type*} (w : List (α × Bool)) (p : ℕ)
    (hper : List.HasPeriod w p) : List.HasPeriod (FreeGroup.invRev w) p := by
  exact hasPeriod_reverse _ p (hasPeriod_map (fun x : α × Bool => (x.1, !x.2)) w p hper)

/-- Two words of the same period with the same initial full period agree
throughout their common length. -/
theorem isPrefix_of_hasPeriod_common_prefix {α : Type*} (c w v : List α)
    (hc : c ≠ []) (hcw : c <+: w) (hcv : c <+: v)
    (hw : List.HasPeriod w c.length) (hv : List.HasPeriod v c.length)
    (hlen : w.length ≤ v.length) : w <+: v := by
  have hwp := (prefix_replicate_of_periodic_prefix c w hc hcw hw).trans
    (flatten_replicate_prefix c (show w.length + 1 ≤ w.length + v.length + 2 by omega))
  have hvp := (prefix_replicate_of_periodic_prefix c v hc hcv hv).trans
    (flatten_replicate_prefix c (show v.length + 1 ≤ w.length + v.length + 2 by omega))
  exact List.prefix_of_prefix_length_le hwp hvp hlen

/-- Periodic words sharing a final full period agree to the left through
their common length. The shorter left context is a literal suffix of the longer. -/
theorem isSuffix_of_hasPeriod_common_suffix {α : Type*} (X Y V : List α) (p : ℕ)
    (hp : 0 < p) (hV : p ≤ V.length)
    (hX : List.HasPeriod (X ++ V) p) (hY : List.HasPeriod (Y ++ V) p)
    (hXY : X.length ≤ Y.length) : X <:+ Y := by
  let c := V.reverse.take p
  have hclen : c.length = p := by
    simp only [c, List.length_take, List.length_reverse, min_eq_left hV]
  have hc : c ≠ [] := by
    intro hzero
    rw [hzero, List.length_nil] at hclen
    omega
  have hcX : c <+: (X ++ V).reverse := by
    rw [List.reverse_append]
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  have hcY : c <+: (Y ++ V).reverse := by
    rw [List.reverse_append]
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  have hpre := isPrefix_of_hasPeriod_common_prefix c (X ++ V).reverse (Y ++ V).reverse
    hc hcX hcY (by simpa only [hclen] using hasPeriod_reverse (X ++ V) p hX)
      (by simpa only [hclen] using hasPeriod_reverse (Y ++ V) p hY)
      (by simp only [List.length_reverse, List.length_append]; omega)
  obtain ⟨T, hT⟩ := hpre
  refine ⟨T.reverse, ?_⟩
  apply List.append_cancel_right (bs := V)
  simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using
    congrArg List.reverse hT

end ART
