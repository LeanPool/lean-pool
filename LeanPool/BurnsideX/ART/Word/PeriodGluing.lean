/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.FineWilf

/-!
# Gluing overlapping periodic words

These generic list facts use mathlib's period-by-indices and modular-index
characterizations. They introduce no occurrence predicates or paper objects.
-/

@[expose] public section

namespace ART

/-- Two words with a common period glue across an overlap at least one period
long. Every pair of positions separated by p lies in one of the two words. -/
theorem hasPeriod_append_of_overlap {α : Type*} (U V W : List α) (p : ℕ)
    (hUV : List.HasPeriod (U ++ V) p) (hVW : List.HasPeriod (V ++ W) p)
    (hoverlap : p ≤ V.length) : List.HasPeriod (U ++ V ++ W) p := by
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  have hlen := hi
  simp only [List.length_append] at hlen
  by_cases hfirst : i + p < (U ++ V).length
  · have hiUV : i < (U ++ V).length := by omega
    rw [List.getElem?_append_left hiUV, List.getElem?_append_left hfirst]
    apply List.hasPeriod_iff_getElem?.mp hUV i
    omega
  · have hiU : U.length ≤ i := by
      simp only [List.length_append] at hfirst
      omega
    have hsecond : i - U.length < (V ++ W).length - p := by
      simp only [List.length_append]
      omega
    calc
      (U ++ V ++ W)[i]? = (V ++ W)[i - U.length]? := by
        rw [List.append_assoc, List.getElem?_append_right hiU]
      _ = (V ++ W)[i - U.length + p]? := List.hasPeriod_iff_getElem?.mp hVW _ hsecond
      _ = (U ++ V ++ W)[i + p]? := by
        rw [List.append_assoc, List.getElem?_append_right (by omega : U.length ≤ i + p)]
        congr 1
        omega

/-- A periodic word beginning with a nonempty full period is a prefix of
enough literal copies of that period. The explicit repetition count is a
simple uniform upper bound; no computation with a paper definition is involved. -/
theorem prefix_replicate_of_periodic_prefix {α : Type*} (a w : List α)
    (ha : a ≠ []) (haw : a <+: w) (hp : List.HasPeriod w a.length) :
    w <+: (List.replicate (w.length + 1) a).flatten := by
  let v := (List.replicate (w.length + 1) a).flatten
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  have hav : a <+: v := by
    have h := flatten_replicate_prefix a (show 1 ≤ w.length + 1 by omega)
    simpa only [v, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using h
  have hpv : List.HasPeriod v a.length := hasPeriod_flatten_replicate a _
  have hlarge : w.length + 1 ≤ v.length := by
    have h := Nat.mul_le_mul_left (w.length + 1) (show 1 ≤ a.length by omega)
    simpa only [v, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, mul_one] using h
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have himod : i % a.length < a.length := Nat.mod_lt _ hapos
  have hiv : i < v.length := by omega
  calc
    v[i]? = v[i % a.length]? := (List.HasPeriod.getElem?_mod a.length i v hpv hiv).symm
    _ = some a[i % a.length] := List.prefix_iff_getElem?.mp hav _ himod
    _ = w[i % a.length]? := (List.prefix_iff_getElem?.mp haw _ himod).symm
    _ = w[i]? := List.HasPeriod.getElem?_mod a.length i w hp hi
    _ = some w[i] := List.getElem?_eq_getElem hi

/-- Existential form of the literal periodic-prefix witness. -/
theorem exists_replicate_prefix_of_hasPeriod {α : Type*} (a w : List α)
    (ha : a ≠ []) (haw : a <+: w) (hp : List.HasPeriod w a.length) :
    ∃ K : ℕ, w <+: (List.replicate K a).flatten :=
  ⟨w.length + 1, prefix_replicate_of_periodic_prefix a w ha haw hp⟩

end ART
