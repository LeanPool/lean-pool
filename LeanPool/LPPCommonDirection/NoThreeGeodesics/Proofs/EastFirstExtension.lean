/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ExtendabilityMeasurability

/-!
# Finite steps of the east-first extension

Greedy finite extensions preserve extendability and agree with the selected ray. Translation
preserves this construction. This supports Lemma 6.2 of *Geodesics with a common direction in
the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Set LPPDifferentiability

namespace LPP.NoThreeGeodesics

private theorem list_ofFn_concat_one {u : Lattice} {d e : ℕ × ℕ}
    (p : Path u d)
    (q : Path (u + ((d.1 : ℤ), (d.2 : ℤ))) e)
    (he : e.1 + e.2 = 1) :
    List.ofFn (p.concat q).vertex =
      List.ofFn p.vertex ++ [q.vertex (Fin.last (e.1 + e.2))] := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_singleton,
      Prod.fst_add, Prod.snd_add]
    omega
  · intro i _hi₁ hi₂
    by_cases hi : i < d.1 + d.2 + 1
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn]
      have hleft := p.concat_vertex_left q ⟨i, hi⟩
      simpa using hleft
    · have hiEq : i = d.1 + d.2 + 1 := by
        simp only [List.length_ofFn, List.length_append, List.length_singleton] at hi₂
        omega
      subst i
      rw [List.getElem_append_right (by simp [List.length_ofFn])]
      simp only [List.getElem_singleton]
      have hright := p.concat_vertex_right q (Fin.last (e.1 + e.2))
      have hindex : (⟨d.1 + d.2 + 1, by
          simp only [Prod.fst_add, Prod.snd_add]
          omega⟩ : Fin ((d + e).1 + (d + e).2 + 1)) =
          (⟨d.1 + d.2 + (Fin.last (e.1 + e.2)).val, by
            simp only [Fin.val_last, Prod.fst_add, Prod.snd_add]
            omega⟩ : Fin ((d + e).1 + (d + e).2 + 1)) := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      simpa [hindex] using hright

private theorem isPrefix_concat_one_iff {u : Lattice} {d e : ℕ × ℕ}
    (p : Path u d)
    (q : Path (u + ((d.1 : ℤ), (d.2 : ℤ))) e)
    (he : e.1 + e.2 = 1) (π : ℕ → Lattice) :
    (∀ i : Fin ((d + e).1 + (d + e).2 + 1),
      π i.val = (p.concat q).vertex i) ↔
    (∀ k : Fin (d.1 + d.2 + 1), π k.val = p.vertex k) ∧
      π (d.1 + d.2 + 1) = q.vertex (Fin.last (e.1 + e.2)) := by
  let xs := List.ofFn p.vertex ++ [q.vertex (Fin.last (e.1 + e.2))]
  have htrace : List.ofFn (p.concat q).vertex = xs := by
    simpa only [xs] using list_ofFn_concat_one p q he
  have htotal : (d + e).1 + (d + e).2 + 1 = d.1 + d.2 + 2 := by
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hxslen : xs.length = (d + e).1 + (d + e).2 + 1 := by
    simp only [xs, List.length_append, List.length_singleton, List.length_ofFn,
      Prod.fst_add, Prod.snd_add]; omega
  have hlenp : (List.ofFn p.vertex).length = d.1 + d.2 + 1 := by simp
  have hfn : List.ofFn (fun i : Fin ((d + e).1 + (d + e).2 + 1) =>
      xs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hxslen.symm)) = xs := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hxslen.symm
    · intro i _ hi
      simp only [List.getElem_ofFn]
  have hconcat : (p.concat q).vertex = fun i : Fin ((d + e).1 + (d + e).2 + 1) =>
      xs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hxslen.symm) := by
    exact List.ofFn_injective (htrace.trans hfn.symm)
  constructor
  · intro h
    constructor
    · intro k
      let i : Fin ((d + e).1 + (d + e).2 + 1) :=
        ⟨k.val, by rw [htotal]; omega⟩
      have hi := h i
      have hi' : π k.val = xs[k.val] := by simpa only [hconcat] using hi
      rw [List.getElem_append_left (by simpa only [xs, List.length_ofFn] using k.isLt)] at hi'
      simpa only [xs, List.getElem_ofFn] using hi'
    · let i : Fin ((d + e).1 + (d + e).2 + 1) :=
        ⟨d.1 + d.2 + 1, by rw [htotal]; omega⟩
      have hi := h i
      have hi' : π (d.1 + d.2 + 1) = xs[d.1 + d.2 + 1] := by
        simpa only [hconcat] using hi
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)] at hi'
      simpa only [xs, List.length_ofFn, Nat.sub_self, List.getElem_singleton] using hi'
  · rintro ⟨hprefix, hnew⟩ i
    by_cases hi : i.val < (List.ofFn p.vertex).length
    · let k : Fin (d.1 + d.2 + 1) := ⟨i.val, by simpa only [hlenp] using hi⟩
      have hk := hprefix k
      rw [hconcat]
      change π i.val = xs[i.val]
      rw [List.getElem_append_left (by simpa only [xs, List.length_ofFn] using hi)]
      simpa only [xs, List.getElem_ofFn] using hk
    · have hiEq : i.val = (List.ofFn p.vertex).length := by
        have hiLen := i.isLt
        have hiLen' : i.val < d.1 + d.2 + 2 := by simpa only [htotal] using hiLen
        rw [hlenp] at hi
        omega
      let j : Fin ((d + e).1 + (d + e).2 + 1) :=
        ⟨d.1 + d.2 + 1, by rw [htotal]; omega⟩
      have hij : i = j := by
        apply Fin.ext
        simpa only [hlenp] using hiEq
      rw [hij, hconcat]
      change π (d.1 + d.2 + 1) = xs[d.1 + d.2 + 1]
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
      simpa only [xs, List.length_ofFn, Nat.sub_self, List.getElem_singleton] using hnew

/-- Append an east step to a finite path, Lemma 6.2. -/
def eastPathExtension {u : Lattice} {d : ℕ × ℕ}
    (p : LPPDifferentiability.Path u d) :
    LPPDifferentiability.Path u (d + (1, 0)) :=
  p.concat (horizontalFirst (u + ((d.1 : ℤ), (d.2 : ℤ))) (1, 0))

/-- Append a north step to a finite path, Lemma 6.2. -/
def northPathExtension {u : Lattice} {d : ℕ × ℕ}
    (p : LPPDifferentiability.Path u d) :
    LPPDifferentiability.Path u (d + (0, 1)) :=
  p.concat (horizontalFirst (u + ((d.1 : ℤ), (d.2 : ℤ))) (0, 1))

/-- An east extension appends its endpoint to the trace, Lemma 6.2. -/
theorem eastPathExtension_trace {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) :
    List.ofFn (eastPathExtension p).vertex =
      List.ofFn p.vertex ++ [p.vertex (Fin.last (d.1 + d.2)) + (1, 0)] := by
  let q := horizontalFirst (u + ((d.1 : ℤ), (d.2 : ℤ))) (1, 0)
  have h := list_ofFn_concat_one p q (by norm_num)
  calc
    List.ofFn (eastPathExtension p).vertex = List.ofFn p.vertex ++
        [q.vertex (Fin.last (1 + 0))] := by
      simpa [eastPathExtension, q] using h
    _ = List.ofFn p.vertex ++ [p.vertex (Fin.last (d.1 + d.2)) + (1, 0)] := by
      apply congrArg (fun x : Lattice => List.ofFn p.vertex ++ [x])
      calc
        q.vertex (Fin.last (1 + 0)) =
            (u + ((d.1 : ℤ), (d.2 : ℤ))) + (1, 0) := by
          simpa [q] using q.finish
        _ = p.vertex (Fin.last (d.1 + d.2)) + (1, 0) := by rw [← p.finish]

/-- A north extension appends its endpoint to the trace, Lemma 6.2. -/
theorem northPathExtension_trace {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) :
    List.ofFn (northPathExtension p).vertex =
      List.ofFn p.vertex ++ [p.vertex (Fin.last (d.1 + d.2)) + (0, 1)] := by
  let q := horizontalFirst (u + ((d.1 : ℤ), (d.2 : ℤ))) (0, 1)
  have h := list_ofFn_concat_one p q (by norm_num)
  calc
    List.ofFn (northPathExtension p).vertex = List.ofFn p.vertex ++
        [q.vertex (Fin.last (0 + 1))] := by
      simpa [northPathExtension, q] using h
    _ = List.ofFn p.vertex ++ [p.vertex (Fin.last (d.1 + d.2)) + (0, 1)] := by
      apply congrArg (fun x : Lattice => List.ofFn p.vertex ++ [x])
      calc
        q.vertex (Fin.last (0 + 1)) =
            (u + ((d.1 : ℤ), (d.2 : ℤ))) + (0, 1) := by
          simpa [q] using q.finish
        _ = p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by rw [← p.finish]

/-- Existence of a geodesic extending the finite path with an east step, Lemma 6.2. -/
def HasEastGeodesicExtension {u : Lattice} {d : ℕ × ℕ}
    (ω : WeightEnvironment) (p : Path u d) : Prop :=
  ∃ π : ℕ → Lattice, π ∈ 𝒢[ω,u] ∧
    (∀ k : Fin (d.1 + d.2 + 1), π k.val = p.vertex k) ∧
    π (d.1 + d.2 + 1) = p.vertex (Fin.last (d.1 + d.2)) + (1, 0)

-- The list-state predicate reduces to the path predicate when the traces agree.
private theorem listTrace_eastWitness_iff {u : Lattice} {d : ℕ × ℕ}
    (ω : WeightEnvironment) (p : Path u d) :
    (∃ π : ℕ → Lattice, π ∈ 𝒢[ω,u] ∧
      (∀ k : Fin (List.ofFn p.vertex).length,
        π k.val = (List.ofFn p.vertex)[k.val]) ∧
      π (List.ofFn p.vertex).length = p.vertex (Fin.last (d.1 + d.2)) + (1, 0)) ↔
      HasEastGeodesicExtension ω p := by
  have hlength : (List.ofFn p.vertex).length = d.1 + d.2 + 1 := by simp
  constructor
  · rintro ⟨π, hπ, htrace, hnext⟩
    have htrace' : ∀ k : Fin (d.1 + d.2 + 1), π k.val = p.vertex k := by
      intro k
      let k' : Fin (List.ofFn p.vertex).length :=
        ⟨k.val, by have hk := k.isLt; omega⟩
      have hk := htrace k'
      simpa only [List.getElem_ofFn] using hk
    refine ⟨π, hπ, htrace', ?_⟩
    simpa only [hlength] using hnext
  · rintro ⟨π, hπ, htrace, hnext⟩
    have htrace' : ∀ k : Fin (List.ofFn p.vertex).length,
        π k.val = (List.ofFn p.vertex)[k.val] := by
      intro k
      let k' : Fin (d.1 + d.2 + 1) :=
        ⟨k.val, by have hk := k.isLt; omega⟩
      have hk := htrace k'
      simpa only [List.getElem_ofFn] using hk
    refine ⟨π, hπ, htrace', ?_⟩
    simpa only [hlength] using hnext

/-- The east test is extendability of the east extension, Lemma 6.2. -/
theorem east_test_iff_extendable {u : Lattice} {d : ℕ × ℕ}
    (ω : WeightEnvironment) (p : Path u d) :
    HasEastGeodesicExtension ω p ↔
      IsExtendablePrefix ω (eastPathExtension p) := by
  change (∃ π : ℕ → Lattice, π ∈ 𝒢[ω,u] ∧
      (∀ k : Fin (d.1 + d.2 + 1), π k.val = p.vertex k) ∧
      π (d.1 + d.2 + 1) = p.vertex (Fin.last (d.1 + d.2)) + (1, 0)) ↔
      IsExtendablePrefix ω (eastPathExtension p)
  let q := horizontalFirst (u + ((d.1 : ℤ), (d.2 : ℤ))) (1, 0)
  have hqend : q.vertex (Fin.last 1) =
      p.vertex (Fin.last (d.1 + d.2)) + (1, 0) := by
    calc
      q.vertex (Fin.last 1) = (u + ((d.1 : ℤ), (d.2 : ℤ))) + (1, 0) := by
        simpa [q] using q.finish
      _ = p.vertex (Fin.last (d.1 + d.2)) + (1, 0) := by rw [← p.finish]
  constructor
  · rintro ⟨π, hπ, hprefix, hnext⟩
    refine ⟨π, hπ, ?_⟩
    change ∀ i : Fin ((d + (1, 0)).1 + (d + (1, 0)).2 + 1),
      π i.val = (eastPathExtension p).vertex i
    have hnext' : π (d.1 + d.2 + 1) = q.vertex (Fin.last 1) :=
      hnext.trans hqend.symm
    have hconcat :=
      (isPrefix_concat_one_iff p q (by norm_num) π).2 ⟨hprefix, hnext'⟩
    simpa only [eastPathExtension, q] using hconcat
  · rintro ⟨π, hπ, hprefix⟩
    change ∀ i : Fin ((d + (1, 0)).1 + (d + (1, 0)).2 + 1),
      π i.val = (eastPathExtension p).vertex i at hprefix
    have hconcat : ∀ i : Fin ((d + (1, 0)).1 + (d + (1, 0)).2 + 1),
        π i.val = (p.concat q).vertex i := by
      simpa only [eastPathExtension, q] using hprefix
    obtain ⟨hprefix', hnext'⟩ :=
      (isPrefix_concat_one_iff p q (by norm_num) π).1 hconcat
    refine ⟨π, hπ, hprefix', ?_⟩
    exact hnext'.trans hqend

-- If east is unavailable, the ray certifying the current prefix must take north.
private theorem extendable_north_of_no_east {u : Lattice} {d : ℕ × ℕ}
    (ω : WeightEnvironment) (p : Path u d)
    (hp : IsExtendablePrefix ω p) (hNoEast : ¬ HasEastGeodesicExtension ω p) :
    IsExtendablePrefix ω (northPathExtension p) := by
  obtain ⟨π, hπ, hprefix⟩ := hp
  change ∀ k : Fin (d.1 + d.2 + 1), π k.val = p.vertex k at hprefix
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  have hlast := hprefix (Fin.last (d.1 + d.2))
  have hlast' : π (d.1 + d.2) = p.vertex (Fin.last (d.1 + d.2)) := by
    simpa only [Fin.val_last] using hlast
  rcases hπ.2.1 (d.1 + d.2) with hEast | hNorth
  · exfalso
    apply hNoEast
    refine ⟨π, hπ, hprefix, ?_⟩
    calc
      π (d.1 + d.2 + 1) = π (d.1 + d.2) + (1, 0) := hEast
      _ = p.vertex (Fin.last (d.1 + d.2)) + (1, 0) := by rw [hlast']
  · let q := horizontalFirst (u + ((d.1 : ℤ), (d.2 : ℤ))) (0, 1)
    have hqend : q.vertex (Fin.last 1) =
        p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by
      calc
        q.vertex (Fin.last 1) = (u + ((d.1 : ℤ), (d.2 : ℤ))) + (0, 1) := by
          simpa [q] using q.finish
        _ = p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by rw [← p.finish]
    have hnext : π (d.1 + d.2 + 1) =
        p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by
      calc
        π (d.1 + d.2 + 1) = π (d.1 + d.2) + (0, 1) := hNorth
        _ = p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by rw [hlast']
    refine ⟨π, hπ, ?_⟩
    change ∀ i : Fin ((d + (0, 1)).1 + (d + (0, 1)).2 + 1),
      π i.val = (northPathExtension p).vertex i
    have hnext' : π (d.1 + d.2 + 1) = q.vertex (Fin.last 1) :=
      hnext.trans hqend.symm
    have hconcat :=
      (isPrefix_concat_one_iff p q (by norm_num) π).2 ⟨hprefix, hnext'⟩
    simpa only [northPathExtension, q] using hconcat

private theorem greedy_step_preserves_extendability {u : Lattice} {d : ℕ × ℕ}
    (ω : WeightEnvironment) (p : Path u d) (hp : IsExtendablePrefix ω p) :
    (HasEastGeodesicExtension ω p → IsExtendablePrefix ω (eastPathExtension p)) ∧
      (¬ HasEastGeodesicExtension ω p → IsExtendablePrefix ω (northPathExtension p)) := by
  constructor
  · exact fun he => (east_test_iff_extendable ω p).mp he
  · exact extendable_north_of_no_east ω p hp

/-- A finite path from a fixed root with its displacement, Lemma 6.2. -/
abbrev ExtensionPath (u : Lattice) :=
  Σ d : ℕ × ℕ, LPPDifferentiability.Path u d

private def pathStateOf {u : Lattice} (p : ExtensionPath u) : Lattice × List Lattice :=
  (p.2.vertex (Fin.last (p.1.1 + p.1.2)), List.ofFn p.2.vertex)

private def RecursiveStateStepsEast {u : Lattice} (ω : WeightEnvironment)
    (s : Lattice × List Lattice) : Prop :=
  ∃ π : ℕ → Lattice, π ∈ 𝒢[ω,u] ∧
    (∀ k : Fin s.2.length, π k.val = s.2[k.val]) ∧
    π s.2.length = s.1 + (1, 0)

private noncomputable def recursiveStateStep {u : Lattice} (ω : WeightEnvironment) :
    (Lattice × List Lattice) → Lattice × List Lattice := by
  classical
  exact fun s =>
    let w := s.1 + if RecursiveStateStepsEast (u := u) ω s then (1, 0) else (0, 1)
    (w, s.2 ++ [w])

/-- Append the east-first extendable step to a finite path, Lemma 6.2. -/
noncomputable def greedyPathStep {u : Lattice} (ω : WeightEnvironment)
    (p : ExtensionPath u) : ExtensionPath u := by
  classical
  exact if HasEastGeodesicExtension ω p.2 then
      ⟨p.1 + (1, 0), eastPathExtension p.2⟩
    else
      ⟨p.1 + (0, 1), northPathExtension p.2⟩

private theorem eastPathExtension_endpoint {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) :
    (eastPathExtension p).vertex
      (Fin.last ((d + (1, 0)).1 + (d + (1, 0)).2)) =
      p.vertex (Fin.last (d.1 + d.2)) + (1, 0) := by
  calc
    (eastPathExtension p).vertex
        (Fin.last ((d + (1, 0)).1 + (d + (1, 0)).2)) =
      u + (((d + (1, 0)).1 : ℤ), ((d + (1, 0)).2 : ℤ)) :=
        (eastPathExtension p).finish
    _ = (u + ((d.1 : ℤ), (d.2 : ℤ))) + (1, 0) := by
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add] <;> omega
    _ = p.vertex (Fin.last (d.1 + d.2)) + (1, 0) := by rw [← p.finish]

private theorem northPathExtension_endpoint {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) :
    (northPathExtension p).vertex
      (Fin.last ((d + (0, 1)).1 + (d + (0, 1)).2)) =
      p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by
  calc
    (northPathExtension p).vertex
        (Fin.last ((d + (0, 1)).1 + (d + (0, 1)).2)) =
      u + (((d + (0, 1)).1 : ℤ), ((d + (0, 1)).2 : ℤ)) :=
        (northPathExtension p).finish
    _ = (u + ((d.1 : ℤ), (d.2 : ℤ))) + (0, 1) := by
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add] <;> omega
    _ = p.vertex (Fin.last (d.1 + d.2)) + (0, 1) := by rw [← p.finish]

private theorem recursiveStateStep_pathStateOf {u : Lattice}
    (ω : WeightEnvironment) (p : ExtensionPath u) :
    recursiveStateStep (u := u) ω (pathStateOf p) =
      pathStateOf (greedyPathStep ω p) := by
  classical
  have htest : RecursiveStateStepsEast ω (pathStateOf p) = HasEastGeodesicExtension ω p.2 :=
    propext (listTrace_eastWitness_iff ω p.2)
  dsimp only [recursiveStateStep]
  rw [htest]
  unfold greedyPathStep
  by_cases he : HasEastGeodesicExtension ω p.2
  · simp only [he, ↓reduceIte]
    change (_, _) = ((eastPathExtension p.2).vertex (Fin.last _),
      List.ofFn (eastPathExtension p.2).vertex)
    rw [eastPathExtension_endpoint, eastPathExtension_trace]
    rfl
  · simp only [he, ↓reduceIte]
    change (_, _) = ((northPathExtension p.2).vertex (Fin.last _),
      List.ofFn (northPathExtension p.2).vertex)
    rw [northPathExtension_endpoint, northPathExtension_trace]
    rfl

private theorem recursiveStateIter_pathStateOf {u : Lattice} (ω : WeightEnvironment)
    (p : ExtensionPath u) (n : ℕ) :
    (recursiveStateStep (u := u) ω)^[n] (pathStateOf p) =
      pathStateOf ((greedyPathStep ω)^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact recursiveStateStep_pathStateOf ω ((greedyPathStep ω)^[n] p)

/-- Every finite greedy extension of an extendable path is extendable, Lemma 6.2. -/
theorem greedyPathIter_extendable {u : Lattice} (ω : WeightEnvironment)
    (p : ExtensionPath u) (hp : IsExtendablePrefix ω p.2) (n : ℕ) :
    IsExtendablePrefix ω (((greedyPathStep ω)^[n] p).2) := by
  classical
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let q := (greedyPathStep ω)^[n] p
    have hs := greedy_step_preserves_extendability ω q.2 ih
    change IsExtendablePrefix ω (greedyPathStep ω q).2
    by_cases he : HasEastGeodesicExtension ω q.2
    · have hstep : greedyPathStep ω q =
          ⟨q.1 + (1, 0), eastPathExtension q.2⟩ := by
        unfold greedyPathStep
        simp only [he, ↓reduceIte]
      rw [hstep]
      exact hs.1 he
    · have hstep : greedyPathStep ω q =
          ⟨q.1 + (0, 1), northPathExtension q.2⟩ := by
        unfold greedyPathStep
        simp only [he, ↓reduceIte]
      rw [hstep]
      exact hs.2 he

/-- After the prefix, the selector reads a finite greedy endpoint, Lemma 6.2. -/
theorem eastFirstExtension_after_prefix {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (ω : ExtendableEnvironment σ) (n : ℕ)
    (hn : ¬ n < d.1 + d.2 + 1) :
    eastFirstExtension σ ω n =
      (((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩).2).vertex
        (Fin.last (((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩).1.1 +
          ((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩).1.2)) := by
  classical
  unfold eastFirstExtension
  dsimp only
  rw [dite_eq_right hn]
  exact congrArg Prod.fst
    (recursiveStateIter_pathStateOf ω.val ⟨d, σ⟩ (n - (d.1 + d.2)))

private theorem greedyPathStep_trace {u : Lattice} (ω : WeightEnvironment)
    (p : ExtensionPath u) :
    List.ofFn (greedyPathStep ω p).2.vertex =
      List.ofFn p.2.vertex ++
        [((greedyPathStep ω p).2).vertex
          (Fin.last ((greedyPathStep ω p).1.1 + (greedyPathStep ω p).1.2))] := by
  classical
  by_cases he : HasEastGeodesicExtension ω p.2
  · have hstep : greedyPathStep ω p =
        ⟨p.1 + (1, 0), eastPathExtension p.2⟩ := by
      unfold greedyPathStep
      simp only [he, ↓reduceIte]
    rw [hstep]
    exact (eastPathExtension_trace p.2).trans (by rw [eastPathExtension_endpoint])
  · have hstep : greedyPathStep ω p =
        ⟨p.1 + (0, 1), northPathExtension p.2⟩ := by
      unfold greedyPathStep
      simp only [he, ↓reduceIte]
    rw [hstep]
    exact (northPathExtension_trace p.2).trans (by rw [northPathExtension_endpoint])

private theorem greedyPathIter_trace_prefix {u : Lattice} (ω : WeightEnvironment)
    (p : ExtensionPath u) {i j : ℕ} (hij : i ≤ j) :
    List.ofFn (((greedyPathStep ω)^[i] p).2).vertex <+:
      List.ofFn (((greedyPathStep ω)^[j] p).2).vertex := by
  induction hij with
  | refl => exact List.prefix_refl _
  | @step j hij ih =>
    rw [Function.iterate_succ_apply']
    rw [greedyPathStep_trace]
    exact ih.trans (List.prefix_append _ _)

/-- Each greedy extension adds one vertex to the finite trace, Lemma 6.2. -/
theorem greedyPathIter_trace_length {u : Lattice} (ω : WeightEnvironment)
    (p : ExtensionPath u) (n : ℕ) :
    (List.ofFn (((greedyPathStep ω)^[n] p).2).vertex).length =
      (List.ofFn p.2.vertex).length + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', greedyPathStep_trace]
    simp only [List.length_append, List.length_singleton, ih, Nat.add_succ]

/-- The selected path agrees with every finite greedy trace, Lemma 6.2. -/
theorem eastFirstExtension_trace {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (ω : ExtendableEnvironment σ) (j k : ℕ)
    (hk : k < d.1 + d.2 + 1 + j) :
    eastFirstExtension σ ω k =
      (((greedyPathStep ω.val)^[j] ⟨d, σ⟩).2).vertex ⟨k, by
        have h := greedyPathIter_trace_length ω.val (⟨d, σ⟩ : ExtensionPath u) j
        simp only [List.length_ofFn] at h
        omega⟩ := by
  classical
  let p : ExtensionPath u := ⟨d, σ⟩
  let q := (greedyPathStep ω.val)^[j] p
  have hlen (t : ℕ) :
      ((greedyPathStep ω.val)^[t] p).1.1 +
          ((greedyPathStep ω.val)^[t] p).1.2 + 1 = d.1 + d.2 + 1 + t := by
    have h := greedyPathIter_trace_length ω.val p t
    simpa only [List.length_ofFn] using h
  by_cases hbase : k < d.1 + d.2 + 1
  · have hpref := greedyPathIter_trace_prefix ω.val p (Nat.zero_le j)
    have heq := hpref.getElem (by simpa only [Function.iterate_zero_apply,
      List.length_ofFn] using hbase : k <
        (List.ofFn (((greedyPathStep ω.val)^[0] p).2).vertex).length)
    have hvertex : σ.vertex ⟨k, hbase⟩ = q.2.vertex ⟨k, by
        dsimp [q]
        have h := hlen j
        omega⟩ := by
      simpa only [Function.iterate_zero_apply, List.getElem_ofFn, p, q] using heq
    calc
      eastFirstExtension σ ω k = σ.vertex ⟨k, hbase⟩ := by
        simp only [eastFirstExtension, hbase, ↓reduceDIte]
      _ = q.2.vertex ⟨k, by dsimp [q]; have h := hlen j; omega⟩ := hvertex
  · let i := k - (d.1 + d.2)
    have hij : i ≤ j := by dsimp [i]; omega
    have hindex : k < (List.ofFn (((greedyPathStep ω.val)^[i] p).2).vertex).length := by
      rw [List.length_ofFn, hlen i]
      dsimp [i]
      omega
    have hpref := greedyPathIter_trace_prefix ω.val p hij
    have heq := hpref.getElem hindex
    have hvertex : (((greedyPathStep ω.val)^[i] p).2).vertex
        (Fin.last (((greedyPathStep ω.val)^[i] p).1.1 +
          ((greedyPathStep ω.val)^[i] p).1.2)) = q.2.vertex ⟨k, by
            dsimp [q]
            have h := hlen j
            omega⟩ := by
      have hlast : (((greedyPathStep ω.val)^[i] p).1.1 +
          ((greedyPathStep ω.val)^[i] p).1.2) = k := by
        have h := hlen i
        dsimp [i] at h ⊢
        omega
      simp only [List.getElem_ofFn] at heq
      convert heq using 1
      congr 1
      apply Fin.ext
      simp [hlast]
    exact (eastFirstExtension_after_prefix σ ω k hbase).trans hvertex

private theorem semiInfiniteGeodesic_untranslate
    (ω : WeightEnvironment) (z u : Lattice) (π : ℕ → Lattice)
    (hπ : GeodesicGeometry.IsSemiInfiniteGeodesic ω (z + u) π) :
    GeodesicGeometry.IsSemiInfiniteGeodesic
      (fun x => ω (z + x)) u (fun n => -z + π n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hπ.1]
  · intro n
    rcases hπ.2.1 n with he | hn
    · left
      calc
        -z + π (n + 1) = -z + (π n + (1, 0)) := congrArg _ he
        _ = (-z + π n) + (1, 0) := by simp [add_assoc]
    · right
      calc
        -z + π (n + 1) = -z + (π n + (0, 1)) := congrArg _ hn
        _ = (-z + π n) + (0, 1) := by simp [add_assoc]
  · intro m N hN
    obtain ⟨d, p, hd, htrace, hweight⟩ := hπ.2.2 m N hN
    let q := p.translate (-z)
    refine ⟨d, q, hd, ?_, ?_⟩
    · intro i
      change -z + p.vertex i = -z + π (m + i.val)
      exact congrArg (fun x : Lattice => -z + x) (htrace i)
    · calc
        pathWeight (fun x => ω (z + x)) q = pathWeight ω p := by
          rw [pathWeight_translate]
          simp
        _ = lastPassage ω (π m) d := hweight
        _ = lastPassage (fun x => ω (z + x)) (-z + π m) d := by
          symm
          rw [lastPassage_translate]
          simp

/-- Extendability is invariant under environment and path translation, Lemma 6.2(c). -/
theorem extendable_prefix_translate_iff {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (z : Lattice) (ω : WeightEnvironment) :
    IsExtendablePrefix ω (σ.translate z) ↔
      IsExtendablePrefix (shiftEnvironment z ω) σ := by
  constructor
  · rintro ⟨π, hπ, hprefix⟩
    refine ⟨fun n => -z + π n, semiInfiniteGeodesic_untranslate ω z u π hπ, ?_⟩
    intro k
    have hk := hprefix k
    change -z + π k.val = σ.vertex k
    calc
      -z + π k.val = -z + (z + σ.vertex k) := by
        have hk' : π k.val = z + σ.vertex k := by
          simpa only [Path.translate_vertex] using hk
        exact congrArg (fun x : Lattice => -z + x) hk'
      _ = σ.vertex k := by simp
  · rintro ⟨π, hπ, hprefix⟩
    change GeodesicGeometry.IsSemiInfiniteGeodesic (shiftEnvironment z ω) u π at hπ
    have hπ' : GeodesicGeometry.IsSemiInfiniteGeodesic
        (shiftEnvironment z ω) ((-z) + (z + u)) π := by
      simpa using hπ
    have hshift :
        GeodesicGeometry.IsSemiInfiniteGeodesic
          (fun x => shiftEnvironment z ω (-z + x)) (z + u)
          (fun n => -(-z) + π n) :=
      semiInfiniteGeodesic_untranslate (shiftEnvironment z ω) (-z) (z + u) π hπ'
    refine ⟨fun n => z + π n, ?_, ?_⟩
    · change GeodesicGeometry.IsSemiInfiniteGeodesic ω (z + u)
        (fun n => z + π n)
      simpa [shiftEnvironment] using hshift
    · intro k
      have hk := hprefix k
      change z + π k.val = (σ.translate z).vertex k
      simpa only [Path.translate_vertex] using
        congrArg (fun x : Lattice => z + x) hk

end LPP.NoThreeGeodesics
