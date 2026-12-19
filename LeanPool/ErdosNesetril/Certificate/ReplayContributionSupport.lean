/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayResidualCoverage
public import LeanPool.ErdosNesetril.Certificate.ReplayDegree
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness

/-! Each exact contribution uses canonical pattern keys. The degree and
square multipliers do not introduce keys outside the construction. -/

@[expose] public section

namespace EN.Certificate

theorem ReplayCanonicalSupport.of_nonzero_rows (rows : ReplayTerms)
    (h : ∀ x ∈ rows, x.2 ≠ 0 → ∃ K : Pattern, serialize K = x.1) :
    ReplayCanonicalSupport rows := by
  intro k hk
  by_contra hn
  apply hk
  unfold sparseCoefficient
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  split <;> rename_i he
  · by_contra nz
    exact hn (he ▸ h a ha nz)
  · rfl

theorem ReplayCanonicalSupport.flatMap {A : Type*} (xs : List A) (f : A → ReplayTerms)
    (h : ∀ x ∈ xs, ReplayCanonicalSupport (f x)) : ReplayCanonicalSupport (xs.flatMap f) := by
  induction xs with
  | nil => exact ReplayCanonicalSupport.of_rows [] (by simp)
  | cons x xs ih =>
    exact (h x (List.mem_cons_self ..)).append (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- The support of a degree identity consists only of genuine keys. -/
theorem replayDegreeOK_canonical (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (row : WeightedRow) (hr : replayDegreeOK K h i row = true) :
    ReplayCanonicalSupport (degreeReplayTerms row).2 := by
  simp only [replayDegreeOK, replayDegreeRecipe_eq, Option.any_some] at hr
  apply ReplayCanonicalSupport.of_eq _ (replayEqualRows_sound _ _ hr)
  apply ReplayCanonicalSupport.of_rows
  intro p hp
  simp only [List.map_map, Function.comp_def, List.mem_map] at hp
  obtain ⟨⟨L, q⟩, _, rfl⟩ := hp
  exact ⟨L, rfl⟩

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj] {status : Fin r → Bool}

/-- Every key in a successful gluing comes from a certified reduced label. -/
theorem replayGluing_canonical (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y))
    (keys : List PatternKey) (h : replayGluing F G = some keys) :
    ∀ k ∈ keys, ∃ K : Pattern, serialize K = k := by
  unfold replayGluing at h
  cases hr : gluingRecipeWithNumbering F G (activeNumbering _) (activeNumbering _)
    (activeNumbering _) with
  | none => simp [hr] at h
  | some labels =>
    rw [hr] at h
    change some (labels.map (fun p => (replaySerialize p.2).getD ⟨0, 0, 0, 0, #[]⟩)) = some keys
      at h
    simp only [replaySerialize_eq, Option.getD_some, Option.some.injEq] at h
    intro k hk
    rw [← h] at hk
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hk
    exact ⟨p.2.pattern, rfl⟩

end RootedFlag

/-- The reflected part of a gluing matrix has the same canonical support
as the upper triangle used to check it. -/
theorem replayBlockTerms_canonical_upper (block : CertificateBlock) (root : TypeKey)
    (flags : (i : Fin block.flags.size) →
      RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize))
    (q : Fin block.flags.size → Fin block.flags.size → ℚ)
    (keys : Fin block.flags.size → Fin block.flags.size → List PatternKey)
    (hq : ∀ i j, q i j = replaySquareCoefficient block i.val j.val)
    (hkeys : ∀ i j, i ≤ j → q i j ≠ 0 → (flags i).replayGluing (flags j) = some (keys i j)) :
    ReplayCanonicalSupport (replayBlockTerms q (reflectUpperKeys keys)) := by
  apply ReplayCanonicalSupport.of_nonzero_rows
  intro a ha hn
  unfold replayBlockTerms at ha
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  by_cases h : i ≤ j
  · rw [reflectUpperKeys, ite_eq_left h] at hk
    exact RootedFlag.replayGluing_canonical _ _ _ (hkeys i j h hn) _ hk
  · rw [reflectUpperKeys, ite_eq_right h] at hk
    have hc : q j i = q i j := by rw [hq, hq, replaySquareCoefficient_comm]
    exact RootedFlag.replayGluing_canonical _ _ _ (hkeys j i (le_of_not_ge h) (hc ▸ hn)) _ hk

private theorem replayWitnessKeys_mem (targets : Array PatternKey)
    (inputs : List (Fin 6 × ReplayLabel)) (witnesses : List (ℕ × ReplayPermutation))
    (keys : List PatternKey) (h : replayGluingWithWitnesses targets inputs witnesses = some keys) :
    keys ⊆ targets.toList := by
  induction inputs generalizing witnesses keys with
  | nil => cases witnesses <;> simp_all [replayGluingWithWitnesses]
  | cons input inputs ih =>
    obtain ⟨n, raw⟩ := input
    cases witnesses with
    | nil => simp [replayGluingWithWitnesses] at h
    | cons w ws =>
      obtain ⟨i, p⟩ := w
      unfold replayGluingWithWitnesses at h
      cases he : targets[i]? with
      | none => simp [he] at h
      | some key =>
        by_cases hm : replayRelabelMatches n raw key p = true
        · cases ht : replayGluingWithWitnesses targets inputs ws with
          | none => simp [he, hm, ht] at h
          | some tail =>
            have hkeys : key :: tail = keys := by simpa [he, hm, ht] using h
            rw [← hkeys]
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hk
            · obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp he
              simp
            · exact ih _ _ ht hk
        · simp [he, hm] at h

/-- Objective witnesses cite only the already verified target keys. -/
theorem replayObjectiveWithWitnesses_canonical (targets : Array PatternKey)
    (htargets : ∀ k ∈ targets.toList, ∃ K : Pattern, serialize K = k)
    (inputs : List ObjectiveInput) (witnesses : List (ℕ × ReplayPermutation))
    (rows : ReplayTerms) (h : replayObjectiveWithWitnesses targets inputs witnesses = some rows) :
    ReplayCanonicalSupport rows := by
  unfold replayObjectiveWithWitnesses at h
  cases he : replayGluingWithWitnesses targets (inputs.map Prod.fst) witnesses with
  | none => simp [he] at h
  | some keys =>
    have e : keys.zip (inputs.map Prod.snd) = rows := by simpa [he] using h
    subst rows
    apply ReplayCanonicalSupport.of_rows
    intro k hk
    obtain ⟨⟨p, q⟩, hp, rfl⟩ := List.mem_map.mp hk
    exact htargets p (replayWitnessKeys_mem _ _ _ _ he (List.of_mem_zip hp).1)

end EN.Certificate
