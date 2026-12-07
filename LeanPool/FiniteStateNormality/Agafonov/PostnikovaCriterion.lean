/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PostnikovaContext
public import LeanPool.FiniteStateNormality.Agafonov.WeightedTransition

/-!
# Postnikova's suffix-context criterion

The equivalence is proved for arbitrary probability vectors when tested contexts
have positive product mass.  Full support recovers all nonempty contexts.  The
forward implication from all infinite context outputs requires no support premise.
-/

@[expose] public section


namespace Agafonov
open Filter Topology
noncomputable section

/-- Positive limiting frequency forces an unbounded number of occurrences. -/
theorem count_unbounded_of_frequency_pos (f : ℕ → ℕ) {p : ℝ} (hp : 0 < p)
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 p)) :
    ∀ k : ℕ, ∃ n : ℕ, k ≤ f n := by
  have ht := Filter.Tendsto.atTop_mul_pos hp
    (tendsto_natCast_atTop_atTop (R := ℝ)) hf
  have he : (fun n : ℕ => (n : ℝ) * ((f n : ℝ) / n)) =ᶠ[atTop]
      (fun n => (f n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have ht' : Tendsto (fun n => (f n : ℝ)) atTop atTop := ht.congr' he
  intro k
  obtain ⟨n, hn⟩ := (ht'.eventually (eventually_ge_atTop (k : ℝ))).exists
  exact ⟨n, by exact_mod_cast hn⟩

/-- Infinite output follows from a positive context frequency, without assuming normality. -/
theorem contextInfinite_of_frequency_pos {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) {p : ℝ} (hp : 0 < p)
    (hf : Tendsto (fun n : ℕ => (blockCount x (List.ofFn u) n : ℝ) / n)
      atTop (𝓝 p)) : ContextInfinite u x := by
  intro k
  obtain ⟨n, hn⟩ := count_unbounded_of_frequency_pos _ hp hf k
  refine ⟨n, ?_⟩
  change k ≤ ((contextSelector u (memoryWindow x m)).select (memoryWindow x m) _).length
  rw [contextSelector_length]
  exact hn

/-- Exact context-ratio formulation of simple normality of an infinite selected output. -/
theorem context_simply_iff_ratio {b m : ℕ} {α : LetterDistribution b}
    {u : Fin m → Fin b} {x y : ℕ → Fin b}
    (hI : ContextInfinite u x) (hy : ContextProduces u x y) :
    IsSimplyWeightedNormal α y ↔ ∀ a,
      Tendsto (fun n : ℕ => (blockCount x (List.ofFn u ++ [a]) n : ℝ) /
        blockCount x (List.ofFn u) n) atTop (𝓝 (α.prob a)) := by
  have h := (contextSelector u (memoryWindow x m)).simplyWeightedNormal_iff_selected_frequency
    (α := α) hI hy
  have hstart : (contextSelector u (memoryWindow x m)).start = memoryWindow x m := rfl
  rw [hstart] at h
  simpa only [contextSelector_count, contextSelector_length] using h

/-- Normal inputs have infinite output after any positive-mass context. -/
theorem IsWeightedNormal.contextInfinite {b m : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (u : Fin m → Fin b)
    (hu : 0 < α.wordMass (List.ofFn u)) : ContextInfinite u x :=
  contextInfinite_of_frequency_pos u x hu (hx (List.ofFn u))

/-- The conditional letter distribution after a positive-mass context is the given law. -/
theorem IsWeightedNormal.context_simply {b m : ℕ} {α : LetterDistribution b}
    {x y : ℕ → Fin b} (hx : IsWeightedNormal α x) (u : Fin m → Fin b)
    (hu : 0 < α.wordMass (List.ofFn u)) (hy : ContextProduces u x y) :
    IsSimplyWeightedNormal α y := by
  apply (context_simply_iff_ratio (hx.contextInfinite u hu) hy).mpr
  intro a
  have ht := (hx (List.ofFn u ++ [a])).div (hx (List.ofFn u)) (ne_of_gt hu)
  have hv : α.wordMass (List.ofFn u ++ [a]) / α.wordMass (List.ofFn u) = α.prob a := by
    rw [LetterDistribution.wordMass_append, LetterDistribution.wordMass_cons,
      LetterDistribution.wordMass_nil, mul_one]
    field_simp
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact div_div_div_cancel_right₀ hn0 _ _

/-- Testing only positive-mass nonempty contexts is sufficient even on the probability simplex
  boundary. -/
theorem weightedNormal_of_positive_contexts {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hs : IsSimplyWeightedNormal α x)
    (hc : ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b,
      0 < α.wordMass (List.ofFn u) → ContextInfinite u x →
      ∀ y : ℕ → Fin b, ContextProduces u x y → IsSimplyWeightedNormal α y) :
    IsWeightedNormal α x := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    simpa [blockCount] using (tendsto_natCast_div_add_atTop (0 : ℝ))
  | append_singleton w a ih =>
    by_cases hw : w = []
    · subst w
      simpa using hs a
    by_cases hp : α.wordMass w = 0
    · have hz : α.wordMass (w ++ [a]) = 0 := by simp [hp]
      rw [hz]
      apply squeeze_zero (g := fun n : ℕ => (blockCount x w n : ℝ) / n) (fun n => by positivity)
      · intro n
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast blockCount_extension_le x w a n
      · simpa [hp] using ih
    · have hp' : 0 < α.wordMass w := lt_of_le_of_ne (α.wordMass_nonneg w) (Ne.symm hp)
      let u : Fin w.length → Fin b := fun i => w[i]
      have hu : List.ofFn u = w := List.ofFn_getElem
      have hI : ContextInfinite u x :=
        contextInfinite_of_frequency_pos u x hp' (by simpa [hu] using ih)
      obtain ⟨y, hy⟩ := Selector.InfiniteOutput.exists_produces hI
      have hs' := hc w.length (List.length_pos_iff.mpr hw) u (by simpa [hu] using hp') hI y hy
      have hr := (context_simply_iff_ratio hI hy).mp hs' a
      rw [hu] at hr
      have ht := hr.mul ih
      have hpos : ∀ᶠ n : ℕ in atTop, 0 < blockCount x w n := by
        have he := ih.eventually (lt_mem_nhds hp')
        filter_upwards [he] with n hn
        have hc : (0 : ℝ) < blockCount x w n := (div_pos_iff.mp hn).elim And.left
          (fun h => (not_lt_of_ge (by positivity : (0 : ℝ) ≤ n) h.2).elim)
        exact_mod_cast hc
      have hmass : α.prob a * α.wordMass w = α.wordMass (w ++ [a]) := by simp [mul_comm]
      rw [hmass] at ht
      apply ht.congr'
      filter_upwards [hpos] with n hn
      have hn0 : (blockCount x w n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
      field_simp

/-- Arbitrary-support criterion with the necessary positive-context restriction. -/
theorem postnikova_positive_context_iff {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ IsSimplyWeightedNormal α x ∧
      ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b,
        0 < α.wordMass (List.ofFn u) → ContextInfinite u x →
        ∀ y : ℕ → Fin b, ContextProduces u x y → IsSimplyWeightedNormal α y := by
  constructor
  · intro hx
    exact ⟨hx.simply, fun _ _ u hu _ _ hy => hx.context_simply u hu hy⟩
  · rintro ⟨hs, hc⟩
    exact weightedNormal_of_positive_contexts hs hc

/-- The usual all-context hypothesis implies full normality without assuming full support. -/
theorem weightedNormal_of_context_collective {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hs : IsSimplyWeightedNormal α x)
    (hc : ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b, ContextInfinite u x →
      ∀ y : ℕ → Fin b, ContextProduces u x y → IsSimplyWeightedNormal α y) :
    IsWeightedNormal α x :=
  weightedNormal_of_positive_contexts hs (fun m hm u _ => hc m hm u)

/-- Postnikova's full-support suffix-context criterion, with explicit infinite-output semantics. -/
theorem postnikova_iff {b : ℕ} (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ IsSimplyWeightedNormal α x ∧
      ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b, ContextInfinite u x →
        ∀ y : ℕ → Fin b, ContextProduces u x y → IsSimplyWeightedNormal α y := by
  constructor
  · intro hx
    exact ⟨hx.simply, fun _ _ u _ _ hy => hx.context_simply u (α.wordMass_pos hα _) hy⟩
  · rintro ⟨hs, hc⟩
    exact weightedNormal_of_context_collective hs hc

end
end Agafonov
