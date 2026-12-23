/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Obstacle
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-! # Appendix: A1 -/

public section

open Filter MeasureTheory TopologicalSpace Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem capacity_iUnion_countable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {ι : Type*} [Countable ι] (E : ι → Set (Fin n → ℝ)) :
    capacity p (⋃ i, E i) ≤ ∑' i, capacity p (E i) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → Set (Fin n → ℝ) := Function.extend e E ⊥
  have hUnion : (⋃ j, F j) = ⋃ i, E i := by
    simpa only [Set.iSup_eq_iUnion] using iSup_extend_bot he E
  have hCap (j : ℕ) : capacity p (F j) = Function.extend e (capacity p ∘ E) 0 j := by
    change capacity p (Function.extend e E ⊥ j) = _
    have hEmpty : capacity p ∘ (⊥ : ℕ → Set (Fin n → ℝ)) = 0 := by
      funext j
      exact capacity_empty hp
    rw [Function.apply_extend (capacity p), hEmpty]
  calc
    capacity p (⋃ i, E i) = capacity p (⋃ j, F j) := by rw [hUnion]
    _ ≤ ∑' j, capacity p (F j) := Capacity.wholeCap_iUnion_le hp F
    _ = ∑' i, capacity p (E i) := by
      simp only [hCap, tsum_extend_zero he, Function.comp_apply]

/-- `A1`: whole-space Sobolev capacity, precise representatives
(with the ball-average limit of Lemma `lem:qc`), and quasi-everywhere uniqueness. -/
theorem A1 {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    -- (A1)
    (Monotone (capacity (n := n) p) ∧
      (∀ (ι : Type*) [Countable ι] (E : ι → Set (Fin n → ℝ)),
        capacity p (⋃ i, E i) ≤ ∑' i, capacity p (E i)) ∧
      ∀ E : Set (Fin n → ℝ),
        capacity p E = ⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : E ⊆ G), capacity p G) ∧
    -- (A2)
    ((∀ w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
        ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w f ∧
          QuasiEverywhereOn p Set.univ (fun x => Tendsto
            (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - f x|)
            (𝓝[>] 0) (𝓝 0))) ∧
      ∀ (w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
        (u : ℕ → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p),
        Tendsto u atTop (𝓝 w) →
        ∀ (f : (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → ℝ),
          IsQuasiContinuousRep p w f → (∀ j, IsQuasiContinuousRep p (u j) (a j)) →
          ∃ k : ℕ → ℕ, StrictMono k ∧
            QuasiEverywhereOn p Set.univ
              (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x)))) ∧
    -- (A3)
    ((∀ (G : Opens (Fin n → ℝ)) (f g : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (G : Set (Fin n → ℝ)) f →
        IsQuasiContinuousOn p (G : Set (Fin n → ℝ)) g →
        f =ᵐ[volume.restrict (G : Set (Fin n → ℝ))] g →
        QuasiEverywhereOn p (G : Set (Fin n → ℝ)) (fun x => f x = g x)) ∧
      ∀ (w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p) (g f : (Fin n → ℝ) → ℝ),
        Continuous g → g =ᵐ[volume] w.value → IsQuasiContinuousRep p w f →
        QuasiEverywhereOn p Set.univ (fun x => g x = f x)) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp' : 1 < p := by linarith
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith) hpn)
  refine ⟨⟨Capacity.wholeCap_mono hp', ?_, Capacity.wholeCap_eq_iInf_open hp'⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ι _ E
    exact capacity_iUnion_countable hp' E
  · intro w
    obtain ⟨f, -, hf, hprecise⟩ := Capacity.exists_preciseRep hn hp' w
    exact ⟨f, hf, hprecise⟩
  · intro w u hu f a hf ha
    exact Capacity.exists_subseq_qe_tendsto hn hp' hu hf ha
  · intro G f g hf hg heq
    exact Capacity.qe_eq_of_ae_eq hp' G hf hg heq
  · intro w g f hg hgw hf
    have hgrep : IsQuasiContinuousRep p w g := Capacity.PR5_rep_of_continuous hg hgw
    have heq : g =ᵐ[volume] f := hgw.trans hf.2.symm
    exact Capacity.qe_eq_of_ae_eq hp' ⊤ hgrep.1 hf.1 (by simpa using heq)

end PLaplace.Paper

end
