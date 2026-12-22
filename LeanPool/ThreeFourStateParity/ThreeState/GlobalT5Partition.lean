/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.GlobalT5Relabel

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateSpectralBranch

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalFloor

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPositiveExitBranch

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Regular

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Conclusion

/-! # Exhaustion of the actual three-state rate sequences -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace C153.GlobalT5
open C153.FiniteSampleCH C153.ThreeStateC1 C153.BoundedPhysical C153.FastPairC6
open C153.BoundedPositiveExit C153.MovingC3

/-- An admissible candidate countersequence for Eq. (19), with the two
printed exact endpoint errors bounded on the entire circle. -/
structure Countersequence (r : ℝ) where
  /-- The sequence of physically prepared three-state models. -/
  models : ℕ → PhysicalThree
  /-- The common cap on the second and third errors for each model in the sequence. -/
  tolerance : ℕ → ℝ
  tolerance_zero : Tendsto tolerance atTop (𝓝 0)
  parity : ∀ k, ((models k).endpoint (-1) 1).re ≤ -r
  defect : ∀ k z, ‖z‖ = 1 → sampleDefect (models k) z ≤ tolerance k

/-- Transmit the same physical bounds along a tail-preserving reindexing. -/
def Countersequence.reindex {r : ℝ} (s : Countersequence r) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) : Countersequence r where
  models := s.models ∘ f
  tolerance := s.tolerance ∘ f
  tolerance_zero := s.tolerance_zero.comp hf
  parity := fun k => s.parity (f k)
  defect := fun k z hz => s.defect (f k) z hz

/-- Sort each model by parity diagonal magnitude without changing samples. -/
def Countersequence.sorted {r : ℝ} (s : Countersequence r) : Countersequence r where
  models := sortedModel ∘ s.models
  tolerance := s.tolerance
  tolerance_zero := s.tolerance_zero
  parity := fun k => by
    simpa only [Function.comp_apply, sortedModel_endpoint] using s.parity k
  defect := fun k z hz => by
    simpa only [sampleDefect, Function.comp_apply, sortedModel_endpoint] using s.defect k z hz

theorem bounded_or_diverging_reindex (u : ℕ → ℝ) :
    (∃ B : ℝ, ∀ᶠ k in atTop, u k ≤ B) ∨
      ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (u ∘ f) atTop atTop := by
  by_cases hB : ∃ B : ℝ, ∀ᶠ k in atTop, u k ≤ B
  · exact Or.inl hB
  · have h (N : ℕ) : ∃ k, N ≤ k ∧ (N:ℝ) ≤ u k := by
      by_contra hN
      apply hB
      refine ⟨(N:ℝ), ?_⟩
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (lt_of_not_ge (fun hq => hN ⟨k,hk,hq⟩)).le
    choose f h₁ h₂ using h
    exact Or.inr ⟨f, tendsto_atTop_mono h₁ tendsto_id,
      tendsto_atTop_mono h₂ tendsto_natCast_atTop_atTop⟩

/-- A fixed choice of K, depending only on r, supplies the exact signed
minor fields from the actual negative parity constraint and defect.
The checked sector constant 7 is sufficient for this qualitative floor. -/
theorem eventual_original_pair {r : ℝ} (s : Countersequence r) (hr : 0 < r)
    (h12 : ∀ k, d₂ (s.models k) ≤ d₁ (s.models k))
    (h23 : ∀ k, d₃ (s.models k) ≤ d₂ (s.models k))
    (hd₂ : Tendsto (fun k => d₂ (s.models k)) atTop atTop) :
    ∀ᶠ k in atTop, PairHypotheses (s.models k) (max 0 (75*(-Real.log (r/2)))) := by
  have hsmall : ∀ᶠ k in atTop, s.tolerance k < (r/2)^3 / 4 :=
    (tendsto_order.1 s.tolerance_zero).2 _ (by positivity)
  have hpos : ∀ᶠ k in atTop, 0 < d₂ (s.models k) :=
    (tendsto_atTop.1 hd₂ 1).mono fun _ hk => (by norm_num : (0:ℝ) < 1).trans_le hk
  filter_upwards [hsmall,hpos] with k hk h₂
  have hdef : parityDefect (s.models k) ≤ s.tolerance k :=
    s.defect k (-1) (by norm_num)
  have hε : 4 * parityDefect (s.models k) < (r/2)^3 := by linarith
  obtain ⟨a, β, v, ha, hv, _, haMax, hsector, hpair, _⟩ :=
    physical_small_defect_pair (s.models k) hr (s.parity k) hε
  have hminor := principal_minors_bounded_of_pair (s.models k) hpair ha.le hv hsector
    (h12 k) ((h23 k).trans (h12 k))
  have hmK : 75 * a ≤ max 0 (75 * (-Real.log (r/2))) := by
    have h' : 75*a ≤ 75*(-Real.log (r/2)) := by linarith
    exact h'.trans (le_max_right _ _)
  have hd : 0 ≤ d₁ (s.models k) := (h₂.le.trans (h12 k))
  refine ⟨le_max_left _ _, h12 k, h23 k, h₂, ?_, ?_⟩
  · exact hminor.1.trans (mul_le_mul_of_nonneg_right hmK hd)
  · exact hminor.2.1.trans (mul_le_mul_of_nonneg_right hmK hd)

theorem unbounded_sorted_second_impossible {r : ℝ} (s : Countersequence r) (hr : 0 < r)
    (h12 : ∀ k, d₂ (s.models k) ≤ d₁ (s.models k))
    (h23 : ∀ k, d₃ (s.models k) ≤ d₂ (s.models k))
    (h₂ : Tendsto (fun k => d₂ (s.models k)) atTop atTop) : False := by
  let K := max 0 (75*(-Real.log (r/2)))
  have hpair : ∀ᶠ k in atTop, PairHypotheses (s.models k) K :=
    eventual_original_pair s hr h12 h23 h₂
  rcases bounded_or_diverging_reindex (fun k => harmonicMass (s.models k)) with
    ⟨H,hH⟩ | ⟨f,hf,hLarge⟩
  · exact unbounded_d2_bounded_h_regular_impossible s.models K (max 0 H) hpair
      (le_max_left _ _) h₂ (hH.mono fun _ hk => hk.trans (le_max_right _ _))
      s.tolerance s.tolerance_zero r hr s.parity s.defect
  · let t := s.reindex f hf
    exact diverging_h_moving_impossible t.models K (hf.eventually hpair) (h₂.comp hf)
      hLarge t.tolerance t.tolerance_zero r hr t.parity t.defect

theorem unbounded_sorted_first_impossible {r : ℝ} (s : Countersequence r) (hr : 0 < r)
    (h12 : ∀ k, d₂ (s.models k) ≤ d₁ (s.models k))
    (h23 : ∀ k, d₃ (s.models k) ≤ d₂ (s.models k))
    (h₁ : Tendsto (fun k => d₁ (s.models k)) atTop atTop) : False := by
  rcases bounded_or_diverging_reindex (fun k => d₂ (s.models k)) with
    ⟨B,hB⟩ | ⟨f,hf,h₂⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.1 hB
    let f : ℕ → ℕ := fun k => k+N
    have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat N
    let t := s.reindex f hf
    have hcap (k : ℕ) : d₂ (t.models k) ≤ B := hN (k+N) (by omega)
    exact unbounded_d1_bounded_d2_impossible B t.models hcap (fun k => h23 (f k))
      (h₁.comp hf) t.tolerance t.tolerance_zero r hr t.parity t.defect
  · exact unbounded_sorted_second_impossible (s.reindex f hf) hr
      (fun k => h12 (f k)) (fun k => h23 (f k)) h₂

/-- All actual sorted C.1 rate sequences are exhausted. No convergence
of the original preparations or regularity of a limiting chart is
assumed at the statement. -/
theorem sorted_countersequence_impossible {r : ℝ} (s : Countersequence r) (hr : 0 < r)
    (h12 : ∀ k, d₂ (s.models k) ≤ d₁ (s.models k))
    (h23 : ∀ k, d₃ (s.models k) ≤ d₂ (s.models k)) : False := by
  rcases bounded_or_diverging_reindex (fun k => d₁ (s.models k)) with
    ⟨B,hB⟩ | ⟨f,hf,h₁⟩
  · obtain ⟨ε,hε,hfloor⟩ := boundedS_sample_floor (3*B) r hr
    have hsmall : ∀ᶠ k in atTop, s.tolerance k < ε :=
      (tendsto_order.1 s.tolerance_zero).2 ε hε
    obtain ⟨k,hkB,hkε⟩ := (hB.and hsmall).exists
    have hS : diagonalTotal (s.models k) ≤ 3*B := by
      change d₁ (s.models k) + d₂ (s.models k) + d₃ (s.models k) ≤ 3*B
      linarith [h12 k,h23 k]
    obtain ⟨z,hz,he⟩ := hfloor (s.models k) hS (s.parity k)
    exact not_lt_of_ge he ((s.defect k z hz).trans_lt hkε)
  · exact unbounded_sorted_first_impossible (s.reindex f hf) hr
      (fun k => h12 (f k)) (fun k => h23 (f k)) h₁

theorem original_countersequence_impossible {r : ℝ} (s : Countersequence r) (hr : 0 < r) :
    False := by
  apply sorted_countersequence_impossible s.sorted hr
  · exact fun _ => sortedModel_diagonalRate (by decide : (0:Fin 3) ≤ 1)
  · exact fun _ => sortedModel_diagonalRate (by decide : (1:Fin 3) ≤ 2)

/-- Uniform positive witness at the exact printed negative-parity margin
for every three-state physical model, without any bound on any rate. -/
theorem physical_three_positive_witness_floor (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : PhysicalThree, (m.endpoint (-1) 1).re ≤ -r →
      ∃ z : ℂ, ‖z‖ = 1 ∧ c ≤ sampleDefect m z := by
  classical
  by_contra hfloor
  have bad (d : ℝ) (hd : 0 < d) :
      ∃ m : PhysicalThree, (m.endpoint (-1) 1).re ≤ -r ∧
        ∀ z : ℂ, ‖z‖ = 1 → sampleDefect m z < d := by
    by_contra hn
    apply hfloor
    refine ⟨d,hd, fun m hm => ?_⟩
    by_contra hnone
    apply hn
    exact ⟨m,hm,fun z hz => lt_of_not_ge (fun hl => hnone ⟨z,hz,hl⟩)⟩
  let e : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have epos (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  choose m hm hd using (fun k => bad (e k) (epos k))
  exact original_countersequence_impossible
    ⟨m,e,tendsto_one_div_add_atTop_nhds_zero_nat,hm,fun k z hz => (hd k z hz).le⟩ hr

end C153.GlobalT5
