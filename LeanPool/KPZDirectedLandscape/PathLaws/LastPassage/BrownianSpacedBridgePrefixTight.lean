/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedDoobCompactLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgePrefixTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianSpacedBridgePrefixWeight
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Tightness of spaced bridge prefixes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace PathLaws.DL

/-- Compact spaced Doob path laws are tight along every positive spacing sequence
converging to zero, by `tendsto_spaced_doob_compact` and the zero entrance law
`existsUnique_brownianChamberEntranceZeroPathLaw` (DOV SS:brownian). -/
theorem isTightMeasureSet_spaced_doob_sequence {n : ℕ} (s : ℝ≥0) (hs : 0 < s)
    (ε : ℕ → {ε : ℝ // 0 < ε})
    (hε : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun j => brownianChamberDoobPathLaw s
      ⟨fun i : Fin n => (ε j : ℝ) * (i : ℝ), strictMono_spaced_start (ε j).property⟩) := by
  -- Use the actual continuous zero entrance to identify the weak limit.
  obtain ⟨R, hR, -⟩ := existsUnique_brownianChamberEntranceZeroPathLaw n
  let P : ℕ → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) := fun j =>
    ⟨brownianChamberDoobPathLaw s
      ⟨fun i : Fin n => (ε j : ℝ) * (i : ℝ), strictMono_spaced_start (ε j).property⟩,
      ⟨brownianChamberDoobPathLaw_mass s _⟩⟩
  have hε' : Tendsto ε atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    exact tendsto_nhdsWithin_iff.mpr ⟨hε, Eventually.of_forall (fun j => (ε j).property)⟩
  have hP : Tendsto P atTop (𝓝 (R.map (brownianChamberGlobalRestrict s))) :=
    (tendsto_spaced_doob_compact s hs R hR.1 hR.2).comp hε'
  -- A convergent sequence has compact closure; Prokhorov gives tightness.
  have hc : IsCompact (closure (Set.range P)) :=
    hP.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (by intro x hx; exact Or.inr hx) hP.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  convert ht using 1
  ext μ
  simp only [Set.mem_range, Set.mem_ofPred_eq, P]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩


private theorem tight_of_eventual_domination {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : ℕ → Measure E) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (hν : IsTightMeasureSet (Set.range ν)) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (N : ℕ) (hdom : ∀ j ≥ N, μ j ≤ C • ν j) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  -- The eventual family uses the same compact sets with a scaled error budget.
  have ht : IsTightMeasureSet (μ '' Set.Ici N) := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro δ hδ
    obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν
      (δ / (C + 1)) (ENNReal.div_pos hδ.ne' (ENNReal.add_ne_top.mpr ⟨hC, by simp⟩))
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    calc
      μ j Kᶜ ≤ (C • ν j) Kᶜ := hdom j hj Kᶜ
      _ = C * ν j Kᶜ := by simp only [smul_apply, smul_eq_mul]
      _ ≤ (C + 1) * (δ / (C + 1)) :=
        mul_le_mul' (le_add_right le_rfl) (hKν _ ⟨j, rfl⟩)
      _ ≤ δ := by exact ENNReal.mul_div_le
  -- A finite initial image is tight by adjoining one finite law at a time.
  have hf : ∀ F : Finset ℕ, IsTightMeasureSet (μ '' (F : Set ℕ)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simpa only [Finset.coe_empty, Set.image_empty] using
        (ht.subset (show (∅ : Set (Measure E)) ⊆ μ '' Set.Ici N from Set.empty_subset _))
    | @insert j F hj ih =>
      let := hμ j
      simpa only [Finset.coe_insert, Set.image_insert_eq, Set.singleton_union] using
        (isTightMeasureSet_singleton.union ih)
  apply (hf (Finset.range N)).union ht |>.subset
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < N
  · exact Or.inl ⟨j, Finset.mem_range.mpr hj, rfl⟩
  · exact Or.inr ⟨j, Nat.le_of_not_gt hj, rfl⟩

/-- The actual equal-endpoint spaced ordered Brownian bridge prefixes are tight
along every positive spacing sequence converging to zero, using
`orderedBrownianBridgeKernel_prefix_doob_density`,
`exists_uniform_spaced_bridge_prefix_weight`, and
`isTightMeasureSet_spaced_doob_sequence` (DOV SS:brownian). -/
theorem isTightMeasureSet_spaced_ordered_bridge_prefix {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (ε : ℕ → {ε : ℝ // 0 < ε})
    (hε : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun j =>
      (orderedBrownianBridgeKernel T hT (fun i : Fin n => (ε j : ℝ) * (i : ℝ))
        ⟨fun i : Fin n => (ε j : ℝ) * (i : ℝ), strictMono_spaced_start (ε j).property⟩).map
          (fun X i => prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) (X i))) := by
  classical
  let s : ℝ≥0 := T / 2
  have hTN : 0 < T := by exact_mod_cast hT
  have hs : 0 < s := by dsimp [s]; positivity
  have hsT : s < T := by dsimp [s]; exact half_lt_self hTN
  let x : ℕ → BrownianChamber n := fun j =>
    ⟨fun i : Fin n => (ε j : ℝ) * (i : ℝ), strictMono_spaced_start (ε j).property⟩
  let P := fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
    fun i => prefixPath hsT.le (X i)
  let μ := fun j => (orderedBrownianBridgeKernel T hT (x j).val (x j)).map P
  let ν := fun j => brownianChamberDoobPathLaw s (x j)
  have hμ : ∀ j, IsProbabilityMeasure (μ j) := by
    intro j
    let := (orderedBrownianBridgeKernel_isMarkov T hT (x j).val (x j).property).isProbabilityMeasure
        (x j)
    exact inferInstance
  have hν : IsTightMeasureSet (Set.range ν) :=
    isTightMeasureSet_spaced_doob_sequence s hs ε hε
  -- Pull the uniform ratio estimate back along the positive spacing sequence.
  obtain ⟨B, _, hbound⟩ := exists_uniform_spaced_bridge_prefix_weight (n := n) hTN
  have hε' : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε, Eventually.of_forall fun j => (ε j).property⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hε' hbound)
  have hdom : ∀ j ≥ N, μ j ≤ ENNReal.ofReal (B + 1) • ν j := by
    intro j hj
    -- The Doob law is absolutely continuous with respect to killed paths,
    -- so its terminal point lies in the strict chamber almost surely.
    have hae : ∀ᵐ p ∂ν j, StrictMono (brownianChamberEndpoint s p) := by
      apply (withDensity_absolutelyContinuous _ _).ae_le
      exact brownianChamber_killed_prefix_endpoint_ae s (x j).val
    rw [show μ j = (ν j).withDensity (fun p => ENNReal.ofReal
      ((Matrix.det (fun i k => gaussianPDFReal
        (p i ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) ((x j).val k)) /
        Matrix.det (fun i k => gaussianPDFReal ((x j).val i) T ((x j).val k))) *
        ((Matrix.vandermonde (x j).val).det /
          (Matrix.vandermonde (brownianChamberEndpoint s p)).det))) from
      orderedBrownianBridgeKernel_prefix_doob_density T s hT hsT (x j) (x j)]
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [hae] with p hp
    apply ENNReal.ofReal_le_ofReal
    have hb := hN j hj s (by simp only [s, NNReal.coe_div, NNReal.coe_ofNat]; exact le_rfl)
      (brownianChamberEndpoint s p) hp
    dsimp [x] at hb ⊢
    dsimp [brownianChamberEndpoint] at hb ⊢
    rw [show ∀ a b c d : ℝ, (a / b) * (c / d) = a / b * c / d by
      intro a b c d; ring]
    exact hb.trans (le_add_of_nonneg_right (by norm_num))
  -- Domination transfers tightness for the tail; finite initial laws are tight.
  exact tight_of_eventual_domination μ ν hμ hν _ ENNReal.ofReal_ne_top N hdom

end PathLaws.DL
