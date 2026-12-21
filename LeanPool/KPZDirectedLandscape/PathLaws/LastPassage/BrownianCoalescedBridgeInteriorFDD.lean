/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeFiniteLaw
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Interior finite evaluations of coalesced Brownian bridges -/

@[expose] public section

namespace PathLaws.DL
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- The increasing enumeration of the distinct observation times recovers every
requested time, including repetitions, by `Finset.orderIsoOfFin` (DOV SS:brownian). -/
theorem finite_observation_time_enumeration {α : Type*} (s : Finset ℝ≥0)
    (t : α → ℝ≥0) (ht : ∀ a, t a ∈ s) :
    ∃ (u : Fin s.card → ℝ≥0) (j : α → Fin s.card),
      StrictMono u ∧ (∀ i, u i ∈ s) ∧ ∀ a, u (j a) = t a := by
  -- Enumerate the finite set in its inherited linear order.
  let e := s.orderIsoOfFin rfl
  refine ⟨fun i => (e i : ℝ≥0), fun a => e.symm ⟨t a, ht a⟩, ?_, ?_, ?_⟩
  · exact e.strictMono
  · intro i
    exact (e i).property
  · intro a
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t a, ht a⟩)


-- Portmanteau turns a vanishing uniform bound on event differences into weak convergence.
private theorem probability_tendsto_of_event_bound {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    {L : Filter ι} [L.IsCountablyGenerated] [L.NeBot] {μ : ProbabilityMeasure Ω}
    {μs : ι → ProbabilityMeasure Ω} {d : ι → ℝ}
    (hd : Tendsto d L (𝓝 0))
    (hbound : ∀ᶠ i in L, ∀ E : Set Ω, MeasurableSet E →
      |(((μs i : ProbabilityMeasure Ω) : Measure Ω) E).toReal -
        (((μ : ProbabilityMeasure Ω) : Measure Ω) E).toReal| ≤ d i) :
    Tendsto μs L (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro E hE
  -- Squeeze each open-event difference by the common error.
  have hreal : Tendsto (fun i => (((μs i : ProbabilityMeasure Ω) : Measure Ω) E).toReal)
      L (𝓝 (((μ : ProbabilityMeasure Ω) : Measure Ω) E).toReal) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
    filter_upwards [hbound] with i hi
    simpa only [Real.dist_eq] using hi E hE.measurableSet
  -- Convert real event convergence to nonnegative event convergence for Portmanteau.
  have hnn : Tendsto (fun i => μs i E) L (𝓝 (μ E)) := by
    apply NNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.coeFn_def, ENNReal.toReal] using hreal
  rw [hnn.liminf_eq]


/-- Ordered bridge histories at increasing interior times converge to the history
of the same entrance-law bridge, by `brownianCoalescedBridgePathLaw_finite_history_limit`
(DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_interior_history_tendsto {n k : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (hB : (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun Y i => bridgeToMotion hT (Y i)) = (P : Measure (Fin n → C(ℝ≥0, ℝ))))
    (u : Fin (k + 1) → ℝ≥0)
    (hu0 : ∀ j, (0 : ℝ) < u j) (hu : StrictMono u) (huT : ∀ j, u j < T) :
    let eval := fun (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) j i =>
      X i ⟨u j, (u j).coe_nonneg, (huT j).le⟩
    Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
      ProbabilityMeasure.map (⟨orderedBrownianBridgeKernel T hT (fun i => (ε : ℝ) * (i : ℝ))
        ⟨fun i => (ε : ℝ) * (i : ℝ), strictMono_spaced_start ε.property⟩,
        (orderedBrownianBridgeKernel_isMarkov T hT _
          (strictMono_spaced_start ε.property)).isProbabilityMeasure _⟩ :
        ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) eval)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (ProbabilityMeasure.map B eval)) := by
  intro eval
  let K := fun z : Fin (k + 1) → Fin n → ℝ =>
    ∏ l : Fin k, (Matrix.of fun i j : Fin n => gaussianPDFReal
      (z l.castSucc i) (u l.succ - u l.castSucc) (z l.succ j)).det
  let a := fun (ε : ℝ) (i : Fin n) => ε * (i : ℝ)
  let V := fun ε => (Matrix.vandermonde (a ε)).det
  let D := fun ε =>
    (Matrix.of fun i j : Fin n => gaussianPDFReal (a ε i) T (a ε j)).det / V ε ^ 2
  let A := fun (v : ℝ≥0) (x : Fin n → ℝ) =>
    (∏ i : Fin n, gaussianPDFReal 0 v (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((v : ℝ) * ((j : ℝ) - (i : ℝ)))
  let N := (gaussianPDFReal 0 T 0) ^ n *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
  let F := fun ε z =>
    (((Matrix.of fun i j : Fin n => gaussianPDFReal (a ε i) (u 0) (z 0 j)).det / V ε) *
      K z * ((Matrix.of fun i j : Fin n =>
        gaussianPDFReal (z (Fin.last k) i) (T - u (Fin.last k)) (a ε j)).det / V ε)) / D ε
  let G := fun z => A (u 0) (z 0) * K z * A (T - u (Fin.last k)) (z (Fin.last k)) / N
  -- The accepted estimate controls every history event by one vanishing integral.
  have h := brownianCoalescedBridgePathLaw_finite_history_limit T hT P B hP hB u hu0 hu huT
  change (∀ᶠ ε in 𝓝[>] 0, Integrable (fun z => |F ε z - G z|)) ∧
    Tendsto (fun ε => ∫ z, |F ε z - G z|) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ ε in 𝓝[>] 0, ∀ (hε : 0 < ε) (E : Set (Fin (k + 1) → Fin n → ℝ)),
      MeasurableSet E → |(((orderedBrownianBridgeKernel T hT (a ε)
        ⟨a ε, strictMono_spaced_start hε⟩).map eval) E).toReal -
        (((B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map eval) E).toReal| ≤ ∫ z,
          |F ε z - G z|) at h
  -- Pull the estimate to the full positive-spacing subtype filter.
  let L : Filter (Set.Ioi (0 : ℝ)) := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))
  let : L.NeBot := Filter.comap_coe_neBot_of_le_principal inf_le_right
  have hc : Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) L (𝓝[>] 0) :=
    tendsto_comap
  apply probability_tendsto_of_event_bound (d := fun ε : Set.Ioi (0 : ℝ) => ∫ z, |F ε z - G z|)
  · exact h.2.1.comp hc
  · filter_upwards [hc.eventually h.2.2] with ε hε E hE
    exact hε ε.property E hE


/-- Any finite family of coordinate evaluations at interior times converges to
that of the same entrance-law bridge. Repeated times are retained by projection
from the increasing history in `brownianCoalescedBridgePathLaw_interior_history_tendsto`
(DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_interior_fdd_tendsto {n m : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (hB : (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun Y i => bridgeToMotion hT (Y i)) = (P : Measure (Fin n → C(ℝ≥0, ℝ))))
    (i : Fin m → Fin n) (t : Fin m → ℝ≥0)
    (ht0 : ∀ j, (0 : ℝ) < t j) (htT : ∀ j, t j < T) :
    let eval := fun (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) j =>
      X (i j) ⟨t j, (t j).coe_nonneg, (htT j).le⟩
    Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
      ProbabilityMeasure.map (⟨orderedBrownianBridgeKernel T hT (fun i => (ε : ℝ) * (i : ℝ))
        ⟨fun i => (ε : ℝ) * (i : ℝ), strictMono_spaced_start ε.property⟩,
        (orderedBrownianBridgeKernel_isMarkov T hT _
          (strictMono_spaced_start ε.property)).isProbabilityMeasure _⟩ :
        ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) eval)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (ProbabilityMeasure.map B eval)) := by
  intro eval
  classical
  cases m with
  | zero =>
    -- Every empty evaluation is the same constant vector under a probability law.
    have he : eval = fun _ => (Fin.elim0 : Fin 0 → ℝ) := by
      funext X j
      exact Fin.elim0 j
    rw [he]
    have hconst : ∀ (Q : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))),
        Q.map (fun _ => (Fin.elim0 : Fin 0 → ℝ)) = B.map (fun _ => Fin.elim0) := by
      intro Q
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]
    convert (tendsto_const_nhds :
      Tendsto (fun _ : Set.Ioi (0 : ℝ) => B.map (fun _ => (Fin.elim0 : Fin 0 → ℝ))) _ _) using 1
    funext ε
    exact hconst _
  | succ m =>
    -- Sort the distinct times and recover each original index through the inverse enumeration.
    let s : Finset ℝ≥0 := Finset.univ.image t
    have htmem (j : Fin (m + 1)) : t j ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hs : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨t 0, htmem 0⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
    have hen := finite_observation_time_enumeration s t htmem
    rw [hk] at hen
    obtain ⟨u, j, hu, humem, hj⟩ := hen
    have hu0 (l : Fin (k + 1)) : (0 : ℝ) < u l := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (humem l)
      rw [← ha]
      exact ht0 a
    have huT (l : Fin (k + 1)) : u l < T := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (humem l)
      rw [← ha]
      exact htT a
    let hist := fun (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) l c =>
      X c ⟨u l, (u l).coe_nonneg, (huT l).le⟩
    let proj := fun z : Fin (k + 1) → Fin n → ℝ => fun a => z (j a) (i a)
    have hp : Continuous proj := by
      dsimp [proj]
      fun_prop
    have he : proj ∘ hist = eval := by
      funext X a
      dsimp [proj, hist, eval]
      congr 2
      exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (hj a)
    -- Push the history convergence through the continuous coordinate projection.
    have hh := brownianCoalescedBridgePathLaw_interior_history_tendsto T hT P B hP hB u hu0 hu huT
    change Tendsto _ _ (𝓝 (B.map hist)) at hh
    have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hp
    have hhist : Measurable hist := Measurable.of_eval fun l => Measurable.of_eval fun c =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply c)
    have hmap (Q : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) :
        (Q.map hist).map proj = Q.map eval := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hp.measurable hhist, he]
    convert hproj using 1
    · funext ε
      exact (hmap _).symm
    · rw [hmap]

end PathLaws.DL

end
