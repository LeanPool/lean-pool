/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeInteriorFDD
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.SimpleWalkBridgeTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.SimpleWalkBridgeFiniteLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.Provider.WeakIdentification
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.BridgeEndpoints

/-! Comparison of interpolated simple walks and their lattice readouts. -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open RandomWalk MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-- Within a mesh cell, the interpolated walk differs from the lattice readout
by at most one rescaled step, by `RandomWalk.walkInterpolant_cell`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_cell_readout_dist_le
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) (t : Set.Icc (0 : ℝ) T)
    (k : ℕ) (hk : k < m) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ht : (t : ℝ) / (T / m) = (k : ℝ) + θ) :
    dist (walkInterpolant T hT m hm x e t)
      (x + (walkPosition e k : ℝ) * Real.sqrt (T / m)) ≤ Real.sqrt (T / m) := by
  -- The fractional contribution is a signed step multiplied by a number in [0,1].
  rw [walkInterpolant_cell T hT m hm x e t k hk θ hθ₀ hθ₁ ht, Real.dist_eq]
  have ha : 0 ≤ Real.sqrt (T / m) := Real.sqrt_nonneg _
  have heq : x + Real.sqrt (T / m) * ((walkPosition e k : ℝ) +
      θ * (if e ⟨k, hk⟩ then 1 else -1)) -
      (x + (walkPosition e k : ℝ) * Real.sqrt (T / m)) =
      Real.sqrt (T / m) * (θ * (if e ⟨k, hk⟩ then 1 else -1)) := by ring
  rw [heq, abs_mul, abs_of_nonneg ha]
  have hb : |θ * (if e ⟨k, hk⟩ then (1 : ℝ) else -1)| ≤ 1 := by
    cases e ⟨k, hk⟩ <;> simp [abs_of_nonneg hθ₀, hθ₁]
  nlinarith

/-- Flooring the time on the common compact interval changes the interpolated
walk by at most one step, including at the terminal mesh point, by
`RandomWalk.walkInterpolant_mesh` and `walkInterpolant_cell_readout_dist_le`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_floor_readout_dist_le
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) (t : Set.Icc (0 : ℝ) T) :
    dist (walkInterpolant T hT m hm x e t)
      (x + (walkPosition e ⌊(t : ℝ) / (T / m)⌋₊ : ℝ) * Real.sqrt (T / m)) ≤
        Real.sqrt (T / m) := by
  let h : ℝ := T / m
  let k : ℕ := ⌊(t : ℝ) / h⌋₊
  have hh : 0 < h := div_pos hT (by exact_mod_cast hm)
  have hmh : (m : ℝ) * h = T := by dsimp [h]; field_simp
  have hlow : (k : ℝ) ≤ (t : ℝ) / h := Nat.floor_le (div_nonneg t.property.1 hh.le)
  have hupp : (t : ℝ) / h ≤ m := (div_le_iff₀ hh).2 (by rw [hmh]; exact t.property.2)
  have hkm : k ≤ m := by exact_mod_cast hlow.trans hupp
  rcases lt_or_eq_of_le hkm with hk | hk
  · -- Inside the interval, the floor and its fractional part determine the cell.
    have hfrac : (t : ℝ) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    apply walkInterpolant_cell_readout_dist_le T hT m hm x e t k hk
      ((t : ℝ) / h - k) (by linarith) (by linarith) (by dsimp [h]; ring)
  · -- At the endpoint the floor is m and the mesh formula is exact.
    have ht : (t : ℝ) = T := by
      have htq : (t : ℝ) / h = m := by rw [hk] at hlow; linarith
      exact (div_eq_iff hh.ne').mp htq |>.trans hmh
    have hte : t = walkMeshTime T hT m hm m (le_refl m) := by
      apply Subtype.ext
      change (t : ℝ) = (m : ℝ) * h
      rw [hmh, ht]
    change dist (walkInterpolant T hT m hm x e t)
      (x + (walkPosition e k : ℝ) * Real.sqrt (T / m)) ≤ Real.sqrt (T / m)
    rw [hk, hte, walkInterpolant_mesh]
    simpa only [mul_comm, dist_self] using (Real.sqrt_nonneg (T / m))

/-- The flooring error is bounded uniformly over any finite family of times,
including repeated and unordered observations, by
`walkInterpolant_floor_readout_dist_le` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_finite_floor_readout_dist_le
    {ι : Type*} [Fintype ι] (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) (t : ι → Set.Icc (0 : ℝ) T) :
    dist (fun j => walkInterpolant T hT m hm x e (t j))
      (fun j => x + (walkPosition e ⌊(t j : ℝ) / (T / m)⌋₊ : ℝ) *
        Real.sqrt (T / m)) ≤ Real.sqrt (T / m) := by
  -- The finite product metric is bounded by the common coordinate bound.
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro j
  exact walkInterpolant_floor_readout_dist_le T hT m hm x e (t j)

/-- At the terminal time, the interpolated bridge has its prescribed endpoint,
by `RandomWalk.walkInterpolant_mesh` and `RandomWalk.walkBridgeCarrier`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_terminal_of_mem_bridgeCarrier
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (z : ℤ) (e : Fin m → Bool) (he : e ∈ walkBridgeCarrier m z) :
    walkInterpolant T hT m hm x e ⟨T, hT.le, le_rfl⟩ =
      x + (z : ℝ) * Real.sqrt (T / m) := by
  -- Membership supplies the actual terminal displacement.
  have hz : walkPosition e m = z := (Finset.mem_filter.mp he).2
  -- The terminal time is the final mesh point.
  have ht : (⟨T, hT.le, le_rfl⟩ : Set.Icc (0 : ℝ) T) =
      walkMeshTime T hT m hm m (le_refl m) := by
    apply Subtype.ext
    change T = (m : ℝ) * (T / m)
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [ht, walkInterpolant_mesh, hz, mul_comm]

/-- The limiting Brownian bridge has its prescribed endpoints almost surely,
by `PathLaws.Provider.brownianBridgeLaw_endpoints_ae` (Corwin–Hammond Definition 2.3). -/
theorem standardBrownianBridge_endpoints_ae
    (T : ℝ) (hT : 0 < T) (x y : ℝ) :
    ∀ᵐ f ∂(brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) T, ℝ)),
      f ⟨0, le_rfl, hT.le⟩ = x ∧ f ⟨T, hT.le, le_rfl⟩ = y := by
  -- Apply the endpoint law to the actual standard Wiener path law.
  exact PathLaws.Provider.brownianBridgeLaw_endpoints_ae
    standardWienerPathLaw standardWienerPathLaw_isBrownian hT x y

/-- A nonempty endpoint-filtered carrier has the cone and parity conditions
required by `RandomWalk.walkProbability_eq_choose` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkBridgeCarrier_feasible {m : ℕ} {z : ℤ}
    (h : (walkBridgeCarrier m z).Nonempty) :
    |z| ≤ (m : ℤ) ∧ Even ((m : ℤ) + z) := by
  -- Use the shared carrier characterization.
  exact walkBridgeCarrier_cone_and_parity h

private theorem walkBridgeObservationLaw_eq_uniform_map {m k : ℕ} (x a : ℝ)
    (i : Fin k → ℕ) (z : ℤ) (hc : |z| ≤ (m : ℤ)) (hp : Even ((m : ℤ) + z)) :
    (walkBridgeObservationLaw x a i z hc hp : Measure (Fin k → ℝ)) =
      (uniformOn (walkBridgeCarrier m z : Set (Fin m → Bool))).map
        (fun e j => x + (walkPosition e (i j) : ℝ) * a) := by
  classical
  -- The preimage in the carrier counts the same words as the Dirac sum.
  let B := walkBridgeCarrier m z
  let f := fun (e : Fin m → Bool) j => x + (walkPosition e (i j) : ℝ) * a
  ext S hS
  change (∑ e ∈ B, (B.card : ℝ≥0∞)⁻¹ • Measure.dirac (f e)) S =
    ((uniformOn (B : Set (Fin m → Bool))).map f) S
  rw [_root_.sum_apply _ _ S, Measure.map_apply Measurable.of_discrete hS,
    uniformOn, cond_apply B.measurableSet, Measure.count_apply_finset]
  have he : (B : Set (Fin m → Bool)) ∩ f ⁻¹' S =
      (↑(B.filter (fun e => f e ∈ S)) : Set (Fin m → Bool)) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter]
  have hcard : ((B.filter (fun e => f e ∈ S)).card : ℝ≥0∞) =
      ∑ e ∈ B.filter (fun e => f e ∈ S), (1 : ℝ≥0∞) := by
    simp
  rw [he, Measure.count_apply_finset, hcard, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply]
  split <;> simp_all

private theorem levyProkhorovDist_map_le_of_ae_dist {Ω E : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure Ω) (f g : Ω → E) (hf : Measurable f) (hg : Measurable g)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ᵐ e ∂μ.toMeasure, dist (f e) (g e) ≤ δ) :
    levyProkhorovDist (μ.map f).toMeasure (μ.map g).toMeasure ≤ δ := by
  -- A preimage under f is almost surely contained in the thickened preimage under g.
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε S hε hS
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hS,
    Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  apply le_add_right (measure_mono_ae ?_)
  filter_upwards [h] with e he hes
  exact Metric.mem_thickening_iff.2 ⟨f e, hes, by rw [dist_comm]; exact he.trans_lt hε⟩

/-- Arbitrary finite evaluations of the actual interpolated walk bridges converge
by `tendsto_walkBridgeObservationLaw` and `standardBrownianBridge_endpoints_ae`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_walkBridgeInterpolantLaw_finite_eval
    {ι : Type*} [Finite ι] (T : ℝ) (hT : 0 < T)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (z : ℕ → ℤ) (x : ℕ → ℝ) (x₀ z₀ : ℝ)
    (hfeasible : ∀ n, (walkBridgeCarrier (m n) (z n)).Nonempty)
    (hm_tendsto : Tendsto m atTop atTop)
    (hx : Tendsto x atTop (𝓝 x₀))
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (T / (m n : ℝ))) atTop (𝓝 z₀))
    (u : ι → Set.Icc (0 : ℝ) T) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z
      n),
      walkBridgeInterpolantLaw_isProbabilityMeasure T hT (m n) (hm n) (x n) (z n)
        (hfeasible n)⟩ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
          (fun (f : C(Set.Icc (0 : ℝ) T, ℝ)) j => f (u j))) atTop
      (𝓝 (ProbabilityMeasure.map (brownianBridgeLaw hT x₀ (x₀ + z₀) standardWienerPathLaw :
        ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
        (fun (f : C(Set.Icc (0 : ℝ) T, ℝ)) j => f (u j)))) := by
  classical
  let _ := Fintype.ofFinite ι
  -- Sort the distinct interior times by enumerating a finite set in order.
  let A : Finset (Set.Icc (0 : ℝ) T) := (Finset.univ.image u).filter (fun (v : Set.Icc (0 : ℝ) T)
    => 0 < (v : ℝ) ∧ (v : ℝ) < T)
  let s : Finset ℝ≥0 := A.image (fun v => ⟨v.val, v.property.1⟩)
  let v (j : ι) : ℝ≥0 := ⟨(u j : ℝ), (u j).property.1⟩
  have hmem (j : ι) (hj : u j ∈ A) : v j ∈ s :=
    Finset.mem_image.mpr ⟨u j, hj, rfl⟩
  obtain ⟨t, idx, ht, hts, hidx⟩ :=
    finite_observation_time_enumeration s (fun j : {j : ι // u j ∈ A} => v j.val)
      (fun j => hmem j.val j.property)
  let T' : ℝ≥0 := ⟨T, hT.le⟩
  have ht0 (j) : (0 : ℝ) < t j := by
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hts j)
    exact he ▸ (Finset.mem_filter.mp hv).2.1
  have htT (j) : t j < T' := by
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hts j)
    exact he ▸ (Finset.mem_filter.mp hv).2.2
  let index (j : ι) (hj : u j ∈ A) := idx ⟨j, hj⟩
  have hindex (j : ι) (hj : u j ∈ A) : (t (index j hj) : ℝ) = (u j : ℝ) :=
    congrArg NNReal.toReal (hidx ⟨j, hj⟩)
  have hend (j : ι) (hj : u j ∉ A) (hzero : (u j : ℝ) ≠ 0) : (u j : ℝ) = T := by
    apply le_antisymm (u j).property.2
    apply le_of_not_gt
    intro hlt
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      lt_of_le_of_ne (u j).property.1 (Ne.symm hzero), hlt⟩)
  -- Restore each coordinate using its interior index or the appropriate endpoint.
  let restore (w : (Fin s.card → ℝ) × (ℝ × ℝ)) (j : ι) :=
    if hj : u j ∈ A then w.1 (index j hj)
    else if (u j : ℝ) = 0 then w.2.1 else w.2.2
  have hr : Continuous restore := by
    apply continuous_pi
    intro j
    by_cases hj : u j ∈ A
    · simpa only [Function.comp_def, restore, dite_eq_left hj] using (continuous_apply (index j
      hj)).comp continuous_fst
    · by_cases hzero : (u j : ℝ) = 0
      · simpa only [Function.comp_def, restore, dite_eq_right hj, ite_eq_left hzero] using
        continuous_fst.comp
          (continuous_snd : Continuous (Prod.snd : (Fin s.card → ℝ) × (ℝ × ℝ) → ℝ × ℝ))
      · simpa only [Function.comp_def, restore, dite_eq_right hj, ite_eq_right hzero] using
        continuous_snd.comp
          (continuous_snd : Continuous (Prod.snd : (Fin s.card → ℝ) × (ℝ × ℝ) → ℝ × ℝ))
  let R (w : Fin s.card → ℝ) := restore (w, (x₀, x₀ + z₀))
  have hR : Continuous R := hr.comp (continuous_id.prodMk continuous_const)
  -- The floor times converge with an error bounded by the mesh.
  let ε (n : ℕ) := T / (m n : ℝ)
  have hε (n) : 0 < ε n := div_pos hT (by exact_mod_cast hm n)
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (C := T)).comp hm_tendsto
  have hmesh (n) : (m n : ℝ) * ε n = T := by
    dsimp [ε]
    have hn : (m n : ℝ) ≠ 0 := by exact_mod_cast (hm n).ne'
    field_simp
  let i (n : ℕ) (j : Fin s.card) := ⌊(t j : ℝ) / ε n⌋₊
  have hi (j) : Tendsto (fun n => (i n j : ℝ) * ε n) atTop (𝓝 (t j : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hε0
    have hlo := Nat.floor_le (div_nonneg (t j).coe_nonneg (hε n).le)
    have hhi := Nat.lt_floor_add_one ((t j : ℝ) / ε n)
    change (i n j : ℝ) ≤ _ at hlo
    change _ < (i n j : ℝ) + 1 at hhi
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ (hε n)).mp hlo))]
    linarith [(div_lt_iff₀ (hε n)).mp hhi]
  -- Apply the ordered observation theorem once, using actual carrier feasibility.
  have hc (n) := (walkBridgeCarrier_feasible (hfeasible n)).1
  have hp (n) := (walkBridgeCarrier_feasible (hfeasible n)).2
  have hordered := tendsto_walkBridgeObservationLaw ε m z i T' x₀ z₀ t hε hε0 hT
    (by rw [show (T' : ℝ) = T from rfl]; simpa only [hmesh] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)))
    hz hc hp ht ht0 htT hi
  let P : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) := brownianBridgeLaw hT x₀ (x₀ + z₀)
    standardWienerPathLaw
  let eval (f : C(Set.Icc (0 : ℝ) T, ℝ)) j := f (u j)
  let evalInt (f : C(Set.Icc (0 : ℝ) T, ℝ)) j :=
    f ⟨t j, (t j).coe_nonneg, le_of_lt (htT j)⟩
  have heval : Measurable eval := .of_eval fun j => ContinuousMap.measurable_eval (u j)
  have hevalInt : Measurable evalInt := .of_eval fun j => ContinuousMap.measurable_eval (⟨t j,
    (t j).coe_nonneg, le_of_lt (htT j)⟩ : Set.Icc (0 : ℝ) T)
  change Tendsto _ _ (𝓝 (P.map evalInt)) at hordered
  have hrestored := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hordered hR
  -- The endpoint identities identify the restored Brownian evaluations almost surely.
  have hBrownian : (P.map evalInt).map R = P.map eval := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hR.measurable hevalInt]
    apply Measure.map_congr
    filter_upwards [standardBrownianBridge_endpoints_ae T hT x₀ (x₀ + z₀)] with f hf
    funext j
    change R (evalInt f) j = f (u j)
    by_cases hj : u j ∈ A
    · simp only [R, restore, dite_eq_left hj, evalInt]
      congr 1
      exact Subtype.ext (hindex j hj)
    · by_cases hzero : (u j : ℝ) = 0
      · rw [show u j = ⟨0, le_rfl, hT.le⟩ from Subtype.ext hzero]
        simpa only [R, restore, dite_eq_right hj, ite_eq_left hzero] using hf.1.symm
      · have htime : u j = ⟨T, hT.le, le_rfl⟩ := Subtype.ext (hend j hj hzero)
        simpa only [R, restore, dite_eq_right hj, ite_eq_right hzero, htime, hT.ne', ite_false]
          using hf.2.symm
  rw [hBrownian] at hrestored
  -- Couple the restored readout and interpolant using the same uniform bridge word.
  let μ (n : ℕ) : ProbabilityMeasure (Fin (m n) → Bool) :=
    ⟨uniformOn (walkBridgeCarrier (m n) (z n) : Set (Fin (m n) → Bool)),
      isProbabilityMeasure_uniformOn (Finset.finite_toSet _) (Finset.coe_nonempty.mpr (hfeasible
        n))⟩
  let F (n : ℕ) (w : Fin (m n) → Bool) := eval (walkInterpolant T hT (m n) (hm n) (x n) w)
  let G (n : ℕ) (w : Fin (m n) → Bool) := R
    (fun j => x₀ + (walkPosition w (i n j) : ℝ) * Real.sqrt (ε n))
  let QF (n : ℕ) := (μ n).map (F n)
  let QG (n : ℕ) := (μ n).map (G n)
  have hQG (n) : QG n = (walkBridgeObservationLaw x₀ (Real.sqrt (ε n))
      (i n) (z n) (hc n) (hp n)).map R := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [QG, ProbabilityMeasure.toMeasure_map, walkBridgeObservationLaw_eq_uniform_map,
      Measure.map_map hR.measurable Measurable.of_discrete]
    rfl
  have hQF (n) : QF n = ProbabilityMeasure.map
      (⟨walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n),
        walkBridgeInterpolantLaw_isProbabilityMeasure T hT (m n) (hm n) (x n) (z n)
          (hfeasible n)⟩ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) eval := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).toMeasure.map (F n) =
      ((μ n).toMeasure.map (walkInterpolant T hT (m n) (hm n) (x n))).map eval
    rw [Measure.map_map heval Measurable.of_discrete]
    rfl
  have hG : Tendsto QG atTop (𝓝 (P.map eval)) := by
    simpa only [← hQG] using hrestored
  -- Interior errors use the mesh estimate; the endpoints use their deterministic limits.
  let y (n : ℕ) := x n + (z n : ℝ) * Real.sqrt (ε n)
  let δ (n : ℕ) := Real.sqrt (ε n) + dist (x n) x₀ + dist (y n) (x₀ + z₀)
  have hδ (n) : 0 ≤ δ n := by
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) dist_nonneg) dist_nonneg
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hε0
    have hy : Tendsto y atTop (𝓝 (x₀ + z₀)) := hx.add hz
    simpa only [δ, Function.comp_def, Real.sqrt_zero, add_zero] using
      (hroot.add (tendsto_iff_dist_tendsto_zero.mp hx)).add (tendsto_iff_dist_tendsto_zero.mp hy)
  have hdist (n) : ∀ᵐ w ∂(μ n).toMeasure, dist (F n w) (G n w) ≤ δ n := by
    have hmem : ∀ᵐ w ∂(μ n).toMeasure, w ∈ walkBridgeCarrier (m n) (z n) := by
      change ∀ᵐ w ∂uniformOn _, w ∈ walkBridgeCarrier (m n) (z n)
      unfold uniformOn ProbabilityTheory.cond
      exact Measure.ae_smul_measure (ae_restrict_mem (walkBridgeCarrier (m n) (z n)).measurableSet)
        _
    filter_upwards [hmem] with w hw
    apply (dist_pi_le_iff (hδ n)).2
    intro j
    change dist (walkInterpolant T hT (m n) (hm n) (x n) w (u j)) (G n w j) ≤ δ n
    by_cases hj : u j ∈ A
    · simp only [G, R, restore, dite_eq_left hj]
      have htj : (t (index j hj) : ℝ) = (u j : ℝ) := hindex j hj
      dsimp only [i]
      rw [htj]
      refine (dist_triangle _ (x n + (walkPosition w ⌊(u j : ℝ) / ε n⌋₊ : ℝ) *
        Real.sqrt (ε n)) _).trans ?_
      rw [dist_add_right]
      have hb := walkInterpolant_floor_readout_dist_le T hT (m n) (hm n) (x n) w (u j)
      change dist _ (x n + (walkPosition w ⌊(u j : ℝ) / ε n⌋₊ : ℝ) *
        Real.sqrt (ε n)) ≤ Real.sqrt (ε n) at hb
      exact (add_le_add_left hb _).trans (le_add_of_nonneg_right dist_nonneg)
    · by_cases hzero : (u j : ℝ) = 0
      · have htime : u j = ⟨0, le_rfl, hT.le⟩ := Subtype.ext hzero
        simp only [G, R, restore, dite_eq_right hj, ite_eq_left hzero]
        rw [htime, walkInterpolant_zero]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (Real.sqrt_nonneg _)) dist_nonneg
      · have htime : u j = ⟨T, hT.le, le_rfl⟩ := Subtype.ext (hend j hj hzero)
        simp only [G, R, restore, dite_eq_right hj, ite_eq_right hzero]
        rw [htime, walkInterpolant_terminal_of_mem_bridgeCarrier _ _ _ _ _ _ _ hw]
        exact le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  -- Vanishing coupled distance transfers weak convergence to interpolant evaluations.
  let L := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ι → ℝ)
  have hclose : Tendsto (fun n => dist (L (QF n)) (L (QG n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n =>
      levyProkhorovDist_map_le_of_ae_dist (μ n) (F n) (G n)
        Measurable.of_discrete Measurable.of_discrete (δ n) (hδ n) (hdist n)) hδ0
  have hlim := ((L.continuous.continuousAt.tendsto.comp hG).congr_dist (by simpa only
    [Function.comp_def, dist_comm] using hclose))
  have hresult := L.symm.continuous.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply, hQF] using hresult

/-- Actual free simple-walk bridges converge in compact-open path law by
`isTightMeasureSet_walkBridgeInterpolantLaw` and
`tendsto_walkBridgeInterpolantLaw_finite_eval` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_walkBridgeInterpolantLaw
    (T : ℝ) (hT : 0 < T) (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (z : ℕ → ℤ) (x : ℕ → ℝ) (x₀ z₀ : ℝ)
    (hfeasible : ∀ n, (walkBridgeCarrier (m n) (z n)).Nonempty)
    (hm_tendsto : Tendsto m atTop atTop)
    (hx : Tendsto x atTop (𝓝 x₀))
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (T / (m n : ℝ))) atTop (𝓝 z₀)) :
    Tendsto (β := ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) (fun n => (⟨walkBridgeInterpolantLaw T
      hT (m n) (hm n) (x n) (z n),
      walkBridgeInterpolantLaw_isProbabilityMeasure T hT (m n) (hm n) (x n) (z n)
        (hfeasible n)⟩ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))) atTop
      (𝓝 (brownianBridgeLaw hT x₀ (x₀ + z₀) standardWienerPathLaw : ProbabilityMeasure C(Set.Icc (0
        : ℝ) T, ℝ))) := by
  -- Tightness and convergence of all finite evaluations identify the path limit.
  apply tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals_provider
  · exact isTightMeasureSet_walkBridgeInterpolantLaw T hT m hm z x x₀ z₀ hfeasible hm_tendsto hx hz
  · intro A
    exact tendsto_walkBridgeInterpolantLaw_finite_eval T hT m hm z x x₀ z₀
      hfeasible hm_tendsto hx hz (fun j : A => j.val)

end PathLaws.DL

end

end
