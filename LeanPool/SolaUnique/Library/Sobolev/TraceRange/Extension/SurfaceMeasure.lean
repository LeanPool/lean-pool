/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.IntegralBounds
public import LeanPool.SolaUnique.Library.Common.Sobolev.BoundaryCharts
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Charts

/-!
# Ahlfors regularity of the surface measure

The Lipschitz charts give uniform upper and lower bounds on the surface
measure of small balls centered at the boundary.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The face `(-1, 1)^k`. -/
abbrev DT9_face (k : ℕ) : TopologicalSpace.Opens (Fin k → ℝ) := cubeFace k

/-- The lower bound: the surface measure of the chart image of a part `V` of the face is at least
`A^(-k)` times its Lebesgue measure. -/
theorem DT9_surface_ge {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    {V : Set (Fin k → ℝ)} (hV : V ⊆ (DT9_face k : Set (Fin k → ℝ))) :
    volume V ≤ (A : ℝ≥0∞) ^ k *
      surfaceMeasure Ω (Ψ '' ((fun y => (Fin.insertNth (Fin.last k) (0 : ℝ) y :
        Fin (k + 1) → ℝ)) '' V)) := by
  set ι : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Fin.insertNth (Fin.last k) 0 y with hι
  set T := Ψ '' (ι '' V) with hT
  have hιV : ∀ v ∈ V, ι v ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0} := fun v hv =>
    ⟨(insertLast_mem_openCube 0 v).2 ⟨⟨by norm_num, by norm_num⟩, hV hv⟩,
      by simp [hι]⟩
  have hιs : ∀ v ∈ V, ι v ∈ Ψ.source := fun v hv => by rw [hsrc]; exact (hιV v hv).1
  have hTF : T ⊆ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
    intro x hx
    have : x ∈ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
      rw [← hface]
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
      exact ⟨ι v, hιV v hv, rfl⟩
    exact this.2
  -- step 1: the Hausdorff measure of the preimage in Euclidean coordinates
  have h1 : (μHE[k] : Measure (EuclideanSpace ℝ (Fin (k + 1)))) (WithLp.ofLp ⁻¹' T) ≤
      surfaceMeasure Ω T := by
    rw [surfaceMeasure]
    simp only [Nat.add_sub_cancel]
    refine le_trans ?_ (Measure.le_restrict_apply _ _)
    rw [inter_eq_left.2 hTF]
    exact Measure.le_map_apply (PiLp.continuous_ofLp 2 _).measurable.aemeasurable T
  -- step 2: the Lipschitz inverse onto the face
  set f : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) := fun z =>
    WithLp.toLp 2 (Fin.removeNth (Fin.last k) (Ψ.symm (WithLp.ofLp z))) with hf
  have hfT : ∀ v ∈ V, f (WithLp.toLp 2 (Ψ (ι v))) = WithLp.toLp 2 v := fun v hv => by
    rw [hf]
    simp only
    rw [Ψ.left_inv (hιs v hv), hι]
    simp only [Fin.removeNth_insertNth]
  have hflip : LipschitzOnWith A f (WithLp.ofLp ⁻¹' T) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    obtain ⟨_, ⟨v, hv, rfl⟩, hzv⟩ := hz
    obtain ⟨_, ⟨v', hv', rfl⟩, hzv'⟩ := hz'
    have ez : z = WithLp.toLp 2 (Ψ (ι v)) := by rw [hzv, WithLp.toLp_ofLp]
    have ez' : z' = WithLp.toLp 2 (Ψ (ι v')) := by rw [hzv', WithLp.toLp_ofLp]
    rw [ez, ez', hfT v hv, hfT v' hv', dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub,
      ← WithLp.toLp_sub, ← PLaplace.len_eq_euclideanNorm, ← PLaplace.len_eq_euclideanNorm, ←
          len_insertLast_zero (v - v'),
      ← insertLast_zero_sub]
    have := hlip.2 _ (Ψ.map_source (hιs v hv)) _ (Ψ.map_source (hιs v' hv'))
    rwa [Ψ.left_inv (hιs v hv), Ψ.left_inv (hιs v' hv')] at this
  have himg : WithLp.toLp 2 '' V ⊆ f '' (WithLp.ofLp ⁻¹' T) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨WithLp.toLp 2 (Ψ (ι v)), ?_, hfT v hv⟩
    change Ψ (ι v) ∈ T
    exact ⟨ι v, ⟨v, hv, rfl⟩, rfl⟩
  have hvol : (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (WithLp.toLp 2 '' V) = volume V := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    change volume ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' V) = _
    rw [MeasurableEquiv.image_eq_preimage_symm]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin k)).measure_preimage_equiv _
  calc volume V = (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (WithLp.toLp 2 '' V) := hvol.symm
    _ ≤ (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (f '' (WithLp.ofLp ⁻¹' T)) :=
        measure_mono himg
    _ ≤ (A : ℝ≥0∞) ^ k * (μHE[k] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
          (WithLp.ofLp ⁻¹' T) := hausdorffMeasure_image_le_mul hflip k
    _ ≤ (A : ℝ≥0∞) ^ k * surfaceMeasure Ω T := by gcongr

/-- A finite Lipschitz boundary-chart cover gives the upper surface-measure growth bound. -/
private theorem surfaceMeasure_upper_of_charts {k m : ℕ}
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (A : ℝ≥0) (hcov : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target)
    (hΨ : ∀ j, (Ψ j).source =
        (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∧
      LipPair (Ψ j) A A ∧
      ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
        {y | y (Fin.last k) = 0}) = (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) :
    ∀ x r, 0 < r → surfaceMeasure Ω (closedBall x r) ≤
      ENNReal.ofReal (m * (A : ℝ) ^ k * (4 * ((A : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) ^ k *
        r ^ (k + 1 - 1)) := by
  set F := frontier (Ω : Set (Fin (k + 1) → ℝ)) with hF
  set σ := surfaceMeasure Ω with hσ
  set ι : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Fin.insertNth (Fin.last k) 0 y with hι
  set A' : ℝ := (A : ℝ) + 1 with hA'
  have hA'0 : 0 < A' := by positivity
  have hAA' : (A : ℝ) ≤ A' := by linarith
  have hsq : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hcompl : σ Fᶜ = 0 := by
    rw [hσ, surfaceMeasure, Measure.restrict_apply isClosed_frontier.measurableSet.compl,
      compl_inter_self, measure_empty]
  have hlen : ∀ z : Fin (k + 1) → ℝ, len z ≤ Real.sqrt ((k : ℝ) + 1) * ‖z‖ := fun z => by
    have := DT9_len_le z
    push_cast at this
    exact this
  set C : ℝ := m * (A : ℝ) ^ k * (4 * A' * Real.sqrt ((k : ℝ) + 1)) ^ k with hC
  have hC0 : 0 ≤ C := by positivity
  have hupper : ∀ x r, 0 < r → σ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ (k + 1 - 1)) := by
    intro x r hr
    rw [Nat.add_sub_cancel]
    have hj : ∀ j, σ (closedBall x r ∩ (Ψ j).target) ≤
        (A : ℝ≥0∞) ^ k * ENNReal.ofReal ((4 * A' * Real.sqrt ((k : ℝ) + 1) * r) ^ k) := by
      intro j
      obtain ⟨hsrc, hlip, hface⟩ := hΨ j
      have h1 := surfaceMeasure_lintegral_le Ω (Ψ j) A hsrc hlip hface
        ((closedBall x r).indicator (1 : (Fin (k + 1) → ℝ) → ℝ≥0∞))
      rw [lintegral_indicator_one measurableSet_closedBall,
        Measure.restrict_apply measurableSet_closedBall] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
      by_cases hT : ∃ y₀ ∈ (DT9_face k : Set (Fin k → ℝ)), (Ψ j) (ι y₀) ∈ closedBall x r
      · obtain ⟨y₀, hy₀, hy₀x⟩ := hT
        set ρ := 2 * A' * Real.sqrt ((k : ℝ) + 1) * r with hρ
        calc ∫⁻ y in (DT9_face k : Set (Fin k → ℝ)),
              (closedBall x r).indicator 1 ((Ψ j) (Fin.insertNth (Fin.last k) 0 y))
            ≤ ∫⁻ y in (DT9_face k : Set (Fin k → ℝ)),
                (closedBall y₀ ρ).indicator (1 : (Fin k → ℝ) → ℝ≥0∞) y := by
              refine setLIntegral_mono' (DT9_face k).isOpen.measurableSet fun y hy => ?_
              by_cases hyx : (Ψ j) (Fin.insertNth (Fin.last k) 0 y) ∈ closedBall x r
              · rw [indicator_of_mem hyx]
                suffices hyb : y ∈ closedBall y₀ ρ by
                  rw [indicator_of_mem hyb]
                  exact le_rfl
                have hs : ∀ v ∈ (DT9_face k : Set (Fin k → ℝ)), ι v ∈ (Ψ j).source := by
                  intro v hv
                  rw [hsrc]
                  exact (insertLast_mem_openCube 0 v).2 ⟨⟨by norm_num, by norm_num⟩, hv⟩
                rw [mem_closedBall, dist_eq_norm]
                calc ‖y - y₀‖ ≤ len (y - y₀) := PLaplace.norm_le_len _
                  _ = len ((Ψ j).symm ((Ψ j) (ι y)) - (Ψ j).symm ((Ψ j) (ι y₀))) := by
                      rw [(Ψ j).left_inv (hs y hy), (Ψ j).left_inv (hs y₀ hy₀), hι,
                        insertLast_zero_sub, len_insertLast_zero]
                  _ ≤ A * len ((Ψ j) (ι y) - (Ψ j) (ι y₀)) :=
                      hlip.2 _ ((Ψ j).map_source (hs y hy)) _ ((Ψ j).map_source (hs y₀ hy₀))
                  _ ≤ A' * (Real.sqrt ((k : ℝ) + 1) * (2 * r)) := by
                      refine mul_le_mul hAA' ((hlen _).trans ?_)
                        (by unfold len; exact Real.sqrt_nonneg _) hA'0.le
                      refine mul_le_mul_of_nonneg_left ?_ hsq.le
                      rw [← dist_eq_norm]
                      have h1 := dist_triangle ((Ψ j) (ι y)) x ((Ψ j) (ι y₀))
                      rw [mem_closedBall] at hyx hy₀x
                      rw [dist_comm x] at h1
                      linarith
                  _ = ρ := by rw [hρ]; ring
              · rw [indicator_of_notMem hyx]
                exact bot_le
          _ ≤ ∫⁻ y, (closedBall y₀ ρ).indicator (1 : (Fin k → ℝ) → ℝ≥0∞) y :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal ((4 * A' * Real.sqrt ((k : ℝ) + 1) * r) ^ k) := by
              rw [lintegral_indicator_one measurableSet_closedBall,
                Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin, hρ]
              congr 2
              ring
      · push Not at hT
        calc ∫⁻ y in (DT9_face k : Set (Fin k → ℝ)),
              (closedBall x r).indicator 1 ((Ψ j) (Fin.insertNth (Fin.last k) 0 y))
            ≤ ∫⁻ _y in (DT9_face k : Set (Fin k → ℝ)), (0 : ℝ≥0∞) :=
              setLIntegral_mono' (DT9_face k).isOpen.measurableSet fun y hy =>
                le_of_eq (indicator_of_notMem (hT y hy) _)
          _ = 0 := lintegral_zero
          _ ≤ _ := bot_le
    calc σ (closedBall x r) ≤ σ ((⋃ j, closedBall x r ∩ (Ψ j).target) ∪ Fᶜ) := by
          refine measure_mono fun z hz => ?_
          by_cases hzF : z ∈ F
          · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hzF)
            exact Or.inl (mem_iUnion.2 ⟨j, hz, hj⟩)
          · exact Or.inr hzF
      _ ≤ σ (⋃ j, closedBall x r ∩ (Ψ j).target) + σ Fᶜ := measure_union_le _ _
      _ = σ (⋃ j, closedBall x r ∩ (Ψ j).target) := by rw [hcompl, add_zero]
      _ ≤ ∑ j, σ (closedBall x r ∩ (Ψ j).target) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin m, (A : ℝ≥0∞) ^ k *
            ENNReal.ofReal ((4 * A' * Real.sqrt ((k : ℝ) + 1) * r) ^ k) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ENNReal.ofReal (C * r ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, show (A : ℝ≥0∞) ^ k = ENNReal.ofReal ((A : ℝ) ^ k) by
              rw [ENNReal.ofReal_pow A.coe_nonneg, ENNReal.ofReal_coe_nnreal],
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hC, mul_pow (4 * A' * Real.sqrt ((k : ℝ) + 1)) r]
          ring
  exact hupper

/-- The surface measure of a bounded Lipschitz domain with nonempty frontier is Ahlfors regular. -/
theorem DT9_ahlfors (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hne : (frontier (Ω : Set (Fin n → ℝ))).Nonempty) :
    ∃ C c r₀ : ℝ, DT9_Ahlfors (surfaceMeasure Ω) (frontier (Ω : Set (Fin n → ℝ))) C c r₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hb hΩ
  set F := frontier (Ω : Set (Fin (k + 1) → ℝ)) with hF
  set σ := surfaceMeasure Ω with hσ
  set Q : Set (Fin (k + 1) → ℝ) := (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
    Set (Fin (k + 1) → ℝ)) with hQ
  set ι : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Fin.insertNth (Fin.last k) 0 y with hι
  set A' : ℝ := (A : ℝ) + 1 with hA'
  have hA'0 : 0 < A' := by positivity
  have hAA' : (A : ℝ) ≤ A' := by linarith
  have hsq : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hFc : IsCompact F := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hb.closure.subset frontier_subset_closure)
  have hcompl : σ Fᶜ = 0 := by
    rw [hσ, surfaceMeasure, Measure.restrict_apply isClosed_frontier.measurableSet.compl,
      compl_inter_self, measure_empty]
  have hlen : ∀ z : Fin (k + 1) → ℝ, len z ≤ Real.sqrt ((k : ℝ) + 1) * ‖z‖ := fun z => by
    have := DT9_len_le z
    push_cast at this
    exact this
  -- the upper bound
  set C : ℝ := m * (A : ℝ) ^ k * (4 * A' * Real.sqrt ((k : ℝ) + 1)) ^ k with hC
  have hC0 : 0 ≤ C := by positivity
  have hupper : ∀ x r, 0 < r → σ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ (k + 1 - 1)) :=
    surfaceMeasure_upper_of_charts Ω Ψ A hcov (fun j => ⟨(hΨ j).1, (hΨ j).2.1,
      (hΨ j).2.2.2.1⟩)
  -- finiteness
  have hfin : IsFiniteMeasure σ := by
    obtain ⟨R, hR⟩ := hFc.isBounded.subset_closedBall (0 : Fin (k + 1) → ℝ)
    refine ⟨?_⟩
    calc σ univ ≤ σ (closedBall 0 (max R 1) ∪ Fᶜ) := by
          refine measure_mono fun z _ => ?_
          by_cases hz : z ∈ F
          · exact Or.inl (closedBall_subset_closedBall (le_max_left _ _) (hR hz))
          · exact Or.inr hz
      _ ≤ σ (closedBall 0 (max R 1)) + σ Fᶜ := measure_union_le _ _
      _ < ⊤ := by
          rw [hcompl, add_zero]
          exact (hupper 0 _ (by positivity)).trans_lt ENNReal.ofReal_lt_top
  -- the uniform margin
  set box : ℕ → Set (Fin (k + 1) → ℝ) := fun M =>
    (openBox (n := k + 1) (fun _ => -(1 - 1 / ((M : ℝ) + 1))) (fun _ => 1 - 1 / ((M : ℝ) + 1)) :
      Set (Fin (k + 1) → ℝ)) with hbox
  have hmembox : ∀ M w, w ∈ box M ↔ ∀ i, |w i| < 1 - 1 / ((M : ℝ) + 1) := by
    intro M w
    simp only [hbox, openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi, Set.mem_univ,
      true_imp_iff, Set.mem_Ioo, abs_lt]
  have hmemQ : ∀ w, w ∈ Q ↔ ∀ i, |w i| < 1 := by
    intro w
    simp only [hQ, openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi, Set.mem_univ,
      true_imp_iff, Set.mem_Ioo, abs_lt]
  have hboxQ : ∀ M, box M ⊆ Q := fun M w hw => (hmemQ w).2 fun i =>
    lt_of_lt_of_le (((hmembox M w).1 hw) i) (by
      have : 0 < 1 / ((M : ℝ) + 1) := by positivity
      linarith)
  have hboxmono : Monotone box := by
    intro M M' hMM' w hw
    refine (hmembox M' w).2 fun i => lt_of_lt_of_le (((hmembox M w).1 hw) i) ?_
    have : 1 / ((M' : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMM' 1)
    linarith
  set U : ℕ → Set (Fin (k + 1) → ℝ) := fun M => ⋃ j, (Ψ j) '' box M with hU
  have hUo : ∀ M, IsOpen (U M) := fun M => isOpen_iUnion fun j =>
    (Ψ j).isOpen_image_of_subset_source (openBox _ _).isOpen
      (by rw [(hΨ j).1]; exact hboxQ M)
  have hUmono : Monotone U := fun M M' h => iUnion_mono fun j => image_mono (hboxmono h)
  have hFU : F ⊆ ⋃ M, U M := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
    have hw : (Ψ j).symm y ∈ Q := by rw [← (hΨ j).1]; exact (Ψ j).map_target hj
    have hev : ∀ᶠ M : ℕ in atTop, (Ψ j).symm y ∈ box M := by
      filter_upwards [eventually_all.2 fun i =>
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (sub_pos.2 ((hmemQ _).1 hw i)))] with M hM
      exact (hmembox M _).2 fun i => by linarith [hM i]
    obtain ⟨M, hM⟩ := hev.exists
    exact mem_iUnion.2 ⟨M, mem_iUnion.2 ⟨j, _, hM, (Ψ j).right_inv hj⟩⟩
  obtain ⟨M, hM⟩ := hFc.elim_directed_cover U hUo hFU hUmono.directed_le
  set ε : ℝ := 1 / ((M : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  set r₀ : ℝ := ε * A' * Real.sqrt ((k : ℝ) + 1) with hr₀
  set c : ℝ := (2 / (A' ^ 2 * Real.sqrt ((k : ℝ) + 1))) ^ k with hc
  have hlower : ∀ y ∈ F, ∀ r, 0 < r → r ≤ r₀ →
      ENNReal.ofReal (c * r ^ (k + 1 - 1)) ≤ σ (closedBall y r) := by
    intro y hy r hr hrr₀
    rw [Nat.add_sub_cancel]
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hM hy)
    obtain ⟨w, hwbox, hwy⟩ := hj
    obtain ⟨hsrc, hlip, -, hface, -⟩ := hΨ j
    have hwQ : w ∈ Q := hboxQ M hwbox
    have hws : w ∈ (Ψ j).source := by rw [hsrc]; exact hwQ
    have hw0 : w (Fin.last k) = 0 := by
      have h1 : y ∈ (Ψ j).target ∩ F := ⟨hwy ▸ (Ψ j).map_source hws, hy⟩
      rw [← hface] at h1
      obtain ⟨w', ⟨hw'Q, hw'0⟩, hw'y⟩ := h1
      have h2 : w' = w := (Ψ j).injOn (by rw [hsrc]; exact hw'Q) hws (hw'y.trans hwy.symm)
      rw [← h2]
      exact hw'0
    set u := Fin.removeNth (Fin.last k) w with hu
    have hwu : ι u = w := by
      rw [hι]
      simp only
      rw [← hw0, Fin.insertNth_self_removeNth]
    have hui : ∀ i, |u i| < 1 - ε := fun i => (hmembox M w).1 hwbox _
    set ρ := r / (A' * Real.sqrt ((k : ℝ) + 1)) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρε : ρ ≤ ε := by
      rw [hρ, div_le_iff₀ (by positivity)]
      calc r ≤ r₀ := hrr₀
        _ = ε * (A' * Real.sqrt ((k : ℝ) + 1)) := by rw [hr₀]; ring
    set V := closedBall u ρ with hV
    have hVf : V ⊆ (DT9_face k : Set (Fin k → ℝ)) := by
      intro v hv
      simp only [DT9_face, cubeFace, openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi,
          Set.mem_univ,
        true_imp_iff, Set.mem_Ioo]
      intro i
      have h1 : |v i - u i| ≤ ρ := by
        have := norm_le_pi_norm (v - u) i
        rw [mem_closedBall, dist_eq_norm] at hv
        rw [Pi.sub_apply, Real.norm_eq_abs] at this
        linarith
      have h2 := hui i
      rw [abs_le] at h1
      rw [abs_lt] at h2
      constructor <;> linarith
    have hsub : (Ψ j) '' (ι '' V) ⊆ closedBall y r := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hvs : ι v ∈ (Ψ j).source := by
        rw [hsrc]; exact (insertLast_mem_openCube 0 v).2 ⟨⟨by norm_num, by norm_num⟩, hVf hv⟩
      have hus : ι u ∈ (Ψ j).source := by rw [hwu]; exact hws
      rw [mem_closedBall, ← hwy, ← hwu, dist_eq_norm]
      calc ‖(Ψ j) (ι v) - (Ψ j) (ι u)‖ ≤ len ((Ψ j) (ι v) - (Ψ j) (ι u)) := PLaplace.norm_le_len _
        _ ≤ A * len (ι v - ι u) := hlip.1 _ hvs _ hus
        _ = A * len (v - u) := by rw [hι, insertLast_zero_sub, len_insertLast_zero]
        _ ≤ A' * (Real.sqrt ((k : ℝ) + 1) * ρ) := by
            refine mul_le_mul hAA' ((DT9_len_le _).trans ?_)
              (by unfold len; exact Real.sqrt_nonneg _) hA'0.le
            refine mul_le_mul (Real.sqrt_le_sqrt (by linarith)) ?_ (norm_nonneg _) hsq.le
            rw [← dist_eq_norm]
            exact hv
        _ = r := by rw [hρ]; field_simp
    have hge := DT9_surface_ge Ω (Ψ j) A hsrc hlip hface hVf
    rw [Real.volume_pi_closedBall u hρ0.le, Fintype.card_fin] at hge
    have hA'k : (A : ℝ≥0∞) ^ k ≤ ENNReal.ofReal (A' ^ k) := by
      rw [ENNReal.ofReal_pow hA'0.le, ← ENNReal.ofReal_coe_nnreal]
      gcongr
    have hge' : ENNReal.ofReal ((2 * ρ) ^ k) ≤ σ ((Ψ j) '' (ι '' V)) *
        ENNReal.ofReal (A' ^ k) := by
      exact (hge.trans (mul_le_mul_of_nonneg_right hA'k bot_le)).trans_eq (mul_comm _ _)
    calc ENNReal.ofReal (c * r ^ k) = ENNReal.ofReal ((2 * ρ) ^ k) / ENNReal.ofReal (A' ^ k) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1
          rw [hc, hρ, ← mul_pow, ← div_pow]
          congr 1
          field_simp
      _ ≤ σ ((Ψ j) '' (ι '' V)) := ENNReal.div_le_of_le_mul hge'
      _ ≤ σ (closedBall y r) := measure_mono hsub
  have hc0 : 0 < c := by rw [hc]; positivity
  have hr₀0 : 0 < r₀ := by rw [hr₀]; positivity
  exact ⟨C, c, r₀, ⟨hFc, hne, hcompl, hfin, hC0, hc0, hr₀0, hupper, hlower⟩⟩

end PLaplace
