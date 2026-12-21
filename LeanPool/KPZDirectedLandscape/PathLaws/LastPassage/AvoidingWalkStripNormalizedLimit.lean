/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkStripWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeLowerWallPositivity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStrongGibbs

/-! # Normalization of the two-strip approximation -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction NNReal

namespace PathLaws.DL

/-- Positive limiting acceptance turns convergence of restricted test integrals
into weak convergence of the normalized restrictions on a positive tail. -/
private theorem tendsto_cond_of_tendsto_restricted_integrals {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (Q : ℕ → ProbabilityMeasure E) (P : ProbabilityMeasure E) (A : ℕ → Set E) (B : Set E)
    (hpos : 0 < (P : Measure E) B)
    (hint : ∀ f : E →ᵇ ℝ, (∀ m, Integrable f ((Q m : Measure E).restrict (A m))) ∧
      Integrable f ((P : Measure E).restrict B))
    (htest : ∀ f : E →ᵇ ℝ, Tendsto (fun m => ∫ p in A m, f p ∂(Q m : Measure E)) atTop
      (𝓝 (∫ p in B, f p ∂(P : Measure E)))) :
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure E) (Klim : ProbabilityMeasure E),
      (∀ m, (K m : Measure E) = ProbabilityTheory.cond (Q (m + N) : Measure E) (A (m + N))) ∧
      (Klim : Measure E) = ProbabilityTheory.cond (P : Measure E) B ∧ Tendsto K atTop (𝓝 Klim) := by
  have hmass (μ : Measure E) [IsFiniteMeasure μ] (s : Set E) :
      IntegrableOn (fun _ => (1 : ℝ)) s μ ∧
        (∫ _ in s, (1 : ℝ) ∂μ) = (μ s).toReal := by
    refine ⟨(integrable_const 1).integrableOn, ?_⟩
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  -- The constant-one test identifies restricted masses and gives a positive tail.
  have hden := htest (1 : E →ᵇ ℝ)
  have hdp : 0 < ∫ _ in B, (1 : ℝ) ∂(P : Measure E) := by
    rw [(hmass _ _).2]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hev : ∀ᶠ m in atTop, 0 < (Q m : Measure E) (A m) := by
    filter_upwards [hden.eventually (eventually_gt_nhds hdp)] with m hm
    change 0 < (∫ _ in A m, (1 : ℝ) ∂(Q m : Measure E)) at hm
    rw [(hmass _ _).2] at hm
    exact pos_iff_ne_zero.mpr fun hz => by simp [hz] at hm
  -- Definition 2.3 normalizes each restricted integral by its mass.
  have hquot (μ : Measure E) (s : Set E) (f : E →ᵇ ℝ)
      [IsFiniteMeasure μ] (hi : Integrable f (μ.restrict s)) (hs : 0 < μ s) :
      IntegrableOn (fun _ => (1 : ℝ)) s μ ∧ Integrable f (cond μ s) ∧ (∫ p, f p ∂cond μ s) =
        (∫ p in s, f p ∂μ) / (∫ _ in s, (1 : ℝ) ∂μ) := by
    refine ⟨(hmass μ s).1, ?_, ?_⟩
    · exact hi.smul_measure (ENNReal.inv_ne_top.mpr hs.ne')
    · rw [ProbabilityTheory.cond, integral_smul_measure, (hmass μ s).2]
      simp [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  -- Shift to the positive-mass tail to construct probability measures.
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let K (m : ℕ) : ProbabilityMeasure E :=
    ⟨cond (Q (m + N) : Measure E) (A (m + N)),
      cond_isProbabilityMeasure (hN _ (Nat.le_add_left _ _)).ne'⟩
  let Klim : ProbabilityMeasure E := ⟨cond (P : Measure E) B, cond_isProbabilityMeasure hpos.ne'⟩
  refine ⟨N, K, Klim, fun _ => rfl, rfl, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hconv := ((htest f).div hden hdp.ne').comp (tendsto_add_atTop_nat N)
  change Tendsto (fun m => ∫ p, f p ∂cond (Q (m + N) : Measure E) (A (m + N))) atTop
    (𝓝 (∫ p, f p ∂cond (P : Measure E) B))
  have hq (m : ℕ) := hquot (Q (m + N) : Measure E) (A (m + N)) f
    ((hint f).1 (m + N)) (hN _ (Nat.le_add_left _ _))
  have hp := hquot (P : Measure E) B f (hint f).2 hpos
  simp_rw [fun m => (hq m).2.2, hp.2.2]
  exact hconv

open BrownianBridgeGibbs

/-- The selected-mesh law conditioned on avoiding the two strips converges
weakly to the bridge product conditioned on avoiding the full strips
(Lean’s derivation of the omitted §6 step for Corwin–Hammond Lemma 2.7;
normalization: Definition 2.3; applications: Lemmas 5.9 and 5.13). -/
theorem tendsto_strip_selected_mesh_cond (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (L : ℝ≥0) (hL : 0 < L) (t : ℝ) (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (w : StripCurve) (ws : ℕ → StripCurve) (hw : Tendsto ws atTop (𝓝 w))
    (hxb : ∀ i, w ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, w ⟨1, by norm_num⟩ < y i)
    (Q : ℕ → ProbabilityMeasure (Fin (n + 1) → StripCurve))
    (P : ProbabilityMeasure (Fin (n + 1) → StripCurve))
    (hQ : Tendsto Q atTop (𝓝 P))
    (hP :
      let H : t + (L : ℝ) * 0 < t + (L : ℝ) * 1 := by
        simpa only [mul_zero, add_zero, mul_one] using
          (lt_add_of_pos_right t (show (0 : ℝ) < L from by exact_mod_cast hL))
      (P : Measure _) =
        (Measure.pi (fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
          Measure C(Set.Icc (t + (L : ℝ) * 0) (t + (L : ℝ) * 1), ℝ)))).map
          (fun p i => (p i).comp (affineIntervalTime L t))) :
    let A := fun m => {p : Fin (n + 1) → StripCurve |
      ∀ j ∈ stripMeshSet a b (mesh m),
        (∀ i, ws m (stripMeshPoint (mesh m) j) < p i (stripMeshPoint (mesh m) j)) ∧
        StrictMono (fun i => p i (stripMeshPoint (mesh m) j))}
    let B := {p : Fin (n + 1) → StripCurve |
      ∀ u ∈ stripGapSet a b, (∀ i, w u < p i u) ∧ StrictMono (fun i => p i u)}
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure (Fin (n + 1) → StripCurve))
      (Klim : ProbabilityMeasure (Fin (n + 1) → StripCurve)),
      (∀ m, (K m : Measure _) = ProbabilityTheory.cond (Q (m + N) : Measure _) (A (m + N))) ∧
      (Klim : Measure _) = ProbabilityTheory.cond (P : Measure _) B ∧ Tendsto K atTop (𝓝 Klim) := by
  intro A B
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  -- The accepted affine bridge-product identity identifies the unit laws.
  have hunit : (P : Measure _) = Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(L : ℝ), hLp⟩, (x i, y i)) :=
    hP.trans (rescaledMelon_affineBridgeProduct_eq_unit ⟨L, hL⟩ t x y)
  -- The positive full-window event lies inside the strip event.
  have hfull := normalized_ordered_bridge_above_wall_pos (Nat.succ_pos n) L hLp x y hx hy w
    (hxb 0) (hyb 0)
  have hsub : {p : Fin (n + 1) → StripCurve |
      (∀ i u, w u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} ⊆ B := by
    intro p hp u _
    exact ⟨fun i => hp.1 i u, hp.2 u⟩
  have hp : 0 < (P : Measure _) B := by
    rw [hunit]
    exact hfull.trans_le (measure_mono hsub)
  -- Normalize the constant-one and signed test limits from the mesh approximation.
  apply tendsto_cond_of_tendsto_restricted_integrals Q P A B hp
  · intro f
    have h := tendsto_strip_selected_mesh_integral n a b ha L hL t x y hx hy mesh hmesh w ws hw
      hxb hyb Q P hQ hP f
    exact ⟨h.1, h.2.1⟩
  · intro f
    exact (tendsto_strip_selected_mesh_integral n a b ha L hL t x y hx hy mesh hmesh w ws hw
      hxb hyb Q P hQ hP f).2.2

end PathLaws.DL
