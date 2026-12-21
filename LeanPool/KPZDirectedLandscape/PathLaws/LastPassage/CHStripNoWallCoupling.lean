/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripBridgeMonotone

/-! # CH strip no wall coupling -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter PathLaws.BrownianBridgeGibbs
open PathLaws.AvoidingWalk PathLaws.LastPassage.AiryBridgeGraph
  PathLaws.LastPassage.AiryBridgeCellGluing
open scoped Topology
namespace PathLaws.DL

private theorem strip_lowering_limit (T : ℝ) (hT : 0 < T) (n N : ℕ)
    (a b : ℝ) (ha : 0 ≤ a) (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxN : ∀ i, -(N : ℝ) < x i) (hyN : ∀ i, -(N : ℝ) < y i) :
    let P := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))
    let A := fun k : ℕ => {Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) |
      ∀ u ∈ stripGapSet a b, (∀ i, -((k + N : ℕ) : ℝ) < Z i u) ∧
        StrictMono (fun i => Z i u)}
    let E := {Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) |
      ∀ u ∈ stripGapSet a b, StrictMono (fun i => Z i u)}
    ∃ K : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)),
      ∃ L : ProbabilityMeasure (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)),
      (∀ k, (K k : Measure _) = cond P (A k)) ∧ (L : Measure _) = cond P E ∧
      Tendsto K atTop (𝓝 L) := by
  intro P A E
  let w (k : ℕ) : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (-((k + N : ℕ) : ℝ))
  have hA (k : ℕ) : MeasurableSet (A k) := by
    have he : A k = {p | 0 < stripRowMinimum n a b ha (w k) p} := by
      ext p
      exact (stripRowMinimum_pos_iff n a b ha (w k) p).symm
    rw [he]
    exact measurableSet_lt measurable_const (continuous_stripRowMinimum n a b ha (w k)).measurable
  -- Each finite family of continuous paths has a common lower bound.
  have hev (Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) :
      ∀ᶠ k : ℕ in atTop, ∀ i u, -((k + N : ℕ) : ℝ) < Z i u := by
    obtain ⟨M, hM⟩ := exists_nat_gt (∑ i, ‖Z i‖)
    filter_upwards [eventually_ge_atTop M] with k hk
    intro i u
    have hi : ‖Z i‖ ≤ ∑ j, ‖Z j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (Z j)) (Finset.mem_univ i)
    have hu := (Z i).norm_coe_le_norm u
    rw [Real.norm_eq_abs] at hu
    have hl := (abs_le.mp hu).1
    have hk' : (M : ℝ) ≤ k := by exact_mod_cast hk
    have hn : (0 : ℝ) ≤ N := by positivity
    push_cast
    linarith
  have hEeq : E = ⋃ k, A k := by
    ext Z
    simp only [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := (hev Z).exists
      exact ⟨k, fun u hu => ⟨fun i => hk i u, hz u hu⟩⟩
    · rintro ⟨k, hk⟩ u hu
      exact (hk u hu).2
  have hE : MeasurableSet E := hEeq ▸ MeasurableSet.iUnion hA
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  -- Full-interval avoidance is a positive subevent of each strip event.
  have hpos (k : ℕ) : 0 < P (A k) := by
    have hk : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    have hf := normalized_ordered_bridge_above_wall_pos (Nat.succ_pos n) ⟨T, hT.le⟩ hT
      x y hx hy (w k) ((neg_le_neg hk).trans_lt (hxN 0))
      ((neg_le_neg hk).trans_lt (hyN 0))
    exact hf.trans_le (measure_mono (fun _ h u _ => ⟨fun i => h.1 i u, h.2 u⟩))
  have hEpos : 0 < P E := (hpos 0).trans_le (measure_mono (fun _ h u hu => (h u hu).2))
  let K (k : ℕ) : ProbabilityMeasure _ := ⟨cond P (A k), cond_isProbabilityMeasure (hpos k).ne'⟩
  let L : ProbabilityMeasure _ := ⟨cond P E, cond_isProbabilityMeasure hEpos.ne'⟩
  refine ⟨K, L, fun _ => rfl, rfl, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  -- Dominated convergence applies to the bounded test indicators pointwise.
  have htests (F : BoundedContinuousFunction (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) ℝ) :
      Tendsto (fun k => ∫ Z in A k, F Z ∂P) atTop (𝓝 (∫ Z in E, F Z ∂P)) := by
    simp only [← integral_indicator (hA _), ← integral_indicator hE]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · exact fun k => (F.continuous.measurable.indicator (hA k)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => Eventually.of_forall fun Z =>
        (norm_indicator_le_norm_self _ _).trans (F.norm_coe_le_norm Z)
    · apply Eventually.of_forall
      intro Z
      apply tendsto_const_nhds.congr'
      filter_upwards [hev Z] with k hk
      have he : Z ∈ A k ↔ Z ∈ E := by
        constructor
        · intro h u hu; exact (h u hu).2
        · intro h u hu; exact ⟨fun i => hk i u, h u hu⟩
      by_cases h : Z ∈ E
      · rw [indicator_of_mem h, indicator_of_mem (he.mpr h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (he.mp h'))]
  -- The test one gives convergence of the normalizing masses.
  have hden := htests (1 : BoundedContinuousFunction (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) ℝ)
  have hmass (S : Set (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ))) :
      (∫ _ in S, (1 : ℝ) ∂P) = (P S).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hne : (∫ _ in E, (1 : ℝ) ∂P) ≠ 0 := by
    rw [hmass]
    exact (ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)).ne'
  intro F
  change Tendsto (fun k => ∫ Z, F Z ∂(cond P (A k))) atTop
    (𝓝 (∫ Z, F Z ∂(cond P E)))
  have hquot (S : Set (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ))) :
      (∫ Z, F Z ∂(cond P S)) = (∫ Z in S, F Z ∂P) / (∫ _ in S, (1 : ℝ) ∂P) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, hmass, ENNReal.toReal_inv, smul_eq_mul,
      div_eq_inv_mul]
  simp_rw [hquot]
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply] at hden
  exact (htests F).div hden hne

/-- The order-only strip law couples below the strip law above a fixed wall.
This Lean limit construction uses the finite-wall monotonicity of
`brownian_strip_avoiding_bridge_ordered_coupling` for Corwin–Hammond Lemma 5.13. -/
theorem brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_wall
    (T : ℝ) (hT : 0 < T) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T))
    (x y X Y : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hXg : ∀ i, g 0 < X i) (hYg : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let L := Fin (n+1) → C(Icc (0 : ℝ) 1, ℝ)
    let A := {Z : L | ∀ u ∈ stripGapSet a b, StrictMono (fun i => Z i u)}
    let B := {Z : L | ∀ u ∈ stripGapSet a b,
      (∀ i, bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ :
        C(Icc (0 : ℝ) T, ℝ)) u < Z i u) ∧ StrictMono (fun i => Z i u)}
    ∃ Q : ProbabilityMeasure (L × L),
      (Q.map Prod.fst : Measure L) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))) A ∧
      (Q.map Prod.snd : Measure L) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) B ∧
      (Q : Measure (L × L)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro L A B
  -- Select a starting wall below both lower endpoints and the fixed wall.
  obtain ⟨m, _, hm⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_isMinOn
    ⟨0, ⟨le_rfl, hT.le⟩⟩ hg
  let c := min (g m) (min (x 0) (y 0))
  obtain ⟨N, hN⟩ := exists_nat_gt (-c)
  have hNneg : -(N : ℝ) < c := neg_lt.mp hN
  have hxN (i : Fin (n + 1)) : -(N : ℝ) < x i :=
    hNneg.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans
      (hx.monotone (Fin.zero_le i)))
  have hyN (i : Fin (n + 1)) : -(N : ℝ) < y i :=
    hNneg.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans
      (hy.monotone (Fin.zero_le i)))
  obtain ⟨K, R, hK, hR, htR⟩ := strip_lowering_limit T hT n N a b ha x y hx hy hxN hyN
  let U : Measure L := cond (Measure.pi fun i =>
    unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) B
  -- Finite-wall monotonicity supplies couplings with the same upper marginal.
  have hcouple (k : ℕ) : ∃ Q : ProbabilityMeasure (L × L),
      Q.map Prod.fst = K k ∧ (Q.map Prod.snd : Measure L) = U ∧
      (Q : Measure (L × L)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
    let w : ℝ → ℝ := fun _ => -((k + N : ℕ) : ℝ)
    have hw : ContinuousOn w (Icc 0 T) := continuousOn_const
    have hk : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    have hwall : ∀ t ∈ Icc 0 T, w t ≤ g t := by
      intro t ht
      exact (neg_le_neg hk).trans (hNneg.le.trans ((min_le_left _ _).trans (hm ht)))
    obtain ⟨Q, h1, h2, ho⟩ := brownian_strip_avoiding_bridge_ordered_coupling T hT n a b ha w g hw
      hg
      x y X Y hx hy hX hY (fun i => (neg_le_neg hk).trans_lt (hxN i))
      (fun i => (neg_le_neg hk).trans_lt (hyN i)) hXg hYg hxx hyy hwall
    exact ⟨Q, ProbabilityMeasure.toMeasure_injective (h1.trans (hK k).symm), h2, ho⟩
  choose Q h1 h2 ho using hcouple
  -- Closedness of pointwise order retains the coupling in the weak limit.
  let S := (Q 0).map Prod.snd
  have hS (k : ℕ) : (Q k).map Prod.snd = S :=
    ProbabilityMeasure.toMeasure_injective ((h2 k).trans (h2 0).symm)
  have htS : Tendsto (fun k => (Q k).map Prod.snd) atTop (𝓝 S) :=
    tendsto_const_nhds.congr (fun k => (hS k).symm)
  obtain ⟨P, hp1, hp2, hpord⟩ := exists_closed_coupling_of_marginal_tendsto Q R S
    (htR.congr fun k => (h1 k).symm) htS
    _ (isClosed_interpolated_order (n + 1) 1) ho
  refine ⟨P, by rw [hp1, hR], ?_, hpord⟩
  rw [hp2]
  exact h2 0

end PathLaws.DL
