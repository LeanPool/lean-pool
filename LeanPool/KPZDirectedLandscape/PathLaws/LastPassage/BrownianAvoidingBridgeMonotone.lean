/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditionedWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkInterpolatedCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.WeakClosedCoupling

/-! Finite rounded approximations for ordered avoiding bridges. -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open MeasureTheory ProbabilityTheory Filter BrownianBridgeGibbs
open PathLaws.AvoidingWalk PathLaws.LastPassage.AiryBridgeGraph
  PathLaws.LastPassage.AiryBridgeCellGluing
open scoped Topology

/-- For full-interval endpoint data, the two rounded avoiding-walk laws admit
ordered couplings on a common final mesh tail. This consumes
`rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit` and
`exists_avoidingWalkInterpolantLaw_ordered_coupling` (Corwin–Hammond §6,
Lemmas 2.6–2.7); it does not provide endpoint-strip comparisons. -/
theorem rounded_avoidingWalk_ordered_coupling_tail
    (T : ℝ) (hT : 0 < T) (n : ℕ)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, g 0 < X i) (hgY : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) :
    ∃ N : ℕ, ∀ k : ℕ,
      ∃ μ : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) ×
          (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ))),
        IsProbabilityMeasure μ ∧
        Measure.map Prod.fst μ = avoidingWalkInterpolantLaw (m := k + N) T hT Set.univ
          (fun t => barrierSite T (k + N) t.val f)
          (fun i => endpointSite T (k + N) 0 (x i.rev))
          (fun i => endpointSite T (k + N) (k + N + 1) (y i.rev))
          (fun t => (t.val : ℤ)) ∧
        Measure.map Prod.snd μ = avoidingWalkInterpolantLaw (m := k + N) T hT Set.univ
          (fun t => barrierSite T (k + N) t.val g)
          (fun i => endpointSite T (k + N) 0 (X i.rev))
          (fun i => endpointSite T (k + N) (k + N + 1) (Y i.rev))
          (fun t => (t.val : ℤ)) ∧
        μ {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  -- Both actual rounded carriers are nonempty after a common finite prefix.
  have ha := (rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit T hT n f hf
    x y hx hy hfx hfy).1
  have hb := (rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit T hT n g hg
    X Y hX hY hgX hgY).1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.and hb)
  refine ⟨N, fun k => ?_⟩
  let m := k + N
  let l := fun i : Fin (n + 1) => endpointSite T m 0 (x i.rev)
  let r := fun i : Fin (n + 1) => endpointSite T m (m + 1) (y i.rev)
  let L := fun i : Fin (n + 1) => endpointSite T m 0 (X i.rev)
  let R := fun i : Fin (n + 1) => endpointSite T m (m + 1) (Y i.rev)
  let b := fun t : Fin (m + 2) => barrierSite T m t.val f
  let c := fun t : Fin (m + 2) => barrierSite T m t.val g
  let p := fun t : Fin (m + 2) => (t.val : ℤ)
  have hcar := hN m (by dsimp [m]; omega)
  have hA : ∃ a, Admissible Set.univ b l r p a := by
    obtain ⟨e, he⟩ := hcar.1
    exact ⟨((admissibleEquivAvoidingWalkCarrier Set.univ b l r p).symm ⟨e, he⟩).val,
      ((admissibleEquivAvoidingWalkCarrier Set.univ b l r p).symm ⟨e, he⟩).property⟩
  have hB : ∃ a, Admissible Set.univ c L R p a := by
    obtain ⟨e, he⟩ := hcar.2
    exact ⟨((admissibleEquivAvoidingWalkCarrier Set.univ c L R p).symm ⟨e, he⟩).val,
      ((admissibleEquivAvoidingWalkCarrier Set.univ c L R p).symm ⟨e, he⟩).property⟩
  -- Common parity rounding preserves endpoint and wall order at each grid node.
  have hl : ∀ i, l i ≤ L i := fun i => bridgeCellSite_mono 0 (by positivity) (hxx i.rev)
  have hr : ∀ i, r i ≤ R i := fun i => bridgeCellSite_mono (m + 1) (by positivity) (hyy i.rev)
  have hw : ∀ t ∈ Set.univ, b t ≤ c t := by
    intro t _
    apply barrierSite_mono T hT m t.val f g
    apply hfg
    have ht := meshTime_mem T hT (m + 1) (by omega) t
    simpa only [meshTime, Nat.cast_add, Nat.cast_one, mul_div_assoc] using ht
  -- Couple the physical interpolants with their full all-times order event.
  exact exists_avoidingWalkInterpolantLaw_ordered_coupling T hT Set.univ b c l r L R p
    hA hB hl hr hw

/-- Transport an ordered physical-time coupling using the row reversal and time map
from `rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit`. -/
theorem ordered_coupling_unit_time (T : ℝ) (hT : 0 < T) (n : ℕ)
    (μ : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ))))
    [IsProbabilityMeasure μ]
    (horder : μ {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1) :
    ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (Q.map Prod.fst : Measure _) = Measure.map
        (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X i.rev)) (Measure.map Prod.fst μ) ∧
      (Q.map Prod.snd : Measure _) = Measure.map
        (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X i.rev)) (Measure.map Prod.snd μ) ∧
      (Q : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
        (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  let U := fun (X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) (i : Fin (n + 1)) =>
    bridgeTimeChange hT (X i.rev)
  have hU : Measurable U := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i.rev)
  let F := fun (z : (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ))) => (U z.1, U z.2)
  have hF : Measurable F := (hU.comp measurable_fst).prodMk (hU.comp measurable_snd)
  let Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))) :=
    ProbabilityMeasure.map ⟨μ, inferInstance⟩ F
  refine ⟨Q, ?_, ?_, ?_⟩
  · -- The first marginal is the transported physical marginal.
    change Measure.map Prod.fst (Measure.map F μ) = Measure.map U (Measure.map Prod.fst μ)
    rw [Measure.map_map measurable_fst hF, Measure.map_map hU measurable_fst]
    rfl
  · -- The second marginal uses the same transport.
    change Measure.map Prod.snd (Measure.map F μ) = Measure.map U (Measure.map Prod.snd μ)
    rw [Measure.map_map measurable_snd hF, Measure.map_map hU measurable_snd]
    rfl
  · -- Order at each physical time implies order at the corresponding unit time.
    change Measure.map F μ {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1
    rw [Measure.map_apply hF (isClosed_interpolated_order (n + 1) 1).measurableSet]
    apply le_antisymm (by calc
      μ _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp)
    calc
      1 = μ {z | ∀ i t, z.1 i t ≤ z.2 i t} := horder.symm
      _ ≤ μ (F ⁻¹' {z | ∀ i t, z.1 i t ≤ z.2 i t}) := by
        apply measure_mono
        intro z hz i t
        exact hz i.rev (bridgeUnitTime hT t)

/-- Corwin–Hammond §6 gives an all-times ordered coupling when the endpoint
pairs and the two continuous finite walls are ordered. Each endpoint pair
strictly clears its own wall. Each marginal conditions on mutual
nonintersection and strict avoidance of its respective wall throughout the
interval. The construction passes through the rounded conditioned weak limits
and a closed-coupling limit. -/
theorem brownian_avoiding_bridge_ordered_coupling
    (T : ℝ) (hT : 0 < T) (n : ℕ)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, g 0 < X i) (hgY : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) :
    let A := {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, bridgeTimeChange hT (⟨fun t => f t.val, hf.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ)) u < Z i u) ∧ ∀ u, StrictMono (fun i => Z i u)}
    let B := {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ)) u < Z i u) ∧ ∀ u, StrictMono (fun i => Z i u)}
    ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (Q.map Prod.fst : Measure _) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))) A ∧
      (Q.map Prod.snd : Measure _) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) B ∧
      (Q : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
        (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro A B
  -- Choose a common mesh tail for feasibility and both weak limits.
  obtain ⟨N, hN⟩ := rounded_avoidingWalk_ordered_coupling_tail T hT n f g hf hg
    x y X Y hx hy hX hY hfx hfy hgX hgY hxx hyy hfg
  obtain ⟨Nf, Kf, Lf, hKf, hLf, hf_lim⟩ :=
    (rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit T hT n f hf
      x y hx hy hfx hfy).2
  obtain ⟨Ng, Kg, Lg, hKg, hLg, hg_lim⟩ :=
    (rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit T hT n g hg
      X Y hX hY hgX hgY).2
  choose μ hμ hμf hμg hμord using hN
  let (k : ℕ) : IsProbabilityMeasure (μ k) := hμ k
  let Q := fun k => Classical.choose (ordered_coupling_unit_time T hT n
    (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))
  have hQ (k : ℕ) := Classical.choose_spec (ordered_coupling_unit_time T hT n
    (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))
  have hfirst (k : ℕ) : (Q k).map Prod.fst = Kf (k + (N + Ng)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Classical.choose (ordered_coupling_unit_time T hT n
      (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))).map Prod.fst :
        Measure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))) = _
    rw [(hQ k).1, hμf, hKf]
    have he : k + (Nf + Ng) + N = k + (N + Ng) + Nf := by omega
    rw [he]
  have hsecond (k : ℕ) : (Q k).map Prod.snd = Kg (k + (N + Nf)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Classical.choose (ordered_coupling_unit_time T hT n
      (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))).map Prod.snd :
        Measure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))) = _
    rw [(hQ k).2.1, hμg, hKg]
    have he : k + (Nf + Ng) + N = k + (N + Nf) + Ng := by omega
    rw [he]
  -- Reindex both limits and retain the closed all-times order in a limiting coupling.
  have ht1 : Tendsto (fun k => (Q k).map Prod.fst) atTop (𝓝 Lf) := by
    convert hf_lim.comp (tendsto_add_atTop_nat (N + Ng)) using 1
    funext k
    exact hfirst k
  have ht2 : Tendsto (fun k => (Q k).map Prod.snd) atTop (𝓝 Lg) := by
    convert hg_lim.comp (tendsto_add_atTop_nat (N + Nf)) using 1
    funext k
    exact hsecond k
  obtain ⟨P, hp1, hp2, hpord⟩ := exists_closed_coupling_of_marginal_tendsto
    Q Lf Lg ht1 ht2 _ (isClosed_interpolated_order (n + 1) 1) (fun k => (hQ k).2.2)
  exact ⟨P, by rw [hp1, hLf], by rw [hp2, hLg], hpord⟩

private theorem finite_paths_bounded_below (n : ℕ)
    (Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ b : ℝ, ∀ i u, b < Z i u := by
  classical
  -- The sum of the finitely many uniform norms bounds every coordinate.
  refine ⟨-(∑ i, ‖Z i‖) - 1, ?_⟩
  intro i u
  have hi : ‖Z i‖ ≤ ∑ j, ‖Z j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (Z j)) (Finset.mem_univ i)
  have hu := (Z i).norm_coe_le_norm u
  rw [Real.norm_eq_abs] at hu
  have hl := (abs_le.mp hu).1
  linarith

private theorem lowering_wall_eventually_below (n : ℕ)
    (Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ i u, -(k : ℝ) < Z i u := by
  -- A sufficiently negative constant lies below the uniform lower bound.
  obtain ⟨b, hb⟩ := finite_paths_bounded_below n Z
  obtain ⟨N, hN⟩ := exists_nat_gt (-b)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  intro i u
  have hz := hb i u
  linarith

private theorem lowering_wall_indicator_eventually (n : ℕ)
    (Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))
    (test : (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) :
    ∀ᶠ k : ℕ in atTop,
      ({X | (∀ i u, -(k : ℝ) < X i u) ∧
          ∀ u, StrictMono (fun i => X i u)} : Set _).indicator test Z =
        ({X | ∀ u, StrictMono (fun i => X i u)} : Set _).indicator test Z := by
  classical
  -- Once the wall is below every path, only the order event remains.
  filter_upwards [lowering_wall_eventually_below n Z] with k hk
  by_cases ho : ∀ u, StrictMono (fun i => Z i u)
  · have ha : Z ∈ {X | (∀ i u, -(k : ℝ) < X i u) ∧
        ∀ u, StrictMono (fun i => X i u)} := ⟨hk, ho⟩
    have hb : Z ∈ {X | ∀ u, StrictMono (fun i => X i u)} := ho
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
  · have ha : Z ∉ {X | (∀ i u, -(k : ℝ) < X i u) ∧
        ∀ u, StrictMono (fun i => X i u)} := fun h => ho h.2
    have hb : Z ∉ {X | ∀ u, StrictMono (fun i => X i u)} := ho
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]

private theorem lowering_wall_conditioned_tendsto
    (T : ℝ) (hT : 0 < T) (n N : ℕ) (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxN : ∀ i, -(N : ℝ) < x i) (hyN : ∀ i, -(N : ℝ) < y i) :
    let P := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))
    let A := fun k : ℕ => {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, -((k + N : ℕ) : ℝ) < Z i u) ∧ ∀ u, StrictMono (fun i => Z i u)}
    let E := {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => Z i u)}
    ∃ K : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)),
      ∃ L : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ k, (K k : Measure _) = cond P (A k)) ∧ (L : Measure _) = cond P E ∧
      Tendsto K atTop (𝓝 L) := by
  intro P A E
  let w (k : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (-((k + N : ℕ) : ℝ))
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_normalizedBridge_avoiding (w k)
  have hE : MeasurableSet E := measurableSet_ordered_paths
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  -- The common starting wall ensures positive acceptance at every later wall.
  have hpos (k : ℕ) : 0 < P (A k) := by
    have hk : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    exact normalized_ordered_bridge_above_wall_pos (Nat.succ_pos n) ⟨T, hT.le⟩ hT
      x y hx hy (w k)
      ((neg_le_neg hk).trans_lt (hxN 0)) ((neg_le_neg hk).trans_lt (hyN 0))
  have hEpos : 0 < P E :=
    (hpos 0).trans_le (measure_mono (fun _ h => h.2))
  let K (k : ℕ) : ProbabilityMeasure _ :=
    ⟨cond P (A k), cond_isProbabilityMeasure (hpos k).ne'⟩
  let L : ProbabilityMeasure _ := ⟨cond P E, cond_isProbabilityMeasure hEpos.ne'⟩
  refine ⟨K, L, fun _ => rfl, rfl, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  -- The bounded test supplies an integrable constant majorant for the indicators.
  have htests (F : BoundedContinuousFunction (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ℝ) :
      Tendsto (fun k => ∫ Z in A k, F Z ∂P) atTop (𝓝 (∫ Z in E, F Z ∂P)) := by
    simp only [← integral_indicator (hA _), ← integral_indicator hE]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · exact fun k => (F.continuous.measurable.indicator (hA k)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => Eventually.of_forall fun Z =>
        (norm_indicator_le_norm_self _ _).trans (F.norm_coe_le_norm Z)
    · apply Eventually.of_forall
      intro Z
      exact tendsto_const_nhds.congr'
        (((tendsto_add_atTop_nat N).eventually
          (lowering_wall_indicator_eventually n Z F)).mono fun _ h => h.symm)
  -- The constant-one test gives the acceptance masses in the two normalizations.
  have hden := htests (1 : BoundedContinuousFunction (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ℝ)
  have hmass (S : Set (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))) :
      (∫ _ in S, (1 : ℝ) ∂P) = (P S).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hne : (∫ _ in E, (1 : ℝ) ∂P) ≠ 0 := by
    rw [hmass]
    exact (ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)).ne'
  intro F
  have hnorm (k : ℕ) := (integral_normalized_avoiding_restriction P (w k) F (hpos k)
    (F.integrable (μ := P)).integrableOn (integrable_const 1)).2
  -- Identify the no-wall law by the same restriction and inverse-mass formula.
  change Tendsto (fun k => ∫ Z, F Z ∂(cond P (A k))) atTop
    (𝓝 (∫ Z, F Z ∂(cond P E)))
  have hlim : (∫ Z, F Z ∂(cond P E)) =
      (∫ Z in E, F Z ∂P) / (∫ _ in E, (1 : ℝ) ∂P) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, hmass, ENNReal.toReal_inv, smul_eq_mul,
      div_eq_inv_mul]
  rw [hlim]
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply] at hden
  exact ((htests F).div hden hne).congr' (Eventually.of_forall fun k => (hnorm k).symm)

/-- The full-interval no-wall laws conditioned on strict all-times order admit
an ordered coupling when both endpoint pairs are coordinatewise ordered. This
is a Lean derivation: lower a common constant wall to negative infinity and
apply `brownian_avoiding_bridge_ordered_coupling` at each finite wall. The
proper-wall input is Corwin–Hammond §6; Proposition 5.6 is a downstream
equal-endpoint application of the mixed result and invokes Lemma 2.6.
Endpoint-strip cases for Lemmas 5.9 and 5.13 are tracked separately. -/
theorem brownian_avoiding_bridge_ordered_coupling_no_wall
    (T : ℝ) (hT : 0 < T) (n : ℕ)
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let E := {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => Z i u)}
    ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (Q.map Prod.fst : Measure _) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))) E ∧
      (Q.map Prod.snd : Measure _) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) E ∧
      (Q : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro E
  -- Start below the lowest endpoints of the lower ensemble and hence below both.
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-x 0) (-y 0))
  have hxN (i : Fin (n + 1)) : -(N : ℝ) < x i := by
    have h := (le_max_left (-x 0) (-y 0)).trans_lt hN
    exact (neg_lt.mp h).trans_le (hx.monotone (Fin.zero_le i))
  have hyN (i : Fin (n + 1)) : -(N : ℝ) < y i := by
    have h := (le_max_right (-x 0) (-y 0)).trans_lt hN
    exact (neg_lt.mp h).trans_le (hy.monotone (Fin.zero_le i))
  have hXN i := (hxN i).trans_le (hxx i)
  have hYN i := (hyN i).trans_le (hyy i)
  obtain ⟨K, L, hK, hL, htL⟩ := lowering_wall_conditioned_tendsto T hT n N x y hx hy hxN hyN
  obtain ⟨J, M, hJ, hM, htM⟩ := lowering_wall_conditioned_tendsto T hT n N X Y hX hY hXN hYN
  -- Couple at each common wall and identify the unit-time marginals.
  have hcouple (k : ℕ) : ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      Q.map Prod.fst = K k ∧ Q.map Prod.snd = J k ∧
      (Q : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
    let f : ℝ → ℝ := fun _ => -((k + N : ℕ) : ℝ)
    have hf : ContinuousOn f (Set.Icc 0 T) := continuousOn_const
    have hk : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    obtain ⟨Q, h1, h2, ho⟩ := brownian_avoiding_bridge_ordered_coupling T hT n f f hf hf
      x y X Y hx hy hX hY (fun i => (neg_le_neg hk).trans_lt (hxN i))
      (fun i => (neg_le_neg hk).trans_lt (hyN i)) (fun i => (neg_le_neg hk).trans_lt (hXN i))
      (fun i => (neg_le_neg hk).trans_lt (hYN i)) hxx hyy (fun _ _ => le_rfl)
    exact ⟨Q, ProbabilityMeasure.toMeasure_injective (h1.trans (hK k).symm),
      ProbabilityMeasure.toMeasure_injective (h2.trans (hJ k).symm), ho⟩
  -- The existing closed all-times order survives the marginal limits.
  choose Q h1 h2 ho using hcouple
  obtain ⟨P, hp1, hp2, hpord⟩ := exists_closed_coupling_of_marginal_tendsto Q L M
    (htL.congr fun k => (h1 k).symm) (htM.congr fun k => (h2 k).symm)
    _ (isClosed_interpolated_order (n + 1) 1) ho
  exact ⟨P, by rw [hp1, hL], by rw [hp2, hM], hpord⟩

/-- For full-interval endpoint data, the order-only law at the lower endpoints
couples monotonically to the law above a fixed continuous finite wall at the
upper endpoints, assuming coordinatewise endpoint order and strict clearance
of the upper endpoints. This is a Lean derivation: lower a constant wall below
the lower endpoints and the fixed wall, then apply
`brownian_avoiding_bridge_ordered_coupling` and pass to the lower-wall limit.
Proposition 5.6 is a downstream equal-endpoint application of this mixed result
and invokes Lemma 2.6. Endpoint-strip cases for Lemmas 5.9 and 5.13 are tracked
separately. -/
theorem brownian_avoiding_bridge_ordered_coupling_no_wall_to_wall
    (T : ℝ) (hT : 0 < T) (n : ℕ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hXg : ∀ i, g 0 < X i) (hYg : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let E := {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono (fun i => Z i u)}
    let B := {Z : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ)) u < Z i u) ∧ ∀ u, StrictMono (fun i => Z i u)}
    ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (Q.map Prod.fst : Measure _) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))) E ∧
      (Q.map Prod.snd : Measure _) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) B ∧
      (Q : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro E B
  -- Put the lowering sequence below the fixed wall and the two lower endpoint vectors.
  obtain ⟨m, _, hm⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_isMinOn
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
  obtain ⟨K, L, hK, hL, htL⟩ := lowering_wall_conditioned_tendsto T hT n N x y hx hy hxN hyN
  let U : Measure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) B
  -- The finite-wall coupling always has the same upper marginal U.
  have hcouple (k : ℕ) : ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      Q.map Prod.fst = K k ∧ (Q.map Prod.snd : Measure _) = U ∧
      (Q : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) ×
        (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
    let w : ℝ → ℝ := fun _ => -((k + N : ℕ) : ℝ)
    have hw : ContinuousOn w (Set.Icc 0 T) := continuousOn_const
    have hk : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    have hwall : ∀ t ∈ Set.Icc 0 T, w t ≤ g t := by
      intro t ht
      exact (neg_le_neg hk).trans
        (hNneg.le.trans ((min_le_left _ _).trans (hm ht)))
    obtain ⟨Q, h1, h2, ho⟩ := brownian_avoiding_bridge_ordered_coupling T hT n w g hw hg
      x y X Y hx hy hX hY (fun i => (neg_le_neg hk).trans_lt (hxN i))
      (fun i => (neg_le_neg hk).trans_lt (hyN i)) hXg hYg hxx hyy hwall
    exact ⟨Q, ProbabilityMeasure.toMeasure_injective (h1.trans (hK k).symm), h2, ho⟩
  choose Q h1 h2 ho using hcouple
  -- The lower marginal tends to the order-only law while the upper marginal stays fixed.
  let R := (Q 0).map Prod.snd
  have hR (k : ℕ) : (Q k).map Prod.snd = R :=
    ProbabilityMeasure.toMeasure_injective ((h2 k).trans (h2 0).symm)
  have htR : Tendsto (fun k => (Q k).map Prod.snd) atTop (𝓝 R) :=
    tendsto_const_nhds.congr (fun k => (hR k).symm)
  obtain ⟨P, hp1, hp2, hpord⟩ := exists_closed_coupling_of_marginal_tendsto Q L R
    (htL.congr fun k => (h1 k).symm) htR
    _ (isClosed_interpolated_order (n + 1) 1) ho
  refine ⟨P, by rw [hp1, hL], ?_, hpord⟩
  rw [hp2]
  exact h2 0

end PathLaws.DL
