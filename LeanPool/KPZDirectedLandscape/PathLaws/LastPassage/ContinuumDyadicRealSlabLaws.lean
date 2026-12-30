/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence

/-! # Continuum dyadic real slab laws -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- The whole spatial slab varies continuously with its strict endpoints. This
compact-open continuity argument supplies a detail in the real-time transfer
implicit after DOV Definition 10.1 (DOV `D:directed-landscape`). -/
theorem continuous_continuumLandscapeSlab_endpoints (g : C(X, ℝ)) :
    Continuous (fun p : {p : ℝ × ℝ // p.1 < p.2} =>
      continuumLandscapeSlab p.val.1 p.val.2 p.property g) := by
  -- The uncurried map evaluates g at the continuously varying strict-time point.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : {p : ℝ × ℝ // p.1 < p.2} × (ℝ × ℝ) =>
    g (continuumMetricPoint q.2.1 q.2.2 q.1.val.1 q.1.val.2 q.1.property))
  apply g.continuous.comp
  unfold continuumMetricPoint
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd
  · exact continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)
  · exact continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)

/-- Scaling a fixed spatial sheet varies continuously with positive duration.
This compact-open continuity argument supplies a detail in the real-time
marginal transfer implicit after DOV Definition 10.1 (DOV `D:directed-landscape`). -/
theorem continuous_continuumLandscapeScaleSheet_duration (f : C(ℝ × ℝ, ℝ)) :
    Continuous (fun d : {d : ℝ // 0 < d} => continuumLandscapeScaleSheet d.val d.property f) := by
  -- Positive durations keep both real-power factors continuous.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : {d : ℝ // 0 < d} × (ℝ × ℝ) =>
    q.1.val ^ ((1 : ℝ) / 3) * f
      (q.2.1 * q.1.val ^ (-(2 : ℝ) / 3), q.2.2 * q.1.val ^ (-(2 : ℝ) / 3)))
  have hd : Continuous (fun q : {d : ℝ // 0 < d} × (ℝ × ℝ) => q.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hp (r : ℝ) : Continuous (fun q : {d : ℝ // 0 < d} × (ℝ × ℝ) => q.1.val ^ r) :=
    hd.rpow_const (fun q => Or.inl (ne_of_gt q.1.property))
  exact (hp _).mul (f.continuous.comp
    ((continuous_fst.comp continuous_snd |>.mul (hp _)).prodMk
      (continuous_snd.comp continuous_snd |>.mul (hp _))))

/-- The common dyadic floor approximation converges to every real time,
including negative times. The floor sequence implements the off-grid transfer
left implicit after Definition 10.1; DOV `L:landscape-S` supplies the dyadic
grid process and its laws. -/
theorem tendsto_dyadicClock_floor (t : ℝ) :
    Tendsto (fun k : ℕ => (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k)
      atTop (𝓝 t) := by
  -- The dyadic mesh tends to zero.
  have hmesh : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  have hlower : Tendsto (fun k : ℕ => t - ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hmesh
  -- The integer floor lies within one mesh of the original time.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
  · intro k
    have hp : 0 < (2 : ℝ) ^ k := by positivity
    have h := Int.sub_one_lt_floor ((2 : ℝ) ^ k * t)
    apply (le_div_iff₀ hp).2
    have hinv : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = 1 := inv_mul_cancel₀ (ne_of_gt hp)
    nlinarith only [h, hinv]
  · intro k
    have hp : 0 < (2 : ℝ) ^ k := by positivity
    have h := Int.floor_le ((2 : ℝ) ^ k * t)
    apply (div_le_iff₀ hp).2
    nlinarith only [h]

/-- A common dyadic floor preserves the weak order of endpoints, as needed for
the off-grid transfer left implicit after DOV Definition 10.1. `L:landscape-S`
supplies the dyadic grid process and its laws. -/
theorem dyadicClock_floor_mono (k : ℕ) :
    Monotone (fun t : ℝ => (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (2 : ℝ) ^ k))

/-- Every value of the common dyadic floor is a dyadic clock in the grid used
for the transfer left implicit after DOV Definition 10.1; `L:landscape-S`
supplies the dyadic grid process and its laws. -/
theorem dyadicClock_floor_mem (k : ℕ) (t : ℝ) :
    ∃ i : ℤ, (2 : ℝ) ^ k * ((⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k) = i := by
  refine ⟨⌊(2 : ℝ) ^ k * t⌋, ?_⟩
  have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Every finite family of strict intervals stays strict at sufficiently fine
common dyadic resolution. This common-floor step implements the off-grid
transfer left implicit after DOV Definition 10.1; `L:landscape-S` supplies the
dyadic grid process and its laws. -/
theorem eventually_dyadicClock_floor_strict (k : ℕ) (t s : Fin k → ℝ)
    (hts : ∀ i, t i < s i) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      (⌊(2 : ℝ) ^ n * t i⌋ : ℝ) / (2 : ℝ) ^ n <
        (⌊(2 : ℝ) ^ n * s i⌋ : ℝ) / (2 : ℝ) ^ n := by
  -- Finiteness permits one resolution for every interval, including the empty family.
  apply Filter.eventually_all.mpr
  intro i
  exact (tendsto_dyadicClock_floor (t i)).eventually_lt
    (tendsto_dyadicClock_floor (s i)) (hts i)

/-- Whole-sheet independence passes to a limit when the finite vector of sheets
converges almost surely in the product of compact-open whole-sheet spaces. The
helper applies `tendstoInDistribution_of_ae_tendsto`, then
`finite_product_law_of_tendsto` to identify the limiting joint law as the
product of its limiting marginal laws. This is the product-limit detail used
to supply the real-time transfer implicit after DOV Definition 10.1; that
definition states the target and `L:landscape-S` supplies the dyadic laws
(DOV `D:directed-landscape`). -/
theorem wholeSheet_independent_of_pointwise_limit {ι : Type} [Finite ι]
    (P : ProbabilityMeasure C(X, ℝ))
    (F : ℕ → C(X, ℝ) → ι → C(ℝ × ℝ, ℝ))
    (G : C(X, ℝ) → ι → C(ℝ × ℝ, ℝ))
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlim : ∀ᵐ g ∂P.toMeasure, Tendsto (fun n => F n g) atTop (𝓝 (G g)))
    (hind : ∀ n, iIndepFun (fun i g => F n g i) P.toMeasure) :
    iIndepFun (fun i g => G g i) P.toMeasure := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have ht : TendstoInDistribution F atTop G (fun _ => P.toMeasure) P.toMeasure :=
    tendstoInDistribution_of_ae_tendsto (fun n => (hF n).aemeasurable)
      hG.aemeasurable hlim
  let Q : ℕ → ProbabilityMeasure (ι → C(ℝ × ℝ, ℝ)) :=
    fun n => ⟨P.toMeasure.map (F n), inferInstance⟩
  let L : ProbabilityMeasure (ι → C(ℝ × ℝ, ℝ)) := ⟨P.toMeasure.map G, inferInstance⟩
  let q := fun i n => (Q n).map (fun v => v i)
  let l := fun i => L.map (fun v => v i)
  -- Coordinate projections give the marginal weak limits.
  have hq (i : ι) : Tendsto (q i) atTop (𝓝 (l i)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht.tendsto
      (continuous_apply i)
  -- The independent approximating sheets have the finite product law.
  have hp : ∀ᶠ n in atTop, Q n = ProbabilityMeasure.pi (fun i => q i n) := by
    apply Filter.Eventually.of_forall
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change P.toMeasure.map (F n) = Measure.pi (fun i => ((Q n).map (fun v => v i)).toMeasure)
    rw [← Measure.infinitePi_eq_pi]
    have hi := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i =>
        (measurable_pi_apply i).comp (hF n))).mp (hind n)
    change P.toMeasure.map (F n) = Measure.infinitePi _ at hi
    rw [hi]
    congr 1
    funext i
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (hF n).aemeasurable).symm
  have hm := congrArg ProbabilityMeasure.toMeasure
    (finite_product_law_of_tendsto Q q L l ht.tendsto hq hp)
  -- Identify the limiting coordinate laws and recover independence.
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => (measurable_pi_apply i).comp hG)).mpr
  change P.toMeasure.map G = Measure.infinitePi (fun i => P.toMeasure.map (fun g => G g i))
  change P.toMeasure.map G = Measure.pi (fun i => (L.map (fun v => v i)).toMeasure) at hm
  rw [← Measure.infinitePi_eq_pi] at hm
  rw [hm]
  apply congrArg Measure.infinitePi
  funext i
  exact AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    hG.aemeasurable

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "Endpoints" => {p : ℝ × ℝ // Prod.fst p < Prod.snd p}
local notation "Duration" => {d : ℝ // 0 < d}

private noncomputable def floorDyadicClock (n : ℕ) (t : ℝ) : DyadicClock :=
  ⟨(⌊(2 : ℝ) ^ n * t⌋ : ℝ) / (2 : ℝ) ^ n, ⟨n, dyadicClock_floor_mem n t⟩⟩

private theorem measurable_slab (p : Endpoints) :
    Measurable (continuumLandscapeSlab p.val.1 p.val.2 p.property) := by
  unfold continuumLandscapeSlab
  exact (ContinuousMap.continuous_precomp _).measurable

private theorem measurable_scaleSheet (d : Duration) :
    Measurable (continuumLandscapeScaleSheet d.val d.property) := by
  unfold continuumLandscapeScaleSheet
  exact ((continuous_const_smul (d.val ^ ((1 : ℝ) / 3))).comp
    (ContinuousMap.continuous_precomp _)).measurable

private theorem tendsto_slab_map (Q : ProbabilityMeasure C(X, ℝ))
    (p : ℕ → Endpoints) (q : Endpoints) (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => Q.map (continuumLandscapeSlab (p n).val.1 (p n).val.2 (p n).property))
      atTop (𝓝 (Q.map (continuumLandscapeSlab q.val.1 q.val.2 q.property))) := by
  -- Whole slabs converge sample by sample in the compact-open topology.
  let F (r : Endpoints) : C(X, ℝ) → Sheet := continuumLandscapeSlab r.val.1 r.val.2 r.property
  change Tendsto (fun n => Q.map (F (p n))) atTop (𝓝 (Q.map (F q)))
  have h : TendstoInDistribution (fun n => F (p n)) atTop (F q)
      (fun _ => Q.toMeasure) Q.toMeasure :=
    tendstoInDistribution_of_ae_tendsto (fun n => (measurable_slab (p n)).aemeasurable)
      (measurable_slab q).aemeasurable
      (Eventually.of_forall fun g =>
        ((continuous_continuumLandscapeSlab_endpoints g).tendsto q).comp hp)
  exact h.tendsto

private theorem tendsto_scaleSheet_map (σ : ProbabilityMeasure Sheet)
    (d : ℕ → Duration) (e : Duration) (hd : Tendsto d atTop (𝓝 e)) :
    Tendsto (fun n => σ.map (continuumLandscapeScaleSheet (d n).val (d n).property))
      atTop (𝓝 (σ.map (continuumLandscapeScaleSheet e.val e.property))) := by
  -- Scaling a sample sheet is continuous at the limiting positive duration.
  let S (r : Duration) : Sheet → Sheet := continuumLandscapeScaleSheet r.val r.property
  change Tendsto (fun n => σ.map (S (d n))) atTop (𝓝 (σ.map (S e)))
  have h : TendstoInDistribution (fun n => S (d n)) atTop (S e)
      (fun _ => σ.toMeasure) σ.toMeasure :=
    tendstoInDistribution_of_ae_tendsto (fun n => (measurable_scaleSheet (d n)).aemeasurable)
      (measurable_scaleSheet e).aemeasurable
      (Eventually.of_forall fun f =>
        ((continuous_continuumLandscapeScaleSheet_duration f).tendsto e).comp hd)
  exact h.tendsto

private theorem dyadic_slab_map_eq (σ : ProbabilityMeasure Sheet)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I)
    (I : DyadicInterval) :
    (P.map G).map (continuumLandscapeSlab I.val.1.val I.val.2.val I.property) =
      σ.map (continuumLandscapeScaleSheet (I.val.2.val - I.val.1.val)
          (sub_pos.mpr I.property)) := by
  let p : Endpoints := ⟨(I.val.1.val, I.val.2.val), I.property⟩
  let F : C(X, ℝ) → Sheet := continuumLandscapeSlab p.val.1 p.val.2 p.property
  apply ProbabilityMeasure.toMeasure_injective
  change (P.toMeasure.map G).map F =
    σ.toMeasure.map (continuumLandscapeScaleSheet (I.val.2.val - I.val.1.val)
        (sub_pos.mpr I.property))
  -- Agreement identifies the pushed-forward slab with the original dyadic coordinate.
  calc
    (P.toMeasure.map G).map F = P.toMeasure.map (F ∘ G) :=
      Measure.map_map (measurable_slab p) hG
    _ = P.toMeasure.map (fun f => f I) := Measure.map_congr (hAgree.mono fun f hf => hf I)
    _ = _ := hP.1 I

/-- DOV Definition 10.1 clause I states the real-time marginal target. This
theorem supplies the transfer left implicit after that definition: the dyadic
marginal input comes from `L:landscape-S`, represented by
`IsDyadicLandscapeLaw`, and agreement with the continuous extension identifies
the approximating slab laws (DOV `D:directed-landscape`). -/
theorem continuumLandscapeSlab_map_of_dyadicLaw (σ : ProbabilityMeasure Sheet)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I) :
    ∀ (t s : ℝ) (hts : t < s),
      (P.map G).toMeasure.map (continuumLandscapeSlab t s hts) =
        σ.toMeasure.map (continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts)) := by
  intro t s hts
  -- Shift the floor sequence so that every approximating interval is strict.
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_dyadicClock_floor t).eventually_lt (tendsto_dyadicClock_floor s) hts)
  let hstrict (n : ℕ) :
      (floorDyadicClock (n + N) t).val < (floorDyadicClock (n + N) s).val :=
    hN (n + N) (Nat.le_add_left N n)
  let I (n : ℕ) : DyadicInterval :=
    ⟨(floorDyadicClock (n + N) t, floorDyadicClock (n + N) s), hstrict n⟩
  let p (n : ℕ) : Endpoints := ⟨((I n).val.1.val, (I n).val.2.val), (I n).property⟩
  let q : Endpoints := ⟨(t, s), hts⟩
  have hp : Tendsto p atTop (𝓝 q) := by
    apply tendsto_subtype_rng.mpr
    exact ((tendsto_dyadicClock_floor t).comp (tendsto_add_atTop_nat N)).prodMk_nhds
      ((tendsto_dyadicClock_floor s).comp (tendsto_add_atTop_nat N))
  -- The duration is the difference of the same endpoints and stays positive.
  let duration (r : Endpoints) : Duration :=
    ⟨r.val.2 - r.val.1, sub_pos.mpr r.property⟩
  have hc : Continuous duration := by
    apply Continuous.subtype_mk
    exact (continuous_snd.comp continuous_subtypeVal).sub
      (continuous_fst.comp continuous_subtypeVal)
  let Q : ProbabilityMeasure C(X, ℝ) := P.map G
  let A (n : ℕ) : ProbabilityMeasure Sheet :=
    Q.map (continuumLandscapeSlab (p n).val.1 (p n).val.2 (p n).property)
  let B (n : ℕ) : ProbabilityMeasure Sheet :=
    σ.map (continuumLandscapeScaleSheet (duration (p n)).val (duration (p n)).property)
  let L : ProbabilityMeasure Sheet := Q.map (continuumLandscapeSlab t s hts)
  let R : ProbabilityMeasure Sheet :=
    σ.map (continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts))
  -- The two weak limits come from one sequence of exact dyadic marginal laws.
  have hA : Tendsto A atTop (𝓝 L) := tendsto_slab_map Q p q hp
  have hB : Tendsto B atTop (𝓝 R) :=
    tendsto_scaleSheet_map σ (duration ∘ p) (duration q) ((hc.tendsto q).comp hp)
  have hAB (n : ℕ) : A n = B n := dyadic_slab_map_eq σ P hP G hG hAgree (I n)
  have hLR : L = R := tendsto_nhds_unique hA (hB.congr fun n => (hAB n).symm)
  exact congrArg ProbabilityMeasure.toMeasure hLR

private theorem iIndepFun_sheet_map {k : ℕ} (P : ProbabilityMeasure DyadicLandscape)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (F : Fin k → C(X, ℝ) → Sheet) (hF : ∀ i, Measurable (F i))
    (h : iIndepFun (fun i => F i ∘ G) P.toMeasure) :
    iIndepFun F (P.map G).toMeasure := by
  -- Pushforward composition identifies the joint law and every marginal law.
  have hj : Measurable (fun g i => F i g) := Measurable.of_eval hF
  have hm (i : Fin k) : (P.toMeasure.map G).map (F i) =
      P.toMeasure.map (F i ∘ G) := Measure.map_map (hF i) hG
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hF).mpr
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hj hG, hm]
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hF i).comp hG)).mp h

/-- DOV Definition 10.1 clause II states the real-time independent-slab target.
This theorem supplies the transfer left implicit after that definition:
`L:landscape-S` supplies the dyadic independence input represented by
`IsDyadicLandscapeLaw`, agreement identifies each approximating slab family,
and `wholeSheet_independent_of_pointwise_limit` passes its finite product law
to the compact-open whole-sheet limit (DOV `D:directed-landscape`). -/
theorem continuumLandscapeSlabs_independent_of_dyadicLaw (σ : ProbabilityMeasure Sheet)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I) :
    ∀ (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i),
      (∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) →
      iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g)
        (P.map G).toMeasure := by
  intro k t s hts hsep
  -- One shift and one floor at each resolution work for the entire family.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_dyadicClock_floor_strict k t s hts)
  let hstrict (n : ℕ) (i : Fin k) :
      (floorDyadicClock (n + N) (t i)).val < (floorDyadicClock (n + N) (s i)).val :=
    hN (n + N) (Nat.le_add_left N n) i
  let I (n : ℕ) (i : Fin k) : DyadicInterval :=
    ⟨(floorDyadicClock (n + N) (t i), floorDyadicClock (n + N) (s i)), hstrict n i⟩
  let p (n : ℕ) (i : Fin k) : Endpoints := ⟨((I n i).val.1.val, (I n i).val.2.val),
      (I n i).property⟩
  let q (i : Fin k) : Endpoints := ⟨(t i, s i), hts i⟩
  have hp (i : Fin k) : Tendsto (fun n => p n i) atTop (𝓝 (q i)) := by
    apply tendsto_subtype_rng.mpr
    exact ((tendsto_dyadicClock_floor (t i)).comp (tendsto_add_atTop_nat N)).prodMk_nhds
      ((tendsto_dyadicClock_floor (s i)).comp (tendsto_add_atTop_nat N))
  have hsepI (n : ℕ) (i j : Fin k) (hij : i ≠ j) :
      (I n i).val.2.val ≤ (I n j).val.1.val ∨ (I n j).val.2.val ≤ (I n i).val.1.val :=
    (hsep i j hij).imp (fun h => dyadicClock_floor_mono (n + N) h)
      (fun h => dyadicClock_floor_mono (n + N) h)
  let Q : ProbabilityMeasure C(X, ℝ) := P.map G
  let F (r : Fin k → Endpoints) (g : C(X, ℝ)) (i : Fin k) : Sheet :=
    continuumLandscapeSlab (r i).val.1 (r i).val.2 (r i).property g
  have hF (r : Fin k → Endpoints) : Measurable (F r) :=
    Measurable.of_eval fun i => measurable_slab (r i)
  -- Agreement transfers independence from the dyadic coordinates to each approximating family.
  have hind (n : ℕ) : iIndepFun (fun i g => F (p n) g i) Q.toMeasure := by
    apply iIndepFun_sheet_map P G hG _ (fun i => measurable_slab (p n i))
    apply (hP.2.1 k (I n) (hsepI n)).congr
    intro i
    exact hAgree.mono fun f hf => (hf (I n i)).symm
  -- Coordinatewise convergence is convergence of the entire finite vector of sheets.
  have hlim : ∀ᵐ g ∂Q.toMeasure, Tendsto (fun n => F (p n) g) atTop (𝓝 (F q g)) :=
    Eventually.of_forall fun g => tendsto_pi_nhds.mpr fun i =>
      ((continuous_continuumLandscapeSlab_endpoints g).tendsto (q i)).comp (hp i)
  exact wholeSheet_independent_of_pointwise_limit Q (fun n => F (p n)) (F q)
    (fun n => hF (p n)) (hF q) hlim hind

end PathLaws.DL
