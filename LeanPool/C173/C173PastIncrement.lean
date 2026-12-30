/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PhysicalGridTilt
public import LeanPool.C173.C173PhysicalIncrement
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

/-! Recover a measurable past version of the driving increment from the physical state. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace C173.Call01

attribute [local instance] Measure.Subtype.measureSpace

private theorem joint_version {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {ι : Type*} [Finite ι] {f : Ioc a b → Ω → Vec ι}
    (hf : ∀ u, Measurable (f u)) :
    ∃ U : Ω × Ioc a b → Vec ι, Measurable U ∧
      ∀ w, Continuous (fun u ↦ f u w) → ∀ u, U (w, u) = f u w := by
  let : Fintype ι := Fintype.ofFinite ι
  let hId : StronglyMeasurable (id : Ioc a b → Ioc a b) := stronglyMeasurable_id
  let step (n : ℕ) (p : Ω × Ioc a b) := f (hId.approx n p.2) p.1
  have hstep (n : ℕ) : Measurable (step n) := by
    let u : Ω × (hId.approx n).range → Vec ι := fun p ↦ f p.2 p.1
    have hu : Measurable u := measurable_from_prod_countable_left fun j ↦ hf j
    change Measurable (u ∘ fun p : Ω × Ioc a b ↦
      (p.1, ⟨hId.approx n p.2, SimpleFunc.mem_range_self _ _⟩))
    refine hu.comp (measurable_fst.prodMk ?_)
    exact ((hId.approx n).measurable.comp measurable_snd).subtype_mk
  let U (p : Ω × Ioc a b) := limUnder atTop (fun n ↦ step n p)
  refine ⟨U, (StronglyMeasurable.limUnder (fun n ↦ (hstep n).stronglyMeasurable)).measurable, ?_⟩
  intro w hw u
  exact ((hw.tendsto u).comp (hId.tendsto_approx u)).limUnder_eq

private theorem measurable_time_integral {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {ι : Type*} [Fintype ι] {U : Ω × Ioc a b → Vec ι}
    (hU : Measurable U) : Measurable (fun w ↦ ∫ s : Ioc a b, U (w, s)) := by
  have hfinite : IsFiniteMeasure (volume : Measure (Ioc a b)) := by
    refine ⟨?_⟩
    change (Measure.comap (Subtype.val : Ioc a b → ℝ) volume) univ < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtypeVal measurableSet_Ioc).measurableSet_image'
      volume MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  exact hU.stronglyMeasurable.integral_prod_right'.measurable

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The actual Brownian increment has a right-endpoint measurable version.
Adaptedness is needed only for the physical state, as in the printed model. -/
theorem raw_increment_has_past_version {P : Measure Ω} {K : ι → ι → ℝ} {g h : Vec ι}
    {T : ℝ} (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {t s : ℝ≥0} (hts : t < s) :
    ∃ Y : Ω → Vec ι, Measurable[path.past (s : ℝ)] Y ∧ rawIncrement path t s =ᵐ[P] Y := by
  let a : ℝ := t
  let b : ℝ := s
  let X := path.state
  let f (u : Ioc a b) (w : Ω) := quarticForce K g h (X u w)
  have ha : 0 ≤ a := NNReal.coe_nonneg _
  have hab : a < b := by exact_mod_cast hts
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hforce : Continuous (quarticForce K g h) := by
    apply continuous_pi
    intro i
    simpa only [quarticForce_eq_eval] using
      MvPolynomial.continuous_eval (ScalarExtractor.force K g h i)
  have hstate (u : ℝ) (hu : 0 ≤ u) (hub : u ≤ b) : Measurable[path.past b] (X u) :=
    (path.adapted u hu).mono (path.past_mono hu hb.le hub) le_rfl
  have hf (u : Ioc a b) : Measurable[path.past b] (f u) :=
    hforce.measurable.comp (hstate u (ha.trans u.property.1.le) u.property.2)
  obtain ⟨U, hU, hUU⟩ := @joint_version Ω (path.past b) a b ι _ f hf
  let I (w : Ω) := ∫ u : Ioc a b, U (w, u)
  have hI : Measurable[path.past b] I := @measurable_time_integral Ω (path.past b) a b ι _ U hU
  have hId : ∀ᵐ w ∂P, I w = ∫ u in a..b, quarticForce K g h (X u w) := by
    filter_upwards [path.pathwise b hb] with w hw
    have hshift : ContinuousOn (path.shifted w) (Icc 0 b) := by
      apply continuousOn_pi.mpr
      intro i u hu
      exact (hw.2 u hu i).continuousAt.continuousWithinAt
    have hstate_cont : ContinuousOn (fun u ↦ X u w) (Icc 0 b) :=
      hshift.add hw.1
    have hsub : Ioc a b ⊆ Icc 0 b := fun _ hu ↦ ⟨ha.trans hu.1.le, hu.2⟩
    have hc : Continuous (fun u : Ioc a b ↦ f u w) :=
      continuousOn_iff_continuous_domRestrict.mp ((hforce.comp_continuousOn hstate_cont).mono hsub)
    rw [intervalIntegral.integral_of_le hab.le, ← integral_subtype measurableSet_Ioc]
    exact integral_congr_ae (Eventually.of_forall (hUU w hc))
  let c := Real.sqrt (2 * T)
  let Y := fun w ↦ c⁻¹ • (X b w - X a w + I w)
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  refine ⟨Y, ?_, ?_⟩
  · exact (((hstate b hb.le le_rfl).sub (hstate a ha hab.le)).add hI).const_smul (c⁻¹ : ℝ)
  · have hinc := ae_physical_increment_eq_noise_sub_force path.noise T K g h path.shifted
      (H := b) (path.pathwise b hb)
    filter_upwards [hinc, hId] with w hw hIw
    have hphys : X b w - X a w =
        c • rawIncrement path t s w - ∫ u in a..b, quarticForce K g h (X u w) := by
      rw [show rawIncrement path t s w = (fun i ↦ path.noise i s w - path.noise i t w) from rfl]
      simpa only [a, b, Real.toNNReal_coe, X, GibbsQuarticPath.state, c]
        using (hw ha hab.le le_rfl).2
    change rawIncrement path t s w = c⁻¹ • (X b w - X a w + I w)
    rw [hIw, hphys, sub_add_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The actual finite-grid Brownian tilt has the normalized rectangle law.
Its statement uses the raw native increments themselves. -/
theorem native_grid_rectangles {P : Measure Ω} {K : ι → ι → ℝ} {g h : Vec ι} {T : ℝ}
    (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) {r : Ω → ℝ≥0∞} {a : ℕ → Ω → Vec ι}
    (hr : Measurable[path.past (t 0)] r) (hr1 : P.withDensity r univ = 1)
    (ha : ∀ j, Measurable[path.past (t j)] (a j)) :
    let v := fun j ↦ t (j + 1) - t j
    let Z := fun j ↦ rawIncrement path (t j) (t (j + 1))
    ∀ n, P.withDensity (gridWeight r v a Z n) univ = 1 ∧
      ∀ (A : Set Ω) (B : ℕ → Set (Vec ι)), MeasurableSet[path.past (t 0)] A →
        (∀ j, MeasurableSet (B j)) →
        P.withDensity (gridWeight r v a Z n) (gridEvent A v a Z B n) =
          P.withDensity r A * ∏ j ∈ Finset.range n, γ ι (v j) (B j) := by
  classical
  let v := fun j ↦ t (j + 1) - t j
  let Z := fun j ↦ rawIncrement path (t j) (t (j + 1))
  have he (j : ℕ) : ∃ Yj : Ω → Vec ι,
      Measurable[path.past (t (j + 1))] Yj ∧ Z j =ᵐ[P] Yj :=
    raw_increment_has_past_version path hT (ht (Nat.lt_succ_self j))
  choose Y hY hZY using he
  have hAll : ∀ᵐ w ∂P, ∀ j, Z j w = Y j w := ae_all_iff.mpr hZY
  dsimp only
  intro n
  have hWeight : gridWeight r v a Z n =ᵐ[P] gridWeight r v a Y n := by
    filter_upwards [hAll] with w hw
    induction n with
    | zero => rfl
    | succ n ih => simp only [gridWeight, ih, hw n]
  have hMeasure := withDensity_congr_ae hWeight
  have hgrid := physical_grid_rectangles path hT ht hr hr1 ha hY hZY n
  change P.withDensity (gridWeight r v a Z n) univ = 1 ∧ _
  rw [hMeasure]
  refine ⟨hgrid.1, ?_⟩
  intro A B hA hB
  have hEvent : gridEvent A v a Z B n =ᵐ[P.withDensity (gridWeight r v a Y n)]
      gridEvent A v a Y B n := by
    filter_upwards [(withDensity_absolutelyContinuous P _).ae_le hAll] with w hw
    have hmem (k : ℕ) : w ∈ gridEvent A v a Z B k ↔ w ∈ gridEvent A v a Y B k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [gridEvent, mem_inter_iff, mem_preimage, ih, hw k]
    exact hmem n
  rw [measure_congr hEvent]
  exact hgrid.2 A B hA hB

end C173.Call01
