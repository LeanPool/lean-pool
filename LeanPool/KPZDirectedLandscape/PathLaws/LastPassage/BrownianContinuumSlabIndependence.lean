/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridFiniteIndependence
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport

/-! # Brownian continuum slab independence -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The inclusive row block for a deterministic time slab in DOV `E:last-pass`. -/
noncomputable abbrev brownianContinuumSlabRows (n a b : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊b * n⌋) (-⌊a * n⌋)

/-- Extend a slab's row vector by zero outside its inclusive block, as in
`brownianTemporalGridExtend`. -/
noncomputable def brownianContinuumSlabExtend (n a b : ℝ)
    (v : brownianContinuumSlabRows n a b → C(ℝ, ℝ)) (r : ℤ) : C(ℝ, ℝ) :=
  if h : r ∈ brownianContinuumSlabRows n a b then v ⟨r, h⟩ else 0

private theorem continuum_row_mem (n a b t s : ℝ) (hn : 0 ≤ n)
    (hat : a ≤ t) (hsb : s ≤ b) (hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (r : Fin (((-⌊t * n⌋ : ℤ) - (-⌊s * n⌋)).toNat + 1)) :
    -⌊t * n⌋ - (r.val : ℤ) ∈ brownianContinuumSlabRows n a b := by
  -- Floor monotonicity bounds the endpoint labels by the slab labels.
  have ha : ⌊a * n⌋ ≤ ⌊t * n⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right hat hn)
  have hb : ⌊s * n⌋ ≤ ⌊b * n⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right hsb hn)
  have he : ((((-⌊t * n⌋ : ℤ) - (-⌊s * n⌋)).toNat : ℤ)) =
      (-⌊t * n⌋ : ℤ) - (-⌊s * n⌋) := Int.toNat_of_nonneg (sub_nonneg.mpr hrows)
  have hr := r.isLt
  simp only [brownianContinuumSlabRows, Finset.mem_Icc]
  omega

/-- A literal DOV `E:last-pass` readout factors through the inclusive slab rows. -/
theorem brownianContinuumSlab_readout_restrict {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n a b x y t s : ℝ)
    (hn : 1 ≤ n) (hts : t < s) (hat : a ≤ t) (hsb : s ≤ b)
    (hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (horder : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout
      (fun r (_ : Unit) => brownianContinuumSlabExtend n a b (fun r => B r ω) r)
      n x y t s hn hts hrows horder () =
    brownianPublicContinuumReadout B n x y t s hn hts hrows horder ω := by
  -- Every descending row in the actual readout lies in the full slab block.
  simp only [brownianPublicContinuumReadout]
  congr 2
  congr 1
  funext r
  have hr := continuum_row_mem n a b t s (by linarith) hat hsb hrows r
  simp only [brownianContinuumSlabExtend, dite_eq_left hr]

/-- The row-vector map for a literal DOV `E:last-pass` readout is measurable,
by `measurable_lastPassage_profiles`. -/
theorem measurable_brownianContinuumSlab_readout (n a b x y t s : ℝ)
    (hn : 1 ≤ n) (hts : t < s) (hat : a ≤ t) (hsb : s ≤ b)
    (hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (horder : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3)) :
    Measurable (fun v : brownianContinuumSlabRows n a b → C(ℝ, ℝ) =>
      brownianPublicContinuumReadout
        (fun r (_ : Unit) => brownianContinuumSlabExtend n a b v r)
        n x y t s hn hts hrows horder ()) := by
  -- Select the finitely many descending rows from the slab vector.
  have hsel : Measurable (fun v : brownianContinuumSlabRows n a b → C(ℝ, ℝ) =>
      fun r : Fin (((-⌊t * n⌋ : ℤ) - (-⌊s * n⌋)).toNat + 1) =>
        brownianContinuumSlabExtend n a b v (-⌊t * n⌋ - r.val)) := by
    apply Measurable.of_eval
    intro r
    have hr := continuum_row_mem n a b t s (by linarith) hat hsb hrows r
    simpa only [brownianContinuumSlabExtend, dite_eq_left hr] using
      (measurable_pi_apply (X := fun _ : brownianContinuumSlabRows n a b => C(ℝ, ℝ))
        (⟨-⌊t * n⌋ - r.val, hr⟩ : brownianContinuumSlabRows n a b))
  -- Continuity of finite last passage and deterministic centering give measurability.
  have hl := (measurable_lastPassage_profiles
    ⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) / 3)), horder⟩).comp hsel
  exact (measurable_const.mul (hl.sub measurable_const))


variable {I Ω : Type*} [Finite I] [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
variable (n : ℝ) (a b : I → ℝ) (N : I → ℕ)
variable (x y t s : ∀ i, Fin (N i) → ℝ)
variable (hn : 1 ≤ n) (hts : ∀ i j, t i j < s i j)
variable (hat : ∀ i j, a i ≤ t i j) (hsb : ∀ i j, s i j ≤ b i)
variable (hrows : ∀ i j, -⌊s i j * n⌋ ≤ -⌊t i j * n⌋)
variable (horder : ∀ i j, t i j + 2 * x i j * n ^ (-(1 : ℝ) / 3) ≤
  s i j + 2 * y i j * n ^ (-(1 : ℝ) / 3))

include hat hsb in
/-- Finite vectors of literal DOV `E:last-pass` readouts on disjoint inclusive
row blocks are jointly independent, by `iIndepFun_finset_blocks`. -/
theorem brownianContinuumSlab_finite_independence
    (hB : ∀ r, AEMeasurable (B r) μ) (hind : iIndepFun B μ)
    (hdis : Pairwise (fun i j => Disjoint (brownianContinuumSlabRows n (a i) (b i))
      (brownianContinuumSlabRows n (a j) (b j)))) :
    iIndepFun (fun i ω j => brownianPublicContinuumReadout B n (x i j) (y i j)
      (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω) μ := by
  -- Group the independent rows into the full disjoint blocks.
  have hblocks := iIndepFun_finset_blocks μ B
    (fun i => brownianContinuumSlabRows n (a i) (b i)) hB hind hdis
  let F := fun i (v : brownianContinuumSlabRows n (a i) (b i) → C(ℝ, ℝ)) j =>
    brownianPublicContinuumReadout
      (fun r (_ : Unit) => brownianContinuumSlabExtend n (a i) (b i) v r)
      n (x i j) (y i j) (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ()
  have hF : ∀ i, Measurable (F i) := by
    intro i
    apply Measurable.of_eval
    intro j
    exact measurable_brownianContinuumSlab_readout n (a i) (b i) (x i j) (y i j)
      (t i j) (s i j) hn (hts i j) (hat i j) (hsb i j) (hrows i j) (horder i j)
  -- Apply the measurable maps and identify them with the actual readouts.
  have hi := hblocks.comp F hF
  convert hi using 1
  funext i ω j
  exact (brownianContinuumSlab_readout_restrict B n (a i) (b i) (x i j) (y i j)
    (t i j) (s i j) hn (hts i j) (hat i j) (hsb i j) (hrows i j) (horder i j) ω).symm


/-- Positive separation larger than one mesh gives disjoint inclusive row blocks,
by the floor bounds in DOV `E:last-pass`. -/
theorem brownianContinuumSlabRows_disjoint (n a b c d : ℝ)
    (hsep : 1 < (c - b) * n) :
    Disjoint (brownianContinuumSlabRows n a b) (brownianContinuumSlabRows n c d) := by
  -- The later slab's upper row label is strictly below the earlier slab's lower label.
  have hflo' : (c * n - 1) < (⌊c * n⌋ : ℝ) := by
    have h := Int.lt_floor_add_one (c * n)
    linarith
  have hfloor : ⌊b * n⌋ < ⌊c * n⌋ := by
    exact_mod_cast (show (⌊b * n⌋ : ℝ) < (⌊c * n⌋ : ℝ) by
      have h := Int.floor_le (b * n)
      nlinarith)
  -- An integer cannot lie in both closed intervals.
  apply Finset.disjoint_left.mpr
  intro r hr hs
  simp only [brownianContinuumSlabRows, Finset.mem_Icc] at hr hs
  omega


include hat hsb in
/-- The joint law of the literal DOV `E:last-pass` evaluation vectors on disjoint
row blocks is the product of their laws, by `brownianContinuumSlab_finite_independence`. -/
theorem brownianContinuumSlab_finite_joint_law
    (hB : ∀ r, AEMeasurable (B r) μ) (hind : iIndepFun B μ)
    (hdis : Pairwise (fun i j => Disjoint (brownianContinuumSlabRows n (a i) (b i))
      (brownianContinuumSlabRows n (a j) (b j)))) :
    μ.map (fun ω i j => brownianPublicContinuumReadout B n (x i j) (y i j)
      (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω) =
    Measure.infinitePi (fun i => μ.map (fun ω j => brownianPublicContinuumReadout B n
      (x i j) (y i j) (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω)) := by
  -- Each evaluation vector is a measurable image of its restricted row family.
  have hm : ∀ i, AEMeasurable (fun ω j => brownianPublicContinuumReadout B n
      (x i j) (y i j) (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω) μ := by
    intro i
    have hr : AEMeasurable (fun ω (r : brownianContinuumSlabRows n (a i) (b i)) => B r ω) μ :=
      AEMeasurable.of_eval fun r => hB r
    have hf : Measurable (fun v : brownianContinuumSlabRows n (a i) (b i) → C(ℝ, ℝ) =>
        fun j => brownianPublicContinuumReadout
          (fun r (_ : Unit) => brownianContinuumSlabExtend n (a i) (b i) v r)
          n (x i j) (y i j) (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ()) := by
      apply Measurable.of_eval
      intro j
      exact measurable_brownianContinuumSlab_readout n (a i) (b i) (x i j) (y i j)
        (t i j) (s i j) hn (hts i j) (hat i j) (hsb i j) (hrows i j) (horder i j)
    have hv := hf.comp_aemeasurable hr
    convert hv using 1
    funext ω j
    exact (brownianContinuumSlab_readout_restrict B n (a i) (b i) (x i j) (y i j)
      (t i j) (s i j) hn (hts i j) (hat i j) (hsb i j) (hrows i j) (horder i j) ω).symm
  -- Apply the finite-family product-law characterization.
  exact (brownianContinuumSlab_finite_independence μ B n a b N x y t s hn hts hat hsb
    hrows horder hB hind hdis).map_fun_eq_infinitePi_map₀' hm


/-- A finite family of strictly separated time slabs has pairwise disjoint
inclusive row blocks for all sufficiently large scales, by
`brownianContinuumSlabRows_disjoint`. -/
theorem brownianContinuumSlabRows_eventually_disjoint
    (a b : I → ℝ) (hsep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) :
    ∀ᶠ n : ℝ in Filter.atTop,
      Pairwise (fun i j => Disjoint (brownianContinuumSlabRows n (a i) (b i))
        (brownianContinuumSlabRows n (a j) (b j))) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  -- Finiteness combines the eventual bounds for every pair of slabs.
  have hp : ∀ᶠ n : ℝ in Filter.atTop, ∀ i j, i ≠ j →
      Disjoint (brownianContinuumSlabRows n (a i) (b i))
        (brownianContinuumSlabRows n (a j) (b j)) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
    · rcases hsep i j hij with h | h
      · have hg : 0 < a j - b i := sub_pos.mpr h
        filter_upwards [Filter.eventually_gt_atTop (1 / (a j - b i))] with n hn
        intro _
        apply brownianContinuumSlabRows_disjoint
        have hh := (div_lt_iff₀ hg).mp hn
        nlinarith only [hh]
      · have hg : 0 < a i - b j := sub_pos.mpr h
        filter_upwards [Filter.eventually_gt_atTop (1 / (a i - b j))] with n hn
        intro _
        apply Disjoint.symm
        apply brownianContinuumSlabRows_disjoint
        have hh := (div_lt_iff₀ hg).mp hn
        nlinarith only [hh]
  exact hp



attribute [local instance_reducible] NullMeasurableSpace

include hat hsb in
/-- The actual DOV `E:last-pass` evaluation vectors have the product law on
 the completed Brownian source, by `brownianContinuumSlab_finite_joint_law`
 and `PathLaws.iIndepFun_completion_iff`. -/
theorem brownianContinuumSlab_completion_joint_law
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) μ) (hind : iIndepFun B μ)
    (hdis : Pairwise (fun i j => Disjoint (brownianContinuumSlabRows n (a i) (b i))
      (brownianContinuumSlabRows n (a j) (b j)))) :
    let : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ
    μ.completion.map (fun ω i j => brownianPublicContinuumReadout B n (x i j) (y i j)
      (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω) =
    Measure.infinitePi (fun i => μ.completion.map (fun ω j =>
      brownianPublicContinuumReadout B n (x i j) (y i j) (t i j) (s i j)
        hn (hts i j) (hrows i j) (horder i j) ω)) := by
  -- Each original Brownian row is measurable on the completed source.
  have hm : ∀ r, @Measurable Ω C(ℝ, ℝ)
      (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ) _ (B r) :=
    fun r => (hB r).aemeasurable_and_zero_provider.1.nullMeasurable.measurable'
  -- Completion preserves the independent row family and total mass.
  have hi := (PathLaws.iIndepFun_completion_iff μ B).2 hind
  have hp : IsProbabilityMeasure μ.completion := ⟨show μ Set.univ = 1 from measure_univ⟩
  let μc := μ.completion
  let : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ
  let : IsProbabilityMeasure μc := hp
  -- Apply the product law to those same rows and the completed measure.
  exact brownianContinuumSlab_finite_joint_law μc B n a b N x y t s hn hts hat hsb
    hrows horder (fun r => (hm r).aemeasurable) hi hdis

/-- For all sufficiently large real scales, the actual literal DOV
`E:last-pass` evaluation vectors on the completed Brownian source have the
product law. The readout guards are stated at the scale in the eventual
conclusion. -/
theorem brownianContinuumSlab_eventually_completion_joint_law
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) μ) (hind : iIndepFun B μ)
    (hsep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) :
    ∀ᶠ n : ℝ in Filter.atTop, ∀ (hn : 1 ≤ n)
      (hts : ∀ i j, t i j < s i j)
      (_hat : ∀ i j, a i ≤ t i j) (_hsb : ∀ i j, s i j ≤ b i)
      (hrows : ∀ i j, -⌊s i j * n⌋ ≤ -⌊t i j * n⌋)
      (horder : ∀ i j, t i j + 2 * x i j * n ^ (-(1 : ℝ) / 3) ≤
        s i j + 2 * y i j * n ^ (-(1 : ℝ) / 3)),
      let : MeasurableSpace Ω :=
        @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ
      μ.completion.map (fun ω i j => brownianPublicContinuumReadout B n
        (x i j) (y i j) (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω) =
      Measure.infinitePi (fun i => μ.completion.map (fun ω j =>
        brownianPublicContinuumReadout B n (x i j) (y i j) (t i j) (s i j)
          hn (hts i j) (hrows i j) (horder i j) ω)) := by
  -- The finite family of strict slab gaps eventually separates every row block.
  filter_upwards [brownianContinuumSlabRows_eventually_disjoint a b hsep] with n hdis
  intro hn hts _hat _hsb hrows horder
  -- At each such scale, use the fixed-scale product law on the same completed source.
  exact brownianContinuumSlab_completion_joint_law μ B n a b N x y t s hn hts
    _hat _hsb hrows horder hB hind hdis

/-- For all sufficiently large real scales, the literal DOV `E:last-pass`
evaluation vectors are independent on the completed Brownian source. -/
theorem brownianContinuumSlab_eventually_completion_independence
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) μ) (hind : iIndepFun B μ)
    (hsep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) :
    ∀ᶠ n : ℝ in Filter.atTop, ∀ (hn : 1 ≤ n)
      (hts : ∀ i j, t i j < s i j)
      (_hat : ∀ i j, a i ≤ t i j) (_hsb : ∀ i j, s i j ≤ b i)
      (hrows : ∀ i j, -⌊s i j * n⌋ ≤ -⌊t i j * n⌋)
      (horder : ∀ i j, t i j + 2 * x i j * n ^ (-(1 : ℝ) / 3) ≤
        s i j + 2 * y i j * n ^ (-(1 : ℝ) / 3)),
      let : MeasurableSpace Ω :=
        @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ
      iIndepFun (fun i ω j => brownianPublicContinuumReadout B n
        (x i j) (y i j) (t i j) (s i j) hn (hts i j) (hrows i j) (horder i j) ω)
        μ.completion := by
  -- Eventual row separation supplies the fixed-scale independence hypotheses.
  filter_upwards [brownianContinuumSlabRows_eventually_disjoint a b hsep] with n hdis
  intro hn hts _hat _hsb hrows horder
  -- Each Brownian row is measurable on the completed source, and completion
  -- preserves the probability measure and the independent row family.
  have hm : ∀ r, @Measurable Ω C(ℝ, ℝ)
      (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ) _ (B r) :=
    fun r => (hB r).aemeasurable_and_zero_provider.1.nullMeasurable.measurable'
  have hi := (PathLaws.iIndepFun_completion_iff μ B).2 hind
  have hp : IsProbabilityMeasure μ.completion := ⟨show μ Set.univ = 1 from measure_univ⟩
  let μc := μ.completion
  let : MeasurableSpace Ω :=
    @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› μ
  let : IsProbabilityMeasure μc := hp
  -- Apply the fixed-scale block independence theorem to the completed rows.
  exact brownianContinuumSlab_finite_independence μc B n a b N x y t s hn hts
    _hat _hsb hrows horder (fun r => (hm r).aemeasurable) hi hdis

end PathLaws.DL
