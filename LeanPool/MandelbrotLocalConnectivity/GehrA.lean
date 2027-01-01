/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Chebyshev
public import Aesop
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Tactic.Lemma

/-! # Metric quasiconformality implies absolute continuity on lines (Gehring)

`MQc N ψ H`: `ψ : ℂ → ℂ` is continuous and injective on the open set `N`, and satisfies the
**metric** definition of quasiconformality there: for each `z ∈ N` and all sufficiently small
`r > 0` (how small may depend on `z`), `|a - z| = |b - z| = r` implies `|ψ a - ψ z| ≤ H |ψ b - ψ
z|`.

* `inner`: the inner ball estimate `π |ψ a - ψ z|² ≤ H² |ψ(B(z, r))|` (invariance of domain);
* `MQc.ac_line`: `ψ` is absolutely continuous on almost every horizontal segment in `N` [F. W.
  Gehring, *The definitions and exceptional sets for quasiconformal mappings*, 1960]. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Gehr

/-- the metric condition at the radius `r` -/
def Cond (ψ : ℂ → ℂ) (H : ℝ) (z : ℂ) (r : ℝ) : Prop :=
  ∀ a b, dist a z = r → dist b z = r → dist (ψ a) (ψ z) ≤ H * dist (ψ b) (ψ z)

/-- the metric definition of quasiconformality on an open set -/
structure MQc (N : Set ℂ) (ψ : ℂ → ℂ) (H : ℝ) : Prop where
  isOpen : IsOpen N
  cont : ContinuousOn ψ N
  inj : InjOn ψ N
  met : ∀ z ∈ N, ∀ᶠ r in 𝓝[>] (0 : ℝ), Cond ψ H z r

variable {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ}

/-! ## 1. The inner ball and the image measure -/

lemma ball_sub (hc : ContinuousOn ψ N) (hi : InjOn ψ N) {z : ℂ} {r l : ℝ} (hr : 0 < r)
    (hB : closedBall z r ⊆ N) (hl0 : 0 < l)
    (hl : ∀ b, dist b z = r → l ≤ dist (ψ b) (ψ z)) : ball (ψ z) l ⊆ ψ '' closedBall z r :=
  by
  have h1 : IsOpen (ψ '' ball z r) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball
      (hc.mono (ball_subset_closedBall.trans hB))
      (hi.mono (ball_subset_closedBall.trans hB)) rfl
  have h2 : IsOpen (ψ '' closedBall z r)ᶜ :=
    ((isCompact_closedBall z r).image_of_continuousOn (hc.mono hB)).isClosed.isOpen_compl
  refine
    (IsPreconnected.subset_left_of_subset_union h1 h2 ?_ ?_
          ⟨ψ z, mem_ball_self hl0, mem_image_of_mem _ (mem_ball_self hr)⟩
          (convex_ball _ _).isPreconnected).trans
      (image_mono ball_subset_closedBall)
  · exact disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)
  · intro w hw
    by_cases h : w ∈ ψ '' closedBall z r
    · obtain ⟨b, hb, rfl⟩ := h
      rcases (mem_closedBall.1 hb).lt_or_eq with h3 | h3
      · exact Or.inl ⟨b, h3, rfl⟩
      · exact absurd (hl b h3) (not_le.2 hw)
    · exact Or.inr h

/-- the measure `E ↦ |ψ(E ∩ B)|` -/
noncomputable def nu (ψ : ℂ → ℂ) (B : Set ℂ) : Measure ℂ :=
  (volume.comap fun z : B => ψ z).map Subtype.val

lemma nu_apply {B E : Set ℂ} (hB : IsCompact B) (hc : ContinuousOn ψ B) (hi : InjOn ψ B)
    (hE : MeasurableSet E) : nu ψ B E = volume (ψ '' (E ∩ B)) :=
  by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have hg : MeasurableEmbedding fun z : B => ψ z :=
    ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
        (injOn_iff_injective.1 hi)).measurableEmbedding
  rw [nu, Measure.map_apply measurable_subtypeVal hE, hg.comap_apply]
  congr 1
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz, z.property⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.2⟩, hz.1, rfl⟩

lemma nu_finite {B : Set ℂ} (hB : IsCompact B) (hc : ContinuousOn ψ B) (hi : InjOn ψ B) :
    IsFiniteMeasure (nu ψ B) :=
  ⟨by
    rw [nu_apply hB hc hi MeasurableSet.univ, univ_inter]
    exact (hB.image_of_continuousOn hc).measure_lt_top⟩

/-- **the inner ball estimate** -/
lemma inner (hc : ContinuousOn ψ N) (hi : InjOn ψ N) {B : Set ℂ} (hBc : IsCompact B)
    (hBN : B ⊆ N) {z : ℂ} {r : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ B) (h : Cond ψ H z r)
    {a : ℂ} (ha : dist a z = r) :
    π * dist (ψ a) (ψ z) ^ 2 ≤ H ^ 2 * (nu ψ B).real (closedBall z r) :=
  by
  have := nu_finite hBc (hc.mono hBN) (hi.mono hBN)
  have hs : sphere z r ⊆ N := (sphere_subset_closedBall.trans hB).trans hBN
  have hz : z ∈ N := hBN (hB (mem_closedBall_self hr.le))
  obtain ⟨b, hb, hmin⟩ :=
    (isCompact_sphere z r).exists_isMinOn ⟨a, ha⟩ (f := fun w => dist (ψ w) (ψ z))
      (continuous_id.dist continuous_const |>.comp_continuousOn (hc.mono hs))
  have hl0 : 0 < dist (ψ b) (ψ z) :=
    dist_pos.2 fun e => by
      have := hi (hs hb) hz e
      rw [mem_sphere, this, dist_self] at hb; exact hr.ne hb
  have h1 := ball_sub hc hi hr (hB.trans hBN) hl0 fun c hc => isMinOn_iff.1 hmin c hc
  have h2 : volume (ball (ψ z) (dist (ψ b) (ψ z))) ≤ nu ψ B (closedBall z r) := by
    rw [nu_apply hBc (hc.mono hBN) (hi.mono hBN) isClosed_closedBall.measurableSet,
      inter_eq_left.2 hB];
    exact measure_mono h1
  have h3 : π * dist (ψ b) (ψ z) ^ 2 ≤ (nu ψ B).real (closedBall z r) :=
    by
    refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (measure_ne_top _ _) h2)
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hl0.le, mul_comm];
    rfl
  have h4 := h a b ha hb
  calc
    π * dist (ψ a) (ψ z) ^ 2 ≤ π * (H * dist (ψ b) (ψ z)) ^ 2 := by gcongr
    _ = H ^ 2 * (π * dist (ψ b) (ψ z) ^ 2) := by ring
    _ ≤ _ := by gcongr

/--
a connected set has one-dimensional measure at least the distance of any two of its points
-/
lemma dist_le_hausdorff {X : Set ℂ} (hX : IsPreconnected X) {p q : ℂ} (hp : p ∈ X)
    (hq : q ∈ X) : ENNReal.ofReal (dist p q) ≤ μH[1] X :=
  by
  have h1 : LipschitzWith 1 fun w : ℂ => dist p w := LipschitzWith.dist_right p
  have h2 := (h1.lipschitzOnWith (s := X)).hausdorffMeasure_image_le (d := 1) zero_le_one
  have h3 : Icc 0 (dist p q) ⊆ (fun w : ℂ => dist p w) '' X :=
    (hX.image _ h1.continuous.continuousOn).Icc_subset ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  have h4 := (measure_mono h3).trans h2
  rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero] at h4
  simpa using h4

/-! ## 2. The estimate on a line -/

/-- the horizontal line at the height `y` -/
noncomputable def ln (y x : ℝ) : ℂ := x + y * I

@[simp] lemma ln_re (y x : ℝ) : (ln y x).re = x := by simp [ln]
@[simp] lemma ln_im (y x : ℝ) : (ln y x).im = y := by simp [ln]
lemma ln_cont (y : ℝ) : Continuous (ln y) := by unfold ln; fun_prop
lemma ln_inj (y : ℝ) : Function.Injective (ln y) := fun x x' h => by simpa using congrArg re h
lemma dist_ln (y x x' : ℝ) : dist (ln y x) (ln y x') = |x - x'| := by
  rw [dist_eq_norm, show ln y x - ln y x' = ((x - x' : ℝ) : ℂ) by simp [ln], norm_real,
    Real.norm_eq_abs]

/-- the cell number `q` of the strip of half-width `r` about the height `y` -/
def cell (r y : ℝ) (q : ℤ) : Set ℂ := {z | ⌊z.re / r⌋ = q ∧ z.im ∈ Ioc (y - r) (y + r)}

lemma cell_meas (r y : ℝ) (q : ℤ) : MeasurableSet (cell r y q) :=
  (measurableSet_eq_fun ((measurable_re.div_const r).floor) measurable_const).inter
    (measurable_im measurableSet_Ioc)

lemma cell_disj (r y : ℝ) (j : ℤ) :
    Pairwise (Function.onFun Disjoint fun q : ℤ => cell r y (q + j)) := fun q q' h => by
  rw [Function.onFun, Set.disjoint_left]; rintro z ⟨h1, -⟩ ⟨h2, -⟩;
  exact h (by linarith [h1.symm.trans h2])

lemma ball_cells {r y x : ℝ} (hr : 0 < r) :
    ball (ln y x) r ⊆
      cell r y (⌊x / r⌋ + -1) ∪ cell r y (⌊x / r⌋ + 0) ∪ cell r y (⌊x / r⌋ + 1) :=
  by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h1 := (abs_re_le_norm _).trans_lt hz
  have h2 := (abs_im_le_norm _).trans_lt hz
  rw [sub_re, ln_re, abs_lt] at h1
  rw [sub_im, ln_im, abs_lt] at h2
  have h3 : z.im ∈ Ioc (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have h4 : x / r - 1 < z.re / r := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_one hr]; linarith
  have h5 : z.re / r < x / r + 1 := by
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_one hr]
    linarith
  have h6 : ⌊x / r⌋ - 1 ≤ ⌊z.re / r⌋ := by
    rw [← Int.floor_sub_one]
    exact Int.floor_mono h4.le
  have h7 : ⌊z.re / r⌋ ≤ ⌊x / r⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono h5.le
  have h8 :
    ⌊z.re / r⌋ = ⌊x / r⌋ + -1 ∨ ⌊z.re / r⌋ = ⌊x / r⌋ + 0 ∨ ⌊z.re / r⌋ = ⌊x / r⌋ + 1 := by
    omega
  rcases h8 with h | h | h
  · exact Or.inl (Or.inl ⟨h, h3⟩)
  · exact Or.inl (Or.inr ⟨h, h3⟩)
  · exact Or.inr ⟨h, h3⟩

lemma sum_cells (ν : Measure ℂ) [IsFiniteMeasure ν] (r y : ℝ) (j : ℤ) (T : Finset ℤ) :
    ∑ q ∈ T, ν.real (cell r y (q + j)) ≤ ν.real {z | z.im ∈ Ioc (y - r) (y + r)} :=
  by
  rw [←
    measureReal_biUnion_finset (fun q _ q' _ h => cell_disj r y j h) fun q _ =>
      cell_meas r y _]
  exact measureReal_mono (iUnion₂_subset fun q _ z hz => hz.2)

/-- the number of cells that meet `F` -/
lemma card_cells {F : Set ℝ} (hF : IsCompact F) {r : ℝ} (hr : 0 < r) (T : Finset ℤ)
    (hT : ∀ q ∈ T, ∃ x ∈ F, ⌊x / r⌋ = q) : T.card * r ≤ volume.real (cthickening r F) :=
  by
  have h0 : ∀ q : ℤ, {x : ℝ | ⌊x / r⌋ = q} = Ico (q * r) ((q + 1) * r) := fun q => by
    ext x
    rw [mem_ofPred_eq, Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr]; rfl
  have h1 : ∑ q ∈ T, volume.real {x : ℝ | ⌊x / r⌋ = q} = T.card * r :=
    by
    rw [Finset.sum_congr rfl fun q _ => by
        rw [h0 q, Real.volume_real_Ico_of_le (by nlinarith)],
      Finset.sum_congr rfl fun q _ => show _ = r by ring]
    simp
  rw [← h1, ←
    measureReal_biUnion_finset
      (fun q _ q' _ h =>
        Set.disjoint_left.2 fun x (h1 : ⌊x / r⌋ = q) (h2 : ⌊x / r⌋ = q') =>
          h (h1.symm.trans h2))
      (fun q _ => by rw [h0]; exact measurableSet_Ico) fun q _ => by
        rw [h0]
        exact measure_Ico_lt_top.ne]
  refine measureReal_mono (iUnion₂_subset fun q hq x hx => ?_) hF.cthickening.measure_ne_top
  obtain ⟨x', hx', h2⟩ := hT q hq
  have h3 : x' ∈ {x : ℝ | ⌊x / r⌋ = q} := h2
  rw [h0] at hx h3
  refine mem_cthickening_of_dist_le x x' r F hx' ?_
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith [hx.1, hx.2, h3.1, h3.2]

/-- **The estimate for a compact part of a line, on which the metric condition holds uniformly** -/
lemma line_est (hc : ContinuousOn ψ N) (hi : InjOn ψ N) {B : Set ℂ} (hBc : IsCompact B)
    (hBN : B ⊆ N) {y A' : ℝ}
    (hA : HasDerivAt (fun t => (nu ψ B).real {z | z.im ≤ t}) A' y) {F : Set ℝ} (hF : IsCompact F)
        {δ : ℝ} (hδ : 0 < δ) (hFB : ∀ x ∈ F, closedBall (ln y x) δ ⊆ B)
    (hFc : ∀ x ∈ F, ∀ r ∈ Ioo 0 δ, Cond ψ H (ln y x) r) :
    μH[1] ((fun x => ψ (ln y x)) '' F) ≤ ENNReal.ofReal (√(6 * H ^ 2 / π * A' * volume.real F)) :=
        by
  have := nu_finite hBc (hc.mono hBN) (hi.mono hBN)
  set ν := nu ψ B
  set A : ℝ → ℝ := fun t => ν.real {z | z.im ≤ t}
  have hstrip : ∀ r : ℝ, 0 < r → ν.real {z | z.im ∈ Ioc (y - r) (y + r)} = A (y + r) - A (y - r)
      := fun r hr => by
    have e : {z : ℂ | z.im ∈ Ioc (y - r) (y + r)} = {z | z.im ≤ y + r} \ {z | z.im ≤ y - r} :=
        by ext z; simp [and_comm]
    have e2 : {z : ℂ | z.im ≤ y - r} ⊆ {z | z.im ≤ y + r} :=
      fun z hz => by rw [mem_ofPred_eq] at hz ⊢; linarith
    rw [e, measureReal_sdiff e2 (measurableSet_le measurable_im measurable_const)]
  -- the two limits
  have hA1 : Tendsto (fun r => (A (y + r) - A (y - r)) / r) (𝓝[>] 0) (𝓝 (2 * A')) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hA).mono_left (nhdsWithin_mono 0 (s := Ioi 0)
        fun r hr => ne_of_gt (mem_Ioi.1 hr))
    have h2 : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 := (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [neg_zero] at h3
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact neg_ne_zero.2 (ne_of_gt hr)
    have h3 := h1.add ((hasDerivAt_iff_tendsto_slope_zero.1 hA).comp h2)
    rw [← two_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    simp only [Function.comp, smul_eq_mul, ← sub_eq_add_neg]
    field_simp; ring
  have hA0 : Tendsto (fun r => A (y + r) - A (y - r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hA1.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ) (x := 𝓝 0)) (s :=
        Ioi 0))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt hr)
  have hF1 : Tendsto (fun r => volume.real (cthickening r F)) (𝓝[>] 0) (𝓝 (volume.real F)) :=
    ((ENNReal.tendsto_toReal hF.measure_ne_top).comp (tendsto_measure_cthickening_of_isCompact
        hF)).mono_left nhdsWithin_le_nhds
  -- the cover
  classical
  let T : ℝ → Finset ℤ := fun r => if h : ({q | ∃ x ∈ F, ⌊x / r⌋ = q} : Set ℤ).Finite then
      h.toFinset else ∅
  have hT : ∀ r : ℝ, 0 < r → ∀ q, q ∈ T r ↔ ∃ x ∈ F, ⌊x / r⌋ = q := fun r hr q => by
    obtain ⟨lo, hlo⟩ := hF.bddBelow; obtain ⟨up, hup⟩ := hF.bddAbove
    have h : ({q | ∃ x ∈ F, ⌊x / r⌋ = q} : Set ℤ).Finite := by
      refine (finite_Icc ⌊lo / r⌋ ⌊up / r⌋).subset ?_
      rintro q ⟨x, hx, rfl⟩
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (hlo hx) hr.le), Int.floor_mono
          (div_le_div_of_nonneg_right (hup hx) hr.le)⟩
    simp only [T, dite_eq_left h, Finite.mem_toFinset, mem_ofPred_eq]
  let t : (r : ℝ) → T r → Set ℂ := fun r q => (fun x => ψ (ln y x)) '' {x ∈ F | ⌊x / r⌋ = (q : ℤ)}
  let S : ℝ → ℤ → ℝ := fun r q => ν.real (cell r y (q + -1)) + ν.real (cell r y (q + 0))
      + ν.real (cell r y (q + 1))
  have hS0 : ∀ r q, 0 ≤ S r q := fun r q => by positivity
  have hsum : ∀ r, 0 < r → ∑ q ∈ T r, S r q ≤ 3 * (A (y + r) - A (y - r)) := fun r hr => by
    simp only [S, Finset.sum_add_distrib]
    have h1 := sum_cells ν r y (-1) (T r); have h2 := sum_cells ν r y 0 (T r); have h3 :=
        sum_cells ν r y 1 (T r)
    rw [hstrip r hr] at h1 h2 h3; linarith
  have hdiam : ∀ r ∈ Ioo 0 δ, ∀ q : T r, ediam (t r q) ≤ ENNReal.ofReal (√(H ^ 2 / π * S r q)) :=
      fun r hr q => by
    refine ediam_le ?_
    rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩ _ ⟨x', ⟨hx', hxq'⟩, rfl⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rcases eq_or_ne x x' with rfl | hne
    · rw [dist_self]; have := hS0 r q; simpa using mul_nonneg (show 0 ≤ H ^ 2 / π by positivity)
        this
    have h1 : |x' - x| < r := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor (hxq'.trans hxq.symm)
      rwa [← sub_div, abs_div, abs_of_pos hr.1, div_lt_one hr.1] at this
    have h2 : 0 < |x' - x| := abs_pos.2 (sub_ne_zero.2 hne.symm)
    have h3 := inner hc hi hBc hBN h2 ((closedBall_subset_closedBall (h1.le.trans hr.2.le)).trans
        (hFB x hx)) (hFc x hx _ ⟨h2, h1.trans hr.2⟩) (dist_ln y x' x)
    have h4 : ν.real (closedBall (ln y x) |x' - x|) ≤ S r q := by
      refine (measureReal_mono ((closedBall_subset_ball h1).trans (ball_cells hr.1))).trans ?_
      rw [hxq]
      exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    rw [dist_comm, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg H)]
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have key := Measure.hausdorffMeasure_le_liminf_sum (l := 𝓝[>] (0 : ℝ)) 1 ((fun x => ψ (ln y x))
      '' F) (fun r => ENNReal.ofReal (√(H ^ 2 / π * (3 * (A (y + r) - A (y - r))))))
    (by
      have := ((hA0.const_mul 3).const_mul (H ^ 2 / π)).sqrt
      simp only [mul_zero, Real.sqrt_zero] at this
      simpa using ENNReal.tendsto_ofReal this) t
    (by
      filter_upwards [hev] with r hr q
      refine (hdiam r hr q).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
      exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun q _ => hS0 r q)
          q.property).trans (hsum r hr.1)) (by positivity))
    (by
      filter_upwards [hev] with r hr
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨⟨⌊x / r⌋, (hT r hr.1 _).2 ⟨x, hx, rfl⟩⟩, x, ⟨hx, rfl⟩, rfl⟩)
  refine key.trans ?_
  have hlim : Tendsto (fun r => ENNReal.ofReal (√(3 * H ^ 2 / π * ((A (y + r) - A (y - r)) / r)
      * volume.real (cthickening r F)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (√(6 * H ^ 2 / π * A' * volume.real F)))) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (((hA1.const_mul (3 * H ^ 2 / π)).mul hF1)).sqrt
    convert this using 3; ring
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hev] with r hr
  simp only [ENNReal.rpow_one]
  calc ∑ q : T r, ediam (t r q) ≤ ∑ q : T r, ENNReal.ofReal (√(H ^ 2 / π * S r q)) :=
      Finset.sum_le_sum fun q _ => hdiam r hr q
    _ = ∑ q ∈ T r, ENNReal.ofReal (√(H ^ 2 / π * S r q)) := Finset.sum_coe_sort (T r)
        fun q => ENNReal.ofReal (√(H ^ 2 / π * S r q))
    _ = ENNReal.ofReal (∑ q ∈ T r, √(H ^ 2 / π * S r q)) := (ENNReal.ofReal_sum_of_nonneg fun q _
        => Real.sqrt_nonneg _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have h1 := card_cells hF hr.1 (T r) fun q hq => (hT r hr.1 q).1 hq
  have h2 := hsum r hr.1
  have hA2 : 0 ≤ A (y + r) - A (y - r) := by rw [← hstrip r hr.1]; positivity
  have hr0 := hr.1
  calc (∑ q ∈ T r, √(H ^ 2 / π * S r q)) ^ 2 ≤ (T r).card * ∑ q ∈ T r, √(H ^ 2 / π * S r q) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = (T r).card * (H ^ 2 / π * ∑ q ∈ T r, S r q) := by
        rw [Finset.mul_sum (T r) (S r)]; congr 1; exact Finset.sum_congr rfl fun q _ =>
            Real.sq_sqrt (mul_nonneg (by positivity) (hS0 r q))
    _ ≤ (T r).card * (H ^ 2 / π * (3 * (A (y + r) - A (y - r)))) := by gcongr
    _ = 3 * H ^ 2 / π * ((A (y + r) - A (y - r)) / r) * ((T r).card * r) := by field_simp
    _ ≤ _ := by gcongr

/-! ## 3. Absolute continuity on lines -/

lemma ln_mem {z₀ : ℂ} {s x y : ℝ} (hx : |x - z₀.re| ≤ s) (hy : |y - z₀.im| ≤ s) :
    ln y x ∈ closedBall z₀ (2 * s) :=
  by
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im, ln_re, ln_im]; linarith

/-- the estimate for a compact part of a line -/
lemma line_est' (h : MQc N ψ H) {z₀ : ℂ} {s y A' : ℝ} (hs : 0 < s)
    (hB : closedBall z₀ (3 * s) ⊆ N) (hy : |y - z₀.im| ≤ s)
    (hA : HasDerivAt (fun t => (nu ψ (closedBall z₀ (3 * s))).real {z | z.im ≤ t}) A' y)
    {S : Set ℝ} (hS : IsCompact S) (hSI : ∀ x ∈ S, |x - z₀.re| ≤ s) :
    μH[1] ((fun x => ψ (ln y x)) '' S) ≤
      ENNReal.ofReal (√(|6 * H ^ 2 / π * A'| * volume.real S)) :=
  by
  let d : ℕ → ℝ := fun j => s / (j + 1)
  have hd0 : ∀ j, 0 < d j := fun j => by positivity
  have hds : ∀ j, d j ≤ s := fun j =>
    div_le_self hs.le (by linarith [j.cast_nonneg (α := ℝ)])
  let F : ℕ → Set ℝ := fun j => {x ∈ S | ∀ r ∈ Ioo 0 (d j), Cond ψ H (ln y x) r}
  have hball : ∀ x ∈ S, ∀ r ≤ s, closedBall (ln y x) r ⊆ closedBall z₀ (3 * s) :=
    fun x hx r hr =>
    closedBall_subset_closedBall'
      (by have := mem_closedBall.1 (ln_mem (hSI x hx) hy); linarith)
  have hcl : ∀ j, IsClosed (F j) := fun j =>
    by
    have e :
      F j =
        S ∩
          ⋂ (r ∈ Ioo 0 (d j)) (u ∈ sphere (0 : ℂ) r) (v ∈ sphere (0 : ℂ) r),
            {x ∈ S |
              dist (ψ (ln y x + u)) (ψ (ln y x)) ≤
                H * dist (ψ (ln y x + v)) (ψ (ln y x))} :=
      by
      ext x
      simp only [mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hx, h1⟩
        exact
          ⟨hx, fun r hr u hu v hv =>
            ⟨hx, h1 r hr _ _ (by simpa using hu) (by simpa using hv)⟩⟩
      · rintro ⟨hx, h1⟩
        refine ⟨hx, fun r hr a b ha hb => ?_⟩
        have h2 :=
          (h1 r hr (a - ln y x) (by simpa [dist_eq_norm] using ha) (b - ln y x)
              (by simpa [dist_eq_norm] using hb)).2
        rwa [add_sub_cancel, add_sub_cancel] at h2
    rw [e]
    refine
      hS.isClosed.inter
        (isClosed_biInter fun r hr =>
          isClosed_biInter fun u hu => isClosed_biInter fun v hv => ?_)
    have hcu : ∀ u ∈ closedBall (0 : ℂ) r, ContinuousOn (fun x => ψ (ln y x + u)) S :=
      fun u hu =>
      h.cont.comp ((ln_cont y).add continuous_const).continuousOn fun x hx =>
        hB (hball x hx r (hr.2.le.trans (hds j)) (by simpa using hu))
    have h0 := hcu 0 (mem_closedBall_self hr.1.le)
    simp only [add_zero] at h0
    exact
      hS.isClosed.isClosed_le
        (continuous_dist.comp_continuousOn
          ((hcu u (sphere_subset_closedBall hu)).prodMk h0))
        (continuousOn_const.mul
          (continuous_dist.comp_continuousOn
            ((hcu v (sphere_subset_closedBall hv)).prodMk h0)))
  have hmono : Monotone F := fun i j hij x hx =>
    ⟨hx.1, fun r hr =>
      hx.2 r
        ⟨hr.1, hr.2.trans_le (div_le_div_of_nonneg_left hs.le (by positivity) (by gcongr))⟩⟩
  have hU : S = ⋃ j, F j :=
    by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun j x hx => hx.1)
    obtain ⟨ε, hε, h1⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1
        (h.met _ (hB (hball x hx s le_rfl (mem_closedBall_self hs.le))))
    obtain ⟨j, hj⟩ := exists_nat_gt (s / ε)
    refine mem_iUnion.2 ⟨j, hx, fun r hr => h1 ⟨hr.1, hr.2.trans ?_⟩⟩
    rw [div_lt_iff₀ hε] at hj
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mem_Ioi.1 hε]
  rw [show (fun x => ψ (ln y x)) '' S = ⋃ j, (fun x => ψ (ln y x)) '' F j by
      rw [← image_iUnion, ← hU],
    (show Monotone fun j => (fun x => ψ (ln y x)) '' F j from fun i j hij =>
        image_mono (hmono hij)).measure_iUnion]
  refine
    iSup_le fun j =>
      (line_est h.cont h.inj (isCompact_closedBall z₀ (3 * s)) hB hA
            (hS.of_isClosed_subset (hcl j) fun x hx => hx.1) (hd0 j)
            (fun x hx => hball x hx.1 _ (hds j)) fun x hx => hx.2).trans
        (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  exact
    mul_le_mul (le_abs_self _) (measureReal_mono (fun x hx => hx.1) hS.measure_ne_top)
      measureReal_nonneg (abs_nonneg _)

/--
**Gehring: a metrically quasiconformal map is absolutely continuous on almost every horizontal
segment.**
-/
theorem MQc.ac_line (h : MQc N ψ H) {z₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (hB : closedBall z₀ (3 * s) ⊆ N) :
    ∀ᵐ y : ℝ,
      |y - z₀.im| ≤ s →
        AbsolutelyContinuousOnInterval (fun x => ψ (ln y x)) (z₀.re - s) (z₀.re + s) :=
  by
  have := nu_finite (isCompact_closedBall z₀ (3 * s)) (h.cont.mono hB) (h.inj.mono hB)
  have hmono : Monotone fun t => (nu ψ (closedBall z₀ (3 * s))).real {z | z.im ≤ t} :=
    fun t t' htt => measureReal_mono fun z hz => le_trans (α := ℝ) hz htt
  filter_upwards [hmono.ae_differentiableAt] with y hyd hy
  set g : ℝ → ℂ := fun x => ψ (ln y x)
  set K :=
    |6 * H ^ 2 / π * deriv (fun t => (nu ψ (closedBall z₀ (3 * s))).real {z | z.im ≤ t}) y|
  have hI : ∀ {x}, x ∈ uIcc (z₀.re - s) (z₀.re + s) → |x - z₀.re| ≤ s := fun {x} hx => by
    rw [uIcc_of_le (by linarith)] at hx; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hmem : ∀ {x}, x ∈ uIcc (z₀.re - s) (z₀.re + s) → ln y x ∈ N := fun hx =>
    hB (closedBall_subset_closedBall (by linarith) (ln_mem (hI hx) hy))
  have hgc : ContinuousOn g (uIcc (z₀.re - s) (z₀.re + s)) :=
    h.cont.comp (ln_cont y).continuousOn fun x hx => hmem hx
  have hgi : InjOn g (uIcc (z₀.re - s) (z₀.re + s)) := fun x hx x' hx' e =>
    ln_inj y (h.inj (hmem hx) (hmem hx') e)
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨ε ^ 2 / (K + 1), by positivity, fun E hE hlt => ?_⟩
  obtain ⟨hE1, hE2⟩ := hE
  have hsub :
    ∀ i ∈ Finset.range E.1, uIcc (E.2 i).1 (E.2 i).2 ⊆ uIcc (z₀.re - s) (z₀.re + s) :=
    fun i hi => uIcc_subset_uIcc (hE1 i hi).1 (hE1 i hi).2
  set S : Set ℝ := ⋃ i ∈ Finset.range E.1, uIcc (E.2 i).1 (E.2 i).2
  have hS : IsCompact S := (Finset.range E.1).isCompact_biUnion fun i _ => isCompact_uIcc
  have hSs : S ⊆ uIcc (z₀.re - s) (z₀.re + s) := iUnion₂_subset hsub
  have hV : volume.real S ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 :=
    by
    refine
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    rw [uIcc, Real.volume_real_Icc_of_le inf_le_sup, max_sub_min_eq_abs, dist_comm,
      Real.dist_eq]
  have := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have h1 :
    ∀ i ∈ Finset.range E.1,
      ENNReal.ofReal (dist (g (E.2 i).1) (g (E.2 i).2)) ≤
        μH[1] (g '' uIoc (E.2 i).1 (E.2 i).2) :=
    fun i hi =>
    by
    refine
      (dist_le_hausdorff (isPreconnected_uIcc.image g (hgc.mono (hsub i hi)))
            (mem_image_of_mem g left_mem_uIcc) (mem_image_of_mem g right_mem_uIcc)).trans
        ?_
    have e :
      uIcc (E.2 i).1 (E.2 i).2 =
        insert (min (E.2 i).1 (E.2 i).2) (uIoc (E.2 i).1 (E.2 i).2) :=
      (insert_left_Ioc min_le_max).symm
    rw [e, image_insert_eq, insert_eq]
    exact (measure_union_le _ _).trans (by rw [measure_singleton, zero_add])
  have h2 :
    ∑ i ∈ Finset.range E.1, μH[1] (g '' uIoc (E.2 i).1 (E.2 i).2) ≤ μH[1] (g '' S) :=
    by
    rw [← measure_biUnion_finset]
    · exact
        measure_mono
          (iUnion₂_subset fun i hi =>
            image_mono
              (uIoc_subset_uIcc.trans
                (subset_biUnion_of_mem (u := fun i => uIcc (E.2 i).1 (E.2 i).2) hi)))
    · intro i hi j hj hij
      exact
        (hE2 hi hj hij).image hgi (uIoc_subset_uIcc.trans (hsub i hi))
          (uIoc_subset_uIcc.trans (hsub j hj))
    · intro i hi
      exact
        measurableSet_uIoc.image_of_continuousOn_injOn
          (hgc.mono (uIoc_subset_uIcc.trans (hsub i hi)))
          (hgi.mono (uIoc_subset_uIcc.trans (hsub i hi)))
  have h3 :=
    ((Finset.sum_le_sum h1).trans h2).trans
      (line_est' h hs hB hy hyd.hasDerivAt hS fun x hx => hI (hSs hx))
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at h3
  refine h3.trans_lt ((Real.sqrt_lt' hε).2 ?_)
  have h4 := hV.trans_lt hlt
  rw [lt_div_iff₀ (by positivity)] at h4
  have h5 : 0 ≤ volume.real S := measureReal_nonneg
  change K * volume.real S < ε ^ 2
  nlinarith

end MLC.Gehr
