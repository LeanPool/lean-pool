/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalFutureEndpoint
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFuturePathMap
import Mathlib.Tactic

/-! # Pitman future truncation -/

@[expose] public section

open Set Filter
open scoped NNReal

namespace PathLaws.DL
/-- BBO §5.4: extend a nonnegative-time path constantly to negative times. -/
def futureGapExtension (g : NonnegativePath) : C(ℝ, ℝ) :=
  ⟨fun t => g (Real.toNNReal t), g.continuous.comp continuous_real_toNNReal⟩

/-- BBO §5.4: coercivity survives the constant extension to negative times. -/
theorem futureGapExtension_admissible (g : NonnegativePath) (hg : Tendsto g atTop atTop) :
    FutureAdmissible (futureGapExtension g) := by
  -- At positive infinity the nonnegative-time projection tends to infinity.
  exact hg.comp Real.tendsto_toNNReal_atTop

/-- BBO §5.4: the scalar future minimum of the extension is the literal
infimum over the nonnegative-time future ray. -/
theorem futureMin_gapExtension (g : NonnegativePath) (hg : Tendsto g atTop atTop)
    (t : ℝ≥0) :
    futureMin ⟨futureGapExtension g, futureGapExtension_admissible g hg⟩ t =
      sInf (g '' Ici t) := by
  -- The projection and inclusion identify the two future rays.
  have himage : (futureGapExtension g) '' Ici (t : ℝ) = g '' Ici t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Real.toNNReal x, ?_, rfl⟩
      change t ≤ Real.toNNReal x
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hx
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(s : ℝ), ?_, ?_⟩
      · exact_mod_cast hs
      · simp [futureGapExtension]
  exact congrArg sInf himage

/-- BBO (5.5): the centered infinite-future root operation on a path with
a coercive root gap, represented as an actual continuous path. -/
noncomputable def futureWordDInfinite {n : ℕ} (p q : Fin n)
    (f : Fin n → NonnegativePath)
    (hg : Tendsto (fun t : ℝ≥0 => f p t - f q t) atTop atTop) :
    Fin n → NonnegativePath := fun j =>
  let gap : NonnegativePath := ⟨fun t => f p t - f q t,
    (f p).continuous.sub (f q).continuous⟩
  let g : {g : C(ℝ, ℝ) // FutureAdmissible g} :=
    ⟨futureGapExtension gap, futureGapExtension_admissible gap hg⟩
  have hMin : Continuous (fun t : ℝ≥0 => futureMin g (t : ℝ)) :=
    (continuous_futureMin g).comp NNReal.continuous_coe
  have hCentered : Continuous (fun t : ℝ≥0 => futureMin g (t : ℝ) - futureMin g 0) :=
    hMin.sub continuous_const
  ⟨fun t => f ((Equiv.swap p q) j) t + futureWordRoot p q j *
    (futureMin g t - futureMin g 0),
    (f ((Equiv.swap p q) j)).continuous.add (hCentered.const_mul _)⟩

/-- BBO (5.5): the continuous infinite root operation has the centered
future-infimum formula on nonnegative times. -/
theorem futureWordDInfinite_apply {n : ℕ} (p q : Fin n)
    (f : Fin n → NonnegativePath)
    (hg : Tendsto (fun t : ℝ≥0 => f p t - f q t) atTop atTop)
    (j : Fin n) (t : ℝ≥0) :
    futureWordDInfinite p q f hg j t = f ((Equiv.swap p q) j) t +
      futureWordRoot p q j *
        (sInf ((fun s : ℝ≥0 => f p s - f q s) '' Ici t) -
          sInf ((fun s : ℝ≥0 => f p s - f q s) '' Ici 0)) := by
  -- Replace the real extension's minimum by the nonnegative future infimum.
  let gap : NonnegativePath := ⟨fun t => f p t - f q t,
    (f p).continuous.sub (f q).continuous⟩
  change f ((Equiv.swap p q) j) t + futureWordRoot p q j *
    (futureMin ⟨futureGapExtension gap, futureGapExtension_admissible gap hg⟩ t -
      futureMin ⟨futureGapExtension gap, futureGapExtension_admissible gap hg⟩
        ((0 : ℝ≥0) : ℝ)) = _
  rw [futureMin_gapExtension gap hg t, futureMin_gapExtension gap hg 0]
  rfl

/-- BBO (5.5): the centered infinite root operation preserves a zero start. -/
theorem futureWordDInfinite_zero {n : ℕ} (p q : Fin n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0)
    (hg : Tendsto (fun t : ℝ≥0 => f p t - f q t) atTop atTop) (j : Fin n) :
    futureWordDInfinite p q f hg j 0 = 0 := by
  -- The two future minima at zero cancel.
  rw [futureWordDInfinite_apply]
  simp [hzero]

/-- Helper for BBO Lemma 5.3: positive linear lower and upper bounds on a gap give the
same bounds for its future minimum on every finite late-time window. -/
theorem futureInf_finite_linear_bounds (g : NonnegativePath) (a c : ℝ)
    (b t T : ℝ≥0) (ha : 0 ≤ a) (hbt : b ≤ t) (htT : t ≤ T)
    (hlower : ∀ s : ℝ≥0, b ≤ s → s ≤ T → a * (s : ℝ) ≤ g s)
    (hupper : g t ≤ c * (t : ℝ)) :
    a * (t : ℝ) ≤ sInf (g '' Icc t T) ∧
      sInf (g '' Icc t T) ≤ c * (t : ℝ) := by
  -- Every point in the future window satisfies the linear lower bound.
  constructor
  · apply le_csInf (show (g '' Icc t T).Nonempty from ⟨g t, ⟨t, ⟨le_rfl, htT⟩, rfl⟩⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.1) ha)
      (hlower s (le_trans hbt hs.1) hs.2)
  · -- Evaluation at the left endpoint supplies the upper bound.
    exact le_trans (csInf_le (isCompact_Icc.bddBelow_image g.continuous.continuousOn)
      ⟨t, ⟨le_rfl, htT⟩, rfl⟩) hupper

/-- Helper for BBO Lemma 5.3: a compact lower bound before a cutoff and a nonnegative tail
bound control the initial finite future minimum uniformly in the horizon. -/
theorem futureInf_finite_zero_bounds (g : NonnegativePath) (b T : ℝ≥0) (L : ℝ)
    (hzero : g 0 = 0) (hL : L ≤ 0)
    (hcompact : ∀ s ∈ Icc (0 : ℝ≥0) b, L ≤ g s)
    (htail : ∀ s : ℝ≥0, b ≤ s → s ≤ T → 0 ≤ g s) :
    L ≤ sInf (g '' Icc 0 T) ∧ sInf (g '' Icc 0 T) ≤ 0 := by
  -- The compact lower bound and nonnegative tail cover the entire window.
  constructor
  · apply le_csInf (show (g '' Icc 0 T).Nonempty from ⟨g 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩)
    rintro _ ⟨s, hs, rfl⟩
    by_cases hsb : s ≤ b
    · exact hcompact s ⟨zero_le, hsb⟩
    · exact le_trans hL (htail s (le_of_not_ge hsb) hs.2)
  · -- The zero-start value is a candidate in every window.
    simpa only [hzero] using
      (csInf_le (isCompact_Icc.bddBelow_image g.continuous.continuousOn)
        (show g 0 ∈ g '' Icc 0 T from ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩))

/-- Helper for BBO Lemma 5.3: the infinite future minimum has the same linear bounds as
the gap on a late tail with a nonnegative lower slope. -/
theorem futureInf_infinite_linear_bounds (g : NonnegativePath) (a c : ℝ)
    (b t : ℝ≥0) (ha : 0 ≤ a) (hbt : b ≤ t)
    (hlower : ∀ s : ℝ≥0, b ≤ s → a * (s : ℝ) ≤ g s)
    (hupper : g t ≤ c * (t : ℝ)) :
    a * (t : ℝ) ≤ sInf (g '' Ici t) ∧ sInf (g '' Ici t) ≤ c * (t : ℝ) := by
  -- The lower slope bounds the whole future ray and makes its image bounded below.
  have hl : ∀ s ∈ Ici t, a * (t : ℝ) ≤ g s := by
    intro s hs
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) ha)
      (hlower s (le_trans hbt hs))
  have hbdd : BddBelow (g '' Ici t) :=
    ⟨a * (t : ℝ), by rintro _ ⟨s, hs, rfl⟩; exact hl s hs⟩
  constructor
  · exact le_csInf ⟨g t, ⟨t, le_rfl, rfl⟩⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hl s hs)
  · -- The value at the left endpoint gives the upper bound.
    exact le_trans (csInf_le hbdd ⟨t, le_rfl, rfl⟩) hupper

/-- Helper for BBO Lemma 5.3: a compact lower bound and nonnegative tail also bound the
initial infinite future minimum between that lower bound and zero. -/
theorem futureInf_infinite_zero_bounds (g : NonnegativePath) (b : ℝ≥0) (L : ℝ)
    (hzero : g 0 = 0) (hL : L ≤ 0)
    (hcompact : ∀ s ∈ Icc (0 : ℝ≥0) b, L ≤ g s)
    (htail : ∀ s : ℝ≥0, b ≤ s → 0 ≤ g s) :
    L ≤ sInf (g '' Ici 0) ∧ sInf (g '' Ici 0) ≤ 0 := by
  -- The compact interval and late tail give a global lower bound.
  have hl : ∀ s : ℝ≥0, L ≤ g s := by
    intro s
    by_cases hs : s ≤ b
    · exact hcompact s ⟨zero_le, hs⟩
    · exact le_trans hL (htail s (le_of_not_ge hs))
  have hbdd : BddBelow (g '' Ici 0) :=
    ⟨L, by rintro _ ⟨s, _, rfl⟩; exact hl s⟩
  constructor
  · exact le_csInf ⟨g 0, ⟨0, le_rfl, rfl⟩⟩
      (by rintro _ ⟨s, _, rfl⟩; exact hl s)
  · -- Zero is a candidate for the infimum.
    simpa only [hzero] using
      (csInf_le hbdd (show g 0 ∈ g '' Ici 0 from ⟨0, le_rfl, rfl⟩))

/-- Helper for BBO Lemma 5.3: the infinite root transform preserves approximate coordinate
slopes up to the bounded initial future minimum. -/
theorem futureWordDInfinite_linear_error {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (ε L : ℝ) (p q j : Fin n) (b t : ℝ≥0)
    (hpq : p ≠ q) (hzero : ∀ k, f k 0 = 0) (hL : L ≤ 0)
    (hg : Tendsto (fun s : ℝ≥0 => f p s - f q s) atTop atTop)
    (hbt : b ≤ t) (ha : 0 ≤ μ p - μ q - 2 * ε)
    (happrox : ∀ k s, b ≤ s → |f k s - μ k * (s : ℝ)| ≤ ε * (s : ℝ))
    (hcompact : ∀ s ∈ Icc (0 : ℝ≥0) b, L ≤ f p s - f q s) :
    |futureWordDInfinite p q f hg j t - μ j * (t : ℝ)| ≤ 3 * ε * (t : ℝ) - L := by
  let gap : NonnegativePath := ⟨fun s => f p s - f q s,
    (f p).continuous.sub (f q).continuous⟩
  -- Coordinate errors bound the gap and hence its future minimum.
  have hgap (s : ℝ≥0) (hs : b ≤ s) :
      (μ p - μ q - 2 * ε) * (s : ℝ) ≤ gap s ∧
        gap s ≤ (μ p - μ q + 2 * ε) * (s : ℝ) := by
    have hp := abs_le.mp (happrox p s hs)
    have hq := abs_le.mp (happrox q s hs)
    dsimp [gap]
    constructor <;> nlinarith
  have hlate := futureInf_infinite_linear_bounds gap (μ p - μ q - 2 * ε)
    (μ p - μ q + 2 * ε) b t ha hbt
    (fun s hs => (hgap s hs).1) (hgap t hbt).2
  have hstart := futureInf_infinite_zero_bounds gap b L (by simp [gap, hzero]) hL
    hcompact (fun s hs => le_trans (mul_nonneg ha s.val_nonneg) (hgap s hs).1)
  have hj := abs_le.mp (happrox j t hbt)
  have hp := abs_le.mp (happrox p t hbt)
  have hq := abs_le.mp (happrox q t hbt)
  rw [futureWordDInfinite_apply]
  change |f ((Equiv.swap p q) j) t + futureWordRoot p q j *
    (sInf (gap '' Ici t) - sInf (gap '' Ici 0)) - μ j * (t : ℝ)| ≤ _
  -- The infimum correction restores the original slopes after the coordinate swap.
  apply abs_le.mpr
  by_cases hjp : j = p
  · subst j
    simp only [futureWordRoot, ↓reduceIte, hpq, sub_zero, Equiv.swap_apply_left]
    constructor <;> nlinarith [hq.1, hq.2, hlate.1, hlate.2, hstart.1, hstart.2]
  · by_cases hjq : j = q
    · subst j
      simp only [futureWordRoot, hjp, ↓reduceIte, zero_sub, Equiv.swap_apply_right]
      constructor <;> nlinarith [hp.1, hp.2, hlate.1, hlate.2, hstart.1, hstart.2]
    · simp only [futureWordRoot, hjp, hjq, ↓reduceIte, sub_self, zero_mul, add_zero,
        Equiv.swap_apply_of_ne_of_ne hjp hjq]
      constructor <;> nlinarith [hj.1, hj.2]

/-- Helper for BBO Lemma 5.3: strictly ordered coordinate slopes make the positive-root gap
coercive, so the infinite root map is defined on the intended paths. -/
theorem futureWordGap_tendsto_atTop {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (p q : Fin n) (hμ : μ q < μ p)
    (hslopes : ∀ ε > 0, ∃ b : ℝ≥0, ∀ k s, b ≤ s →
      |f k s - μ k * (s : ℝ)| ≤ ε * (s : ℝ)) :
    Tendsto (fun s : ℝ≥0 => f p s - f q s) atTop atTop := by
  -- Half of the strictly positive gap slope remains after the two errors.
  let ε := (μ p - μ q) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨b, hb⟩ := hslopes ε hε
  have ha : 0 < μ p - μ q - 2 * ε := by dsimp [ε]; linarith
  have hlinear : Tendsto (fun s : ℝ≥0 => (μ p - μ q - 2 * ε) * (s : ℝ))
      atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop ha
  apply tendsto_atTop_mono' atTop ?_ hlinear
  filter_upwards [eventually_ge_atTop b] with s hs
  have hp := abs_le.mp (hb p s hs)
  have hq := abs_le.mp (hb q s hs)
  nlinarith [hp.1, hp.2, hq.1, hq.2]

private theorem futureWord_center_cost {L δ : ℝ} (hL : L ≤ 0) (hδ : 0 < δ)
    {t : ℝ≥0} (ht : Real.toNNReal ((-2 * L) / δ) ≤ t) : -2 * L ≤ δ * (t : ℝ) := by
  -- Convert the time cutoff to a bound on the fixed centering cost.
  have hc : ((Real.toNNReal ((-2 * L) / δ) : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast ht
  rw [Real.coe_toNNReal _ (div_nonneg (by linarith) hδ.le)] at hc
  exact mul_comm (t : ℝ) δ ▸ (div_le_iff₀ hδ).mp hc

/-- Helper for BBO Lemma 5.3: an infinite positive-root future transform preserves all
coordinate slopes of a zero-start path. -/
theorem futureWordDInfinite_preserves_slopes {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (p q : Fin n) (hpq : p ≠ q) (hμ : μ q < μ p)
    (hzero : ∀ k, f k 0 = 0)
    (hg : Tendsto (fun s : ℝ≥0 => f p s - f q s) atTop atTop)
    (hslopes : ∀ ε > 0, ∃ b : ℝ≥0, ∀ k s, b ≤ s →
      |f k s - μ k * (s : ℝ)| ≤ ε * (s : ℝ)) :
    ∀ δ > 0, ∃ b : ℝ≥0, ∀ k s, b ≤ s →
      |futureWordDInfinite p q f hg k s - μ k * (s : ℝ)| ≤ δ * (s : ℝ) := by
  intro δ hδ
  -- Choose an input error small against both the desired error and the gap slope.
  let ε := min (δ / 6) ((μ p - μ q) / 4)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hεδ : ε ≤ δ / 6 := min_le_left _ _
  have hεμ : ε ≤ (μ p - μ q) / 4 := min_le_right _ _
  obtain ⟨b, hb⟩ := hslopes ε hε
  let gap : NonnegativePath := ⟨fun s => f p s - f q s,
    (f p).continuous.sub (f q).continuous⟩
  -- Compactness bounds the initial gap, independently of time.
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) b)).bddBelow_image
    gap.continuous.continuousOn
  let L := min L₀ 0
  have hL : L ≤ 0 := min_le_right _ _
  have hcompact : ∀ s ∈ Icc (0 : ℝ≥0) b, L ≤ f p s - f q s := by
    intro s hs
    exact le_trans (min_le_left _ _) (hL₀ ⟨s, hs, rfl⟩)
  -- Beyond a larger cutoff the fixed centering cost is absorbed by δt/2.
  let B : ℝ≥0 := max b (Real.toNNReal ((-2 * L) / δ))
  refine ⟨B, ?_⟩
  intro k t ht
  have hbt : b ≤ t := le_trans (le_max_left _ _) ht
  have hcost := futureWord_center_cost hL hδ ((le_max_right b _).trans ht)
  have hbound := futureWordDInfinite_linear_error f μ ε L p q k b t hpq hzero hL hg
    hbt (by linarith) hb hcompact
  have ht0 : 0 ≤ (t : ℝ) := t.val_nonneg
  nlinarith

/-- BBO (5.3), helper for Lemma 5.3: a finite root transform preserves approximate coordinate
slopes uniformly over horizons, up to the bounded initial minimum. -/
theorem futureWordD_uniform_linear_error {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (ε L : ℝ) (p q j : Fin n) (b t T : ℝ≥0)
    (hpq : p ≠ q) (hzero : ∀ k, f k 0 = 0) (hL : L ≤ 0)
    (hbt : b ≤ t) (htT : t ≤ T) (ha : 0 ≤ μ p - μ q - 2 * ε)
    (happrox : ∀ k s, b ≤ s → s ≤ T →
      |f k s - μ k * (s : ℝ)| ≤ ε * (s : ℝ))
    (hcompact : ∀ s ∈ Icc (0 : ℝ≥0) b, L ≤ f p s - f q s) :
    |futureWordD T p q f j t - μ j * (t : ℝ)| ≤ 3 * ε * (t : ℝ) - L := by
  let gap : NonnegativePath := ⟨fun s => f p s - f q s,
    (f p).continuous.sub (f q).continuous⟩
  -- Coordinate errors give upper and lower linear bounds for the gap.
  have hgap (s : ℝ≥0) (hs : b ≤ s) (hsT : s ≤ T) :
      (μ p - μ q - 2 * ε) * (s : ℝ) ≤ gap s ∧
        gap s ≤ (μ p - μ q + 2 * ε) * (s : ℝ) := by
    have hp := abs_le.mp (happrox p s hs hsT)
    have hq := abs_le.mp (happrox q s hs hsT)
    dsimp [gap]
    constructor <;> nlinarith
  have hlate := futureInf_finite_linear_bounds gap (μ p - μ q - 2 * ε)
    (μ p - μ q + 2 * ε) b t T ha hbt htT
    (fun s hs hsT => (hgap s hs hsT).1) (hgap t hbt htT).2
  -- Compact control and the positive late slope bound the centering uniformly.
  have hstart := futureInf_finite_zero_bounds gap b T L (by simp [gap, hzero]) hL
    hcompact (fun s hs hsT => le_trans (mul_nonneg ha s.val_nonneg) (hgap s hs hsT).1)
  have hj := abs_le.mp (happrox j t hbt htT)
  have hp := abs_le.mp (happrox p t hbt htT)
  have hq := abs_le.mp (happrox q t hbt htT)
  rw [futureWordD_futureInf T t htT f p q j hzero]
  change |f ((Equiv.swap p q) j) t + futureWordRoot p q j *
    (sInf (gap '' Icc t T) - sInf (gap '' Icc 0 T)) - μ j * (t : ℝ)| ≤ _
  -- Check the two affected coordinates and the unaffected coordinates.
  apply abs_le.mpr
  by_cases hjp : j = p
  · subst j
    simp only [futureWordRoot, ↓reduceIte, hpq, sub_zero, Equiv.swap_apply_left]
    constructor <;> nlinarith [hq.1, hq.2, hlate.1, hlate.2, hstart.1, hstart.2]
  · by_cases hjq : j = q
    · subst j
      simp only [futureWordRoot, hjp, ↓reduceIte, zero_sub, Equiv.swap_apply_right]
      constructor <;> nlinarith [hp.1, hp.2, hlate.1, hlate.2, hstart.1, hstart.2]
    · simp only [futureWordRoot, hjp, hjq, ↓reduceIte, sub_self, zero_mul, add_zero,
        Equiv.swap_apply_of_ne_of_ne hjp hjq]
      constructor <;> nlinarith [hj.1, hj.2]

private theorem futureInf_retained_candidate (f : NonnegativePath) (t a b : ℝ≥0)
    (E : Set ℝ≥0) (hta : t ≤ a) (hab : a ≤ b)
    (hsub : Icc t b ⊆ E)
    (houtside : ∀ s ∈ E, t ≤ s ∧ (s ≤ b ∨ f a ≤ f s)) :
    sInf (f '' E) = sInf (f '' Icc t b) := by
  -- The minimum on the retained window is bounded by the retained candidate.
  obtain ⟨u, hu, humin⟩ := (isCompact_Icc : IsCompact (Icc t b)).exists_isMinOn
    ⟨a, hta, hab⟩ f.continuous.continuousOn
  have hglobal : ∀ s ∈ E, f u ≤ f s := by
    intro s hs
    obtain ⟨hts, hshort | hlate⟩ := houtside s hs
    · exact humin ⟨hts, hshort⟩
    · exact le_trans (humin ⟨hta, hab⟩) hlate
  have hbdd : BddBelow (f '' E) :=
    ⟨f u, by rintro _ ⟨s, hs, rfl⟩; exact hglobal s hs⟩
  -- The same attained minimum describes both infima.
  have hE : sInf (f '' E) = f u := le_antisymm (csInf_le hbdd ⟨u, hsub hu, rfl⟩)
    (le_csInf ⟨_, ⟨u, hsub hu, rfl⟩⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hglobal s hs))
  have hI : sInf (f '' Icc t b) = f u := le_antisymm
    (csInf_le (isCompact_Icc.bddBelow_image f.continuous.continuousOn) ⟨u, hu, rfl⟩)
    (le_csInf ⟨_, ⟨u, hu, rfl⟩⟩ (by
      rintro _ ⟨s, hs, rfl⟩; exact humin hs))
  exact hE.trans hI.symm

/-- Helper for BBO Lemma 5.3: two paths with a common retained prefix have the same
finite and infinite future infima if both tails exceed one retained value. -/
theorem futureInf_varying_path_cutoff (f g : NonnegativePath) (t a b T : ℝ≥0)
    (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (heq : ∀ s, s ≤ b → f s = g s)
    (hf : ∀ s, b ≤ s → f a ≤ f s)
    (hg : ∀ s, b ≤ s → s ≤ T → f a ≤ g s) :
    sInf (g '' Icc t T) = sInf (f '' Ici t) := by
  -- Exclude the two tails using the common retained candidate.
  have hfinite := futureInf_retained_candidate g t a b (Icc t T) hta hab
    (fun _ hs => ⟨hs.1, hs.2.trans hbT⟩) (fun s hs =>
      ⟨hs.1, (le_total s b).elim Or.inl (fun h => Or.inr ((heq a hab).symm ▸ hg s h hs.2))⟩)
  have hinfinite := futureInf_retained_candidate f t a b (Ici t) hta hab
    (fun _ hs => hs.1) (fun s hs =>
      ⟨hs, (le_total s b).elim Or.inl (fun h => Or.inr (hf s h))⟩)
  -- Agreement on the retained window identifies its two images.
  have himage : g '' Icc t b = f '' Icc t b :=
    image_congr (fun s hs => (heq s hs.2).symm)
  rw [hfinite, hinfinite, himage]

/-- Helper for BBO Lemma 5.3: a finite root operation on a varying input agrees with the
infinite operation on a common retained prefix when both tails are excluded. -/
theorem futureWordD_varying_path_cutoff {n : ℕ} (f g : Fin n → NonnegativePath)
    (hzero : ∀ j, g j 0 = 0) (p q j : Fin n) (t a b T : ℝ≥0)
    (hcoercive : Tendsto (fun s : ℝ≥0 => f p s - f q s) atTop atTop)
    (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (heq : ∀ j s, s ≤ b → f j s = g j s)
    (hf : ∀ s, b ≤ s → f p a - f q a ≤ f p s - f q s)
    (hg : ∀ s, b ≤ s → s ≤ T → f p a - f q a ≤ g p s - g q s) :
    futureWordD T p q g j t = futureWordDInfinite p q f hcoercive j t := by
  let F : NonnegativePath := ⟨fun s => f p s - f q s,
    (f p).continuous.sub (f q).continuous⟩
  let G : NonnegativePath := ⟨fun s => g p s - g q s,
    (g p).continuous.sub (g q).continuous⟩
  -- Use the same candidate to identify the future minima at t and zero.
  have heqgap : ∀ s, s ≤ b → F s = G s := by
    intro s hs
    change f p s - f q s = g p s - g q s
    rw [heq p s hs, heq q s hs]
  have ht := futureInf_varying_path_cutoff F G t a b T hta hab hbT heqgap hf hg
  have h0 := futureInf_varying_path_cutoff F G 0 a b T zero_le hab hbT heqgap hf hg
  rw [futureWordD_futureInf T t (le_trans (le_trans hta hab) hbT) g p q j hzero,
    futureWordDInfinite_apply]
  simp only [F, G, ContinuousMap.coe_mk] at ht h0
  rw [ht, h0, ← heq _ t (le_trans hta hab)]

/-- Helper for BBO Lemma 5.3: uniform slopes for varying finite-horizon inputs transfer to
their finite root transforms when those inputs stabilize on every prefix. -/
theorem futureWordD_varying_preserves_slopes {n : ℕ}
    (f : Fin n → NonnegativePath) (g : ℝ≥0 → Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (p q : Fin n) (hpq : p ≠ q) (hμ : μ q < μ p)
    (hzero : ∀ T j, g T j 0 = 0)
    (hprefix : ∀ b : ℝ≥0, ∃ B : ℝ≥0, ∀ T, B ≤ T →
      ∀ j s, s ≤ b → f j s = g T j s)
    (hslopes : ∀ ε > 0, ∃ b B : ℝ≥0, ∀ T, B ≤ T → ∀ j s,
      b ≤ s → s ≤ T → |g T j s - μ j * (s : ℝ)| ≤ ε * (s : ℝ)) :
    ∀ δ > 0, ∃ b B : ℝ≥0, ∀ T, B ≤ T → ∀ j s, b ≤ s → s ≤ T →
      |futureWordD T p q (g T) j s - μ j * (s : ℝ)| ≤ δ * (s : ℝ) := by
  intro δ hδ
  -- Take a uniform input error small against the desired error and gap slope.
  let ε := min (δ / 6) ((μ p - μ q) / 4)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hεδ : ε ≤ δ / 6 := min_le_left _ _
  have hεμ : ε ≤ (μ p - μ q) / 4 := min_le_right _ _
  obtain ⟨b, B₁, hb⟩ := hslopes ε hε
  obtain ⟨B₂, hB₂⟩ := hprefix b
  let gap : NonnegativePath := ⟨fun s => f p s - f q s,
    (f p).continuous.sub (f q).continuous⟩
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) b)).bddBelow_image
    gap.continuous.continuousOn
  let L := min L₀ 0
  have hL : L ≤ 0 := min_le_right _ _
  let b' : ℝ≥0 := max b (Real.toNNReal ((-2 * L) / δ))
  refine ⟨b', max B₁ B₂, ?_⟩
  intro T hT j t ht htT
  have hT₁ : B₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT₂ : B₂ ≤ T := le_trans (le_max_right _ _) hT
  have hbt : b ≤ t := le_trans (le_max_left _ _) ht
  -- Prefix agreement transfers one compact lower bound to every large horizon.
  have hcompact : ∀ s ∈ Icc (0 : ℝ≥0) b, L ≤ g T p s - g T q s := by
    intro s hs
    rw [← hB₂ T hT₂ p s hs.2, ← hB₂ T hT₂ q s hs.2]
    exact le_trans (min_le_left _ _) (hL₀ ⟨s, hs, rfl⟩)
  have hbound := futureWordD_uniform_linear_error (g T) μ ε L p q j b t T hpq
    (hzero T) hL hbt htT (by linarith) (hb T hT₁) hcompact
  -- Absorb the fixed centering cost at the larger time cutoff.
  have hcost := futureWord_center_cost hL hδ ((le_max_right b _).trans ht)
  have ht0 : 0 ≤ (t : ℝ) := t.val_nonneg
  nlinarith

/-- Helper for BBO Lemma 5.3: a positive root word admits an infinite stage
with the original slopes and eventual agreement of the finite stages on every prefix. -/
noncomputable def futureWordDInfiniteStageOfPositiveWord {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (hμ : StrictAnti μ) (hz : ∀ j, f j 0 = 0)
    (hs : ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |f j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ))
    (whole : List ℕ)
    (hpositive : ∀ u v i, whole = u ++ i :: v → ∃ hi : i + 1 < n,
      futureWordFinSwaps n u ⟨i, by omega⟩ < futureWordFinSwaps n u ⟨i + 1, hi⟩)
    (u w : List ℕ) (hw : whole = u ++ w) :
    {g : Fin n → NonnegativePath //
      (∀ j, g j 0 = 0) ∧
      (∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t → |g j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ)) ∧
      (∀ ε > 0, ∃ b B : ℝ≥0, ∀ T, B ≤ T → ∀ j t, b ≤ t → t ≤ T →
        |futureWordDAction T (futureWordFinSwaps n u) w f j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ)) ∧
      (∀ a : ℝ≥0, ∃ B : ℝ≥0, ∀ T, B ≤ T → ∀ j t, t ≤ a →
        g j t = futureWordDAction T (futureWordFinSwaps n u) w f j t)} := by
  induction w generalizing u with
  | nil =>
    -- The empty stage is the original path at every horizon.
    refine ⟨f, hz, hs, ?_, fun a => ⟨a, fun _ _ _ _ _ => rfl⟩⟩
    intro ε hε
    obtain ⟨b, hb⟩ := hs ε hε
    exact ⟨b, b, fun _ _ j t ht _ => hb j t ht⟩
  | cons i w ih =>
    -- The positive order fixes the outer root.
    have hroot := hpositive u w i hw
    have hi : i + 1 < n := hroot.choose
    let p : Fin n := futureWordFinSwaps n u ⟨i, by omega⟩
    let q : Fin n := futureWordFinSwaps n u ⟨i + 1, hi⟩
    have hpq : p < q := hroot.choose_spec
    let G (T : ℝ≥0) := futureWordDAction T
      (futureWordFinSwaps n (u ++ [i])) w f
    obtain ⟨g, hg0, hg, hG, heq⟩ := ih (u ++ [i]) (by simpa only [List.append_assoc,
      List.singleton_append] using hw)
    have hc := futureWordGap_tendsto_atTop g μ p q (hμ hpq) hg
    have hstep (T : ℝ≥0) : futureWordDAction T (futureWordFinSwaps n u) (i :: w) f =
        futureWordD T p q (G T) := by
      have hsnoc (pre : List ℕ) :
          futureWordFinSwaps n (pre ++ [i]) =
            (futureWordFinSwap n i).trans (futureWordFinSwaps n pre) := by
        induction pre with
        | nil => ext x; rfl
        | cons j pre ih =>
          simp only [List.cons_append, futureWordFinSwaps, ih, Equiv.trans_assoc]
      simp only [futureWordDAction, dite_eq_left hi, G, hsnoc u, p, q]
    have hG0 (T : ℝ≥0) := futureWordDAction_zero T (futureWordFinSwaps n (u ++ [i])) w f hz
    -- Propagate infinite slopes and uniform finite slopes through the outer root.
    refine ⟨futureWordDInfinite p q g hc, futureWordDInfinite_zero p q g hg0 hc,
      futureWordDInfinite_preserves_slopes g μ p q hpq.ne (hμ hpq) hg0 hc hg, ?_, ?_⟩
    · simp_rw [hstep]
      exact futureWordD_varying_preserves_slopes g G μ p q hpq.ne (hμ hpq) hG0 heq hG
    -- Compare the retained value against both coercive tails.
    intro a
    let ε := (μ p - μ q) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith [hμ hpq]
    obtain ⟨b, B, hb⟩ := hG ε hε
    have hlinear : Tendsto (fun s : ℝ≥0 => 2 * ε * (s : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by positivity)
    obtain ⟨c, hc'⟩ := eventually_atTop.1
      ((hlinear.eventually_ge_atTop (g p a - g q a)).and
        (hc.eventually_ge_atTop (g p a - g q a)))
    let r := max a (max b c)
    obtain ⟨R, hR⟩ := heq r
    refine ⟨max r (max B R), fun T hT j t ht => ?_⟩
    have ⟨hrT, hBT, hRT⟩ := max_le_iff.mp hT |>.imp_right max_le_iff.mp
    rw [hstep]
    symm
    apply futureWordD_varying_path_cutoff g (G T) (hG0 T) p q j t a r T hc
      ht (le_max_left _ _) hrT (hR T hRT)
    · exact fun s hrs => (hc' s ((le_max_right b c).trans ((le_max_right a _).trans hrs))).2
    · intro s hrs hsT
      have hbs := (le_max_left b c).trans ((le_max_right a _).trans hrs)
      have hl := (hc' s ((le_max_right b c).trans ((le_max_right a _).trans hrs))).1
      have hp := (abs_le.mp (hb T hBT p s hbs hsT)).1
      have hq := (abs_le.mp (hb T hBT q s hbs hsT)).2
      dsimp [ε] at hp hq hl
      linarith

/-- BBO §5.4 specializes the infinite stage to the canonical conjugated-root order. -/
noncomputable def futureWordDInfiniteStage {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (hμ : StrictAnti μ) (hz : ∀ j, f j 0 = 0)
    (hs : ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |f j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ))
    (u w : List ℕ) (hw : (pitmanCanonicalWord n).reverse = u ++ w) :
    {g : Fin n → NonnegativePath //
      (∀ j, g j 0 = 0) ∧
      (∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t → |g j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ)) ∧
      (∀ ε > 0, ∃ b B : ℝ≥0, ∀ T, B ≤ T → ∀ j t, b ≤ t → t ≤ T →
        |futureWordDAction T (futureWordFinSwaps n u) w f j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ)) ∧
      (∀ a : ℝ≥0, ∃ B : ℝ≥0, ∀ T, B ≤ T → ∀ j t, t ≤ a →
        g j t = futureWordDAction T (futureWordFinSwaps n u) w f j t)} :=
  futureWordDInfiniteStageOfPositiveWord f μ hμ hz hs (pitmanCanonicalWord n).reverse
    (futureWordFinSwaps_canonical_positive n) u w hw

/-- Helper for BBO Lemma 5.3: the finite canonical future word equals its infinite stage on
every retained compact prefix for all sufficiently large finite horizons. -/
theorem futureWordDAction_canonical_truncation {n : ℕ} (f : Fin n → NonnegativePath)
    (μ : Fin n → ℝ) (hμ : StrictAnti μ) (hz : ∀ j, f j 0 = 0)
    (hs : ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |f j t - μ j * (t : ℝ)| ≤ ε * (t : ℝ)) (a : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ T, B ≤ T → ∀ j t, t ≤ a →
      (futureWordDInfiniteStage f μ hμ hz hs [] (pitmanCanonicalWord n).reverse rfl).val j t =
        futureWordDAction T (Equiv.refl _) (pitmanCanonicalWord n).reverse f j t := by
  -- The empty conjugating prefix gives the identity permutation.
  exact (futureWordDInfiniteStage f μ hμ hz hs [] _ rfl).property.2.2.2 a

end PathLaws.DL
end
