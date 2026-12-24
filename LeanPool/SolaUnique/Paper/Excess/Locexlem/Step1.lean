/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Locexlem.BorelRepresentative
public import LeanPool.SolaUnique.Paper.Excess.GoodRadii
public import LeanPool.SolaUnique.Paper.Prelim.Diff
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents

/-!
# locexlem#step1

We work with measures on the open subtype. Their extensions by zero are pushforwards
under the inclusion. The sign index is true for plus and false for minus.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PLaplace.Paper.locexlem

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Q : Opens (Fin n → ℝ)}

/-- Volume of the unit ball. -/
def unitVol (n : ℕ) := volume.real (ball (0 : Fin n → ℝ) 1)

/-- The two strict tails. -/
def tail (w : (Fin n → ℝ) → ℝ) (b : Bool) (l : ℕ) : Set (Fin n → ℝ) :=
  if b then {y | (l : ℝ) < w y} else {y | w y < -(l : ℝ)}

/-- Hypothesis of (a) or (b). -/
def Thin (w : (Fin n → ℝ) → ℝ) (c : ℝ) (x : Fin n → ℝ) (b : Bool) (l : ℕ) (r : ℝ) :=
  c * r ^ n ≤ volume.real (ball x (r / 16) \ tail w b l)

/-- Local data of Lemma `locexlem`, with a choice of jets. -/
structure Data (p : ℝ) [Fact (1 ≤ p)] (Q : Opens (Fin n → ℝ)) where
  hp : 2 < p
  hpn : p < n
  bounded : Bornology.IsBounded (Q : Set (Fin n → ℝ))
  /-- The function whose level sets are being estimated. -/
  w : (Fin n → ℝ) → ℝ
  int : Integrable w (volume.restrict (Q : Set (Fin n → ℝ)))
  /-- The chosen pointwise representative of the truncations. -/
  wt : (Fin n → ℝ) → ℝ
  /-- Weak gradients of the truncations at integer heights. -/
  G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  /-- The common truncation energy bound. -/
  Cw : ℝ
  tr : Truncations p Q w wt G Cw
  /-- The positive and negative limiting measures. -/
  β : Bool → Measure Q
  fin : ∀ b, IsFiniteMeasure (β b)
  /-- The diffuse sink measures indexed by sign and height. -/
  s : Bool → ℕ → Measure Q
  bound : ∃ S : ℝ, ∀ b l, 1 ≤ l → s b l Set.univ ≤ ENNReal.ofReal S
  diffuse : ∀ b l, 1 ≤ l → ∀ E : Set Q, MeasurableSet E →
    IsPolar p (Subtype.val '' E) → s b l E = 0
  carried : ∀ l : ℕ, 1 ≤ l →
    s true l {x | wt x.val < l} = 0 ∧ s false l {x | -(l : ℝ) < wt x.val} = 0
  /-- The lower volume threshold for a thin tail. -/
  c : ℝ
  /-- The constant in the local excess estimate. -/
  C : ℝ
  hc : 0 < c
  hc' : c ≤ unitVol n / (2 * 16 ^ n)
  ab : ∀ b l, 1 ≤ l → ∀ x r, 0 < r → ball x r ⊆ Q → Thin w c x b l r →
    (β b).real (Subtype.val ⁻¹' ball x (r / 16)) ≤
      C * ((s b l).real (Subtype.val ⁻¹' ball x r) +
        r ^ (((n : ℝ) - p) / p) * volume.real (tail w b l ∩ ball x r) ^
          (1 / conjExponent n p hp hpn))

variable (d : Data p Q)

/-- Energy measure on the open subtype. -/
def energyMeasure (j : ℕ) : Measure Q :=
  (volume.withDensity (fun x => ENNReal.ofReal (len (d.G j x) ^ p))).comap Subtype.val

/-- The dyadic series starting at index one. -/
def series {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) : Measure X :=
  Measure.sum fun i : ℕ => ((2 : ℝ≥0) ^ (i+1))⁻¹ • μ (i+1)

/-- Reference measure on Q from the proof of Lemma `locexlem`. -/
def reference : Measure Q :=
  d.β true + d.β false + series (fun j => d.s true j + d.s false j) +
    series (fun j => (j : ℝ≥0)⁻¹ • energyMeasure d j)

private theorem series_finite {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X)
    {A : ℝ≥0∞} (hA : A ≠ ∞) (h : ∀ i, 1 ≤ i → μ i Set.univ ≤ A) :
    IsFiniteMeasure (series μ) := by
  constructor
  rw [series, Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (b := ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i * A) (tsum_le_tsum ?_) ?_
  · intro i
    dsimp only
    rw [Measure.coe_nnreal_smul_apply, ← inv_pow, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num),
      ENNReal.coe_ofNat]
    exact mul_le_mul' (pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two)
        (Nat.le_succ i)) (h _ (by omega))
  · rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top (by norm_num) hA.lt_top

private theorem series_bound {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X)
    {ν : Measure X} (h : series μ ≤ ν) (j : ℕ) (hj : 1 ≤ j) :
    μ j ≤ (2 : ℝ≥0) ^ j • ν := by
  cases j with
  | zero => omega
  | succ i =>
    have hle : ((2 : ℝ≥0) ^ (i+1))⁻¹ • μ (i+1) ≤ ν :=
      (Measure.le_sum _ i).trans h
    calc
      _ = (2 : ℝ≥0) ^ (i+1) • (((2 : ℝ≥0) ^ (i+1))⁻¹ • μ (i+1)) :=
        (smul_inv_smul₀ (by positivity : (2 : ℝ≥0) ^ (i+1) ≠ 0) _).symm
      _ ≤ _ := by
        intro s
        rw [Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply]
        exact mul_le_mul_right (hle s) _

private theorem energy_apply {j : ℕ} (hj : 1 ≤ j) (A : Set Q) (hA : MeasurableSet A) :
    energyMeasure d j A = ENNReal.ofReal (∫ x in Subtype.val '' A, len (d.G j x) ^ p) := by
  have he : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  rw [energyMeasure, he.comap_apply, withDensity_apply _ (he.measurableSet_image' hA)]
  have hi := A21_integrable_len_rpow (lt_trans (by norm_num) d.hp)
    (d.tr.jet j (by exact_mod_cast (show 0 < j by omega))).2.1
  exact (ofReal_integral_eq_lintegral_ofReal
    (hi.mono_measure (Measure.restrict_mono (show Subtype.val '' A ⊆ (Q : Set (Fin n → ℝ)) from
      by rintro _ ⟨x, _, rfl⟩; exact x.property) le_rfl))
    (Eventually.of_forall fun x => Real.rpow_nonneg (len_nonneg _) _)).symm

private theorem ref_finite : IsFiniteMeasure (reference d) := by
  have := d.fin true
  have := d.fin false
  obtain ⟨S, hS⟩ := d.bound
  have hs : IsFiniteMeasure (series (fun j => d.s true j + d.s false j)) := by
    refine series_finite _ (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top (r := S), ENNReal.ofReal_ne_top (r := S)⟩) ?_
    intro i hi
    rw [add_apply]
    exact add_le_add (hS true i hi) (hS false i hi)
  have hg : IsFiniteMeasure (series (fun j => (j : ℝ≥0)⁻¹ • energyMeasure d j)) := by
    refine series_finite _ (ENNReal.ofReal_ne_top (r := d.Cw)) ?_
    intro j hj
    have hj0 : 0 < j := by omega
    rw [Measure.coe_nnreal_smul_apply, energy_apply d hj _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (d.tr.energy j hj)) _).trans ?_
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_natCast, mul_left_comm,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_one]
  unfold reference
  infer_instance


private theorem beta_le (b : Bool) : d.β b ≤ reference d := by
  apply Measure.le_add_right
  apply Measure.le_add_right
  cases b
  · exact Measure.le_add_left le_rfl
  · exact Measure.le_add_right le_rfl

private theorem sink_le (b : Bool) (j : ℕ) (hj : 1 ≤ j) :
    d.s b j ≤ (2 : ℝ≥0) ^ j • reference d := by
  have h : series (fun i => d.s true i + d.s false i) ≤ reference d :=
    Measure.le_add_right (Measure.le_add_left le_rfl)
  refine le_trans ?_ (series_bound _ h j hj)
  cases b
  · exact Measure.le_add_left le_rfl
  · exact Measure.le_add_right le_rfl

private theorem energy_le (j : ℕ) (hj : 1 ≤ j) :
    energyMeasure d j ≤ ((2 : ℝ≥0) ^ j * j) • reference d := by
  have h : series (fun i => (i : ℝ≥0)⁻¹ • energyMeasure d i) ≤ reference d :=
    Measure.le_add_left le_rfl
  have hj0 : 0 < j := by omega
  have hle := series_bound _ h j hj
  rw [mul_comm, mul_smul]
  calc
    _ = (j : ℝ≥0) • ((j : ℝ≥0)⁻¹ • energyMeasure d j) :=
      (smul_inv_smul₀ (by positivity : (j : ℝ≥0) ≠ 0) _).symm
    _ ≤ _ := by
      intro A
      rw [Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply]
      exact mul_le_mul_right (hle A) _

/-- Closed-ball masses on Q. -/
def mass (μ : Measure Q) (x : Q) (r : ℝ) : ℝ := μ.real (Radon.closedBallIn Q x r)

/-- Closed-ball ratio, evaluated only at positive radii with positive denominator. -/
def ratio (μ ν : Measure Q) (x : Q) (r : ℝ) := mass ν x r / mass μ x r

private theorem energy_ball (j : ℕ) (hj : 1 ≤ j) (x : Q) (r : ℝ) (hsub : ball x.val r ⊆ Q) :
    ∫ y in ball x.val r, len (d.G j y) ^ p ≤
      (2 ^ j * (j : ℝ)) * mass (reference d) x r := by
  have := ref_finite d
  let A : Set Q := Subtype.val ⁻¹' ball x.val r
  have hm : MeasurableSet A := (euclidBall x.val r).isOpen.measurableSet.preimage
    measurable_subtype_coe
  have him : Subtype.val '' A = ball x.val r :=
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)
  have hA : A ⊆ Radon.closedBallIn Q x r := fun y hy =>
    (show len (y.val - x.val) < r from hy).le
  have h := (energy_le d j hj A).trans (measure_mono hA)
  rw [energy_apply d hj A hm, him] at h
  have h' := (ENNReal.toReal_mono (measure_ne_top _ _) h)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (len_nonneg _) _)] at h'
  change _ ≤ (_ • reference d : Measure Q).real _ at h'
  rw [measureReal_nnreal_smul_apply, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast] at h'
  exact h'

/-- The extension by zero to the ambient space. -/
def extMeasure (μ : Measure Q) : Measure (Fin n → ℝ) := μ.map Subtype.val

private theorem ext_ball (μ : Measure Q) (x : Q) (r : ℝ) :
    extMeasure μ {y | len (y - x.val) ≤ r} = μ (Radon.closedBallIn Q x r) := by
  have he : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  exact he.map_apply μ _

private theorem compact_support (μ : Measure Q) (hb : Bornology.IsBounded (Q : Set (Fin n → ℝ))) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ extMeasure μ Kᶜ = 0 := by
  refine ⟨_, hb.isCompact_closure, ?_⟩
  rw [extMeasure, Measure.map_apply measurable_subtype_coe isClosed_closure.measurableSet.compl]
  exact measure_mono_null (Set.subset_empty_iff.mpr (Set.eq_empty_of_forall_notMem
    fun x hx => hx (subset_closure x.property))) (measure_empty)

/-- Upper density in dimension γ. -/
def density (μ : Measure Q) (x : Q) (γ : ℝ) : ℝ≥0∞ :=
  limsup (fun r : ℝ => ENNReal.ofReal (r ^ (-γ)) * μ (Radon.closedBallIn Q x r)) (𝓝[>] 0)

private theorem all_pos {μ : Measure Q} {x : Q} (h : 0 < density μ x n) {r : ℝ} (hr : 0 < r) :
    0 < μ (Radon.closedBallIn Q x r) := by
  obtain ⟨s, hs, hsr⟩ := ((frequently_lt_of_lt_limsup (h := h)).and_eventually
    ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)).exists
  have hs' : 0 < μ (Radon.closedBallIn Q x s) := pos_of_mul_pos_right hs zero_le
  exact hs'.trans_le (measure_mono fun y hy => (show len (y.val - x.val) ≤ s from hy).trans hsr.le)

private theorem real_ratio (μ ν : Measure Q) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : Q) {a : ℝ} (h : 0 < density μ x n)
    (ht : Tendsto (Radon.closedBallRatio Q μ ν x) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 a)) :
    Tendsto (ratio μ ν x) (𝓝[>] 0) (𝓝 a) := by
  intro s hs
  change ∀ᶠ r in 𝓝[>] (0 : ℝ), ratio μ ν x r ∈ s
  have he := eventually_comap.mp (ht.eventually (eventually_mem_set.mpr hs))
  filter_upwards [he, self_mem_nhdsWithin] with r hr hr0
  exact hr ⟨r, hr0, all_pos h hr0, measure_lt_top _ _, measure_lt_top _ _⟩ rfl

private theorem sink_ratio (μ ν : Measure Q) [IsFiniteMeasure μ]
    {c : ℝ≥0} (hle : ν ≤ c • μ) {A : Set Q} (hA : ν Aᶜ = 0) :
    ∀ᵐ x ∂μ, 0 < density μ x n → x ∉ A → Tendsto (ratio μ ν x) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure ν := ⟨(hle _).trans_lt (measure_lt_top _ _)⟩
  obtain ⟨g, hg, -, he, ht⟩ := (lem_diff Q μ ν).2 c hle
  have ha : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) ≠ 0 → x ∈ A :=
    (ae_withDensity_iff hg.ennreal_ofReal).mp (by rw [he]; exact hA)
  filter_upwards [ha, ht] with x hx htx hd hxA
  have h0 := real_ratio μ ν x hd htx
  have hg0 : g x ≤ 0 := ENNReal.ofReal_eq_zero.mp
    (Classical.byContradiction fun h => hxA (hx h))
  have hg1 : 0 ≤ g x := ge_of_tendsto h0 (Eventually.of_forall fun _ =>
    div_nonneg measureReal_nonneg measureReal_nonneg)
  rwa [le_antisymm hg0 hg1] at h0


private theorem density_top {μ : Measure Q} {x : Q} {γ : ℝ} (hγ : (n : ℝ) < γ)
    (h : 0 < density μ x n) : density μ x γ = ∞ := by
  by_contra ht
  obtain ⟨B, hB, hBt⟩ := exists_between (lt_top_iff_ne_top.mpr ht)
  have he := eventually_lt_of_limsup_lt hB
  have ha : Tendsto (fun r : ℝ => r ^ (γ - ↑n)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow (sub_pos.mpr hγ).ne'] using
      hh.rpow_const (p := γ - ↑n) (.inr (sub_pos.mpr hγ).le)
  have hb : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (γ - ↑n)) * B) (𝓝[>] 0) (𝓝 0) := by
    have hc := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha)
      (.inr hBt.ne)
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using hc
  apply h.not_ge
  refine le_trans ?_ hb.limsup_eq.le
  unfold density
  refine limsup_le_limsup ?_
  filter_upwards [he, self_mem_nhdsWithin] with r hr hr0
  have hpos : 0 < r := hr0
  refine le_trans ?_ (mul_le_mul_right hr.le _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hpos,
    show γ - ↑n + -γ = -(n : ℝ) by ring]

/-- Selection of arbitrarily small doubling balls, in sequential form. -/
def Selected (μ : Measure Q) (x : Q) (γ K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ ∀ i,
    r i ∈ Set.Ioo 0 t ∧ K * (r i) ^ γ ≤ mass μ x (r i) ∧
      mass μ x (r i) ≤ (2 * 32 ^ γ) * mass μ x (r i / 32)

private theorem selected {μ : Measure Q} [IsFiniteMeasure μ] {x : Q} {γ K : ℝ}
    (hγ : 0 < γ) (hK : 1 ≤ K) (h : density μ x γ = ∞)
    (hb : Bornology.IsBounded (Q : Set (Fin n → ℝ))) : Selected μ x γ K := by
  have : IsFiniteMeasure (extMeasure μ) := by unfold extMeasure; infer_instance
  have hlim : limsup (fun r : ℝ => ENNReal.ofReal (r ^ (-γ)) *
      extMeasure μ {y | len (y - x.val) ≤ r}) (𝓝[>] 0) = ∞ := by
    simp_rw [ext_ball]
    exact h
  have hs := lem_good_radii.scale_selection (extMeasure μ) (compact_support μ hb) x γ hγ hlim K hK
  intro t ht
  refine (frequently_iff_seq_forall (l := 𝓝[>] (0 : ℝ)) (p := fun r =>
    r ∈ Set.Ioo 0 t ∧ K * r ^ γ ≤ mass μ x r ∧
      mass μ x r ≤ (2 * 32 ^ γ) * mass μ x (r / 32))).mp ?_
  intro he
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨r, hr, h1, h2⟩ := hs (min t u) (lt_min ht hu)
  rw [ext_ball] at h1
  rw [ext_ball, ext_ball] at h2
  have hK0 : 0 < K := by linarith
  have hr0 := hr.1
  have h1' := ENNReal.toReal_mono (measure_ne_top μ _) h1
  have h2' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) h2
  rw [ENNReal.toReal_ofReal (by positivity)] at h1'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2'
  exact hsub ⟨hr.1, (lt_min_iff.mp hr.2).2⟩ ⟨⟨hr.1, (lt_min_iff.mp hr.2).1⟩, h1', h2'⟩

/-- Exponent n′ from the proof of Lemma `locexlem`. -/
def dim (n : ℕ) (p : ℝ) := (n : ℝ) + p * (p - 2) / 2

/-- The reciprocal conjugate exponent. -/
def q (p : ℝ) := 1 / (p / (p - 1))

/-- The normalized load in (le-ratio). -/
def load (n : ℕ) (p r V M : ℝ) := r ^ (((n : ℝ) - p) / p) * V ^ q p / M

omit [Fact (1 ≤ p)] in
private theorem load_eq {r Θ M : ℝ} (hp : 2 < p) (hr : 0 < r) (hΘ : 0 < Θ) (hm : 0 < M) :
    load n p r (Θ * r ^ p * M) M =
      Θ ^ q p * (r ^ ((n : ℝ) + p * (p - 2)) / M) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : q p = (p - 1) / p := by rw [q, one_div, inv_div]
  have e : ((n : ℝ) - p) / p + p * q p = (↑n + p * (p - 2)) * (1 / p) := by
    rw [hq]
    field_simp
    ring
  have e' : q p + 1 / p = 1 := by rw [hq, ← add_div, sub_add_cancel, div_self hp0.ne']
  have hm' : M ^ q p * M ^ (1 / p) = M := by rw [← Real.rpow_add hm, e', Real.rpow_one]
  unfold load
  rw [Real.mul_rpow (by positivity) hm.le, Real.mul_rpow hΘ.le (by positivity),
    Real.div_rpow (by positivity) hm.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← e,
    Real.rpow_add hr]
  field_simp
  simpa only [one_div] using hm'

omit [Fact (1 ≤ p)] in
private theorem load_bound {r Θ M : ℝ} (hp : 2 < p) (hr : 0 < r) (hΘ : 0 < Θ)
    (hm : r ^ dim n p ≤ M) :
    load n p r (Θ * r ^ p * M) M ≤ Θ ^ q p * r ^ ((p - 2) / 2) := by
  have hp0 : 0 < p := by linarith
  have hm0 := (Real.rpow_pos_of_pos hr _).trans_le hm
  rw [load_eq hp hr hΘ hm0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (r ^ ((n : ℝ) + p * (p - 2)) / r ^ dim n p) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hm) (by positivity)
    _ = _ := by
      rw [← Real.rpow_sub hr, ← Real.rpow_mul hr.le]
      congr 1
      unfold dim
      field_simp
      ring


-- If the supplied real constant is negative, (a) or (b) forces both terms of the
-- bracket to vanish. In particular we need to exclude mass on the boundary sphere.
private theorem shift_center {x y : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hy : len (y - x) ≤ r) (hyQ : y ∈ (Q : Set (Fin n → ℝ))) :
    ∃ (z : Fin n → ℝ) (s : ℝ), 0 < s ∧ y ∈ ball z s ∧ ball z s ⊆ Q ∧
      ball z (s / 16) ⊆ ball x r := by
  obtain ⟨t, ht, htQ⟩ := exists_euclidBall_sub Q.isOpen hyQ
  let a := min (r / 2) (t / 4)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have har : a ≤ r / 2 := min_le_left _ _
  have hat : a ≤ t / 4 := min_le_right _ _
  let z := x + (1 - a / r) • (y - x)
  have hzx : len (z - x) ≤ r - a := by
    have h : 0 ≤ 1 - a / r := sub_nonneg.mpr ((div_le_one hr).mpr (by linarith))
    rw [show z - x = (1 - a / r) • (y - x) by unfold z; abel, len_smul_of_nonneg h]
    refine (mul_le_mul_of_nonneg_left hy h).trans_eq ?_
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  have hyz : len (y - z) ≤ a := by
    have h : y - z = (a / r) • (y - x) := by
      unfold z
      rw [sub_smul, one_smul]
      abel
    rw [h, len_smul_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ a / r)).trans_eq
      (div_mul_cancel₀ _ hr.ne')
  refine ⟨z, 2 * a, by positivity, show len (y - z) < 2 * a by linarith, ?_, ?_⟩
  · intro w hw
    apply htQ
    change len (w - y) < t
    change len (w - z) < 2 * a at hw
    rw [len_sub_comm] at hyz
    linarith [len_sub_le w z y]
  · intro w hw
    change len (w - x) < r
    change len (w - z) < 2 * a / 16 at hw
    linarith [len_sub_le w z x]

private theorem negative_terms (hC : d.C < 0) {b : Bool} {l : ℕ} (hl : 1 ≤ l)
    [IsFiniteMeasure (d.s b l)] {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hs : ball x r ⊆ Q)
    (hthin : Thin d.w d.c x b l r) :
    d.s b l (Subtype.val ⁻¹' ball x r) = 0 ∧ volume (tail d.w b l ∩ ball x r) = 0 := by
  have hle := measureReal_nonneg.trans (d.ab b l hl x r hr hs hthin)
  constructor
  · apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    refine le_antisymm (le_of_not_gt fun h => ?_) measureReal_nonneg
    exact hle.not_gt (mul_neg_of_neg_of_pos hC
      (add_pos_of_pos_of_nonneg h (by positivity)))
  · apply (measureReal_eq_zero_iff (measure_ne_top_of_subset Set.inter_subset_right
      (volume_euclidBall_ne_top _ _))).mp
    refine le_antisymm (le_of_not_gt fun h => ?_) measureReal_nonneg
    exact hle.not_gt (mul_neg_of_neg_of_pos hC (add_pos_of_nonneg_of_pos measureReal_nonneg
      (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos h _))))

private theorem closed_sink_zero (hC : d.C < 0) {b : Bool} {l : ℕ} (hl : 1 ≤ l)
    [IsFiniteMeasure (d.s b l)] {x : Q} {r : ℝ} (hr : 0 < r) (hs : ball x.val r ⊆ Q)
    (hthin : Thin d.w d.c x b l r) :
    d.s b l (Radon.closedBallIn Q x r) = 0 := by
  have htail := (negative_terms d hC hl hr hs hthin).2
  apply measure_null_of_locally_null
  intro y hy
  obtain ⟨z, s, hs0, hyz, hzQ, hsub⟩ := shift_center hr hy y.property
  have hsmall : Thin d.w d.c z b l s := by
    have hvol : volume.real (ball z (s / 16)) = unitVol n * (s / 16) ^ n := by
      unfold ball unitVol
      rw [volume_real_euclidBall _ (by positivity), volume_real_euclidBall _ zero_lt_one,
        one_pow, one_mul, mul_comm]
    have hnull : volume.real (ball z (s / 16) ∩ tail d.w b l) = 0 := by
      rw [Set.inter_comm, measureReal_def, measure_mono_null (Set.inter_subset_inter_right
        (tail d.w b l) hsub) htail, ENNReal.toReal_zero]
    unfold Thin
    rw [measureReal_sdiff_null' hnull (volume_euclidBall_ne_top _ _), hvol, div_pow]
    have hc := mul_le_mul_of_nonneg_right d.hc' (pow_nonneg hs0.le n)
    have hu : 0 ≤ unitVol n := measureReal_nonneg
    refine hc.trans ?_
    calc
      _ = unitVol n * (s ^ n / 16 ^ n) / 2 := by ring
      _ ≤ _ := half_le_self (by positivity)
  exact ⟨Subtype.val ⁻¹' ball z s, mem_nhdsWithin_of_mem_nhds
    (((euclidBall z s).isOpen.preimage continuous_subtype_val).mem_nhds hyz),
    (negative_terms d hC hl hs0 hzQ hsmall).1⟩

private theorem divide_estimate {a s v m M C D : ℝ} (hm : 0 < m) (hM : 0 < M)
    (ha : 0 ≤ a) (h : a ≤ C * (s + v)) (hd : M ≤ D * m) :
    a / m ≤ D * C * (s / M + v / M) := by
  have hd0 : 0 ≤ D := (pos_of_mul_pos_left (hM.trans_le hd) hm.le).le
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ hm hM]
  calc
    _ ≤ a * (D * m) := mul_le_mul_of_nonneg_left hd ha
    _ ≤ C * (s + v) * (D * m) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- Both signs of (le-ratio), with the given doubling factor. -/
def RatioBound (μ : Measure Q) (x : Q) : Prop :=
  ∀ (b : Bool) (l : ℕ), 1 ≤ l → ∀ r : ℝ, 0 < r → ball x.val r ⊆ Q →
    Thin d.w d.c x b l r → ∀ D : ℝ, mass μ x r ≤ D * mass μ x (r / 32) →
      ∀ L : ℝ, d.C ≤ L → ratio μ (d.β b) x (r / 32) ≤ D * L * (ratio μ (d.s b l) x r +
        load n p r (volume.real (tail d.w b l ∩ ball x.val r)) (mass μ x r))

private theorem ratio_bound (x : Q) (h : 0 < density (reference d) x n) :
    RatioBound d (reference d) x := by
  have := ref_finite d
  intro b l hl r hr hs hthin D hd L hL
  have := d.fin b
  have : IsFiniteMeasure (d.s b l) := ⟨(sink_le d b l hl _).trans_lt (measure_lt_top _ _)⟩
  have hm (s : ℝ) (hs : 0 < s) : 0 < mass (reference d) x s :=
    ENNReal.toReal_pos (all_pos h hs).ne' (measure_ne_top _ _)
  have h1 : Radon.closedBallIn Q x (r / 32) ⊆ Subtype.val ⁻¹' ball x.val (r / 16) :=
    fun y hy => lt_of_le_of_lt (show len (y.val - x.val) ≤ r / 32 from hy) (by linarith)
  have h2 : (Subtype.val : Q → Fin n → ℝ) ⁻¹' ball x.val r ⊆ Radon.closedBallIn Q x r :=
    fun y hy => (show len (y.val - x.val) < r from hy).le
  refine divide_estimate (hm _ (by positivity)) (hm _ hr) measureReal_nonneg ?_ hd
  refine ((measureReal_mono h1).trans (d.ab b l hl x r hr hs hthin)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (add_nonneg measureReal_nonneg
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg measureReal_nonneg _))))
  rcases le_or_gt 0 d.C with hc | hc
  · exact mul_le_mul_of_nonneg_left (add_le_add_left (measureReal_mono h2) _) hc
  · have he := closed_sink_zero d hc hl hr hs hthin
    have ho := measure_mono_null h2 he
    unfold mass
    simp only [measureReal_def, ho, he, q, conjExponent, le_refl]

/-- The simultaneous differentiation and upper density properties (P1)–(P4). -/
structure Typical (μ : Measure Q) (N : Set Q) (f : Bool → Q → ℝ) (x : Q) : Prop where
  pos : ∀ r : ℝ, 0 < r → 0 < mass μ x r
  beta : ∀ b, Tendsto (ratio μ (d.β b) x) (𝓝[>] 0) (𝓝 (f b x))
  sink : ∀ b l, 1 ≤ l → x ∉ carrier N (fun y : Q => d.wt y) b l →
    Tendsto (ratio μ (d.s b l) x) (𝓝[>] 0) (𝓝 0)
  upper : 0 < density μ x n
  polar : x ∈ N → density μ x (↑n - 1) = ∞
  ratio_le : RatioBound d μ x
  radii : Selected μ x (dim n p) 1
  polar_radii : x ∈ N → ∀ K : ℝ, 1 ≤ K → Selected μ x (↑n - 1) K

/-- The limit consequence of (le-ratio), (le-load), (le-radii) used in Steps 2 and 4. -/
def Vanishing (μ : Measure Q) (N : Set Q) (f : Bool → Q → ℝ) (x : Q) : Prop :=
  ∀ b l, 1 ≤ l → x ∉ carrier N (fun y : Q => d.wt y) b l →
    ∀ Θ : ℝ, 0 < Θ → (∀ᶠ r in 𝓝[>] (0 : ℝ), ball x.val r ⊆ Q ∧ Thin d.w d.c x b l r ∧
      volume.real (tail d.w b l ∩ ball x.val r) ≤ Θ * r ^ p * mass μ x r) → f b x = 0

private theorem vanishing {μ : Measure Q} {N : Set Q} {f : Bool → Q → ℝ} {x : Q}
    (ht : Typical d μ N f x) (hf : ∀ b, 0 ≤ f b x) : Vanishing d μ N f x := by
  intro b l hl hcar Θ hΘ he
  obtain ⟨t, ht0, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨r, hr, hgood⟩ := ht.radii t ht0
  have hr' := hr.mono_right nhdsWithin_le_nhds
  have hr32 : Tendsto (fun i => r i / 32) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hr'.div_const 32, ?_⟩
    exact Eventually.of_forall fun i => div_pos (hgood i).1.1 (by norm_num)
  have hp := d.hp
  have hq : 0 < q p := by
    unfold q
    exact one_div_pos.mpr (div_pos (by linarith) (by linarith))
  have hpow : Tendsto (fun i => r i ^ ((p - 2) / 2)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by linarith : (p - 2) / 2 ≠ 0)] using
      hr'.rpow_const (p := (p - 2) / 2) (.inr (by linarith))
  let D : ℝ := 2 * 32 ^ dim n p
  have hlim := (((ht.sink b l hl hcar).comp hr).add (hpow.const_mul (Θ ^ q p))).const_mul
    (D * max d.C 0)
  rw [mul_zero, add_zero, mul_zero] at hlim
  refine le_antisymm (le_of_tendsto_of_tendsto ((ht.beta b).comp hr32) hlim ?_) (hf b)
  refine Eventually.of_forall fun i => ?_
  obtain ⟨hi, hlow, hd⟩ := hgood i
  obtain ⟨hsub, hthin, hv⟩ := hsmall hi
  rw [one_mul] at hlow
  apply (ht.ratio_le b l hl _ hi.1 hsub hthin D hd _ (le_max_left _ _)).trans
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (mul_nonneg (by unfold D; positivity)
      (le_max_right _ _))
  refine le_trans ?_ (load_bound hp hi.1 hΘ hlow)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg hv hq.le) (Real.rpow_nonneg hi.1.le _))
    (ht.pos _ hi.1).le


/-- Output of Step 1, with N and the reference-null set A kept separate. -/
structure Setup (N : Set Q) (μ : Measure Q) (A : Set Q) (f : Bool → Q → ℝ) : Prop where
  borel : MeasurableSet N
  polar : IsPolar p (Subtype.val '' N)
  precise : PreciseOff Q d.w d.wt N
  version : ∃ g : Q → ℝ, Measurable g ∧ (∀ x : Q, x ∉ N → g x = d.wt x) ∧
    ∀ b l, 1 ≤ l → MeasurableSet (carrier N g b l) ∧ d.s b l (carrier N g b l)ᶜ = 0
  formula : μ = reference d
  finite : IsFiniteMeasure μ
  support : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ extMeasure μ Kᶜ = 0
  beta_le : ∀ b, d.β b ≤ μ
  sink_le : ∀ b l, 1 ≤ l → d.s b l ≤ (2 : ℝ≥0) ^ l • μ
  energy_le : ∀ j : ℕ, 1 ≤ j → energyMeasure d j ≤ ((2 : ℝ≥0) ^ j * j) • μ
  energy_ball : ∀ j : ℕ, 1 ≤ j → ∀ (x : Q) (r : ℝ), ball x.val r ⊆ Q →
    ∫ y in ball x.val r, len (d.G j y) ^ p ≤ (2 ^ j * (j : ℝ)) * mass μ x r
  meas : ∀ b, Measurable (f b)
  nn : ∀ b x, 0 ≤ f b x
  rn : ∀ b, μ.withDensity (fun x => ENNReal.ofReal (f b x)) = d.β b
  borel_null : MeasurableSet A
  null : μ A = 0
  typical : ∀ x : Q, x ∉ A → Typical d μ N f x
  exponents : (n : ℝ) < dim n p ∧ dim n p < (n : ℝ) + p * (p - 2)
  load_estimate : ∀ (r Θ M : ℝ), 0 < r → 0 < Θ → r ^ dim n p ≤ M →
    load n p r (Θ * r ^ p * M) M =
      Θ ^ q p * (r ^ ((n : ℝ) + p * (p - 2)) / M) ^ (1 / p) ∧
    load n p r (Θ * r ^ p * M) M ≤ Θ ^ q p * r ^ ((p - 2) / 2)
  vanish : ∀ x : Q, x ∉ A → Vanishing d μ N f x

private theorem densities {N : Set Q} (hN : MeasurableSet N) (hpN : IsPolar p (Subtype.val '' N)) :
    ∀ᵐ x ∂reference d, 0 < density (reference d) x n ∧
      (x ∈ N → density (reference d) x (↑n - 1) = ∞) := by
  have := ref_finite d
  have : IsFiniteMeasure (extMeasure (reference d)) := by unfold extMeasure; infer_instance
  obtain ⟨hpos, hpol, -⟩ := lem_good_radii p d.hp d.hpn (extMeasure (reference d))
    (compact_support _ d.bounded)
  have he : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  have h1 := ae_of_ae_map (μ := reference d) measurable_subtype_coe.aemeasurable hpos
  have h2 := ae_of_ae_map (μ := reference d) measurable_subtype_coe.aemeasurable
    (hpol _ (he.measurableSet_image' hN) hpN)
  filter_upwards [h1, h2] with x hx hx'
  constructor
  · simp_rw [ext_ball] at hx
    exact hx
  · intro hn
    specialize hx' ⟨x, hn, rfl⟩
    simp_rw [ext_ball] at hx'
    unfold density
    rw [neg_sub]
    exact hx'

private theorem beta_density (b : Bool) :
    ∃ f : Q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      (reference d).withDensity (fun x => ENNReal.ofReal (f x)) = d.β b ∧
      ∀ᵐ x ∂reference d, 0 < density (reference d) x n →
        Tendsto (ratio (reference d) (d.β b) x) (𝓝[>] 0) (𝓝 (f x)) := by
  have := ref_finite d
  have := d.fin b
  obtain ⟨f, hf, hn, he, ht⟩ := (lem_diff Q (reference d) (d.β b)).2 1
    (by rw [one_smul]; exact beta_le d b)
  exact ⟨f, hf, fun x => (hn x).1, he, ht.mono fun x hx hd => real_ratio _ _ x hd hx⟩

private theorem sink_densities {N : Set Q} {g : Q → ℝ} (he : ∀ x : Q, x ∉ N → g x = d.wt x)
    (hc : ∀ b l, 1 ≤ l → d.s b l (carrier N g b l)ᶜ = 0) :
    ∀ᵐ x ∂reference d, ∀ b l, 1 ≤ l → 0 < density (reference d) x n →
      x ∉ carrier N (fun y : Q => d.wt y) b l →
        Tendsto (ratio (reference d) (d.s b l) x) (𝓝[>] 0) (𝓝 0) := by
  have := ref_finite d
  refine ae_all_iff.2 fun b => ae_all_iff.2 fun l => ae_all_iff.2 fun hl => ?_
  filter_upwards [sink_ratio _ _ (sink_le d b l hl) (hc b l hl)] with x hx hd hcar
  apply hx hd
  rintro ⟨hxN, hlevel⟩
  rw [he x hxN] at hlevel
  exact hcar ⟨hxN, hlevel⟩

/-- `locexlem#step1`. A single reference measure and a
single null set work for all heights and both signs. -/
theorem step1 : ∃ (N : Set Q) (μ : Measure Q) (A : Set Q) (f : Bool → Q → ℝ), Setup d N μ A f := by
  obtain ⟨N, g, hN, hpN, hprec, hg, he, hcar⟩ :=
    borel_representative d.hp d.hpn d.tr (d.s true) (d.s false)
      (fun l hl E hE hpE => ⟨d.diffuse true l hl E hE hpE, d.diffuse false l hl E hE hpE⟩)
      d.carried
  have hc : ∀ b l, 1 ≤ l → MeasurableSet (carrier N g b l) ∧ d.s b l (carrier N g b l)ᶜ = 0 := by
    intro b l hl
    obtain ⟨h1, h2, h3, h4⟩ := hcar l hl
    cases b
    · exact ⟨h2, h4⟩
    · exact ⟨h1, h3⟩
  have := ref_finite d
  choose f hf hn hr ht using beta_density d
  have hp := d.hp
  have hpn := d.hpn
  have hdim : (n : ℝ) < dim n p ∧ dim n p < (n : ℝ) + p * (p - 2) := by
    have hpp : 0 < p * (p - 2) := mul_pos (by linarith) (by linarith)
    unfold dim
    constructor <;> linarith
  have htyp : ∀ᵐ x ∂reference d, Typical d (reference d) N f x := by
    filter_upwards [densities d hN hpN, ae_all_iff.2 ht,
      sink_densities d he (fun b l hl => (hc b l hl).2)] with x hx hb hs
    have hγ : 0 < dim n p := lt_trans (by linarith) hdim.1
    exact ⟨fun _ h => ENNReal.toReal_pos (all_pos hx.1 h).ne' (measure_ne_top _ _),
      fun b => hb b hx.1, fun b l hl => hs b l hl hx.1, hx.1, hx.2, ratio_bound d x hx.1,
      selected hγ le_rfl (density_top hdim.1 hx.1) d.bounded,
      fun h _ hK => selected (by linarith) hK (hx.2 h) d.bounded⟩
  let B := {x | ¬Typical d (reference d) N f x}
  let A := toMeasurable (reference d) B
  have hgood (x : Q) (hx : x ∉ A) : Typical d (reference d) N f x :=
    Classical.byContradiction fun h => hx (subset_toMeasurable _ B h)
  refine ⟨N, reference d, A, f, hN, hpN, hprec, ⟨g, hg, he, hc⟩, rfl, ref_finite d,
    compact_support _ d.bounded, beta_le d, sink_le d, energy_le d, energy_ball d, hf, hn,
    hr, measurableSet_toMeasurable _ _, (measure_toMeasurable B).trans htyp, hgood,
    hdim, ?_, fun x hx => vanishing d (hgood x hx) (fun b => hn b x)⟩
  intro r Θ M hr hΘ hm
  exact ⟨load_eq hp hr hΘ ((Real.rpow_pos_of_pos hr _).trans_le hm), load_bound hp hr hΘ hm⟩

end PLaplace.Paper.locexlem

end

end
