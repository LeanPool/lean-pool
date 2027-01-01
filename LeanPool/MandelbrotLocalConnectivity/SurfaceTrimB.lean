/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA

/-! # Periodic parametrizations of the trimmed covering surface -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

namespace Canon.Quads
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  {D : Canon U K lw Cerr} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (E : D.Quads h P)

/-- The part of the upper line outside the ideal intervals of the arcs in `A`. -/
def Co (A : Finset (Fin D.m × Bool)) : Set ℝ :=
  {x | ∀ α ∈ A, ∀ n : ℤ, x - n ∉ Ioo (E.lo α) (E.hi α)}

variable {A : Finset (Fin D.m × Bool)} {i : ZMod p}

lemma Co_period (n : ℤ) {x : ℝ} (hx : x ∈ E.Co A) : x + n ∈ E.Co A := fun α hα m => by
  have := hx α hα (m - n)
  rwa [show x + n - m = x - ((m - n : ℤ) : ℝ) by push_cast; ring]

/-- Endpoints of the ideal intervals lie outside all of them. -/
lemma lo_mem (hA : ∀ α ∈ A, D.src α = i) {α} (hα : α ∈ A) (n : ℤ) : E.lo α + n ∈ E.Co A :=
  by
  intro β hβ m hm
  by_cases h : β = α ∧ m = n
  · obtain ⟨rfl, rfl⟩ := h; rw [add_sub_cancel_right] at hm; exact lt_irrefl _ hm.1
  · have hd :=
      E.disj β α ((hA β hβ).trans (hA α hα).symm) (n - m)
        (by
          by_cases h1 : β = α
          · exact .inr fun h2 => h ⟨h1, by omega⟩
          · exact .inl h1)
    push_cast at hd
    have h3 := E.lt α
    obtain ⟨x, h4, h5⟩ :=
      exists_between (lt_min hm.2 (show E.lo α + n - m < E.hi α + (n - m) by linarith))
    rw [lt_min_iff] at h5
    exact disjoint_left.1 hd ⟨hm.1.trans h4, h5.1⟩ ⟨by linarith, h5.2⟩

lemma hi_mem (hA : ∀ α ∈ A, D.src α = i) {α} (hα : α ∈ A) (n : ℤ) : E.hi α + n ∈ E.Co A :=
  by
  intro β hβ m hm
  by_cases h : β = α ∧ m = n
  · obtain ⟨rfl, rfl⟩ := h; rw [add_sub_cancel_right] at hm; exact lt_irrefl _ hm.2
  · have hd :=
      E.disj β α ((hA β hβ).trans (hA α hα).symm) (n - m)
        (by
          by_cases h1 : β = α
          · exact .inr fun h2 => h ⟨h1, by omega⟩
          · exact .inl h1)
    push_cast at hd
    have h3 := E.lt α
    obtain ⟨x, h4, h5⟩ :=
      exists_between (max_lt hm.1 (show E.lo α + (n - m) < E.hi α + n - m by linarith))
    rw [max_lt_iff] at h4
    exact disjoint_left.1 hd ⟨h4.1, h5.trans hm.2⟩ ⟨h4.2, by linarith⟩

lemma Co_nonempty (hA : ∀ α ∈ A, D.src α = i) : (E.Co A).Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨α, hα⟩
  · exact ⟨0, by simp [Co]⟩
  · exact ⟨_, E.lo_mem hA hα 0⟩

/-- **Lemma 3.2, the area, over one period.** -/
theorem area_period (hA : ∀ α ∈ A, D.src α = i) (hh : 0 < h i) :
    ∃ b : ℝ,
      volume (Ico b (b + 1) ∩ {x | infDist x (E.Co A) ≤ h i}) ≤
        ENNReal.ofReal (1 - h i * ∑ α ∈ A, D.XH α.1 + 2 * A.card * h i) :=
  by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ α ∈ A, ∃ n : ℤ, b ≤ E.lo α + n ∧ E.hi α + n ≤ b + 1 :=
    by
    rcases A.eq_empty_or_nonempty with rfl | ⟨β, hβ⟩
    · exact ⟨0, by simp⟩
    refine ⟨E.lo β, fun α hα => ⟨-⌊E.lo α - E.lo β⌋, ?_, ?_⟩⟩
    · have := Int.floor_le (E.lo α - E.lo β); push_cast; linarith
    · by_contra hcon
      push Not at hcon
      have h1 := Int.lt_floor_add_one (E.lo α - E.lo β)
      set n := ⌊E.lo α - E.lo β⌋
      push_cast at hcon
      have hd :=
        E.disj α β ((hA α hα).trans (hA β hβ).symm) (n + 1)
          (by
            by_cases h2 : α = β
            · right; subst h2; simp [n]
            · exact .inl h2)
      push_cast at hd
      have h3 := E.lt β
      obtain ⟨x, h4, h5⟩ :=
        exists_between
          (lt_min (show E.lo β + (n + 1) < E.hi α by linarith)
            (show E.lo β + (n + 1) < E.hi β + (n + 1) by linarith))
      rw [lt_min_iff] at h5
      exact disjoint_left.1 hd ⟨by linarith, h5.1⟩ ⟨h4, h5.2⟩
  choose! n hn1 hn2 using hb
  refine ⟨b, ?_⟩
  set H := h i
  let e := A.equivFin.symm
  have key :=
    Walks.end_area (a := 1 / H) (b := b / H) (r := A.card)
      (fun j => (E.lo (e j) + n (e j)) / H) (fun j => (E.hi (e j) + n (e j)) / H)
      (fun j => by have := E.lt (e j); gcongr) (fun j => by have := hn1 _ (e j).property; gcongr)
      (fun j => by rw [← add_div]; have := hn2 _ (e j).property; gcongr)
      (fun j k hjk =>
        by
        have hne : ((e j : Fin D.m × Bool)) ≠ e k := fun h =>
          hjk (e.injective (Subtype.ext h))
        have hd :=
          E.disj (e j) (e k) ((hA _ (e j).property).trans (hA _ (e k).property).symm) (n (e k) - n
              (e j))
            (.inl hne)
        refine disjoint_left.2 fun x hx hx' => ?_
        have hd' := disjoint_left.1 hd
        refine @hd' (x * H - ((n (e j) : ℤ) : ℝ)) ?_ ?_
        · rw [mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh] at hx;
          constructor <;> linarith [hx.1, hx.2]
        · rw [mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh] at hx'; push_cast;
          constructor <;> linarith [hx'.1, hx'.2])
      ((· / H) '' E.Co A) ((E.Co_nonempty hA).image _)
      (fun j => by
        refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ hx'
        rw [mem_Ioo, div_lt_div_iff_of_pos_right hh, div_lt_div_iff_of_pos_right hh] at hx'
        exact hx _ (e j).property (n (e j)) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (by positivity)
  have e1 :
    (fun x => H * x) ⁻¹' (Ico b (b + 1) ∩ {x | infDist x (E.Co A) ≤ H}) =
      Ico (b / H) (b / H + 1 / H) ∩ {x | infDist x ((· / H) '' E.Co A) ≤ 1} :=
    by
    ext x
    have h1 := infDist_div hh (H * x) (E.Co A)
    rw [mul_div_cancel_left₀ x hh.ne'] at h1
    simp only [mem_preimage, mem_inter_iff, mem_Ico, mem_ofPred_eq, h1, div_le_one hh,
      ← add_div, div_le_iff₀ hh, lt_div_iff₀ hh, mul_comm x]
  have e2 :=
    Real.volume_preimage_mul_left hh.ne' (Ico b (b + 1) ∩ {x | infDist x (E.Co A) ≤ H})
  rw [e1] at e2
  have e3 :
    volume (Ico b (b + 1) ∩ {x | infDist x (E.Co A) ≤ H}) =
      ENNReal.ofReal H *
        volume (Ico (b / H) (b / H + 1 / H) ∩ {x | infDist x ((· / H) '' E.Co A) ≤ 1}) :=
    by
    rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul hh.le, abs_of_pos (by positivity),
      mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]
  rw [e3]
  refine (mul_le_mul_right key _).trans ?_
  rw [← ENNReal.ofReal_mul hh.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e4 :
    ∑ j, ((E.hi (e j) + n (e j)) / H - (E.lo (e j) + n (e j)) / H) =
      ∑ α ∈ A, (E.hi α - E.lo α) / H :=
    by
    rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ α ∈ A, D.XH α.1 ≤ ∑ α ∈ A, (E.hi α - E.lo α) / H := Finset.sum_le_sum fun α hα => by
    rw [le_div_iff₀ hh]; have := E.len_J α (by rw [hA α hα]; exact hh); rwa [hA α hα] at this
  rw [e4]
  have e6 :
    H * (1 / H - ∑ α ∈ A, (E.hi α - E.lo α) / H + 2 * A.card) =
      1 - H * ∑ α ∈ A, (E.hi α - E.lo α) / H + 2 * A.card * H :=
    by field_simp
  rw [e6]
  have := mul_le_mul_of_nonneg_left e5 hh.le
  linarith

/--
A high point that is not close to the ideal interval of an arc in `A` lies over a neighbourhood of
`Co A`.
-/
theorem near_Co (hA : ∀ α ∈ A, D.src α = i) {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    ∃ r > 0,
      ∀ z ∈ S (h i),
        h i - r < z.im →
          (∀ α ∈ A, ∀ n : ℤ, t ≤ (E.M' α (z - n)).im) → infDist z.re (E.Co A) ≤ η :=
  by
  have h1 :
    ∀ α ∈ A,
      ∃ r > 0,
        ∀ z ∈ S (h i),
          z.re ∈ Icc (E.lo α + η) (E.hi α - η) → |z.im - h i| < r → (E.M' α z).im < t :=
    by
    intro α hα
    refine tube isCompact_Icc fun x hx => ?_
    have := E.top α x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hA α hα] at this
    exact this.eventually_lt_const ht
  choose! r hr0 hr using h1
  obtain ⟨r₀, h2, h3⟩ : ∃ r₀ > 0, ∀ α ∈ A, r₀ ≤ r α :=
    by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨β, hβ, h⟩ := A.exists_min_image r hne; exact ⟨r β, hr0 β hβ, h⟩
  refine ⟨r₀, h2, fun z hz h4 h5 => ?_⟩
  by_contra hcon
  push Not at hcon
  have h6 : z.re ∉ E.Co A := fun h => by rw [infDist_zero_of_mem h] at hcon; linarith
  simp only [Co, mem_ofPred_eq, not_forall, not_not] at h6
  obtain ⟨α, hα, n, h6⟩ := h6
  have h7 := hcon.trans_le (infDist_le_dist_of_mem (x := z.re) (E.lo_mem hA hα n))
  have h8 := hcon.trans_le (infDist_le_dist_of_mem (x := z.re) (E.hi_mem hA hα n))
  rw [Real.dist_eq, abs_of_pos (by linarith [h6.1])] at h7
  rw [Real.dist_eq, abs_of_neg (by linarith [h6.2])] at h8
  have h9 : z - n ∈ S (h i) := by simpa [S] using hz
  have :=
    hr α hα (z - n) h9 (by constructor <;> simp <;> linarith)
      (by
        have : (z - n).im = z.im := by simp
        rw [this, abs_sub_lt_iff]; constructor <;> linarith [hz.2, h3 α hα])
  exact absurd (h5 α hα n) (not_le.2 this)

/-- A scaling factor close to 1 costs less than the given room. -/
lemma exists_scale {H B r : ℝ} (hH : 0 < H) (hr : 0 < r) :
    ∃ η > 0, η ≤ r ∧ 2 * η < H ∧ ∀ x ≤ B, x * (H / (H - 2 * η)) ^ 2 ≤ x + 1 :=
  by
  have hc : Tendsto (fun η : ℝ => (|B| + 1) * ((H / (H - 2 * η)) ^ 2 - 1)) (𝓝[>] 0) (𝓝 0) :=
    by
    have h1 : ContinuousAt (fun η : ℝ => (|B| + 1) * ((H / (H - 2 * η)) ^ 2 - 1)) 0 :=
      by
      have : H - 2 * (0 : ℝ) ≠ 0 := by simpa using hH.ne'
      fun_prop (disch := exact this)
    have h2 := h1.tendsto
    simp only [mul_zero, sub_zero, div_self hH.ne', one_pow, sub_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 (min r (H / 2)) from
            Ioo_mem_nhdsGT (by positivity)).and
        (hc.eventually_lt_const one_pos)).exists
  rw [lt_min_iff] at h2
  refine ⟨η, h1, h2.1.le, by linarith, fun x hx => ?_⟩
  have h4 : 1 ≤ (H / (H - 2 * η)) ^ 2 :=
    one_le_pow₀ (by rw [le_div_iff₀ (by linarith)]; linarith)
  have h5 : x * ((H / (H - 2 * η)) ^ 2 - 1) ≤ (|B| + 1) * ((H / (H - 2 * η)) ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (by linarith)
  linarith

lemma vol_periods {T : Set ℝ} {b : ℝ} (hT : ∀ (n : ℤ) (x : ℝ), x ∈ T → x + n ∈ T) (k : ℕ) :
    volume (Ico b (b + k) ∩ T) ≤ k * volume (Ico b (b + 1) ∩ T) :=
  by
  have h1 :
    Ico b (b + k) ∩ T ⊆
      ⋃ j ∈ Finset.range k, (fun x => x + (-(j : ℝ))) ⁻¹' (Ico b (b + 1) ∩ T) :=
    by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    have h0 : 0 ≤ x - b := by linarith
    have h4 := Nat.floor_le h0
    have h5 := Nat.lt_floor_add_one (x - b)
    refine
      mem_iUnion₂.2
        ⟨⌊x - b⌋₊, Finset.mem_range.2 ((Nat.floor_lt h0).2 (by linarith)),
          ⟨by linarith, by linarith⟩, ?_⟩
    have := hT (-(⌊x - b⌋₊ : ℤ)) x h3
    push_cast at this; exact this
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [measure_preimage_add_right]
  simp

/-- the arcs of `A` weigh at most the local width -/
lemma sum_le_lw (hA : ∀ α ∈ A, D.src α = i) : ∑ α ∈ A, D.XH α.1 ≤ lw i :=
  by
  have h0 := D.rh.nonneg
  have h1 := D.rv.nonneg
  calc
    _ ≤ ∑ α with D.src α = i, D.XH α.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => by simpa using hA α hα)
        fun _ _ _ => h0 _
    _ = (∑ a with D.hs a = i, D.XH a) + ∑ a with D.ht a = i, D.XH a :=
      by
      have e1 : ∀ a, D.src (a, true) = D.hs a := fun _ => rfl
      have e2 : ∀ a, D.src (a, false) = D.ht a := fun _ => rfl
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_filter, e1, e2]
    _ ≤ _ := by
      have := D.inc i;
      have : 0 ≤ ∑ a with D.vs a = i, D.XV a := Finset.sum_nonneg fun a _ => h1 a
      linarith

/--
**Lemma 3.2 in the strip.** A periodic metric for the proper paths that start at `K i` and
represent none of the arcs in `A`; the paths start at a height at most `η` and end
at a height at least `H - η`, off the `t`-neighbourhoods of the ideal intervals of the arcs in `A`.
-/
theorem end_strip (hA : ∀ α ∈ A, D.src α = i) (hh : 0 < h i) (hlw : lw i = 1 / h i) {t : ℝ}
    (ht : 0 < t) :
    ∃ σ : ℂ → ℝ≥0∞,
      Measurable σ ∧
        (∀ (n : ℤ) z, σ (z + n) = σ z) ∧
          (∃ b : ℝ,
              ∀ k : ℕ,
                ∫⁻ z in Ico b (b + k) ×ℂ Ioo 0 (h i), σ z ^ 2 ≤
                  ENNReal.ofReal (k * (lw i - ∑ α ∈ A, D.XH α.1 + 2 * A.card + 2))) ∧
            ∃ η > 0,
              ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
                c ≤ d →
                  (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
                    ContinuousOn φ' (Icc c d) →
                      φ d ∈ S (h i) →
                        (φ c).im ≤ η →
                          h i - η ≤ (φ d).im →
                            (∀ α ∈ A, ∀ n : ℤ, t ≤ (E.M' α (φ d - n)).im) →
                              1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖ :=
  by
  set H := h i
  obtain ⟨η₁, h1, h2, h3, h4⟩ :=
    exists_scale (H := H) (B := lw i - ∑ α ∈ A, D.XH α.1 + 2 * A.card) hh one_pos
  obtain ⟨r, hr, hr1⟩ := E.near_Co hA h1 ht
  set N : Set ℂ := {z | infDist z.re (E.Co A) ≤ H}
  have hN : MeasurableSet N :=
    (isClosed_le ((continuous_infDist_pt _).comp continuous_re)
        continuous_const).measurableSet
  have hT : ∀ (n : ℤ) (x : ℝ), infDist x (E.Co A) ≤ H → infDist (x + n) (E.Co A) ≤ H :=
    fun n x hx => by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨c, hc, h5⟩ :=
      (infDist_lt_iff (E.Co_nonempty hA)).1 (hx.trans_lt (lt_add_of_pos_right H hε))
    refine (infDist_le_dist_of_mem (E.Co_period n hc)).trans_lt ?_
    rwa [dist_add_right]
  have hq : 0 < H - 2 * η₁ := by linarith
  refine
    ⟨N.indicator fun _ => ENNReal.ofReal (H - 2 * η₁)⁻¹, measurable_const.indicator hN,
      fun n z => ?_, ?_, min η₁ (r / 2), by positivity, ?_⟩
  · have : z + n ∈ N ↔ z ∈ N := by
      constructor
      · intro h; have := hT (-n) _ h; simpa [N] using this
      · intro h; have := hT n _ h; simpa [N] using this
    by_cases h : z ∈ N
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.1 h')]
  · obtain ⟨b, hb⟩ := E.area_period hA hh
    refine ⟨b, fun k => ?_⟩
    have e1 :
      ∀ z,
        (N.indicator (fun _ => ENNReal.ofReal (H - 2 * η₁)⁻¹) z) ^ 2 =
          N.indicator (fun _ => ENNReal.ofReal ((H - 2 * η₁)⁻¹ ^ 2)) z :=
      fun z => by
      by_cases h : z ∈ N
      · rw [indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_pow (by positivity)]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    simp only [e1]
    rw [setLIntegral_indicator hN, setLIntegral_const]
    have e2 :
      N ∩ Ico b (b + k) ×ℂ Ioo 0 H =
        (Ico b (b + k) ∩ {x | infDist x (E.Co A) ≤ H}) ×ℂ Ioo 0 H :=
      by ext z; simp only [N, mem_inter_iff, mem_ofPred_eq, mem_reProdIm]; tauto
    have hm : MeasurableSet {x | infDist x (E.Co A) ≤ H} :=
      (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
    rw [e2, vol_rect (measurableSet_Ico.inter hm) measurableSet_Ioo, Real.volume_Ioo,
      sub_zero]
    have h5 := (vol_periods (b := b) hT k).trans (mul_le_mul_right hb _)
    have h6 := sum_le_lw hA
    have h7 : 0 ≤ 1 - H * ∑ α ∈ A, D.XH α.1 + 2 * A.card * H :=
      by
      have : H * ∑ α ∈ A, D.XH α.1 ≤ H * (1 / H) :=
        mul_le_mul_of_nonneg_left (hlw ▸ h6) hh.le
      rw [mul_one_div_cancel hh.ne'] at this
      have : 0 ≤ 2 * (A.card : ℝ) * H := by positivity
      linarith
    calc
      _ ≤
          ENNReal.ofReal ((H - 2 * η₁)⁻¹ ^ 2) *
            ((k * ENNReal.ofReal (1 - H * ∑ α ∈ A, D.XH α.1 + 2 * A.card * H)) *
              ENNReal.ofReal H) :=
        by gcongr
      _ =
          ENNReal.ofReal
            (k * ((lw i - ∑ α ∈ A, D.XH α.1 + 2 * A.card) * (H / (H - 2 * η₁)) ^ 2)) :=
        by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ←
          ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hlw]
        congr 1; field_simp
      _ ≤ _ :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith [h4 _ le_rfl]) (by positivity))
  · intro c d φ φ' hcd hd hc hdS h5 h6 h7
    have h8 := hr1 (φ d) hdS (by linarith [min_le_right η₁ (r / 2)]) h7
    have h9 :=
      seg_length (H := H) h1.le hcd hd hc (h5.trans (min_le_left _ _))
        (by linarith [min_le_left η₁ (r / 2)]) h8
    have hφm : MeasurableSet (Ioc c d ∩ {y | infDist (φ y).re (E.Co A) ≤ H}) :=
      by
      have h10 : ContinuousOn (fun y => infDist (φ y).re (E.Co A)) (Icc c d) :=
        (continuous_infDist_pt _).comp_continuousOn
          (continuous_re.comp_continuousOn fun y hy =>
            (hd y hy).continuousAt.continuousWithinAt)
      have h11 :=
        (h10.preimage_isClosed_of_isClosed isClosed_Icc
            (isClosed_Iic (a := H))).measurableSet
      have equality : Ioc c d ∩ {y | infDist (φ y).re (E.Co A) ≤ H} =
          Ioc c d ∩ (Icc c d ∩ (fun y => infDist (φ y).re (E.Co A)) ⁻¹' Iic H) := by
        ext y
        constructor
        · rintro ⟨a, b⟩
          exact ⟨a, Ioc_subset_Icc_self a, b⟩
        · rintro ⟨a, -, b⟩
          exact ⟨a, b⟩
      rw [equality]
      exact measurableSet_Ioc.inter h11
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (H - 2 * η₁)⁻¹ * ENNReal.ofReal (H - 2 * η₁) := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hq.ne',
          ENNReal.ofReal_one]
      _ ≤
          ENNReal.ofReal (H - 2 * η₁)⁻¹ *
            ∫⁻ y in Ioc c d ∩ {y | infDist (φ y).re (E.Co A) ≤ H}, ENNReal.ofReal ‖φ' y‖ :=
        by gcongr
      _ =
          ∫⁻ y in Ioc c d ∩ {y | infDist (φ y).re (E.Co A) ≤ H},
            ENNReal.ofReal (H - 2 * η₁)⁻¹ * ENNReal.ofReal ‖φ' y‖ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ =
          ∫⁻ y in Ioc c d ∩ {y | infDist (φ y).re (E.Co A) ≤ H},
            N.indicator (fun _ => ENNReal.ofReal (H - 2 * η₁)⁻¹) (φ y) *
              ENNReal.ofReal ‖φ' y‖ :=
        by
        refine setLIntegral_congr_fun hφm fun y hy => ?_
        rw [indicator_of_mem (show φ y ∈ N from hy.2)]
      _ ≤ _ := lintegral_mono_set inter_subset_left

/--
**2.3(a) in the strip.** A metric for the paths from `I` to the ideal interval of `α`: the flat
metric of the quadrilateral.
-/
theorem test_strip (α : Fin D.m × Bool) (hh : ∀ i, 0 < h i) :
    ∃ σ : ℂ → ℝ≥0∞,
      Measurable σ ∧
        ∫⁻ z in S (h (D.src α)), σ z ^ 2 ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
          ∃ η > 0,
            ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
              c ≤ d →
                (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
                  ContinuousOn φ' (Icc c d) →
                    (∀ y ∈ Icc c d, φ y ∈ S (h (D.src α))) →
                      (φ c).im ≤ η →
                        (E.M' α (φ d)).im ≤ η →
                          1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖ :=
  by
  set H := h (D.src α)
  set H' := h (D.tgt α)
  have hH : 0 < H := hh _
  have hH' : 0 < H' := hh _
  set X := D.XH α.1
  have hX : 0 ≤ X := D.rh.nonneg _
  obtain ⟨η₁, h1, h2, h3, h4⟩ := exists_scale (H := 1) (B := X + 2) one_pos one_pos
  have hq : 0 < 1 - 2 * η₁ := by linarith
  let G := deriv (E.Ψ α)
  have hGc : ContinuousOn G (S H) := ((E.hol_Ψ α).deriv (isOpen_S H)).continuousOn
  have hSm : MeasurableSet (S H) := (isOpen_S H).measurableSet
  refine
    ⟨fun z => ENNReal.ofReal (1 - 2 * η₁)⁻¹ * ENNReal.ofReal ‖G z‖,
      ((measurable_deriv _).norm.ennreal_ofReal).const_mul _, ?_, min (η₁ * H) (η₁ * H'), by
      positivity, ?_⟩
  · have hd :
      ∀ z ∈ S H,
        HasFDerivWithinAt (E.Ψ α)
          ((ContinuousLinearMap.toSpanSingleton ℂ (G z)).restrictScalars ℝ) (S H) z :=
      fun z hz =>
      (((E.hol_Ψ α).differentiableAt
              ((isOpen_S H).mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt
    have hinj : InjOn (E.Ψ α) (S H) := fun z hz w hw hzw => by
      rw [← E.Φ_Ψ α hz, ← E.Φ_Ψ α hw, hzw]
    have h5 : volume (E.Ψ α '' S H) ≤ ENNReal.ofReal (X + 2) := by
      calc
        _ ≤ volume (Qd X) := measure_mono (by rintro _ ⟨z, hz, rfl⟩; exact E.Ψ_mem α hz)
        _ = _ := by
          rw [Qd, vol_rect measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo,
            Real.volume_Ioo];
          simp; ring_nf
    have h6 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hd hinj 1
    simp only [Pi.one_apply, mul_one, setLIntegral_one, Cyl.abs_det_smulRight] at h6
    have e1 :
      ∀ z,
        (ENNReal.ofReal (1 - 2 * η₁)⁻¹ * ENNReal.ofReal ‖G z‖) ^ 2 =
          ENNReal.ofReal ((1 - 2 * η₁)⁻¹ ^ 2) * ENNReal.ofReal (‖G z‖ ^ 2) :=
      fun z => by
      rw [mul_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h6]
    refine (mul_le_mul_right h5 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h4 _ le_rfl
    rw [one_div] at this; linarith
  · intro c d φ φ' hcd hd hc hS h5 h6
    have hc0 := hS c ⟨le_rfl, hcd⟩
    have hd0 := hS d ⟨hcd, le_rfl⟩
    have h7 : (E.Ψ α (φ c)).im ≤ η₁ :=
      (E.im_Ψ_le α hc0).trans (by rw [div_le_iff₀ hH]; exact h5.trans (min_le_left _ _))
    have h8 : 1 - η₁ ≤ (E.Ψ α (φ d)).im :=
      by
      have :=
        (E.one_sub_im_Ψ_le α hd0).trans
          (by rw [div_le_iff₀ hH']; exact h6.trans (min_le_right _ _))
      linarith
    have hd' : ∀ y ∈ Icc c d, HasDerivAt (fun y => E.Ψ α (φ y)) (G (φ y) * φ' y) y :=
      fun y hy =>
      ((E.hol_Ψ α).differentiableAt ((isOpen_S H).mem_nhds (hS y hy))).hasDerivAt.comp y
        (hd y hy)
    have hc' : ContinuousOn (fun y => G (φ y) * φ' y) (Icc c d) :=
      (hGc.comp (fun y hy => (hd y hy).continuousAt.continuousWithinAt) hS).mul hc
    have h9 :=
      Walks.ofReal_sub_le_lintegral (x := fun y => (E.Ψ α (φ y)).im) (x' := fun y =>
        (G (φ y) * φ' y).im) (v := fun y => ‖G (φ y) * φ' y‖) hcd
        (fun y hy => imCLM.hasFDerivAt.comp_hasDerivAt y (hd' y hy))
        (continuous_im.comp_continuousOn hc') fun u => abs_im_le_norm _
    have h10 :=
      (ENNReal.ofReal_le_ofReal
            (show 1 - 2 * η₁ ≤ |(E.Ψ α (φ d)).im - (E.Ψ α (φ c)).im| from
              le_trans (by linarith) (le_abs_self _))).trans
        h9
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (1 - 2 * η₁)⁻¹ * ENNReal.ofReal (1 - 2 * η₁) := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hq.ne',
          ENNReal.ofReal_one]
      _ ≤
          ENNReal.ofReal (1 - 2 * η₁)⁻¹ *
            ∫⁻ y in Ioc c d, ENNReal.ofReal ‖G (φ y) * φ' y‖ :=
        by gcongr
      _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

end Canon.Quads

end MLC.Surf
