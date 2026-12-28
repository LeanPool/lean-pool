/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnE

/-!
# The metric of a finite set of lifted rectangles

`notes-review/AL-blueprint-A.md`, package B7; `AL-proof.md`, 8.1. No stars and no dynamics here.

* `Sheet V W Q`: `Q` maps the rectangle `(-1, W+1) × (0,1)` into `V`, locally injective, and
  injective on the middle part `(0, W) × (0,1)`.
* `Thru W Q γ u v`: the curve `γ` over `(u, v)` runs through the sheet from one horizontal side to
  the other one, and does not stay at distance `< 1` from a vertical side of the middle part.
* `box_len`: such a curve has length at least 1 in the middle part.
* **`star_len`: the series law.** For finitely many disjoint sheets with weights `w k` there is a
  measurable function `L` on the set of leaves with `∫ L² ≤ ∑ w² W`, such that `L ℓ` is at least
  the
  sum of the weights of the sheets that a lift of the leaf `ℓ` runs through, counted with
  multiplicity. Neither measurability of a set of leaves nor of the choice of the lifts is needed.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.Surf MLC.Sd MLC.Tw MLC.Pw

/-! ## 1. Length in the middle part of a rectangle -/

/-- a continuous function that goes from `≤ 0` to `≥ 1` crosses `(0, 1)` -/
lemma cross_up {φ : ℝ → ℝ} {s₀ t₀ : ℝ} (hst : s₀ < t₀) (hφ : ContinuousOn φ (Icc s₀ t₀))
    (h0 : φ s₀ ≤ 0) (h1 : 1 ≤ φ t₀) :
    ∃ s t, s₀ ≤ s ∧ s < t ∧ t ≤ t₀ ∧ φ s ≤ 0 ∧ 1 ≤ φ t ∧ ∀ y ∈ Ioo s t, φ y ∈ Ioo (0 : ℝ) 1 := by
  have e1 : IsCompact {y ∈ Icc s₀ t₀ | 1 ≤ φ y} := isCompact_Icc.of_isClosed_subset
      (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun y hy => hy.1
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := e1.exists_isLeast ⟨t₀, ⟨hst.le, le_rfl⟩, h1⟩
  have hsub : Icc s₀ t ⊆ Icc s₀ t₀ := Icc_subset_Icc le_rfl t1.2
  have e2 : IsCompact {y ∈ Icc s₀ t | φ y ≤ 0} := isCompact_Icc.of_isClosed_subset ((hφ.mono
      hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun y hy => hy.1
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := e2.exists_isGreatest ⟨s₀, ⟨le_rfl, t1.1⟩, h0⟩
  refine ⟨s, t, s1.1, lt_of_le_of_ne s1.2 fun h => by rw [h] at s2; linarith, t1.2, s2, t2,
      fun y hy => ⟨?_, ?_⟩⟩
  · by_contra! h; exact not_le.2 hy.1 (s3 ⟨⟨s1.1.trans hy.1.le, hy.2.le⟩, h⟩)
  · by_contra! h; exact not_le.2 hy.2 (t3 ⟨⟨s1.1.trans hy.1.le, hy.2.le.trans t1.2⟩, h⟩)

/-- the same in both directions of time -/
lemma cross_any {φ : ℝ → ℝ} {a b s₀ t₀ : ℝ} (hs : s₀ ∈ Ioo a b) (ht : t₀ ∈ Ioo a b)
    (hφ : ContinuousOn φ (Ioo a b)) (h0 : φ s₀ ≤ 0) (h1 : 1 ≤ φ t₀) :
    ∃ s ∈ Ioo a b,
      ∃ t ∈ Ioo a b, s < t ∧ 1 ≤ |φ t - φ s| ∧ ∀ y ∈ Ioo s t, φ y ∈ Ioo (0 : ℝ) 1 :=
  by
  rcases lt_trichotomy s₀ t₀ with h | h | h
  · obtain ⟨s, t, k1, k2, k3, k4, k5, k6⟩ :=
      cross_up h (hφ.mono fun y hy => ⟨hs.1.trans_le hy.1, hy.2.trans_lt ht.2⟩) h0 h1
    exact
      ⟨s, ⟨hs.1.trans_le k1, (k2.trans_le k3).trans ht.2⟩, t,
        ⟨hs.1.trans_le (k1.trans k2.le), k3.trans_lt ht.2⟩, k2,
        le_abs.2 (.inl (by linarith)), k6⟩
  · rw [h] at h0; linarith
  · obtain ⟨s, t, k1, k2, k3, k4, k5, k6⟩ :=
      cross_up (φ := fun y => φ (-y)) (neg_lt_neg h)
        (hφ.comp continuousOn_neg fun y hy =>
          ⟨by linarith [hy.2, ht.1], by linarith [hy.1, hs.2]⟩)
        (by simpa using h0) (by simpa using h1)
    refine
      ⟨-t, ⟨by linarith [ht.1], by linarith [hs.2]⟩, -s,
        ⟨by linarith [ht.1], by linarith [hs.2]⟩, neg_lt_neg k2,
        le_abs.2 (.inr (by linarith)), fun y hy => by
        simpa using k6 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩

/-- the curve `ω` goes from one of the lines `Im = 0`, `Im = 1` to the other one -/
def Ovr (ω : ℝ → ℂ) (u v : ℝ) : Prop :=
  Tendsto (fun y => (ω y).im) (𝓝[>] u) (𝓝 0) ∧ Tendsto (fun y => (ω y).im) (𝓝[<] v) (𝓝 1) ∨
    Tendsto (fun y => (ω y).im) (𝓝[>] u) (𝓝 1) ∧ Tendsto (fun y => (ω y).im) (𝓝[<] v) (𝓝 0)

lemma ovr_len {B : Set ℂ} {c : Cv} (hin : In c B) (hh : Ovr c.γ c.a c.b) :
    1 ≤ c.len (B.indicator fun _ => 1) :=
  by
  have key :
    ∀ κ : ℝ,
      |κ| = 1 →
        ∀ α,
          Tendsto (fun y => (κ * c.γ y).im) (𝓝[>] c.a) (𝓝 α) →
            Tendsto (fun y => (κ * c.γ y).im) (𝓝[<] c.b) (𝓝 (α + 1)) →
              1 ≤ c.len (B.indicator fun _ => 1) :=
    fun κ hκ α k1 k2 =>
    by
    have h3 :=
      c.im_le_len isOpen_univ (F := fun z => κ * z) (by fun_prop) (fun _ _ => mem_univ _) k1
        k2
    rw [add_sub_cancel_left, ENNReal.ofReal_one] at h3
    refine h3.trans (Cv.len_mono _ fun y hy => ?_)
    have h4 : deriv (fun z : ℂ => (κ : ℂ) * z) (c.γ y) = κ := by simp
    rw [h4, indicator_of_mem (hin y hy), norm_real, Real.norm_eq_abs, hκ,
      ENNReal.ofReal_one]
  rcases hh with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact key 1 (by simp) 0 (by simpa using k1) (by simpa using k2)
  · exact key (-1) (by simp) (-1) (by simpa using k1.neg) (by simpa using k2.neg)

/--
**A curve that crosses the rectangle `(-1, W+1) × (0,1)` and does not stay near a vertical side of
`(0, W) × (0,1)`, has length at least 1 in `(0, W) × (0,1)`.**
-/
theorem box_len {W : ℝ} (hW : 1 ≤ W) {c : Cv} (hc : In c (Qd W)) (hh : Ovr c.γ c.a c.b)
    (h1 : ∃ y ∈ Ioo c.a c.b, 1 ≤ (c.γ y).re) (h2 : ∃ y ∈ Ioo c.a c.b, (c.γ y).re ≤ W - 1) :
    1 ≤ c.len ((Bx W).indicator fun _ => 1) :=
  by
  have hr : ContinuousOn (fun y => (c.γ y).re) (Ioo c.a c.b) :=
    continuous_re.comp_continuousOn c.cont
  by_cases hin : ∀ y ∈ Ioo c.a c.b, c.γ y ∈ Bx W
  · exact ovr_len hin hh
  · push Not at hin
    obtain ⟨y₀, hy₀, hn⟩ := hin
    have him : ∀ y ∈ Ioo c.a c.b, (c.γ y).im ∈ Ioo (0 : ℝ) 1 := fun y hy => (hc y hy).2
    have hor : (c.γ y₀).re ≤ 0 ∨ W ≤ (c.γ y₀).re := by
      by_contra! h; exact hn ⟨h, him y₀ hy₀⟩
    rcases hor with h0 | h0
    · obtain ⟨y₁, hy₁, h1⟩ := h1
      obtain ⟨s, hs, t, ht, hst, k1, k2⟩ := cross_any hy₀ hy₁ hr h0 h1
      have :=
        Lc.seg_re c (N := Bx W) hst hs ht fun y hy =>
          ⟨⟨(k2 y hy).1, (k2 y hy).2.trans_le hW⟩, him y ⟨hs.1.trans hy.1, hy.2.trans ht.2⟩⟩
      exact
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal k1 :
              (1 : ℝ≥0∞) ≤ _).trans
          this
    · obtain ⟨y₁, hy₁, h1⟩ := h2
      obtain ⟨s, hs, t, ht, hst, k1, k2⟩ :=
        cross_any (φ := fun y => W - (c.γ y).re) hy₀ hy₁ (continuousOn_const.sub hr)
          (by linarith) (by linarith)
      have :=
        Lc.seg_re c (N := Bx W) hst hs ht fun y hy =>
          ⟨⟨by linarith [(k2 y hy).2], by linarith [(k2 y hy).1]⟩,
            him y ⟨hs.1.trans hy.1, hy.2.trans ht.2⟩⟩
      refine (?_ : (1 : ℝ≥0∞) ≤ _).trans this
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (k1.trans (le_of_eq ?_))
      rw [← abs_neg]; congr 1; ring

/-! ## 2. Sheets -/

/-- a rectangle in `V`, with buffers of width 1 -/
structure Sheet (V : Set ℂ) (W : ℝ) (Q : ℂ → ℂ) : Prop where
  one : 1 ≤ W
  hol : DifferentiableOn ℂ Q (Qd W)
  maps : MapsTo Q (Qd W) V
  ne : ∀ z ∈ Qd W, deriv Q z ≠ 0
  inj : InjOn Q (Bx W)

/-- the curve `γ` over `(u, v)` runs through the sheet, in one of the two directions -/
def Thru (W : ℝ) (Q : ℂ → ℂ) (γ : ℝ → ℂ) (u v : ℝ) : Prop :=
  ∃ ω : ℝ → ℂ, ContinuousOn ω (Ioo u v) ∧ (∀ y ∈ Ioo u v, ω y ∈ Qd W ∧ Q (ω y) = γ y) ∧ Ovr ω u v ∧
    (∃ y ∈ Ioo u v, 1 ≤ (ω y).re) ∧ ∃ y ∈ Ioo u v, (ω y).re ≤ W - 1

/-- the metric of the middle part of a sheet -/
noncomputable def shm (W : ℝ) (Q : ℂ → ℂ) : ℂ → ℝ≥0∞ :=
  (Q '' Bx W).indicator fun z => ENNReal.ofReal ‖deriv (invFunOn Q (Bx W)) z‖

section
variable {V : Set ℂ} {W : ℝ} {Q : ℂ → ℂ} (H : Sheet V W Q)
include H

lemma Sheet.opn : IsOpen (Q '' Bx W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' := Bx_sub_Qd _ hz
  rw [← ((H.hol.analyticAt ((isOpen_Qd W).mem_nhds hz')).hasStrictDerivAt).map_nhds_eq (H.ne z hz')]
  exact image_mem_map ((Surf.isOpen_Bx W).mem_nhds hz)

lemma Sheet.meas : Measurable (shm W Q) :=
  (measurable_deriv _).norm.ennreal_ofReal.indicator H.opn.measurableSet

lemma Sheet.area : ∫⁻ z, shm W Q z ^ 2 ≤ ENNReal.ofReal W :=
  by
  have hd : DifferentiableOn ℂ (invFunOn Q (Bx W)) (Q '' Bx W) :=
    by
    rintro _ ⟨z, hz, rfl⟩
    exact
      (Chart.hasDerivAt_invFunOn (Surf.isOpen_Bx W) (H.hol.mono (Bx_sub_Qd _)) H.inj hz
          (H.ne z (Bx_sub_Qd _ hz))).differentiableAt.differentiableWithinAt
  have h2 :
    ∀ z,
      shm W Q z ^ 2 =
        (Q '' Bx W).indicator (fun z => ENNReal.ofReal ‖deriv (invFunOn Q (Bx W)) z‖ ^ 2)
          z :=
    fun z => by by_cases hz : z ∈ Q '' Bx W <;> simp [shm, hz]
  simp only [h2]
  rw [lintegral_indicator H.opn.measurableSet,
    area_image H.opn hd (fun x hx y hy e => by rw [← invFunOn_eq hx, e, invFunOn_eq hy])
      H.opn.measurableSet Subset.rfl]
  refine
    (measure_mono (t := Bx W) (by rintro _ ⟨z, hz, rfl⟩; exact invFunOn_mem hz)).trans ?_
  rw [Bx, vol_Bx']; simp

/-- a curve that runs through the sheet has length at least 1 -/
theorem Sheet.len {g : Cv} (hg : Thru W Q g.γ g.a g.b) : 1 ≤ g.len (shm W Q) :=
  by
  obtain ⟨ω, w1, w2, w3, w4, w5⟩ := hg
  set k : Cv := g.lift (isOpen_Qd W) H.hol H.ne w1 w2 with hk
  have hin : In k (Qd W) := fun y hy => (w2 y hy).1
  have hi : Img Q k g := ⟨rfl, rfl, fun y hy => (w2 y hy).2.symm⟩
  rw [hi.len_eq (isOpen_Qd W) H.hol hin]
  refine (box_len H.one hin w3 w4 w5).trans (Cv.len_mono _ fun y hy => ?_)
  by_cases hz : k.γ y ∈ Bx W
  · have hz' := Bx_sub_Qd _ hz
    rw [indicator_of_mem hz, pull, shm, indicator_of_mem (mem_image_of_mem Q hz),
      (Chart.hasDerivAt_invFunOn (Surf.isOpen_Bx W) (H.hol.mono (Bx_sub_Qd _)) H.inj hz
          (H.ne _ hz')).deriv,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, inv_mul_cancel₀ (H.ne _ hz')]
    simp
  · rw [indicator_of_notMem hz]; exact zero_le
end

/-! ## 3. The series law -/

/-- the length of a curve in disjoint parts -/
lemma len_parts (g : Cv) (ρ : ℂ → ℝ≥0∞) {J : Finset (ℝ × ℝ)}
    (hJ : ∀ j ∈ J, g.a ≤ j.1 ∧ j.1 < j.2 ∧ j.2 ≤ g.b)
    (hd : (J : Set (ℝ × ℝ)).PairwiseDisjoint fun j => Ioo j.1 j.2) :
    ∑ j ∈ J, ∫⁻ t in Ioo j.1 j.2, ρ (g.γ t) * ENNReal.ofReal ‖g.γ' t‖ ≤ g.len ρ :=
  by
  rw [← lintegral_biUnion_finset hd fun _ _ => measurableSet_Ioo]
  exact
    lintegral_mono_set (iUnion₂_subset fun j hj => Ioo_subset_Ioo (hJ j hj).1 (hJ j hj).2.2)

/-- **The series law** for the leaves of disjoint rectangles and finitely many disjoint sheets in
`V`, where `V` is immersed in `V₀` by `i`. -/
theorem star_len {V V₀ : Set ℂ} (hV : IsOpen V) {i : ℂ → ℂ} (hi : DifferentiableOn ℂ i V)
    (hi' : ∀ z ∈ V, deriv i z ≠ 0) {m : ℕ} {X : Fin m → ℝ} {q : Fin m → ℂ → ℂ} (R : Rects V₀ X q)
    {κ : Type*} (S : Finset κ) {W : κ → ℝ} {Q : κ → ℂ → ℂ} (hS : ∀ k ∈ S, Sheet V (W k) (Q k))
        (hd : (S : Set κ).PairwiseDisjoint fun k => Q k '' Bx (W k)) (w : κ → ℝ≥0∞) :
    ∃ L : Fin m × ℝ → ℝ≥0∞, Measurable L ∧ ∫⁻ ℓ, L ℓ ^ 2 ∂(lm X) ≤ ∑ k ∈ S, w k ^ 2 *
        ENNReal.ofReal (W k) ∧
      ∀ ℓ ∈ Lv X, ∀ γ : ℝ → ℂ, ContinuousOn γ (Ioo 0 1) → MapsTo γ (Ioo 0 1) V → (∀ y ∈ Ioo (0 :
          ℝ) 1, i (γ y) = lp q (ℓ, y)) → ∀ (J : Finset (ℝ × ℝ)) (k : ℝ × ℝ → κ), (∀ j ∈ J,
          0 ≤ j.1 ∧ j.1 < j.2 ∧ j.2 ≤ 1) →
        (J : Set (ℝ × ℝ)).PairwiseDisjoint (fun j => Ioo j.1 j.2) → (∀ j ∈ J, k j ∈ S ∧ Thru (W (k
            j)) (Q (k j)) γ j.1 j.2) → ∑ j ∈ J, w (k j) ≤ L ℓ := by
  classical
  -- the metric in `V`
  set ρ : ℂ → ℝ≥0∞ := fun z => ∑ k ∈ S, w k * shm (W k) (Q k) z with hρ
  have r1 : Measurable ρ := Finset.measurable_fun_sum _ fun k hk => (hS k hk).meas.const_mul _
  have r2 : ∀ z, ρ z ^ 2 ≤ ∑ k ∈ S, w k ^ 2 * shm (W k) (Q k) z ^ 2 := fun z => by
    by_cases hz : ∃ k ∈ S, z ∈ Q k '' Bx (W k)
    · obtain ⟨k, hk, hz⟩ := hz
      have e : ρ z = w k * shm (W k) (Q k) z := Finset.sum_eq_single_of_mem k hk fun k' hk' hne =>
          by
        rw [shm, indicator_of_notMem fun h => (disjoint_left.1 (hd hk' hk hne) h hz), mul_zero]
      rw [e, mul_pow]
      exact Finset.single_le_sum (f := fun k => w k ^ 2 * shm (W k) (Q k) z ^ 2) (fun _ _ =>
          zero_le) hk
    · push Not at hz
      have e : ρ z = 0 := Finset.sum_eq_zero fun k hk => by rw [shm, indicator_of_notMem (hz k
          hk), mul_zero]
      rw [e]; simp
  have r3 : ∫⁻ z, ρ z ^ 2 ≤ ∑ k ∈ S, w k ^ 2 * ENNReal.ofReal (W k) := by
    refine (lintegral_mono r2).trans ?_
    rw [lintegral_finsetSum' _ fun k hk => (((hS k hk).meas.pow_const 2).const_mul _).aemeasurable]
    exact Finset.sum_le_sum fun k hk => by rw
      [lintegral_const_mul _ ((hS k hk).meas.pow_const 2)]; exact mul_le_mul' le_rfl (hS k hk).area
  -- in `V₀`
  obtain ⟨σ, s1, s2, s3⟩ := push_metric hV hi hV.measurableSet Subset.rfl r1
  have hB : ∀ a, IsOpen (Bx (X a)) := fun a => Surf.isOpen_Bx _
  have hqm : ∀ a, Measurable ((Bx (X a)).piecewise (q a) 0) := fun a => (R.hol
      a).continuousOn.measurable_piecewise continuousOn_const (hB a).measurableSet
  set f : Fin m → ℂ → ℝ≥0∞ := fun a => (Bx (X a)).indicator fun z => σ ((Bx (X a)).piecewise (q a)
      0 z) * ENNReal.ofReal ‖deriv (q a) z‖ with hf
  have hfm : ∀ a, Measurable (f a) := fun a => ((s1.comp (hqm a)).mul (measurable_deriv (q
      a)).norm.ennreal_ofReal).indicator (hB a).measurableSet
  have hfq : ∀ a, ∀ z ∈ Bx (X a), f a z = pull (q a) σ z := fun a z hz => by simp only [hf]; rw
      [indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz, pull]
  have hfm' : ∀ a, Measurable fun p : ℝ × ℝ => f a (p.1 + p.2 * I) := fun a => (hfm a).comp (by
      fun_prop : Measurable fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ))
  have hfs : ∀ a, Measurable fun x : ℝ => ∫⁻ y in Ioo (0 : ℝ) 1, f a (x + y * I) :=
      fun a => (hfm' a).lintegral_prod_right'
  set L : Fin m × ℝ → ℝ≥0∞ := fun ℓ => ∫⁻ y in Ioo (0 : ℝ) 1, f ℓ.1 (ℓ.2 + y * I) with hL
  have hLm : Measurable L := measurable_from_prod_countable_right hfs
  refine ⟨L, hLm, ?_, ?_⟩
  · -- the area
    rw [lint_lm (hLm.pow_const 2)]
    have one : ∀ a, ∫⁻ x in Ioo 0 (X a), L (a, x) ^ 2 ≤ ∫⁻ z in q a '' Bx (X a), σ z ^ 2 :=
        fun a => by
      have hO : MeasurableSet (q a '' Bx (X a)) := (hB
          a).measurableSet.image_of_continuousOn_injOn (R.hol a).continuousOn (R.inj a)
      have h1 : ∀ x : ℝ, L (a, x) ^ 2 ≤ ∫⁻ y : ℝ, f a (x + y * I) ^ 2 := fun x => by
        have := Walks.sq_lintegral_mul_le (volume.restrict (Ioo (0 : ℝ) 1)) (measurable_const (a
            := (1 : ℝ≥0∞))) ((hfm' a).comp (measurable_prodMk_left (x := x)))
        simp only [one_mul, one_pow, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo,
            sub_zero, ENNReal.ofReal_one, comp_def] at this
        exact this.trans (setLIntegral_le_lintegral _ _)
      calc _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, f a (x + y * I) ^ 2 := (setLIntegral_le_lintegral _
          _).trans (lintegral_mono h1)
        _ = ∫⁻ z, f a z ^ 2 := (lint_prod ((hfm a).pow_const 2)).symm
        _ = ∫⁻ z in Bx (X a), pull (q a) ((q a '' Bx (X a)).indicator σ) z ^ 2 := by
            rw [← lintegral_indicator (hB a).measurableSet]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ Bx (X a)
            · rw [indicator_of_mem hz, hfq a z hz, pull, pull, indicator_of_mem (mem_image_of_mem
                _ hz)]
            · simp [hf, hz]
        _ ≤ (1 : ℕ) * ∫⁻ z, (q a '' Bx (X a)).indicator σ z ^ 2 := pull_area (hB a) (R.hol a)
            (fun w => by
            rw [Nat.cast_one, encard_le_one_iff]
            exact fun a' b ha hb => R.inj a ha.1 hb.1 (ha.2.trans hb.2.symm)) (s1.indicator hO)
        _ = _ := by
            rw [Nat.cast_one, one_mul, ← lintegral_indicator hO]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ q a '' Bx (X a) <;> simp [hz]
    refine (Finset.sum_le_sum fun a _ => one a).trans ?_
    rw [← lintegral_biUnion_finset (fun a _ b _ hab => R.disj a b hab) fun a _ => (hB
        a).measurableSet.image_of_continuousOn_injOn (R.hol a).continuousOn (R.inj a)]
    exact (setLIntegral_le_lintegral _ _).trans (s2.trans ((setLIntegral_le_lintegral _ _).trans
        r3))
  · -- the length
    intro ℓ hℓ γ g1 g2 g3 J k hJ hJd hJk
    have hx : ℓ.2 ∈ Ioo 0 (X ℓ.1) := hℓ
    set c : Cv := (vline ℓ.2).map (hB ℓ.1) (R.hol ℓ.1) (vline_in hx) with hc
    have hcL : c.len σ = L ℓ := by
      rw [((vline ℓ.2).map_img (hB ℓ.1) (R.hol ℓ.1) (vline_in hx)).len_eq (hB ℓ.1) (R.hol ℓ.1)
          (vline_in hx)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have : f ℓ.1 (ℓ.2 + y * I) = _ := hfq _ _ (bx_pt hx hy)
      simp only [this]; simp [vline]
    set g : Cv := c.lift hV hi hi' (g := γ) g1 (fun y hy => ⟨g2 hy, g3 y hy⟩) with hg
    have hgV : In g V := fun y hy => g2 hy
    have hle : g.len ρ ≤ c.len σ := Img.le_len hV hi (by
      convert countable_empty using 1; exact
      eq_empty_of_forall_notMem fun z hz => hi' z hz.1 hz.2)
      s3 hgV ⟨rfl, rfl, fun y hy => (g3 y hy).symm⟩
    rw [← hcL]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) ((len_parts g ρ hJ hJd).trans hle)
    obtain ⟨k1, k2⟩ := hJk j hj
    have hs : Ioo j.1 j.2 ⊆ Ioo g.a g.b := Ioo_subset_Ioo (hJ j hj).1 (hJ j hj).2.2
    have h1 : 1 ≤ (res g j.1 j.2 (hJ j hj).2.1 hs).len (shm (W (k j)) (Q (k j))) := (hS _ k1).len k2
    calc w (k j) = w (k j) * 1 := (mul_one _).symm
      _ ≤ w (k j) * (res g j.1 j.2 (hJ j hj).2.1 hs).len (shm (W (k j)) (Q (k j))) :=
          mul_le_mul' le_rfl h1
      _ ≤ ∫⁻ t in Ioo j.1 j.2, w (k j) * (shm (W (k j)) (Q (k j)) (g.γ t) * ENNReal.ofReal ‖g.γ'
          t‖) := lintegral_const_mul_le _ _
      _ ≤ _ := lintegral_mono fun t => by
          rw [← mul_assoc]
          exact mul_le_mul' (Finset.single_le_sum (f := fun k => w k * shm (W k) (Q k) (g.γ t))
              (fun _ _ => zero_le) k1) le_rfl

end MLC.Pn
