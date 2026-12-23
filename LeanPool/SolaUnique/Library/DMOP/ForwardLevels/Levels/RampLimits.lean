/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.ProductIdentity

/-!
# Clamps and limits of level ramps

Compute pointwise limits and obtain the ramp identities for the
restricted measures and the inner and outer tests.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-! ### Clamps, limits and the ramp identity -/

/-- The clamp of a real value at height `m` is its truncation. -/
theorem DL1_clamp_coe {m : ℝ} (hm : 0 < m) (t : ℝ) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) (t : EReal))).toReal = trunc m hm t := by
  unfold trunc
  rcases le_total t m with h1 | h1
  · rw [min_eq_right (EReal.coe_le_coe_iff.2 h1), min_eq_left h1]
    rcases le_total (-m) t with h2 | h2
    · rw [max_eq_right (EReal.coe_le_coe_iff.2 h2), max_eq_right h2, EReal.toReal_coe]
    · rw [max_eq_left (EReal.coe_le_coe_iff.2 h2), max_eq_left h2, EReal.toReal_coe]
  · rw [min_eq_left (EReal.coe_le_coe_iff.2 h1), min_eq_right h1,
      max_eq_right (EReal.coe_le_coe_iff.2 (by linarith : -m ≤ m)),
      max_eq_right (by linarith : -m ≤ m), EReal.toReal_coe]

theorem DL1_clamp_top {m : ℝ} (hm : 0 < m) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) ⊤)).toReal = m := by
  rw [min_eq_left le_top, max_eq_right (EReal.coe_le_coe_iff.2 (by linarith : -m ≤ m)),
    EReal.toReal_coe]

theorem DL1_abs_clamp_le {m : ℝ} (hm : 0 < m) (e : EReal) :
    |(max ((-m : ℝ) : EReal) (min (m : EReal) e)).toReal| ≤ m := by
  induction e using EReal.rec with
  | bot => rw [ereal_clamp_bot_toReal, abs_neg, abs_of_pos hm]
  | top => rw [DL1_clamp_top hm, abs_of_pos hm]
  | coe t => rw [DL1_clamp_coe hm]; exact DL1_abs_trunc_le hm t

theorem DL1_measurable_clamp {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {U : (Fin n → ℝ) → EReal} (hU : Measurable U) (m : ℝ) :
    Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) =>
      (max ((-m : ℝ) : EReal) (min (m : EReal) (U (x : Fin n → ℝ)))).toReal) :=
  (measurable_const.max (measurable_const.min (hU.comp measurable_subtype_coe))).ereal_toReal

/-- Bounded convergence for a finite signed measure. -/
theorem DL1_tendsto_vint {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X)
    {F : ℕ → X → ℝ} {f : X → ℝ} (hF : ∀ j, Measurable (F j)) {C : ℝ}
    (hC : ∀ j x, |F j x| ≤ C) (hlim : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => ∫ᵛ x, F j x ∂<•ν) atTop (𝓝 (∫ᵛ x, f x ∂<•ν)) := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  exact VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun j => (hF j).aestronglyMeasurable)
    ⟨C, Eventually.of_forall fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC j x⟩ (Eventually.of_forall hlim)

/-- The heights `ε_j = c / (j + 2)` lie in `(0, c / 2]` and tend to `0`. -/
theorem DL1_eps {c : ℝ} (hc : 0 < c) :
    (∀ j : ℕ, 0 < c / ((j : ℝ) + 2)) ∧ (∀ j : ℕ, c / ((j : ℝ) + 2) < c) ∧
      Tendsto (fun j : ℕ => c / ((j : ℝ) + 2)) atTop (𝓝 0) := by
  refine ⟨fun j => div_pos hc (by positivity), fun j => ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The ramp identity at height `k`: for a Lipschitz `h` constant off `(-k, k)` and a smooth test
`ψ`, the level datum and the product identity give
`∫ h(T_k U) ψ dα = ∫ h(T_k U) ψ dμd + h(k) ∫ ψ dμp - h(-k) ∫ ψ dμm - ∫_{|u| ≥ k} h(u) a(x,G)·Dψ`. -/
theorem DL1_ramp_identity {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h) (hhM : ∀ t : ℝ, k ≤ t → h t = h k)
    (hhm : ∀ t : ℝ, t ≤ -k → h t = h (-k)) {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∫ᵛ x, h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) *
        ψ x ∂<•α =
      (∫ᵛ x, h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) *
        ψ x ∂<•μd) +
        h k * (∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
        h (-k) * (∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) -
        ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ |u x|}.indicator
          (fun x => h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := by
  obtain ⟨-, hIS, hEα⟩ := DL1_ramp_action hP.1 α hαd hαw hk le_rfl hh hψ hψc hψs
  obtain ⟨v, -, hvv, hvg, -⟩ := hP.1.2.2.2.2 k hk
  obtain ⟨w, hw0, -, hwv, -⟩ := DL1_test hΩ hk v hvv hvg hh hψ hψc hψs
  obtain ⟨Cψ, hψC, hDψC⟩ := DL1_bounds hψ hψc
  obtain ⟨hA, hB, -, hE⟩ := DL1_prod_apply hP hk hh hhM hhm hψ hψC hDψC
    ⟨w, hw0, hwv.mono fun x hx => by
      rw [hx]
      beta_reduce
      rw [comp_trunc_eq_of_constOutside hk hhM hhm]⟩
  have hpt : ∀ x, {x | k ≤ |u x|}.indicator
      (fun x => h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x =
      (deriv h (u x) * ψ x * dot (a x (G x)) (G x) +
        h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      {x | |u x| < k}.indicator (fun x => deriv h (u x) * ψ x * dot (a x (G x)) (G x) +
        h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := by
    intro x
    by_cases hx : |u x| < k
    · rw [Set.indicator_of_notMem (show x ∉ {x | k ≤ |u x|} from not_le.2 hx),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx), sub_self]
    · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |u x|} from not_lt.1 hx),
        Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
        deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hx)]
      ring
  have e1 : (∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ |u x|}.indicator
      (fun x => h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) =
      ((∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * ψ x * dot (a x (G x)) (G x)) +
        ∫ x in (Ω : Set (Fin n → ℝ)),
          h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
        (fun x => deriv h (u x) * ψ x * dot (a x (G x)) (G x) +
          h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := by
    have hAB : Integrable (fun x => deriv h (u x) * ψ x * dot (a x (G x)) (G x) +
        h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hA.add hB
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hAB hIS, integral_add hA hB]
  rw [hEα]
  linarith

/-! ### The side and outer ramps, and pointwise limits of the ramps of `T_m U` -/

/-- The upper ramp: `0` below `k - ε`, `1` above `k`. -/
@[expose] noncomputable def DL1_up (k ε t : ℝ) : ℝ := DL1_cut (k - ε) k t

/-- The lower ramp: `1` below `-k`, `0` above `-(k - ε)`. -/
@[expose] noncomputable def DL1_down (k ε t : ℝ) : ℝ := DL1_cut (k - ε) k (-t)

/-- The outer ramp: `0` on `[-k, k]`, `1` off `(-(k + ε), k + ε)`. -/
@[expose] noncomputable def DL1_outer (k ε t : ℝ) : ℝ :=
  DL1_cut k (k + ε) t + DL1_cut k (k + ε) (-t)

/-- A truncation of a value of modulus at least the height has modulus the height. -/
theorem DL1_abs_trunc_of_le {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : m ≤ |t|) :
    m ≤ |trunc m hm t| := by
  unfold trunc
  rcases le_abs'.1 ht with h | h
  · rw [min_eq_left (by linarith : t ≤ m), max_eq_left h, abs_neg, abs_of_pos hm]
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_pos hm]

/-- The inner ramps of `T_k e` tend to the indicator of `-k < e < k`. -/
theorem DL1_lim_inner {k : ℝ} (hk : 0 < k) (e : EReal) (c : ℝ) :
    Tendsto (fun j : ℕ => DL1_inner k (k / ((j : ℝ) + 2))
        ((max ((-k : ℝ) : EReal) (min (k : EReal) e)).toReal) * c) atTop
      (𝓝 (if ((-k : ℝ) : EReal) < e ∧ e < (k : EReal) then c else 0)) := by
  obtain ⟨hε0, hεk, hεlim⟩ := DL1_eps hk
  induction e using EReal.rec with
  | bot =>
    have hc : ¬ (((-k : ℝ) : EReal) < ⊥ ∧ ⊥ < (k : EReal)) := fun h => not_lt_bot h.1
    simp only [eq_false hc, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [ereal_clamp_bot_toReal, DL1_inner_of_ge (hε0 j) (hεk j) (by rw [abs_neg, abs_of_pos hk]),
      zero_mul]
  | top =>
    have hc : ¬ (((-k : ℝ) : EReal) < ⊤ ∧ ⊤ < (k : EReal)) := fun h => not_top_lt h.2
    simp only [eq_false hc, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [DL1_clamp_top hk, DL1_inner_of_ge (hε0 j) (hεk j) (by rw [abs_of_pos hk]), zero_mul]
  | coe t =>
    rw [DL1_clamp_coe hk]
    by_cases ht : |t| < k
    · obtain ⟨h1, h2⟩ := abs_lt.1 ht
      have hc : ((-k : ℝ) : EReal) < (t : EReal) ∧ (t : EReal) < (k : EReal) :=
        ⟨EReal.coe_lt_coe_iff.2 h1, EReal.coe_lt_coe_iff.2 h2⟩
      simp only [hc, and_self, ↓reduceIte]
      rw [DL1_trunc_of_abs_lt hk ht]
      have hev : ∀ᶠ j : ℕ in atTop, k / ((j : ℝ) + 2) < k - |t| :=
        hεlim.eventually (gt_mem_nhds (by linarith))
      refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
      rw [DL1_inner_of_le (hε0 j) (by linarith), one_mul]
    · have hc : ¬ (((-k : ℝ) : EReal) < (t : EReal) ∧ (t : EReal) < (k : EReal)) := fun h =>
        ht (abs_lt.2 ⟨EReal.coe_lt_coe_iff.1 h.1, EReal.coe_lt_coe_iff.1 h.2⟩)
      simp only [eq_false hc, ↓reduceIte]
      refine DL1_tendsto_of_eq fun j => ?_
      rw [DL1_inner_of_ge (hε0 j) (hεk j) (DL1_abs_trunc_of_le hk (not_lt.1 ht)), zero_mul]

/-- The upper ramps of `T_k e` tend to the indicator of `k ≤ e`. -/
theorem DL1_lim_up {k : ℝ} (hk : 0 < k) (e : EReal) (c : ℝ) :
    Tendsto (fun j : ℕ => DL1_up k (k / ((j : ℝ) + 2))
        ((max ((-k : ℝ) : EReal) (min (k : EReal) e)).toReal) * c) atTop
      (𝓝 (if (k : EReal) ≤ e then c else 0)) := by
  obtain ⟨hε0, hεk, hεlim⟩ := DL1_eps hk
  induction e using EReal.rec with
  | bot =>
    have hc : ¬ ((k : EReal) ≤ ⊥) := not_le.2 (EReal.bot_lt_coe k)
    simp only [eq_false hc, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [ereal_clamp_bot_toReal, DL1_up, DL1_cut_of_le (by linarith [hε0 j]) (by linarith [hεk j]),
      zero_mul]
  | top =>
    simp only [le_top, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [DL1_clamp_top hk, DL1_up, DL1_cut_of_ge (by linarith [hε0 j]) le_rfl, one_mul]
  | coe t =>
    rw [DL1_clamp_coe hk]
    by_cases ht : k ≤ t
    · simp only [EReal.coe_le_coe_iff.2 ht, ↓reduceIte]
      refine DL1_tendsto_of_eq fun j => ?_
      have e1 : trunc k hk t = k := by
        unfold trunc
        rw [min_eq_right ht, max_eq_right (by linarith)]
      rw [e1, DL1_up, DL1_cut_of_ge (by linarith [hε0 j]) le_rfl, one_mul]
    · have hc := fun h => ht (EReal.coe_le_coe_iff.1 h)
      simp only [eq_false hc, ↓reduceIte]
      have hlt : trunc k hk t < k := by
        unfold trunc
        rw [min_eq_left (by linarith)]
        exact max_lt (by linarith) (by linarith)
      have hev : ∀ᶠ j : ℕ in atTop, k / ((j : ℝ) + 2) < k - trunc k hk t :=
        hεlim.eventually (gt_mem_nhds (by linarith))
      refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
      rw [DL1_up, DL1_cut_of_le (by linarith [hε0 j]) (by linarith), zero_mul]

/-- The lower ramps of `T_k e` tend to the indicator of `e ≤ -k`. -/
theorem DL1_lim_down {k : ℝ} (hk : 0 < k) (e : EReal) (c : ℝ) :
    Tendsto (fun j : ℕ => DL1_down k (k / ((j : ℝ) + 2))
        ((max ((-k : ℝ) : EReal) (min (k : EReal) e)).toReal) * c) atTop
      (𝓝 (if e ≤ ((-k : ℝ) : EReal) then c else 0)) := by
  obtain ⟨hε0, hεk, hεlim⟩ := DL1_eps hk
  induction e using EReal.rec with
  | bot =>
    simp only [bot_le, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [ereal_clamp_bot_toReal, DL1_down, neg_neg, DL1_cut_of_ge (by linarith [hε0 j]) le_rfl,
        one_mul]
  | top =>
    have hc : ¬ ((⊤ : EReal) ≤ ((-k : ℝ) : EReal)) := not_le.2 (EReal.coe_lt_top _)
    simp only [eq_false hc, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [DL1_clamp_top hk, DL1_down, DL1_cut_of_le (by linarith [hε0 j]) (by linarith [hεk j]),
      zero_mul]
  | coe t =>
    rw [DL1_clamp_coe hk]
    by_cases ht : t ≤ -k
    · simp only [EReal.coe_le_coe_iff.2 ht, ↓reduceIte]
      refine DL1_tendsto_of_eq fun j => ?_
      have e1 : trunc k hk t = -k := by
        unfold trunc
        rw [min_eq_left (by linarith), max_eq_left ht]
      rw [e1, DL1_down, neg_neg, DL1_cut_of_ge (by linarith [hε0 j]) le_rfl, one_mul]
    · have hc := fun h => ht (EReal.coe_le_coe_iff.1 h)
      simp only [eq_false hc, ↓reduceIte]
      have hgt : -k < trunc k hk t := by
        unfold trunc
        exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      have hev : ∀ᶠ j : ℕ in atTop, k / ((j : ℝ) + 2) < k + trunc k hk t :=
        hεlim.eventually (gt_mem_nhds (by linarith))
      refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
      rw [DL1_down, DL1_cut_of_le (by linarith [hε0 j]) (by linarith), zero_mul]

/-- The outer ramps of `T_{k+1} e`, `ε_j = 1/(j+2)`, tend to the indicator of `k < |e|`. -/
theorem DL1_lim_outer {k : ℝ} (hk : 0 < k) (e : EReal) (c : ℝ) :
    Tendsto (fun j : ℕ => DL1_outer k (1 / ((j : ℝ) + 2))
        ((max ((-(k + 1) : ℝ) : EReal) (min ((k + 1 : ℝ) : EReal) e)).toReal) * c) atTop
      (𝓝 (if (k : EReal) < e ∨ e < ((-k : ℝ) : EReal) then c else 0)) := by
  obtain ⟨hε0, hεk, hεlim⟩ := DL1_eps one_pos
  have hk1 : 0 < k + 1 := by linarith
  induction e using EReal.rec with
  | bot =>
    simp only [EReal.bot_lt_coe, or_true, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [ereal_clamp_bot_toReal, DL1_outer, neg_neg,
      DL1_cut_of_le (by linarith [hε0 j]) (by linarith : -(k + 1) ≤ k),
      DL1_cut_of_ge (by linarith [hε0 j]) (by linarith [hεk j]), zero_add, one_mul]
  | top =>
    simp only [EReal.coe_lt_top, true_or, ↓reduceIte]
    refine DL1_tendsto_of_eq fun j => ?_
    rw [DL1_clamp_top hk1, DL1_outer, DL1_cut_of_ge (by linarith [hε0 j]) (by linarith [hεk j]),
      DL1_cut_of_le (by linarith [hε0 j]) (by linarith : -(k + 1) ≤ k), add_zero, one_mul]
  | coe t =>
    rw [DL1_clamp_coe hk1]
    by_cases h1 : k < t
    · simp only [EReal.coe_lt_coe_iff.2 h1, true_or, ↓reduceIte]
      have hτ : k < trunc (k + 1) hk1 t := by
        unfold trunc
        exact lt_max_of_lt_right (lt_min h1 (by linarith))
      have hτ' : trunc (k + 1) hk1 t ≤ k + 1 := (abs_le.1 (DL1_abs_trunc_le hk1 t)).2
      have hev : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 2) < trunc (k + 1) hk1 t - k :=
        hεlim.eventually (gt_mem_nhds (by linarith))
      refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
      rw [DL1_outer, DL1_cut_of_ge (by linarith [hε0 j]) (by linarith),
        DL1_cut_of_le (by linarith [hε0 j]) (by linarith), add_zero, one_mul]
    · by_cases h2 : t < -k
      · simp only [EReal.coe_lt_coe_iff.2 h2, or_true, ↓reduceIte]
        have hτ : trunc (k + 1) hk1 t < -k := by
          unfold trunc
          rw [min_eq_left (by linarith)]
          exact max_lt (by linarith) h2
        have hev : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 2) < -trunc (k + 1) hk1 t - k :=
          hεlim.eventually (gt_mem_nhds (by linarith))
        refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
        rw [DL1_outer, DL1_cut_of_le (by linarith [hε0 j]) (by linarith),
          DL1_cut_of_ge (by linarith [hε0 j]) (by linarith), zero_add, one_mul]
      · have hc : ¬ ((k : EReal) < (t : EReal) ∨ (t : EReal) < ((-k : ℝ) : EReal)) := fun h =>
          h.elim (fun h' => h1 (EReal.coe_lt_coe_iff.1 h')) (fun h' => h2
              (EReal.coe_lt_coe_iff.1 h'))
        simp only [eq_false hc, ↓reduceIte]
        have ht : |t| < k + 1 := abs_lt.2 ⟨by linarith [not_lt.1 h2], by linarith [not_lt.1 h1]⟩
        refine DL1_tendsto_of_eq fun j => ?_
        rw [DL1_trunc_of_abs_lt hk1 ht, DL1_outer,
          DL1_cut_of_le (by linarith [hε0 j]) (not_lt.1 h1),
          DL1_cut_of_le (by linarith [hε0 j]) (by linarith [not_lt.1 h2]), add_zero, zero_mul]

/-- On `{-k < U < k}` the level datum is the diffuse part: `∫_{-k<U<k} ψ dα = ∫_{-k<U<k} ψ dμd`
for every smooth test (ramp identity with the inner ramps, then `ε → 0`). -/
theorem DL1_inner_restrict {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
        U (x : Fin n → ℝ) < (k : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•α =
      ∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
        U (x : Fin n → ℝ) < (k : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd := by
  obtain ⟨hε0, hεk, -⟩ := DL1_eps hk
  have hU : Measurable U := hP.1.2.2.1
  obtain ⟨Cψ, hψC, -⟩ := DL1_bounds hψ hψc
  have hstep : ∀ j : ℕ,
      ∫ᵛ x, DL1_inner k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α =
      ∫ᵛ x, DL1_inner k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•μd := by
    intro j
    obtain ⟨K, hK⟩ := DL1_lipschitz_inner (k := k) (hε0 j)
    have hik : DL1_inner k (k / ((j : ℝ) + 2)) k = 0 :=
      DL1_inner_of_ge (hε0 j) (hεk j) (by rw [abs_of_pos hk])
    have hik' : DL1_inner k (k / ((j : ℝ) + 2)) (-k) = 0 :=
      DL1_inner_of_ge (hε0 j) (hεk j) (by rw [abs_neg, abs_of_pos hk])
    have hiM : ∀ t : ℝ, k ≤ t → DL1_inner k (k / ((j : ℝ) + 2)) t =
        DL1_inner k (k / ((j : ℝ) + 2)) k := fun t ht => by
      rw [hik, DL1_inner_of_ge (hε0 j) (hεk j) (by rw [abs_of_pos (by linarith)]; exact ht)]
    have him : ∀ t : ℝ, t ≤ -k → DL1_inner k (k / ((j : ℝ) + 2)) t =
        DL1_inner k (k / ((j : ℝ) + 2)) (-k) := fun t ht => by
      rw [hik', DL1_inner_of_ge (hε0 j) (hεk j) (by rw [abs_of_neg (by linarith)]; linarith)]
    have h := DL1_ramp_identity hP hk α hαd hαw hK hiM him hψ hψc hψs
    have hT0 : (∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ |u x|}.indicator
        (fun x => DL1_inner k (k / ((j : ℝ) + 2)) (u x) *
          dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : k ≤ |u x|
      · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |u x|} from hx),
          DL1_inner_of_ge (hε0 j) (hεk j) hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem (show x ∉ {x | k ≤ |u x|} from hx)]
        rfl
    rw [h, hik, hik', hT0]
    ring
  have hF : ∀ ν' : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      Tendsto (fun j : ℕ => ∫ᵛ x, DL1_inner k (k / ((j : ℝ) + 2))
        ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•ν')
        atTop (𝓝 (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) <
          U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)}.indicator
            (fun x => ψ (x : Fin n → ℝ)) x ∂<•ν')) := by
    intro ν'
    refine DL1_tendsto_vint ν' (fun j => ?_) (C := Cψ) (fun j x => ?_) (fun x => ?_)
    · obtain ⟨K, hK⟩ := DL1_lipschitz_inner (k := k) (hε0 j)
      exact (hK.continuous.measurable.comp (DL1_measurable_clamp hU k)).mul
        (hψ.continuous.measurable.comp measurable_subtype_coe)
    · rw [abs_mul, abs_of_nonneg (DL1_inner_nonneg (hε0 j) (hεk j) _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (DL1_inner_le_one _)).trans (hψC x)
    · have := DL1_lim_inner hk (U (x : Fin n → ℝ)) (ψ x)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      exact this
  exact tendsto_nhds_unique ((hF α).congr hstep) (hF μd)

theorem DL1_lipschitz_outer {k ε : ℝ} (hε : 0 < ε) :
    ∃ K : NNReal, LipschitzWith K (DL1_outer k ε) := by
  have hc := DL1_lipschitz_cut (a := k) (b := k + ε) (by linarith)
  have hn : LipschitzWith 1 (fun t : ℝ => -t) := LipschitzWith.id.neg
  exact ⟨_, hc.add (hc.comp hn)⟩

/-- The outer ramp and its derivative vanish on `(-k, k)`. -/
theorem DL1_outer_of_lt {k ε t : ℝ} (hε : 0 < ε) (ht : |t| < k) :
    DL1_outer k ε t = 0 ∧ deriv (DL1_outer k ε) t = 0 := by
  have hab : k < k + ε := by linarith
  have hev : DL1_outer k ε =ᶠ[𝓝 t] fun _ => 0 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    rw [DL1_outer, DL1_cut_of_le hab hs.2.le, DL1_cut_of_le hab (by linarith [hs.1]), add_zero]
  exact ⟨hev.eq_of_nhds, ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv⟩

/-- Off `[-k, k]` the level datum vanishes: `∫_{|U| > k} ψ dα = 0` for every smooth test (ramp
action at height `k + 1` with the outer ramps, which vanish with their derivative where
`|u| < k`, then `ε → 0`). -/
theorem DL1_outer_vanish {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : TruncationRep hn Ω hΩ p hp u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ) ∨
        U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•α =
      0 := by
  obtain ⟨hε0, hεk, -⟩ := DL1_eps one_pos
  have hU : Measurable U := hT.2.2.1
  obtain ⟨Cψ, hψC, -⟩ := DL1_bounds hψ hψc
  have hk1 : 0 < k + 1 := by linarith
  have hstep : ∀ j : ℕ, ∫ᵛ x, DL1_outer k (1 / ((j : ℝ) + 2))
      ((max ((-(k + 1) : ℝ) : EReal) (min ((k + 1 : ℝ) : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α = 0 := by
    intro j
    obtain ⟨K, hK⟩ := DL1_lipschitz_outer (k := k) (hε0 j)
    obtain ⟨-, -, h⟩ := DL1_ramp_action hT α hαd hαw hk1 (by linarith) hK hψ hψc hψs
    rw [h]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : |u x| < k
    · obtain ⟨e1, e2⟩ := DL1_outer_of_lt (hε0 j) hx
      rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx), e1, e2]
      simp
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx)]
      rfl
  have hF : Tendsto (fun j : ℕ => ∫ᵛ x, DL1_outer k (1 / ((j : ℝ) + 2))
      ((max ((-(k + 1) : ℝ) : EReal) (min ((k + 1 : ℝ) : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α) atTop
      (𝓝 (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ) ∨
        U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x
          ∂<•α)) := by
    refine DL1_tendsto_vint α (fun j => ?_) (C := 2 * Cψ) (fun j x => ?_) (fun x => ?_)
    · obtain ⟨K, hK⟩ := DL1_lipschitz_outer (k := k) (hε0 j)
      exact (hK.continuous.measurable.comp (DL1_measurable_clamp hU (k + 1))).mul
        (hψ.continuous.measurable.comp measurable_subtype_coe)
    · rw [abs_mul]
      have h1 : |DL1_outer k (1 / ((j : ℝ) + 2)) ((max ((-(k + 1) : ℝ) : EReal)
          (min ((k + 1 : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal)| ≤ 2 := by
        unfold DL1_outer
        rw [abs_of_nonneg (add_nonneg (DL1_cut_nonneg _ _ _) (DL1_cut_nonneg _ _ _))]
        linarith [DL1_cut_le_one k (k + 1 / ((j : ℝ) + 2)) ((max ((-(k + 1) : ℝ) : EReal)
          (min ((k + 1 : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal),
          DL1_cut_le_one k (k + 1 / ((j : ℝ) + 2)) (-(max ((-(k + 1) : ℝ) : EReal)
          (min ((k + 1 : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal)]
      exact mul_le_mul h1 (hψC x) (abs_nonneg _) zero_le_two
    · have := DL1_lim_outer hk (U (x : Fin n → ℝ)) (ψ x)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      exact this
  exact tendsto_nhds_unique hF ((tendsto_const_nhds (x := (0 : ℝ))).congr fun j => (hstep j).symm)

end PLaplace.DMOP
