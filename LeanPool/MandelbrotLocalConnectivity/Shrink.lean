/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.MandelbrotLocalConnectivity.Cylinder
public import LeanPool.MandelbrotLocalConnectivity.Tuning

/-! # Copies shrink: from size estimates to local connectivity

Concrete notions of conformal radius and main component, a proof that conformal radii of disjoint
components tend to `0`, and a proof that the two size estimates (`SizeClaims`, the NEW mathematics
of the
papers) make the copies around an infinitely renormalizable parameter shrink to it. -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Complex
open scoped ENNReal Real

namespace MLC

/-! ## Conformal radius and area -/

/-- `ψ` maps the unit disk conformally onto `H`, taking `0` to `a`; `‖deriv ψ 0‖` is the conformal
radius of `H` at `a`. -/
structure Unif (ψ : ℂ → ℂ) (H : Set ℂ) (a : ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 1)
  inj : InjOn ψ (ball 0 1)
  image : ψ '' ball 0 1 = H
  zero : ψ 0 = a

/-- `|φ(0)|²` is at most the mean of `|φ|²` on circles, so `π |φ(0)|² ≤ ∫ |φ|²` over the unit
disk. -/
lemma pi_mul_sq_le_lintegral {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) :
    ENNReal.ofReal (π * ‖φ 0‖ ^ 2) ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖φ z‖ ^ 2) := by
  have hcirc : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * π * ‖φ 0‖ ^ 2) ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (‖φ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) := by
    intro r hr
    have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
      rw [abs_of_pos hr.1]; exact closedBall_subset_ball hr.2
    have hd : DiffContOnCl ℂ (fun z => φ z ^ 2) (ball 0 |r|) :=
      ((hφ.pow 2).mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    have hav := hd.circleAverage
    have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ =>
      hsub (by simp [circleMap, abs_of_pos hr.1])
    have hcont : Continuous fun θ : ℝ => φ (circleMap 0 r θ) :=
      hφ.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
    have hper : Function.Periodic (fun θ : ℝ => ‖φ (circleMap 0 r θ)‖ ^ 2) (2 * π) := fun θ => by
      simp only [periodic_circleMap 0 r θ]
    have h1 : 2 * π * ‖φ 0‖ ^ 2 ≤ ∫ θ in (-π)..π, ‖φ (circleMap 0 r θ)‖ ^ 2 := by
      have e : ∫ θ in (-π)..π, ‖φ (circleMap 0 r θ)‖ ^ 2
          = ∫ θ in (0 : ℝ)..2 * π, ‖φ (circleMap 0 r θ)‖ ^ 2 := by
        have := hper.intervalIntegral_add_eq (-π) 0
        rw [zero_add] at this
        rw [← this]; congr 1; ring
      rw [e]
      have h2 : ‖∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 r θ) ^ 2‖
          ≤ ∫ θ in (0 : ℝ)..2 * π, ‖φ (circleMap 0 r θ)‖ ^ 2 := by
        refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
        simp only [norm_pow]
      refine le_trans (le_of_eq ?_) h2
      rw [Real.circleAverage_def] at hav
      have h3 : ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 r θ) ^ 2 = (2 * π : ℝ) • φ 0 ^ 2 := by
        rw [← hav, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
      rw [h3, norm_smul, norm_pow, Real.norm_of_nonneg Real.two_pi_pos.le]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    have hint : Integrable (fun θ : ℝ => ‖φ (circleMap 0 r θ)‖ ^ 2)
        (volume.restrict (Ioc (-π) π)) := (hcont.norm.pow 2).integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-π) π)] fun θ : ℝ => ‖φ (circleMap 0 r θ)‖ ^ 2 :=
      Eventually.of_forall fun θ => sq_nonneg _
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ofReal_integral_eq_lintegral_ofReal hint hnn, ← restrict_Ioo_eq_restrict_Ioc]
    refine lintegral_congr fun θ => ?_
    have e2 : circleMap 0 r θ = r * (Real.cos θ + Real.sin θ * I) := by
      simp [circleMap, Complex.exp_mul_I]
    rw [e2]
  -- polar coordinates
  have hpol := Complex.lintegral_comp_polarCoord_symm
    ((ball (0 : ℂ) 1).indicator fun z => ENNReal.ofReal (‖φ z‖ ^ 2))
  rw [lintegral_indicator measurableSet_ball] at hpol
  rw [← hpol]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hpt : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p
      = p.1 * (Real.cos p.2 + Real.sin p.2 * I) := fun p => Complex.polarCoord_symm_apply p
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (ball (0 : ℂ) 1).indicator (fun z => ENNReal.ofReal (‖φ z‖ ^ 2)) (Complex.polarCoord.symm p))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
        ENNReal.ofReal (‖φ (p.1 * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => φ (p.1 * (Real.cos p.2 + Real.sin p.2 * I)))
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := by
        refine hφ.continuousOn.comp (by fun_prop) fun p hp => ?_
        rw [← hpt, mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal
          (p.1 * ‖φ (p.1 * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2))
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) :=
        ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_fst.mul (h1.norm.pow 2))
      exact h2.congr fun p hp => (ENNReal.ofReal_mul hp.1.1.le).symm
    refine (hc.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [hpt, indicator_of_mem, smul_eq_mul]
    rw [← hpt, mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
    exact hp.1.2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas]
  calc ENNReal.ofReal (π * ‖φ 0‖ ^ 2)
      = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ENNReal.ofReal (2 * π * ‖φ 0‖ ^ 2) := by
        rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal,
          ← ENNReal.ofReal_mul]
        · congr 1
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_id]
          ring
        · exact setIntegral_nonneg measurableSet_Ioo fun r hr => hr.1.le
        · exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
            Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      calc _ ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal (‖φ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) := by
              gcongr; exact hcirc r hr
        _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
            ENNReal.ofReal (‖φ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) :=
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = _ := by
          refine lintegral_congr fun θ => ?_
          rw [hpt, indicator_of_mem, smul_eq_mul]
          rw [← hpt (r, θ), mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          exact hr.2

/-- A domain of conformal radius `s` has area at least `π s²`. -/
theorem Unif.area {ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) :
    ENNReal.ofReal (π * ‖deriv ψ 0‖ ^ 2) ≤ volume H := by
  rw [← h.image, Cyl.volume_image isOpen_ball h.diff h.inj]
  exact pi_mul_sq_le_lintegral (h.diff.deriv isOpen_ball)

lemma Unif.measurable {ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) : MeasurableSet H := by
  rw [← h.image]
  exact measurableSet_ball.image_of_continuousOn_injOn h.diff.continuousOn h.inj

/-- Conformal radii of disjoint domains in a set of finite area tend to `0`. -/
theorem tendsto_confRadius {ψ : ℕ → ℂ → ℂ} {H : ℕ → Set ℂ} {a : ℕ → ℂ} {S : Set ℂ}
    (h : ∀ n, Unif (ψ n) (H n) (a n)) (hd : Pairwise (Function.onFun Disjoint H))
    (hS : ∀ n, H n ⊆ S) (hfin : volume S ≠ ∞) :
    Tendsto (fun n => ‖deriv (ψ n) 0‖) atTop (𝓝 0) := by
  have h1 : ∑' n, ENNReal.ofReal (π * ‖deriv (ψ n) 0‖ ^ 2) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    calc _ ≤ ∑' n, volume (H n) := tsum_le_tsum fun n => (h n).area
      _ = volume (⋃ n, H n) := (measure_iUnion hd fun n => (h n).measurable).symm
      _ ≤ _ := measure_mono (iUnion_subset hS)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1)
  have h3 : Tendsto (fun n => π * ‖deriv (ψ n) 0‖ ^ 2) atTop (𝓝 0) := by
    refine h2.congr fun n => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have h4 := (h3.const_mul π⁻¹).sqrt
  simpa [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, Real.sqrt_sq] using h4

/-! ## Main components of copies -/

/-- The main cardioid: `f_c` has an attracting fixed point. -/
def Card : Set ℂ := {c | ∃ z, f c z = z ∧ ‖deriv (f c) z‖ < 1}

lemma zero_mem_M : (0 : ℂ) ∈ M := by
  rw [mem_M_iff]
  intro n
  have : (f 0)^[n] 0 = 0 := Function.iterate_fixed (by simp [f]) n
  simp [this]

namespace TuningData
variable (T : TuningData)

/-- The main component of the copy with word `w`. -/
def main (w : List T.P) : Set ℂ := Subtype.val '' (T.comp w '' (Subtype.val ⁻¹' Card))

/-- Its center. -/
def center (w : List T.P) : ℂ := T.comp w ⟨0, zero_mem_M⟩

/-- The root of the copy with word `w`. -/
noncomputable def root (w : List T.P) : ℂ := T.comp w ⟨1 / 4, quarter_mem_M⟩

lemma main_subset_M (w : List T.P) : T.main w ⊆ M := by
  rintro _ ⟨x, -, rfl⟩; exact x.property

end TuningData

/-- Classical facts on tuning, beyond those in `TuningData` (Douady-Hubbard, Haïssinsky, Milnor). -/
structure TuningFacts (T : TuningData) : Prop where
  /-- a small copy does not meet the main cardioid -/
  card_disj : ∀ i x, ((T.τ i x : M) : ℂ) ∉ Card
  /-- the multiplier map is a conformal isomorphism of each hyperbolic component onto the disk -/
  unif : ∀ w, ∃ ψ, Unif ψ (T.main w) (T.center w)

/-- The main components of the levels of a sequence are pairwise disjoint. -/
lemma main_disjoint {T : TuningData} (F : TuningFacts T) (l : ℕ → T.P) :
    Pairwise (Function.onFun Disjoint fun n => T.main (T.pre l n)) := by
  have key : ∀ m n, m < n → Disjoint (T.main (T.pre l m)) (T.main (T.pre l n)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, -, rfl⟩, hy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    rw [add_assoc, T.pre_add, T.comp_append] at hy
    have h1 := T.comp_injective _ (Subtype.val_injective hy)
    have h2 : T.pre (fun j => l (m + j)) (k + 1)
        = l m :: T.pre (fun j => l (m + (1 + j))) k := by
      rw [add_comm k 1, T.pre_add]; simp [TuningData.pre]
    rw [h2] at h1
    refine F.card_disj (l m) (T.comp (T.pre (fun j => l (m + (1 + j))) k) y) ?_
    change ((T.comp (l m :: _) y : M) : ℂ) ∈ Card
    rw [h1]; exact hx
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  exacts [key m n h, (key n m h).symm]

lemma volume_M_ne_top : volume M ≠ ∞ := isCompact_M.measure_lt_top.ne

/-- The conformal radii of the levels tend to `0`. -/
theorem tendsto_level_radius {T : TuningData} (F : TuningFacts T) (l : ℕ → T.P) {ψ : ℕ → ℂ → ℂ}
    (hψ : ∀ n, Unif (ψ n) (T.main (T.pre l n)) (T.center (T.pre l n))) :
    Tendsto (fun n => ‖deriv (ψ n) 0‖) atTop (𝓝 0) :=
  tendsto_confRadius hψ (main_disjoint F l) (fun _ => T.main_subset_M _) volume_M_ne_top

/-! ## The new claims, as size estimates -/

/--
The NEW mathematics of the papers that MLC needs, as statements about sizes. NOT accepted
literature; to be proved. -/
structure SizeClaims (T : TuningData) (rot : T.P → ℝ) : Prop where
  /-- [Jas26a, Thm 1.1]: a primitive copy lies in a disk of radius `C s_H` about its center
  -/
  primitive :
    ∃ C : ℝ,
      ∀ w i,
        ¬T.satellite i →
          ∀ ψ,
            Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
              ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖
  /--
  [Jas26b, Thms 1.2, 1.3]: in a satellite nest from `M`, the copy at a large record `p` is small
    compared with the main component `H` of the copy before it. `rot i` is the rotation number `tⱼ`
  -/
  record :
    ∃ θ C : ℝ,
      ∃ p₀ : ℕ,
        0 < θ ∧
          θ < 1 ∧
            ∀ l : ℕ → T.P,
              (∀ n, T.satellite (l n)) →
                ∀ n,
                  1 ≤ n →
                    p₀ ≤ T.period (l n) →
                      (∀ k < n, T.period (l k) < T.period (l n)) →
                        ∀ ψ,
                          Unif ψ (T.main (T.pre l n)) (T.center (T.pre l n)) →
                            ((T.period (l (n - 1)) < (T.period (l n) : ℝ) ^ θ ∨
                                  (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|) →
                                ∀ x ∈ T.copy (T.pre l (n + 1)),
                                  ‖(x : ℂ) - T.root (T.pre l (n + 1))‖ ≤
                                    (T.period (l n) : ℝ) ^ (-(1 / 5) : ℝ) * ‖deriv ψ 0‖) ∧
                              (((T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) ∧
                                  |rot (l n)| ≤ (T.period (l n) : ℝ) ^ (-θ)) →
                                ∀ x ∈ T.copy (T.pre l (n + 1)),
                                  ∀ y ∈ T.copy (T.pre l (n + 1)),
                                    ‖(x : ℂ) - y‖ ≤
                                      C * ‖deriv ψ 0‖ / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊)

variable {T : TuningData} {rot : T.P → ℝ}

/-- Copies in a nest with arbitrarily small diameters have at most one common point. -/
lemma unique_of_small {l : ℕ → T.P}
    (h : ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε)
    {c c' : M} (hc : T.Itin c l) (hc' : T.Itin c' l) : c' = c := by
  refine Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)))
  obtain ⟨n, hn⟩ := h ε hε
  rw [zero_add]; exact hn _ (hc' n) _ (hc n)

/-- Case 2: with infinitely many primitive levels the levels shrink. -/
theorem shrink_primitive (F : TuningFacts T) (S : SizeClaims T rot) {l : ℕ → T.P}
    (hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)) :
    ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε := by
  intro ε hε
  choose ψ hψ using fun n => F.unif (T.pre l n)
  obtain ⟨C, hC⟩ := S.primitive
  have ht : Tendsto (fun n => 2 * (C * ‖deriv (ψ (n + 1)) 0‖)) atTop (𝓝 0) := by
    simpa using (((tendsto_level_radius F l hψ).comp (tendsto_add_atTop_nat 1)).const_mul
        C).const_mul 2
  obtain ⟨n, hn, hsmall⟩ := (hp.and_eventually (ht.eventually (gt_mem_nhds hε))).exists
  have e : T.pre l (n + 1) = T.pre l n ++ [l n] := by rw [T.pre_add]; simp [TuningData.pre]
  have hψ' := hψ (n + 1)
  refine ⟨n + 1, fun x hx y hy => ?_⟩
  rw [e] at hψ' hx hy
  have h1 := hC _ _ hn _ hψ' x hx
  have h2 := hC _ _ hn _ hψ' y hy
  calc ‖(x : ℂ) - y‖ = ‖((x : ℂ) - T.center (T.pre l n ++ [l n]))
        - (y - T.center (T.pre l n ++ [l n]))‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ε := by linarith

/-- An unbounded sequence has arbitrarily late records. -/
lemma exists_record {q : ℕ → ℕ} (h : ∀ b, ∃ n, b < q n) (m p₀ : ℕ) :
    ∃ n, m ≤ n ∧ p₀ ≤ q n ∧ ∀ k < n, q k < q n := by
  classical
  set b := max p₀ ((Finset.range m).sup q)
  have hb := h b
  refine ⟨Nat.find hb, ?_, (le_max_left _ _).trans (Nat.find_spec hb).le, fun k hk =>
    (not_lt.1 (Nat.find_min hb hk)).trans_lt (Nat.find_spec hb)⟩
  by_contra hlt
  have h1 := Finset.le_sup (f := q) (Finset.mem_range.2 (not_le.1 hlt))
  exact absurd (Nat.find_spec hb) (not_lt.2 (h1.trans (le_max_right _ _)))

/-- Case 4 from `M`: with unbounded denominators the levels shrink. -/
theorem shrink_satellite (F : TuningFacts T) (S : SizeClaims T rot) {l : ℕ → T.P}
    (hs : ∀ n, T.satellite (l n)) (hu : ∀ b, ∃ n, b < T.period (l n)) :
    ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε := by
  intro ε hε
  choose ψ hψ using fun n => F.unif (T.pre l n)
  obtain ⟨θ, C, p₀, hθ, -, hrec⟩ := S.record
  have ht := tendsto_level_radius F l hψ
  have ht2 : Tendsto (fun n => (2 + |C|) * ‖deriv (ψ n) 0‖) atTop (𝓝 0) := by
    simpa using ht.const_mul (2 + |C|)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht2.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn, hp, hr⟩ := exists_record hu (max N 1) p₀
  have hsmall := hN n ((le_max_left _ _).trans hn)
  obtain ⟨ha, hb⟩ := hrec l hs n ((le_max_right _ _).trans hn) hp hr (ψ n) (hψ n)
  set s := ‖deriv (ψ n) 0‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hp1 : (1 : ℝ) ≤ T.period (l n) := by
    have := T.two_le_period (l n); exact_mod_cast (by omega : 1 ≤ T.period (l n))
  have hCs : 0 ≤ |C| * s := by positivity
  refine ⟨n + 1, fun x hx y hy => ?_⟩
  by_cases hcase : (T.period (l (n - 1)) : ℝ) < (T.period (l n) : ℝ) ^ θ ∨
      (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|
  · have hle : (T.period (l n) : ℝ) ^ (-(1 / 5) : ℝ) * s ≤ s :=
      mul_le_of_le_one_left hs0 (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num))
    have h1 := (ha hcase x hx).trans hle
    have h2 := (ha hcase y hy).trans hle
    calc ‖(x : ℂ) - y‖ = ‖((x : ℂ) - T.root (T.pre l (n + 1))) - (y - T.root (T.pre l (n + 1)))‖
        := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ε := by linarith
  · push Not at hcase
    refine (hb hcase x hx y hy).trans ?_
    have hfl : (1 : ℝ) ≤ ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by
      have : 1 ≤ ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ :=
        Nat.le_floor (by simpa using Real.one_le_rpow hp1 (by linarith))
      exact_mod_cast this
    calc C * s / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊
        ≤ |C| * s / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by gcongr; exact le_abs_self C
      _ ≤ |C| * s := div_le_self hCs hfl
      _ ≤ ε := by linarith

end MLC
