/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Moments.Variance

/-!
# Log-concave functions

A function `f : E → ℝ` on a real vector space is **log-concave** (`IsLogConcave f`) if `f ≥ 0` and
`f(a x + b y) ≥ f(x)^a f(y)^b` for `a, b ≥ 0`, `a + b = 1`; densities with jumps at the ends of
their support, such as uniform densities, are included.

* `e^{-V}` is log-concave for convex `V` (`IsLogConcave.exp_neg`); nonnegative constants, products,
  and compositions with affine maps of log-concave functions are log-concave
  (`IsLogConcave.const`, `IsLogConcave.mul`, `IsLogConcave.comp_affineMap`). Superlevel sets are
  convex (`IsLogConcave.convex_setOf_le`), so log-concave functions on `ℝ` are measurable
  (`IsLogConcave.measurable`).
* **Prékopa–Leindler** (`IsLogConcave.lintegral_rpow_mul_lintegral_rpow_le`): on a
  finite-dimensional space with an additive Haar measure, for measurable `f, g, h ≥ 0` (with values
  in `[0, ∞]`) and `t ∈ [0, 1]` with `h((1 - t) x + t y) ≥ f(x)^{1-t} g(y)^t`,
  `∫ h ≥ (∫ f)^{1-t} (∫ g)^t`.
* **Prékopa–Leindler in dimension one** (`IsLogConcave.integral_rpow_mul_integral_rpow_le`): the
  same for integrable log-concave `f, g : ℝ → ℝ` and an integrable `h ≥ 0`, with Bochner integrals.
* **Marginals** (`IsLogConcave.integral_snd`): for log-concave `F : E × ℝ → ℝ` with integrable
  slices, `y ↦ ∫ F(y, z) dz` is log-concave.
* **The peak bound** (`IsLogConcave.le_sqrt_two`): a log-concave probability density of variance
  one on `ℝ` is at most `√2` everywhere; so its law is at most `√2` times Lebesgue measure
  (`IsLogConcave.withDensity_le_sqrt_two_smul_volume`). On the way, a log-concave `p` on `ℝ` has
  `p(b + t + w) p(b) ≤ p(b + t) p(b + w)` for `t, w ≥ 0` (`IsLogConcave.apply_add_add_mul_le`).
* The density `f` of a probability measure `f μ` has `∫ f dμ = 1`
  (`MeasureTheory.lintegral_eq_one_of_eq_withDensity`).

**Proof sketch.** Brunn–Minkowski on `ℝ`: for nonempty compact `K, L`, `K + L` contains
`max K + L` and `K + min L`, which meet in one point, so `|K + L| ≥ |K| + |L|`; inner regularity
extends this to measurable sets. Prékopa–Leindler on `ℝ`: if `f(x₀), g(y₀) ≥ 1`, then
`{h ≥ s} ⊇ (1 - t) {f ≥ s} + t {g ≥ s}` for `s ≤ 1`, and the layer cake formula gives
`∫ h ≥ (1 - t) ∫ min(f, 1) + t ∫ min(g, 1)`. Rescaling by values `α = f(x₀)`, `β = g(y₀)` and
weighted AM–GM give `∫ h ≥ (∫ min(f, α))^{1-t} (∫ min(g, β))^t`; let `α ↑ sup f`, `β ↑ sup g`
(monotone convergence). Induction on the dimension with Tonelli gives `ℝⁿ`, and a linear
isomorphism `E ≅ ℝⁿ` gives `E` (Haar measures are proportional). Marginals: apply it to the
slices. Peak: for `p(b) > 0`, `p(b + t + w) p(b) ≤ p(b + t) p(b + w)` (`t, w ≥ 0`) bounds the tail
`P(X > b + t) ≤ P(X > b) p(b + t)/p(b)`; the layer cake formula gives
`E (X - b)₊ ≤ P(X > b)²/p(b)` and `E (X - b)₊² ≤ 2 P(X > b)³/p(b)²`, and with the reflected bound
`1 = Var X ≤ E (X - b)² ≤ 2/p(b)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

/-- `f` is **log-concave**: `f ≥ 0` and `f(a x + b y) ≥ f(x)^a f(y)^b` for `a, b ≥ 0`,
`a + b = 1`. -/
structure IsLogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop where
  /-- `f ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ f x
  /-- `f(a x + b y) ≥ f(x)^a f(y)^b`. -/
  rpow_mul_rpow_le : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a • x + b • y)

namespace IsLogConcave

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- `e^{-V}` is log-concave for convex `V`. -/
theorem exp_neg {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V) :
    IsLogConcave fun x ↦ Real.exp (-V x) := by
  refine ⟨fun x ↦ (Real.exp_pos _).le, fun x y a b ha hb hab ↦ ?_⟩
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  have := hV.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at this
  linarith

/-- A product of log-concave functions is log-concave. -/
theorem mul {f g : E → ℝ} (hf : IsLogConcave f) (hg : IsLogConcave g) :
    IsLogConcave fun x ↦ f x * g x := by
  refine ⟨fun x ↦ mul_nonneg (hf.nonneg x) (hg.nonneg x), fun x y a b ha hb hab ↦ ?_⟩
  rw [Real.mul_rpow (hf.nonneg x) (hg.nonneg x), Real.mul_rpow (hf.nonneg y) (hg.nonneg y),
    mul_mul_mul_comm]
  exact mul_le_mul (hf.rpow_mul_rpow_le x y a b ha hb hab) (hg.rpow_mul_rpow_le x y a b ha hb hab)
    (mul_nonneg (Real.rpow_nonneg (hg.nonneg x) _) (Real.rpow_nonneg (hg.nonneg y) _))
    (hf.nonneg _)

/-- A log-concave function composed with an affine map is log-concave. -/
theorem comp_affineMap {f : F → ℝ} (hf : IsLogConcave f) (L : E →ᵃ[ℝ] F) :
    IsLogConcave (f ∘ L) := by
  refine ⟨fun x ↦ hf.nonneg _, fun x y a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, Convex.combo_affine_apply hab]
  exact hf.rpow_mul_rpow_le _ _ a b ha hb hab

/-- A nonnegative constant is log-concave. -/
theorem const {c : ℝ} (hc : 0 ≤ c) : IsLogConcave fun _ : E ↦ c :=
  ⟨fun _ ↦ hc, fun _ _ a b _ _ hab ↦ by
    rw [← Real.rpow_add' hc (by rw [hab]; exact one_ne_zero), hab, Real.rpow_one]⟩

/-- Superlevel sets of a log-concave function are convex. -/
theorem convex_setOf_le {f : E → ℝ} (hf : IsLogConcave f) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {x | c ≤ f x} := by
  intro x hx y hy a b ha hb hab
  calc c = c ^ a * c ^ b := by
        rw [← Real.rpow_add' hc (by rw [hab]; exact one_ne_zero), hab, Real.rpow_one]
    _ ≤ f x ^ a * f y ^ b := mul_le_mul (Real.rpow_le_rpow hc hx ha)
        (Real.rpow_le_rpow hc hy hb) (Real.rpow_nonneg hc _) (Real.rpow_nonneg (hf.nonneg x) _)
    _ ≤ f (a • x + b • y) := hf.rpow_mul_rpow_le x y a b ha hb hab

/-- A log-concave function on `ℝ` is measurable. -/
theorem measurable {f : ℝ → ℝ} (hf : IsLogConcave f) : Measurable f := by
  refine measurable_of_Ici fun c ↦ ?_
  rcases le_or_gt 0 c with hc | hc
  · exact (convex_iff_ordConnected.1 (hf.convex_setOf_le hc)).measurableSet
  · convert MeasurableSet.univ
    exact Set.eq_univ_of_forall fun x ↦ hc.le.trans (hf.nonneg x)

/-! ### Brunn–Minkowski and Prékopa–Leindler -/

/-- One-dimensional Brunn–Minkowski for nonempty compact sets. -/
private lemma volume_add_volume_le {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK₀ : K.Nonempty) (hL₀ : L.Nonempty) : volume K + volume L ≤ volume (K + L) := by
  have ha : sSup K ∈ K := hK.sSup_mem hK₀
  have hb : sInf L ∈ L := hL.sInf_mem hL₀
  have h₁ : sSup K +ᵥ L ⊆ K + L := by
    rintro _ ⟨y, hy, rfl⟩
    exact add_mem_add ha hy
  have h₂ : sInf L +ᵥ K ⊆ K + L := by
    rintro _ ⟨x, hx, rfl⟩
    change sInf L + x ∈ K + L
    rw [add_comm (sInf L) x]
    exact add_mem_add hx hb
  have h₃ : (sSup K +ᵥ L) ∩ (sInf L +ᵥ K) ⊆ {sSup K + sInf L} := by
    rintro _ ⟨⟨y, hy, rfl⟩, ⟨x, hx, hxy⟩⟩
    simp only [vadd_eq_add] at hxy ⊢
    have := le_csSup hK.bddAbove hx
    have := csInf_le hL.bddBelow hy
    rw [mem_singleton_iff]
    linarith
  calc volume K + volume L = volume (sSup K +ᵥ L) + volume (sInf L +ᵥ K) := by
        rw [measure_vadd, measure_vadd, add_comm]
    _ = volume ((sSup K +ᵥ L) ∪ (sInf L +ᵥ K)) + volume ((sSup K +ᵥ L) ∩ (sInf L +ᵥ K)) :=
        (measure_union_add_inter _ ((hK.vadd _).isClosed.measurableSet)).symm
    _ = volume ((sSup K +ᵥ L) ∪ (sInf L +ᵥ K)) := by
        rw [measure_mono_null h₃ (measure_singleton _), add_zero]
    _ ≤ volume (K + L) := measure_mono (union_subset h₁ h₂)

/-- One-dimensional Brunn–Minkowski with weights, for nonempty compact sets. -/
private lemma smul_volume_add_le {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK₀ : K.Nonempty) (hL₀ : L.Nonempty) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal u * volume K + ENNReal.ofReal v * volume L ≤ volume (u • K + v • L) := by
  have := volume_add_volume_le (hK.smul u) (hL.smul v) (hK₀.smul_set) (hL₀.smul_set)
  simpa [Measure.addHaar_smul, abs_of_nonneg hu, abs_of_nonneg hv] using this

/-- **One-dimensional Brunn–Minkowski**: if `C ⊇ u A + v B` for nonempty measurable `A, B ⊆ ℝ`
and `u, v ≥ 0`, then `|C| ≥ u |A| + v |B|`. -/
private lemma volume_le_of_forall_mem {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA₀ : A.Nonempty) (hB₀ : B.Nonempty) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hC : ∀ x ∈ A, ∀ y ∈ B, u * x + v * y ∈ C) :
    ENNReal.ofReal u * volume A + ENNReal.ofReal v * volume B ≤ volume C := by
  obtain ⟨x₀, hx₀⟩ := hA₀
  obtain ⟨y₀, hy₀⟩ := hB₀
  have key : ∀ K, K ⊆ A ∧ IsCompact K → ∀ L, L ⊆ B ∧ IsCompact L →
      ENNReal.ofReal u * volume K + ENNReal.ofReal v * volume L ≤ volume C := by
    rintro K ⟨hKA, hK⟩ L ⟨hLB, hL⟩
    calc _ ≤ ENNReal.ofReal u * volume (insert x₀ K) + ENNReal.ofReal v * volume (insert y₀ L) := by
          gcongr <;> exact subset_insert _ _
      _ ≤ volume (u • insert x₀ K + v • insert y₀ L) :=
          smul_volume_add_le (hK.insert x₀) (hL.insert y₀) (insert_nonempty _ _)
            (insert_nonempty _ _) hu hv
      _ ≤ volume C := by
          refine measure_mono ?_
          rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
          exact hC x (insert_subset hx₀ hKA hx) y (insert_subset hy₀ hLB hy)
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup, iSup_and']
  exact ENNReal.biSup_add_biSup_le' ⟨∅, ⟨empty_subset _, isCompact_empty⟩⟩
    ⟨∅, ⟨empty_subset _, isCompact_empty⟩⟩ key

/-- The layer cake formula for `min φ 1`. -/
private lemma lintegral_min_one_eq {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) :
    ∫⁻ x, min (φ x) 1 = ∫⁻ s in Ioi 0, volume {x | s ≤ (min (φ x) 1).toReal} := by
  rw [← lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (hφ.min aemeasurable_const).ennreal_toReal]
  congr 1 with x
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]

/-- `s ≤ (min a 1).toReal ↔ ofReal s ≤ a` for `s ≤ 1`. -/
private lemma le_toReal_min_one_iff {s : ℝ} (hs₁ : s ≤ 1) (a : ℝ≥0∞) :
    s ≤ (min a 1).toReal ↔ ENNReal.ofReal s ≤ a := by
  rw [← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _)), le_min_iff, and_iff_left (by simpa using hs₁)]

/-- No `s > 1` is below `(min a 1).toReal`. -/
private lemma setOf_le_toReal_min_one_eq_empty {s : ℝ} (hs : 1 < s) (φ : ℝ → ℝ≥0∞) :
    {x | s ≤ (min (φ x) 1).toReal} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have : (min (φ x) 1).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (φ x) 1)
  exact absurd (lt_of_lt_of_le hs (hx.trans this)) (lt_irrefl _)

/-- **Prékopa–Leindler for functions with peak at least one**: if `f x₀ ≥ 1`, `g y₀ ≥ 1`, and
`h((1 - t) x + t y) ≥ f(x)^{1-t} g(y)^t`, then
`∫ h ≥ (1 - t) ∫ min f 1 + t ∫ min g 1`. -/
private lemma add_le_lintegral {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : AEMeasurable h) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) {x₀ y₀ : ℝ}
    (hx₀ : 1 ≤ f x₀) (hy₀ : 1 ≤ g y₀) :
    ENNReal.ofReal (1 - t) * (∫⁻ x, min (f x) 1) + ENNReal.ofReal t * ∫⁻ x, min (g x) 1 ≤
      ∫⁻ x, h x := by
  have hanti : ∀ φ : ℝ → ℝ≥0∞, Measurable fun s : ℝ ↦ volume {x | s ≤ (min (φ x) 1).toReal} :=
    fun φ ↦ Antitone.measurable fun s s' hss' ↦ measure_mono fun x hx ↦ hss'.trans hx
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (1 - t) * volume {x | s ≤ (min (f x) 1).toReal} +
        ENNReal.ofReal t * volume {x | s ≤ (min (g x) 1).toReal} ≤
      volume {x | s ≤ (min (h x) 1).toReal} := by
    intro s hs
    rw [mem_Ioi] at hs
    rcases le_or_gt s 1 with hs₁ | hs₁
    · simp only [le_toReal_min_one_iff hs₁]
      refine volume_le_of_forall_mem (measurableSet_le measurable_const hf)
        (measurableSet_le measurable_const hg) ⟨x₀, (ENNReal.ofReal_le_one.2 hs₁).trans hx₀⟩
        ⟨y₀, (ENNReal.ofReal_le_one.2 hs₁).trans hy₀⟩ (by linarith) ht₀ fun x hx y hy ↦ ?_
      have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
      calc ENNReal.ofReal s = ENNReal.ofReal s ^ (1 - t) * ENNReal.ofReal s ^ t := by
            rw [← ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top]; simp
        _ ≤ f x ^ (1 - t) * g y ^ t :=
            mul_le_mul' (ENNReal.rpow_le_rpow hx (by linarith)) (ENNReal.rpow_le_rpow hy ht₀)
        _ ≤ _ := hfgh x y
    · simp [setOf_le_toReal_min_one_eq_empty hs₁]
  calc _ = ∫⁻ s in Ioi 0, (ENNReal.ofReal (1 - t) * volume {x | s ≤ (min (f x) 1).toReal} +
        ENNReal.ofReal t * volume {x | s ≤ (min (g x) 1).toReal}) := by
        rw [lintegral_add_left ((hanti f).const_mul _), lintegral_const_mul _ (hanti f),
          lintegral_const_mul _ (hanti g), ← lintegral_min_one_eq hf.aemeasurable,
          ← lintegral_min_one_eq hg.aemeasurable]
    _ ≤ ∫⁻ s in Ioi 0, volume {x | s ≤ (min (h x) 1).toReal} :=
        setLIntegral_mono (hanti h) hpt
    _ = ∫⁻ x, min (h x) 1 := (lintegral_min_one_eq hh).symm
    _ ≤ ∫⁻ x, h x := lintegral_mono fun x ↦ min_le_left _ _

/-- `(a/α)^{1-t} (b/β)^t = a^{1-t} b^t / (α^{1-t} β^t)`. -/
private lemma mul_inv_rpow_mul_mul_inv_rpow (a b α β : ℝ≥0∞) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (a * α⁻¹) ^ (1 - t) * (b * β⁻¹) ^ t = a ^ (1 - t) * b ^ t * (α ^ (1 - t) * β ^ t)⁻¹ := by
  have h1 : 0 ≤ 1 - t := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1, ENNReal.mul_rpow_of_nonneg _ _ ht₀, ENNReal.inv_rpow,
    ENNReal.inv_rpow, ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos_of_nonneg
      (pos_iff_ne_zero.2 hα) h1).ne') (Or.inr (ENNReal.rpow_pos_of_nonneg
      (pos_iff_ne_zero.2 hβ) ht₀).ne')]
  ring

/-- **Prékopa–Leindler for truncations**: for `0 < t < 1` and finite `α ≤ f x₀`, `β ≤ g y₀`,
`(∫ min f α)^{1-t} (∫ min g β)^t ≤ ∫ h`. -/
private lemma rpow_mul_rpow_le_of_le {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : AEMeasurable h) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) {α β : ℝ≥0∞}
    (hα : α ≠ ⊤) (hβ : β ≠ ⊤) {x₀ y₀ : ℝ} (hx₀ : α ≤ f x₀) (hy₀ : β ≤ g y₀) :
    (∫⁻ x, min (f x) α) ^ (1 - t) * (∫⁻ x, min (g x) β) ^ t ≤ ∫⁻ x, h x := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 ht₁)]
  rcases eq_or_ne β 0 with rfl | hβ₀
  · simp [ENNReal.zero_rpow_of_pos ht₀]
  have h1 : 0 ≤ 1 - t := by linarith
  set γ := α ^ (1 - t) * β ^ t with hγ_def
  have hγ₀ : γ ≠ 0 := mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 hα₀) hα).ne'
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hβ₀) hβ).ne'
  have hγ : γ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1 hα)
    (ENNReal.rpow_ne_top_of_nonneg ht₀.le hβ)
  have hmin : ∀ (a c : ℝ≥0∞), c ≠ 0 → c ≠ ⊤ → min (a * c⁻¹) 1 = min a c * c⁻¹ := by
    intro a c hc hc'
    rw [← ENNReal.mul_inv_cancel hc hc']
    exact (Monotone.map_min fun a b hab ↦ mul_le_mul_left hab c⁻¹).symm
  have key := add_le_lintegral (f := fun x ↦ f x * α⁻¹) (g := fun x ↦ g x * β⁻¹)
    (h := fun x ↦ h x * γ⁻¹) (hf.mul_const _) (hg.mul_const _) (hh.mul_const _) ht₀.le ht₁.le
    (fun x y ↦ by
      rw [mul_inv_rpow_mul_mul_inv_rpow _ _ _ _ ht₀.le ht₁.le hα₀ hβ₀]
      exact mul_le_mul_left (hfgh x y) _)
    (x₀ := x₀) (y₀ := y₀)
    (by rw [← ENNReal.mul_inv_cancel hα₀ hα]; exact mul_le_mul_left hx₀ _)
    (by rw [← ENNReal.mul_inv_cancel hβ₀ hβ]; exact mul_le_mul_left hy₀ _)
  simp only [hmin _ _ hα₀ hα, hmin _ _ hβ₀ hβ] at key
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hα₀),
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hβ₀),
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hγ₀)] at key
  have amgm := ENNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal (1 - t)) (Real.toNNReal t)
    ((∫⁻ x, min (f x) α) * α⁻¹) ((∫⁻ x, min (g x) β) * β⁻¹)
    (by rw [← Real.toNNReal_add h1 ht₀.le]; simp)
  rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ ht₀.le,
    mul_inv_rpow_mul_mul_inv_rpow _ _ _ _ ht₀.le ht₁.le hα₀ hβ₀] at amgm
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.2 hγ) (ENNReal.inv_ne_top.2 hγ₀)).1
    (amgm.trans key)

/-- Finite levels `α n ≤ f xₙ`, increasing, with `⨆ n, min f (α n) = f`. -/
private lemma exists_seq_iSup_min (f : ℝ → ℝ≥0∞) :
    ∃ α : ℕ → ℝ≥0∞, Monotone α ∧ (∀ n, α n ≠ ⊤ ∧ ∃ x, α n ≤ f x) ∧
      ∀ x, ⨆ n, min (f x) (α n) = f x := by
  by_cases htop : ∃ x, f x = ⊤
  · obtain ⟨x₀, hx₀⟩ := htop
    refine ⟨fun n ↦ n, fun m n hmn ↦ Nat.cast_le.2 hmn, fun n ↦
      ⟨ENNReal.natCast_ne_top n, x₀, hx₀ ▸ le_top⟩, fun x ↦ ?_⟩
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  · push Not at htop
    obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sSup (range_nonempty f) (OrderTop.bddAbove _)
    refine ⟨u, hu, fun n ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hmem n
      exact ⟨hx ▸ htop x, x, hx.ge⟩
    · rw [← inf_iSup_eq, tendsto_nhds_unique (tendsto_atTop_iSup hu) hlim]
      exact inf_eq_left.2 (le_sSup (mem_range_self x))

/-- **Prékopa–Leindler on `ℝ`** for measurable `f, g` and a.e.-measurable `h`. -/
private lemma rpow_mul_rpow_le_lintegral {f g h : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hh : AEMeasurable h) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · simpa using lintegral_mono fun x ↦ by simpa using hfgh x 0
  rcases ht₁.eq_or_lt with rfl | ht₁
  · simpa using lintegral_mono fun y ↦ by simpa using hfgh 0 y
  obtain ⟨α, hαm, hα, hαf⟩ := exists_seq_iSup_min f
  obtain ⟨β, hβm, hβ, hβg⟩ := exists_seq_iSup_min g
  have hI : ∀ (φ : ℝ → ℝ≥0∞) (a : ℕ → ℝ≥0∞), Measurable φ → Monotone a →
      (∀ x, ⨆ n, min (φ x) (a n) = φ x) → ∫⁻ x, φ x = ⨆ n, ∫⁻ x, min (φ x) (a n) := by
    intro φ a hφ ha hφa
    rw [← lintegral_iSup (fun n ↦ hφ.min measurable_const)
      fun m n hmn x ↦ min_le_min_left _ (ha hmn)]
    simp_rw [hφa]
  rw [hI f α hf hαm hαf, hI g β hg hβm hβg, ENNReal.iSup_rpow_of_pos (by linarith),
    ENNReal.iSup_rpow_of_pos ht₀, ENNReal.iSup_mul]
  refine iSup_le fun m ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  obtain ⟨x₀, hx₀⟩ := (hα m).2
  obtain ⟨y₀, hy₀⟩ := (hβ n).2
  exact rpow_mul_rpow_le_of_le hf hg hh ht₀ ht₁ hfgh (hα m).1 (hβ n).1 hx₀ hy₀

/-- Inserting a first coordinate commutes with linear combinations. -/
private lemma piFinSuccAbove_symm_combo {n : ℕ} (a b u v : ℝ) (x y : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (u * a + v * b, u • x + v • y) =
      u • (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (a, x) +
        v • (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (b, y) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

/-- **Prékopa–Leindler on `ℝⁿ`**. -/
private lemma rpow_mul_rpow_le_lintegral_pi (n : ℕ) {f g h : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  induction n with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default :=
      Measure.pi_of_empty _ _
    rw [hvol, lintegral_dirac' _ hf, lintegral_dirac' _ hg, lintegral_dirac' _ hh]
    have := hfgh default default
    rwa [Subsingleton.elim ((1 - t) • default + t • default) (default : Fin 0 → ℝ)] at this
  | succ n ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).symm
    have hsplit : ∀ φ : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        ∫⁻ x, φ x = ∫⁻ a, ∫⁻ x, φ (e.symm (a, x)) := fun φ hφ ↦ by
      rw [← he.lintegral_comp hφ,
        lintegral_prod (fun z ↦ φ (e.symm z)) (hφ.comp e.symm.measurable).aemeasurable]
    have hsl : ∀ φ : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable φ → ∀ a : ℝ,
        Measurable fun x ↦ φ (e.symm (a, x)) := fun φ hφ a ↦
      hφ.comp (e.symm.measurable.comp measurable_prodMk_left)
    rw [hsplit f hf, hsplit g hg, hsplit h hh]
    refine rpow_mul_rpow_le_lintegral (hf.comp e.symm.measurable).lintegral_prod_right'
      (hg.comp e.symm.measurable).lintegral_prod_right'
      (hh.comp e.symm.measurable).lintegral_prod_right'.aemeasurable ht₀ ht₁ fun a b ↦
      ih (hsl f hf a) (hsl g hg b) (hsl h hh _) fun x y ↦ ?_
    have hcombo : e.symm ((1 - t) * a + t * b, (1 - t) • x + t • y) =
        (1 - t) • e.symm (a, x) + t • e.symm (b, y) := piFinSuccAbove_symm_combo a b _ _ x y
    simp only [Function.comp_apply, hcombo]
    exact hfgh _ _

/-- `c^{1-t} c^t = c` for finite `c` and `t ∈ [0, 1]`. -/
private lemma rpow_sub_mul_rpow_self {c : ℝ≥0∞} (hc : c ≠ ⊤) {t : ℝ} (ht₁ : t ≤ 1) :
    c ^ (1 - t) * c ^ t = c := by
  rcases eq_or_ne c 0 with rfl | hc₀
  · rcases ht₁.lt_or_eq with ht | rfl
    · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 ht)]
    · simp
  · rw [← ENNReal.rpow_add _ _ hc₀ hc]
    simp

/-- **Prékopa–Leindler**: on a finite-dimensional space with an additive Haar measure, for
measurable `f, g, h ≥ 0` and `t ∈ [0, 1]` with `h((1 - t) x + t y) ≥ f(x)^{1-t} g(y)^t`,
`∫ h ≥ (∫ f)^{1-t} (∫ g)^t`. -/
theorem lintegral_rpow_mul_lintegral_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g h : E → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x ∂μ) ^ (1 - t) * (∫⁻ x, g x ∂μ) ^ t ≤ ∫⁻ x, h x ∂μ := by
  let φ : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hmap := Measure.isAddLeftInvariant_eq_smul (μ.map φ) volume
  have key : ∀ ψ : E → ℝ≥0∞, Measurable ψ →
      ∫⁻ x, ψ x ∂μ = Measure.addHaarScalarFactor (μ.map φ) volume * ∫⁻ y, ψ (φ.symm y) := by
    intro ψ hψ
    have := lintegral_map (μ := μ) (hψ.comp φ.symm.continuous.measurable) φ.continuous.measurable
    rw [hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] at this
    simpa using this.symm
  rw [key f hf, key g hg, key h hh, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
    ENNReal.mul_rpow_of_nonneg _ _ ht₀, mul_mul_mul_comm,
    rpow_sub_mul_rpow_self ENNReal.coe_ne_top ht₁]
  refine mul_le_mul_right (rpow_mul_rpow_le_lintegral_pi _ (hf.comp φ.symm.continuous.measurable)
    (hg.comp φ.symm.continuous.measurable) (hh.comp φ.symm.continuous.measurable) ht₀ ht₁
    fun x y ↦ ?_) _
  simpa only [Function.comp_apply, map_add, map_smul] using hfgh (φ.symm x) (φ.symm y)

/-- **Prékopa–Leindler in dimension one**: for integrable log-concave `f, g`, an integrable
`h ≥ 0`, and `t ∈ [0, 1]` with `h((1 - t) x + t y) ≥ f(x)^{1-t} g(y)^t`,
`∫ h ≥ (∫ f)^{1-t} (∫ g)^t`. -/
theorem integral_rpow_mul_integral_rpow_le {f g h : ℝ → ℝ} (hf : IsLogConcave f)
    (hg : IsLogConcave g) (hfi : Integrable f) (hgi : Integrable g) (hh : ∀ x, 0 ≤ h x)
    (hhi : Integrable h) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫ x, f x) ^ (1 - t) * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  have h1 : 0 ≤ 1 - t := by linarith
  have hf0 : 0 ≤ ∫ x, f x := integral_nonneg hf.nonneg
  have key := rpow_mul_rpow_le_lintegral hf.measurable.ennreal_ofReal
    hg.measurable.ennreal_ofReal hhi.aemeasurable.ennreal_ofReal ht₀ ht₁ fun x y ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (hf.nonneg x) h1,
        ENNReal.ofReal_rpow_of_nonneg (hg.nonneg y) ht₀,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.nonneg x) _)]
      exact ENNReal.ofReal_le_ofReal (hfgh x y)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf.nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg.nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hhi (ae_of_all _ hh),
    ENNReal.ofReal_rpow_of_nonneg hf0 h1,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hg.nonneg) ht₀,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hf0 _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hh)).1 key

/-- **Marginals** of log-concave functions with integrable slices are log-concave. -/
theorem integral_snd {F : E × ℝ → ℝ} (hF : IsLogConcave F)
    (hint : ∀ y, Integrable fun z ↦ F (y, z)) : IsLogConcave fun y ↦ ∫ z, F (y, z) := by
  refine ⟨fun y ↦ integral_nonneg fun z ↦ hF.nonneg _, fun x y a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hslice : ∀ y, IsLogConcave fun z ↦ F (y, z) := fun y ↦
    ⟨fun z ↦ hF.nonneg _, fun z₁ z₂ a' b' ha' hb' hab' ↦ by
      have := hF.rpow_mul_rpow_le (y, z₁) (y, z₂) a' b' ha' hb' hab'
      rwa [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab', one_smul] at this⟩
  refine integral_rpow_mul_integral_rpow_le (hslice x) (hslice y) (hint x) (hint y)
    (fun z ↦ hF.nonneg _) (hint _) hb (by linarith) fun z₁ z₂ ↦ ?_
  have := hF.rpow_mul_rpow_le (x, z₁) (y, z₂) (1 - b) b ha hb (by ring)
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this

/-! ### The peak bound -/

/-- `p(b + t + w) p(b) ≤ p(b + t) p(b + w)` for `t, w ≥ 0`: the ratios `p(x + w)/p(x)` decrease
in `x`. -/
theorem apply_add_add_mul_le {p : ℝ → ℝ} (hp : IsLogConcave p) (b : ℝ) {t w : ℝ} (ht : 0 ≤ t)
    (hw : 0 ≤ w) : p (b + t + w) * p b ≤ p (b + t) * p (b + w) := by
  rcases (add_nonneg ht hw).eq_or_lt with h | h
  · obtain rfl : t = 0 := by linarith
    obtain rfl : w = 0 := by linarith
    simp
  have hs : w / (t + w) + t / (t + w) = 1 := by field_simp; ring
  have hs' : t / (t + w) + w / (t + w) = 1 := by field_simp
  have h1 := hp.rpow_mul_rpow_le b (b + t + w) (w / (t + w)) (t / (t + w)) (by positivity)
    (by positivity) hs
  have h2 := hp.rpow_mul_rpow_le b (b + t + w) (t / (t + w)) (w / (t + w)) (by positivity)
    (by positivity) hs'
  have e1 : (w / (t + w)) • b + (t / (t + w)) • (b + t + w) = b + t := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : (t / (t + w)) • b + (w / (t + w)) • (b + t + w) = b + w := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have hb0 := hp.nonneg b
  have hc0 := hp.nonneg (b + t + w)
  calc p (b + t + w) * p b
      = (p b ^ (w / (t + w)) * p (b + t + w) ^ (t / (t + w))) *
          (p b ^ (t / (t + w)) * p (b + t + w) ^ (w / (t + w))) := by
        calc p (b + t + w) * p b
            = p b ^ (w / (t + w) + t / (t + w)) * p (b + t + w) ^ (t / (t + w) + w / (t + w)) := by
              rw [hs, hs', Real.rpow_one, Real.rpow_one, mul_comm]
          _ = _ := by
              rw [Real.rpow_add' hb0 (by rw [hs]; norm_num),
                Real.rpow_add' hc0 (by rw [hs']; norm_num)]
              ring
    _ ≤ p (b + t) * p (b + w) :=
        mul_le_mul h1 h2 (by positivity) (hp.nonneg _)

/-- `∫⁻ t in Ioi c, F (b + t) = ∫⁻ x in Ioi (b + c), F x`. -/
private theorem peak_setLIntegral_Ioi_add (F : ℝ → ℝ≥0∞) (b c : ℝ) :
    ∫⁻ t in Ioi c, F (b + t) = ∫⁻ x in Ioi (b + c), F x := by
  have := (measurePreserving_add_left volume b).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft b).measurableEmbedding F (Ioi (b + c))
  simpa [preimage_const_add_Ioi] using this

/-- The tail bound `∫_{b+t}^∞ p ≤ (p(b + t)/p(b)) ∫_b^∞ p` for `t ≥ 0`. -/
private theorem peak_tail {p : ℝ → ℝ} (hp : IsLogConcave p) {b : ℝ} (hb : 0 < p b) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫⁻ x in Ioi (b + t), ENNReal.ofReal (p x) ≤
      ENNReal.ofReal (p (b + t) / p b) * ∫⁻ x in Ioi b, ENNReal.ofReal (p x) := by
  have h₁ := peak_setLIntegral_Ioi_add (fun x ↦ ENNReal.ofReal (p x)) (b + t) 0
  have h₂ := peak_setLIntegral_Ioi_add (fun x ↦ ENNReal.ofReal (p x)) b 0
  simp only [add_zero] at h₁ h₂
  rw [← h₁, ← h₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun w hw ↦ ?_
  rw [← ENNReal.ofReal_mul (by have := hp.nonneg (b + t); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  exact hp.apply_add_add_mul_le b ht (le_of_lt hw)

/-- For `t > 0`, `{x | t < max (x - b) 0} = Ioi (b + t)`. -/
private theorem peak_setOf_lt_max {b t : ℝ} (ht : 0 < t) :
    {x : ℝ | t < max (x - b) 0} = Ioi (b + t) := by
  ext x
  simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    left
    linarith

/-- `∫ (x - b)₊ p(x) dx ≤ (∫_b^∞ p)² / p(b)`. -/
private theorem peak_first {p : ℝ → ℝ} (hp : IsLogConcave p) {b : ℝ} (hb : 0 < p b) :
    ∫⁻ x, ENNReal.ofReal (max (x - b) 0) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤
      ENNReal.ofReal (1 / p b) * (∫⁻ x in Ioi b, ENNReal.ofReal (p x)) ^ 2 := by
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  set P := ∫⁻ x in Ioi b, ENNReal.ofReal (p x)
  have hpm := hp.measurable
  rw [lintegral_eq_lintegral_meas_lt ν (f := fun x ↦ max (x - b) 0)
    (ae_of_all _ fun x ↦ le_max_right _ _) (by fun_prop)]
  calc ∫⁻ t in Ioi 0, ν {x | t < max (x - b) 0}
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (1 / p b) * P * ENNReal.ofReal (p (b + t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        rw [peak_setOf_lt_max ht, withDensity_apply _ measurableSet_Ioi]
        refine (peak_tail hp hb (le_of_lt ht)).trans_eq ?_
        rw [show p (b + t) / p b = 1 / p b * p (b + t) by ring,
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ENNReal.ofReal (1 / p b) * P ^ 2 := by
        rw [lintegral_const_mul _ (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (p (b + t))),
          peak_setLIntegral_Ioi_add (fun x ↦ ENNReal.ofReal (p x)) b 0, add_zero]
        ring

/-- `∫ (x - b)₊² p(x) dx ≤ 2 (∫_b^∞ p)³ / p(b)²`. -/
private theorem peak_second {p : ℝ → ℝ} (hp : IsLogConcave p) {b : ℝ} (hb : 0 < p b) :
    ∫⁻ x, ENNReal.ofReal (max (x - b) 0 ^ 2)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤
      ENNReal.ofReal (2 / p b ^ 2) * (∫⁻ x in Ioi b, ENNReal.ofReal (p x)) ^ 3 := by
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  set P := ∫⁻ x in Ioi b, ENNReal.ofReal (p x)
  have hpm := hp.measurable
  have key := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := fun x ↦ max (x - b) 0)
    (ae_of_all _ fun x ↦ le_max_right _ _) (by fun_prop) (g := fun t ↦ 2 * t)
    (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ by
      simp only [mem_Ioi] at ht; positivity))
  have hint : ∀ a : ℝ, ∫ t in (0 : ℝ)..a, 2 * t = a ^ 2 := by
    intro a
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [hint] at key
  rw [key]
  calc ∫⁻ t in Ioi 0, ν {x | t < max (x - b) 0} * ENNReal.ofReal (2 * t)
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (2 / p b) * P *
          (ENNReal.ofReal (p (b + t)) * ENNReal.ofReal (b + t - b)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        rw [peak_setOf_lt_max ht, withDensity_apply _ measurableSet_Ioi]
        have e : ENNReal.ofReal (p (b + t) / p b) * ENNReal.ofReal (2 * t) =
            ENNReal.ofReal (2 / p b) *
              (ENNReal.ofReal (p (b + t)) * ENNReal.ofReal (b + t - b)) := by
          have := hp.nonneg (b + t)
          simp only [mem_Ioi] at ht
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
        calc _ ≤ ENNReal.ofReal (p (b + t) / p b) * P * ENNReal.ofReal (2 * t) := by
              gcongr
              exact peak_tail hp hb (le_of_lt ht)
          _ = _ := by rw [mul_right_comm, e]; ring
    _ = ENNReal.ofReal (2 / p b) * P * ∫⁻ x, ENNReal.ofReal (max (x - b) 0) ∂ν := by
        rw [lintegral_const_mul _ (by fun_prop)]
        congr 1
        rw [peak_setLIntegral_Ioi_add (fun x ↦ ENNReal.ofReal (p x) * ENNReal.ofReal (x - b)) b 0,
          add_zero, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
          ← setLIntegral_eq_of_support_subset (μ := volume) (s := Ioi b)
            (f := (fun x ↦ ENNReal.ofReal (p x)) * fun x ↦ ENNReal.ofReal (max (x - b) 0))]
        · refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          simp
        · intro x hx
          by_contra h
          simp only [mem_Ioi, not_lt] at h
          simp only [Function.mem_support, Pi.mul_apply, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero,
            not_or, not_le] at hx
          exact absurd (max_eq_right (sub_nonpos.2 h)) (by linarith [hx.2])
    _ ≤ ENNReal.ofReal (2 / p b) * P * (ENNReal.ofReal (1 / p b) * P ^ 2) := by
        gcongr
        exact peak_first hp hb
    _ = ENNReal.ofReal (2 / p b ^ 2) * P ^ 3 := by
        rw [show 2 / p b ^ 2 = 2 / p b * (1 / p b) by ring, ENNReal.ofReal_mul (by positivity)]
        ring

/-- The reflected bound `∫ (b - x)₊² p(x) dx ≤ 2 (∫_{-∞}^b p)³ / p(b)²`. -/
private theorem peak_second_left {p : ℝ → ℝ} (hp : IsLogConcave p) {b : ℝ} (hb : 0 < p b) :
    ∫⁻ x, ENNReal.ofReal (max (b - x) 0 ^ 2)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤
      ENNReal.ofReal (2 / p b ^ 2) * (∫⁻ x in Iio b, ENNReal.ofReal (p x)) ^ 3 := by
  have hq : IsLogConcave fun x ↦ p (-x) := ⟨fun x ↦ hp.nonneg _, fun x y a c ha hc hac ↦ by
    convert hp.rpow_mul_rpow_le (-x) (-y) a c ha hc hac using 2
    simp only [smul_eq_mul]
    ring⟩
  have h := peak_second hq (b := -b) (by simpa using hb)
  simp only [neg_neg] at h
  have hpm := hp.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at h ⊢
  have eL : ∫⁻ x, ((fun x ↦ ENNReal.ofReal (p (-x))) *
        fun x ↦ ENNReal.ofReal (max (x - -b) 0 ^ 2)) x =
      ∫⁻ x, ((fun x ↦ ENNReal.ofReal (p x)) * fun x ↦ ENNReal.ofReal (max (b - x) 0 ^ 2)) x := by
    rw [← lintegral_neg_eq_self
      (fun x ↦ ((fun x ↦ ENNReal.ofReal (p x)) * fun x ↦ ENNReal.ofReal (max (b - x) 0 ^ 2)) x)]
    congr 1
    ext x
    simp only [Pi.mul_apply, sub_neg_eq_add]
    rw [add_comm x b]
  have eR : ∫⁻ x in Ioi (-b), ENNReal.ofReal (p (-x)) = ∫⁻ x in Iio b, ENNReal.ofReal (p x) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal (p x)) (Iio b)
    simpa using this
  rwa [eL, eR] at h

/-- `E (X - b)² ≤ 2 / p(b)²` for a log-concave probability density `p` with `p(b) > 0`. -/
private theorem peak_sq_le {p : ℝ → ℝ} (hp : IsLogConcave p) {ν : Measure ℝ}
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsProbabilityMeasure ν] {b : ℝ}
    (hb : 0 < p b) : ∫⁻ x, ENNReal.ofReal ((x - b) ^ 2) ∂ν ≤ ENNReal.ofReal (2 / p b ^ 2) := by
  have hsplit : ∀ x : ℝ, ENNReal.ofReal ((x - b) ^ 2) =
      ENNReal.ofReal (max (x - b) 0 ^ 2) + ENNReal.ofReal (max (b - x) 0 ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rcases le_total x b with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  set Pr := ∫⁻ x in Ioi b, ENNReal.ofReal (p x)
  set Pl := ∫⁻ x in Iio b, ENNReal.ofReal (p x)
  have hPr : Pr = ν (Ioi b) := by rw [hν, withDensity_apply _ measurableSet_Ioi]
  have hPl : Pl = ν (Iio b) := by rw [hν, withDensity_apply _ measurableSet_Iio]
  have hP : Pr + Pl ≤ 1 := by
    rw [hPr, hPl, ← measure_union Ioi_disjoint_Iio_same measurableSet_Iio]
    exact prob_le_one
  have hr : Pr ^ 3 ≤ Pr := pow_le_of_le_one zero_le (le_self_add.trans hP) (by norm_num)
  have hl : Pl ^ 3 ≤ Pl := pow_le_of_le_one zero_le (le_add_self.trans hP) (by norm_num)
  simp_rw [hsplit]
  rw [lintegral_add_left (by fun_prop)]
  subst hν
  calc _ ≤ ENNReal.ofReal (2 / p b ^ 2) * Pr ^ 3 + ENNReal.ofReal (2 / p b ^ 2) * Pl ^ 3 :=
        add_le_add (peak_second hp hb) (peak_second_left hp hb)
    _ = ENNReal.ofReal (2 / p b ^ 2) * (Pr ^ 3 + Pl ^ 3) := by ring
    _ ≤ ENNReal.ofReal (2 / p b ^ 2) * 1 := by
        gcongr
        exact (add_le_add hr hl).trans hP
    _ = _ := mul_one _

/-- **The peak bound**: a log-concave probability density of variance one on `ℝ` is at most
`√2`. -/
theorem le_sqrt_two {p : ℝ → ℝ} (hp : IsLogConcave p) {ν : Measure ℝ}
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsProbabilityMeasure ν]
    (hvar : variance id ν = 1) (x : ℝ) : p x ≤ √2 := by
  rcases (hp.nonneg x).eq_or_lt with h | hb
  · rw [← h]
    positivity
  have h1 : 1 ≤ ∫ y, (y - x) ^ 2 ∂ν := by
    calc (1 : ℝ) = variance (fun y ↦ id y - x) ν := by
          rw [variance_sub_const measurable_id.aestronglyMeasurable, hvar]
      _ ≤ ν[(fun y ↦ id y - x) ^ 2] := variance_le_expectation_sq (by fun_prop)
      _ = ∫ y, (y - x) ^ 2 ∂ν := rfl
  have h2 : ∫ y, (y - x) ^ 2 ∂ν ≤ 2 / p x ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ sq_nonneg _) (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (peak_sq_le hp hν hb)
  have h3 : p x ^ 2 ≤ 2 := by
    have := h1.trans h2
    rwa [le_div_iff₀ (by positivity), one_mul] at this
  exact (Real.le_sqrt (hp.nonneg x) zero_le_two).2 h3

/-- A log-concave law of variance one on `ℝ` is at most `√2` times Lebesgue measure. -/
theorem withDensity_le_sqrt_two_smul_volume {p : ℝ → ℝ} (hp : IsLogConcave p) {ν : Measure ℝ}
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsProbabilityMeasure ν]
    (hvar : variance id ν = 1) : ν ≤ ENNReal.ofReal √2 • volume := by
  have h := le_sqrt_two hp hν hvar
  rw [hν, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (h x))

end IsLogConcave

/-! ### Probability densities -/

namespace MeasureTheory

/-- The density `f` of a probability measure `ν = f μ` has `∫ f dμ = 1`. -/
theorem lintegral_eq_one_of_eq_withDensity {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {f : α → ℝ≥0∞} (hν : ν = μ.withDensity f) [IsProbabilityMeasure ν] : ∫⁻ x, f x ∂μ = 1 := by
  have := measure_univ (μ := ν)
  rwa [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

end MeasureTheory
