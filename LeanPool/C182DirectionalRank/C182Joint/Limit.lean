/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Multiplicative

/-! Real, finite Laplace functional and normalized determinant limit for all bounded
measurable amplitudes (not just indicators or penalizing fields). -/

@[expose] public section
noncomputable section
open MeasureTheory Finset C182Fredholm C182Law Filter
open scoped ComplexConjugate Topology ENNReal
namespace C182Joint
variable {X I : Type*} [MeasurableSpace X] [DecidableEq I]
theorem positive_minor (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ) (s : Finset I)
    (h : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) :
    0 ≤ (gramMatrix μ (fun j : s => f j.val)).det.re := by
  rw [←top_andreief μ (fun j : s => f j.val) (fun i j => h _ _) s.card (by simp),coefficient]
  exact div_nonneg (integral_nonneg (density_nonneg f s)) (Nat.cast_nonneg _)
omit [DecidableEq I] in
theorem cross_marked (μ : Measure X) (f : I → X → ℂ) (h : ∀ i j,
    Integrable (fun y => f i y * conj (f j y)) μ)
    (a : X → ℝ) (ha : Measurable a) {B : ℝ} (hb : ∀ y, (a y) ^ 2 ≤ B) :
    ∀ i j, Integrable (fun y => marked a f i y * conj (marked a f j y)) μ := by
  intro i j
  have h' : Integrable (fun y => (((a y)^2:ℝ):ℂ) * (f i y * conj (f j y))) μ := by
    refine (h i j).bdd_mul (Complex.continuous_ofReal.measurable.comp (ha.pow_const
        2)).aestronglyMeasurable
      (c:=B) (Eventually.of_forall fun y => ?_)
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (a y))] using hb y
  apply h'.congr;apply Eventually.of_forall;intro y
  simp [marked,map_mul,pow_two];ring

theorem minor_majorant (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ) (q : I → ℝ)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) (ho : Ort μ f q)
    (a : X → ℝ) (ha : Measurable a) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, (a y) ^ 2 ≤ B)
    (s : Finset I) :
    (gramMatrix μ (fun j : s => marked a f j.val)).det.re ≤ B^s.card * monoWt q s := by
  have hm := cross_marked μ f hi a ha hb
  have hp := positive_minor μ (marked a f) s hm
  have h := lintegral_mono (μ:=sector μ f s) (f:=fun p => mark a ⟨s.card,p⟩)
    (g:=fun _ => ENNReal.ofReal (B^s.card)) (fun p => ENNReal.ofReal_le_ofReal (by
      calc ∏ i, a (p i)^2 ≤ ∏ _i : Fin s.card, B := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg
          _) (fun i _ => hb _)
           _ = _ := by simp))
  rw [sector_mark μ f hi s a ha hm,lintegral_const,sector_diag μ f q hi ho,
      ←ENNReal.ofReal_mul (pow_nonneg hB _)] at h
  have nq : 0 ≤ monoWt q s := by
    by_contra! hn
    have hdiag : gramMatrix μ (fun j : s => f j.val) = Matrix.diagonal (fun j : s => (q
        j.val:ℂ)) := by
      ext i j;change (∫ y, f i.val y * conj (f j.val y)
          ∂μ) = _;rw [ho];simp only [Matrix.diagonal_apply,Subtype.ext_iff]
    have z := positive_minor μ f s hi
    rw [hdiag,Matrix.det_diagonal,←Complex.ofReal_prod,Complex.ofReal_re,Finset.prod_coe_sort] at z
    exact hn.not_ge z
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hB _) nq)).mp h

theorem normalized_sections (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ) (q : I → ℝ)
    (hn : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) (ho : Ort μ f q)
    (a : X → ℝ) (ha : Measurable a) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ y, (a y) ^ 2 ≤ B) :
    let L := ∫⁻ p, mark a p ∂configLaw μ f q
    L ≠ ⊤ ∧ Tendsto (fun s : Finset I =>
      (1+gramMatrix μ (fun j : s => marked a f j.val)).det.re / (∏ i ∈ s, (1+q i)))
      atTop (𝓝 L.toReal) := by
  let G (s : Finset I) := (gramMatrix μ (fun j : s => marked a f j.val)).det.re
  have hm := cross_marked μ f hi a ha hb
  have nn (s : Finset I) : 0 ≤ G s := positive_minor μ _ s hm
  have su : Summable G := Summable.of_nonneg_of_le nn
    (minor_majorant μ f q hi ho a ha hB hb) (wt_exponential q hn hs B)
  have eq := spatial_transform μ f q hi a ha hm
  change _ = _ * ∑' s, ENNReal.ofReal (G s) at eq
  have hz : 0 < Z q := partition_pos q hn hs
  rw [← ENNReal.ofReal_tsum_of_nonneg nn su,←ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)] at eq
  dsimp only;rw [eq,ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hz.le) (tsum_nonneg nn))]
  refine ⟨ENNReal.ofReal_ne_top,?_⟩
  have hh := (su.hasSum.comp tendsto_finset_powerset_atTop_atTop).div (wt_partition q hn
      hs) (partition_pos q hn hs).ne'
  change Tendsto (fun s : Finset I => (∑ t ∈ s.powerset,G t) / (∏ i ∈ s,(1+q i))) atTop _ at hh
  simpa only [finite_minor_sum,G,div_eq_inv_mul,Z] using hh
end C182Joint
