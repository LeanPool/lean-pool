/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.HitLimit
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.StarLimit
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.Recurrence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# The hitting term of the rescaled kernel

The conjugated and rescaled hitting term of NQR (2.2) is `∫ S^*(v) H(v) dv` with the rescaled
`klStar` and `klBarHit` (`klHitTerm_eq`). It converges (`tendsto_klHitTerm`) and is bounded by
`C e^{cu} e^{cu'}` uniformly in `u` and in `u' ≤ A` (`eventually_abs_klHitTerm_le`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit
open KPZIdentification.RBM.LimitKernel

/-- The rescaled hitting term; `O` is the space origin at the first block. -/
@[expose] noncomputable def klHitTerm (δ t : ℝ) (X : ℕ → ℝ) (n n' : ℕ) (O z z' : ℝ) : ℝ :=
  ∫ v, klStar δ t n (O + δ⁻¹ * v - z) * klBarHit δ t X n' z' (O + δ⁻¹ * v)

private theorem klBarHit_eq (δ t : ℝ) (X : ℕ → ℝ) (n : ℕ) (z η : ℝ) :
    klBarHit δ t X n z η =
      δ⁻¹ * Real.exp (t / δ ^ 3 / 2 + z - η) * rbmHitExpect X (t / δ ^ 3) n η z := by
  unfold klBarHit klHit rbmHitExpect
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [rbmHitPayoff]
  split_ifs
  · rw [klBar]
    set b := rbmWalk η ω (rbmHitTime X η ω)
    rw [show t / δ ^ 3 / 2 - (b - z) = (t / δ ^ 3 / 2 + z - η) + (η - b) by ring, Real.exp_add]
    ring
  · rw [mul_zero]

/-- The change of variables `η = O + δ^{−1} v` in the hitting term of NQR (2.2), (2.3). -/
theorem klHitTerm_eq {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (X : ℕ → ℝ) (n n' : ℕ) (O z z' : ℝ) :
    δ⁻¹ * (Real.exp (z' - z) * ∫ η, rbmHermitePsi (t / δ ^ 3) n (η - z) *
      rbmHitExpect X (t / δ ^ 3) n' η z') = klHitTerm δ t X n n' O z z' := by
  set g : ℝ → ℝ := fun η => klStar δ t n (η - z) * klBarHit δ t X n' z' η with hg
  have e1 : ∫ η, g η = δ⁻¹ ^ 2 * (Real.exp (z' - z) * ∫ η, rbmHermitePsi (t / δ ^ 3) n (η - z) *
      rbmHitExpect X (t / δ ^ 3) n' η z') := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [hg, klBarHit_eq, klStar]
    rw [show z' - z = (η - z - t / δ ^ 3 / 2) + (t / δ ^ 3 / 2 + z' - η) by ring, Real.exp_add]
    ring
  have e2 := Measure.integral_comp_mul_left (fun v => g (O + v)) δ⁻¹
  rw [integral_add_left_eq_self g, inv_inv, abs_of_pos hδ, smul_eq_mul, e1] at e2
  rw [klHitTerm, show (∫ v, klStar δ t n (O + δ⁻¹ * v - z) *
    klBarHit δ t X n' z' (O + δ⁻¹ * v)) = ∫ v, g (O + δ⁻¹ * v) from rfl, e2]
  field_simp

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {t x₁ x₂ c : ℝ}

/-- The integrand bound behind both statements. -/
private theorem kl_integrand_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0)) (hc : 0 < c) {A : ℝ}
    {z z' O : α → ℝ} {n n' : α → ℕ} {X : α → ℕ → ℝ} {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (hL : (p :: L).Pairwise (fun p q => p.1 < q.1)) (hB : KlBlocks l δ (p :: L) X n' O)
    (hn : Tendsto (fun e => δ e ^ 2 * (n e - t / δ e ^ 3)) l (𝓝 (-2 * x₁)))
    (hO : Tendsto (fun e => δ e * (O e - z e - t / δ e ^ 3 - n e)) l (𝓝 0))
    (hn' : Tendsto (fun e => δ e ^ 2 * (n' e - t / δ e ^ 3)) l (𝓝 (2 * (x₂ - p.1))))
    (hO' : Tendsto (fun e => δ e * (O e - z' e - t / δ e ^ 3 - n' e)) l (𝓝 0))
    (hc₁ : 0 < t * c + x₁) (hc₂ : ∀ q ∈ p :: L, 0 < t * c + (x₂ - q.1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in l, ∀ u, ∀ u' ≤ A, ∀ v : ℝ,
      ‖klStar (δ e) t (n e) (O e + (δ e)⁻¹ * v - (z e + (δ e)⁻¹ * u)) *
        klBarHit (δ e) t (X e) (n' e) (z' e + (δ e)⁻¹ * u') (O e + (δ e)⁻¹ * v)‖ ≤
      C * Real.exp (c * u) * Real.exp (c * u') * Real.exp (-(c * |v|)) := by
  obtain ⟨C, hC, h1⟩ := eventually_abs_klStar_le ht hδ hn hc₁
  obtain ⟨D, hD, h2⟩ := eventually_abs_klBarHit_le (A := A) ht hδ hc.le
    (show 0 ≤ 2 * c by linarith) L p X n' O hL hB hn' hO' hc₂
  refine ⟨C * Real.exp c * D, by positivity, ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, h1, h2,
    hO.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with e he hs hb hOe u u' hu' v
  have he' : 0 < δ e := he
  have hcoord : δ e * (O e + (δ e)⁻¹ * v - (z e + (δ e)⁻¹ * u) - t / δ e ^ 3 - n e) =
      δ e * (O e - z e - t / δ e ^ 3 - n e) + (v - u) := by
    linear_combination (v - u) * mul_inv_cancel₀ he'.ne'
  have hs' := hs (O e + (δ e)⁻¹ * v - (z e + (δ e)⁻¹ * u))
  rw [hcoord] at hs'
  have h3 : Real.exp (-c * (δ e * (O e - z e - t / δ e ^ 3 - n e) + (v - u))) ≤
      Real.exp c * Real.exp (c * u) * Real.exp (-c * v) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hOe.le hc.le
    linarith
  have h4 : Real.exp (-c * v) * klWeight (2 * c) v ≤ Real.exp (-(c * |v|)) := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h, ← neg_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (klWeight_le_one _ _)
    · rw [abs_of_nonpos h]
      refine (mul_le_mul_of_nonneg_left (klWeight_le_exp _ _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ (C * (Real.exp c * Real.exp (c * u) * Real.exp (-c * v))) *
        (D * Real.exp (c * u') * klWeight (2 * c) v) :=
        mul_le_mul (hs'.trans (mul_le_mul_of_nonneg_left h3 hC)) (hb u' hu' v) (abs_nonneg _)
          (by positivity)
    _ = C * Real.exp c * D * Real.exp (c * u) * Real.exp (c * u') *
        (Real.exp (-c * v) * klWeight (2 * c) v) := by ring
    _ ≤ _ := by gcongr

private theorem kl_integrable_weight (hc : 0 < c) :
    Integrable fun v : ℝ => Real.exp (-(c * |v|)) := by
  have h := (integrable_exp_neg_abs_sub 0).comp_mul_left' hc.ne'
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_sub, abs_neg, abs_mul, abs_of_pos hc]

/-- **Uniform bound** for the rescaled hitting term. -/
theorem eventually_abs_klHitTerm_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0)) (hc : 0 < c) {A : ℝ}
    {z z' O : α → ℝ} {n n' : α → ℕ} {X : α → ℕ → ℝ} {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (hL : (p :: L).Pairwise (fun p q => p.1 < q.1)) (hB : KlBlocks l δ (p :: L) X n' O)
    (hn : Tendsto (fun e => δ e ^ 2 * (n e - t / δ e ^ 3)) l (𝓝 (-2 * x₁)))
    (hO : Tendsto (fun e => δ e * (O e - z e - t / δ e ^ 3 - n e)) l (𝓝 0))
    (hn' : Tendsto (fun e => δ e ^ 2 * (n' e - t / δ e ^ 3)) l (𝓝 (2 * (x₂ - p.1))))
    (hO' : Tendsto (fun e => δ e * (O e - z' e - t / δ e ^ 3 - n' e)) l (𝓝 0))
    (hc₁ : 0 < t * c + x₁) (hc₂ : ∀ q ∈ p :: L, 0 < t * c + (x₂ - q.1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in l, ∀ u, ∀ u' ≤ A,
      |klHitTerm (δ e) t (X e) (n e) (n' e) (O e) (z e + (δ e)⁻¹ * u) (z' e + (δ e)⁻¹ * u')| ≤
        C * Real.exp (c * u) * Real.exp (c * u') := by
  obtain ⟨C, hC, hev⟩ := kl_integrand_le (A := A) ht hδ hc hL hB hn hO hn' hO' hc₁ hc₂
  have hI : 0 ≤ ∫ v : ℝ, Real.exp (-(c * |v|)) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨C * ∫ v : ℝ, Real.exp (-(c * |v|)), by positivity, hev.mono fun e h u u' hu' => ?_⟩
  have h' := norm_integral_le_of_norm_le ((kl_integrable_weight hc).const_mul
    (C * Real.exp (c * u) * Real.exp (c * u'))) (Eventually.of_forall (h u u' hu'))
  rw [integral_const_mul, Real.norm_eq_abs] at h'
  exact h'.trans_eq (by ring)

/-- **Limit** of the rescaled hitting term. -/
theorem tendsto_klHitTerm [l.IsCountablyGenerated] (t : Ioi (0 : ℝ)) (hδ : Tendsto δ l (𝓝[>] 0))
    (hc : 0 < c) {z z' O : α → ℝ} {n n' : α → ℕ} {X : α → ℕ → ℝ} {p : ℝ × ℝ}
    {L : List (ℝ × ℝ)}
    (hL : (p :: L).Pairwise (fun p q => p.1 < q.1)) (hB : KlBlocks l δ (p :: L) X n' O)
    (hn : Tendsto (fun e => δ e ^ 2 * (n e - t.val / δ e ^ 3)) l (𝓝 (-2 * x₁)))
    (hO : Tendsto (fun e => δ e * (O e - z e - t.val / δ e ^ 3 - n e)) l (𝓝 0))
    (hn' : Tendsto (fun e => δ e ^ 2 * (n' e - t.val / δ e ^ 3)) l (𝓝 (2 * (x₂ - p.1))))
    (hO' : Tendsto (fun e => δ e * (O e - z' e - t.val / δ e ^ 3 - n' e)) l (𝓝 0))
    (hc₁ : 0 < t.val * c + x₁) (hc₂ : ∀ q ∈ p :: L, 0 < t.val * c + (x₂ - q.1)) (u u' : ℝ) :
    Tendsto (fun e => klHitTerm (δ e) t.val (X e) (n e) (n' e) (O e) (z e + (δ e)⁻¹ * u)
      (z' e + (δ e)⁻¹ * u')) l
      (𝓝 (∫ v, nqrAiryProfile t x₁ (v - u) * klHitLim t x₂ u' (p :: L) v)) := by
  obtain ⟨C, hC, hev⟩ := kl_integrand_le (A := u') t.property hδ hc hL hB hn hO hn' hO' hc₁ hc₂
  refine tendsto_integral_filter_of_dominated_convergence _ ?_
    (hev.mono fun e h => Eventually.of_forall (h u u' le_rfl))
    ((kl_integrable_weight hc).const_mul _) ?_
  · refine Eventually.of_forall fun e => Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_ ((measurable_klBarHit _ _ _ _ _).comp (by fun_prop))
    unfold klStar
    exact ((by fun_prop : Measurable _).mul
      ((continuous_rbmHermitePsi _ _).measurable.comp (by fun_prop))).const_mul _
  · have hfin : ((fun r : ℝ × ℝ => -r.2) '' {r | r ∈ p :: L}).Finite :=
      (List.finite_toSet (p :: L)).image _
    filter_upwards [hfin.countable.ae_notMem volume] with v hv
    refine Tendsto.mul (tendsto_klStar t hδ hn ?_)
      (tendsto_klBarHit t hδ hc.le u' L p X n' O hL hB hn' hO' hc₂ v fun r hr hrv =>
        hv ⟨r, hr, hrv.symm⟩)
    have h := hO.add_const (v - u)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2] with e he
    have he' : 0 < δ e := he
    linear_combination (-(v - u)) * mul_inv_cancel₀ he'.ne'

end KPZIdentification.RBM.KernelLimit

end
