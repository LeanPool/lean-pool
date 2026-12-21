/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.IIReplacement
public import LeanPool.LiYau.SemigroupPI2

/-!
# Proposition `local-poisson` (Steps 4–5) and Theorem C, (ii) ⇒ (i) (paper, Section 6.5,
  `sec:rev-ii`)

* `setAverage_le_of_ae`, `approx_cont`: at a.e. point `x` (Lebesgue differentiation for
  uniformly locally doubling measures), `|f - h| ≤ K` a.e. near `x` with `h` continuous at `x`
  gives `|f(x) - h(x)| ≤ K`;
* `lipschitz_lebesgue`: Step 4, `|f(x) - f(y)| ≤ L d(x,y)` at such points, `d(x,y) ≤ r/9`;
* `PE_ii`: Step 5, the Lipschitz version (McShane extension) and Lemma `Lipschitz-calculus`(a)
  give (PE) up to a radius `r_* > 0`;
* `ii_to_i`: **Theorem C, (ii) ⇒ (i)** (for nontrivial `X`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


lemma setAverage_le_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α}
    (hA : MeasurableSet A) (hA0 : μ A ≠ 0) (hAf : μ A ≠ ⊤) {F : α → ℝ}
    (hF : IntegrableOn F A μ) {b : ℝ} (hb : ∀ᵐ x ∂μ, x ∈ A → F x ≤ b) :
    ⨍ x in A, F x ∂μ ≤ b := by
  have hpos : 0 < μ.real A := ENNReal.toReal_pos hA0 hAf
  have h1 : ∫ x in A, F x ∂μ ≤ ∫ _ in A, b ∂μ :=
    setIntegral_mono_ae_restrict hF (integrableOn_const hAf)
      (by rw [EventuallyLE, ae_restrict_iff' hA]; exact hb)
  rw [setIntegral_const, smul_eq_mul] at h1
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
  linarith

/-- Approximate continuity property of `f` at `x`. -/
def ApproxCont {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (x : X) : Prop :=
  ∀ (h : X → ℝ) (K ε : ℝ), 0 < ε → ContinuousAt h x →
    (∀ᵐ z ∂μ, z ∈ ball x ε → |f z - h z| ≤ K) → |f x - h x| ≤ K

theorem approx_cont {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [ProperSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [IsUnifLocDoublingMeasure μ] {B : Set X} (hB : IsOpen B)
    {f : X → ℝ} (hf : IntegrableOn f B μ) :
    ∀ᵐ x ∂μ, x ∈ B → ApproxCont μ f x := by
  have hf' : LocallyIntegrable (B.indicator f) μ :=
    (hf.integrable_indicator hB.measurableSet).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := μ) hf' 1]
    with x hx hxB h K ε hε hhc hae
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hδpos⟩
  have hT := hx (fun _ => x) δ hδ (Eventually.of_forall fun n => by
    rw [mem_closedBall, dist_self, one_mul]; exact (hδpos n).le)
  rw [indicator_of_mem hxB] at hT
  by_contra hlt
  push Not at hlt
  set η := (|f x - h x| - K) / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨ρ1, hρ1, hρ1B⟩ := Metric.isOpen_iff.1 hB x hxB
  obtain ⟨ρ2, hρ2, hρ2h⟩ := Metric.continuousAt_iff.1 hhc η hη0
  set ρ := min (min ρ1 ε) ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hε) hρ2
  obtain ⟨N1, hN1⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hρ0)).exists_forall_of_atTop
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hT η hη0)
  set n := max N1 N2 with hn
  have hδn : δ n < ρ := hN1 n (le_max_left _ _)
  have havg := hN2 n (le_max_right _ _)
  rw [Real.dist_eq] at havg
  set A := closedBall x (δ n) with hA
  have hAρ : ∀ z ∈ A, dist z x < ρ := fun z hz => lt_of_le_of_lt hz hδn
  have hA0 : μ A ≠ 0 := (measure_closedBall_pos μ x (hδpos n)).ne'
  have hAf : μ A ≠ ⊤ := (isCompact_closedBall x _).measure_lt_top.ne
  have hAi : IntegrableOn (B.indicator f) A μ := hf'.integrableOn_isCompact
    (isCompact_closedBall _ _)
  have hρρ1 : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hρρ2 : ρ ≤ ρ2 := min_le_right _ _
  have hbd : ∀ᵐ z ∂μ, z ∈ A → |B.indicator f z - h x| ≤ K + η := by
    filter_upwards [hae] with z hz hzA
    have hd := hAρ z hzA
    have hzB : z ∈ B := hρ1B (mem_ball.2 (hd.trans_le hρρ1))
    have hzε : z ∈ ball x ε := mem_ball.2 (hd.trans_le hρε)
    have hzh : dist (h z) (h x) < η := hρ2h (hd.trans_le hρρ2)
    rw [Real.dist_eq] at hzh
    rw [indicator_of_mem hzB]
    have := hz hzε
    calc |f z - h x| ≤ |f z - h z| + |h z - h x| := by
          have := abs_sub_le (f z) (h z) (h x); linarith
      _ ≤ K + η := by linarith
  have hup : ⨍ z in A, B.indicator f z ∂μ ≤ h x + (K + η) :=
    setAverage_le_of_ae measurableSet_closedBall hA0 hAf hAi (by
      filter_upwards [hbd] with z hz hzA; have := (abs_le.1 (hz hzA)).2; linarith)
  have hlow : h x - (K + η) ≤ ⨍ z in A, B.indicator f z ∂μ := by
    have := setAverage_le_of_ae (F := fun z => -(B.indicator f z)) measurableSet_closedBall
      hA0 hAf hAi.neg (b := -(h x - (K + η)))
      (by filter_upwards [hbd] with z hz hzA; have := (abs_le.1 (hz hzA)).1; linarith)
    rw [setAverage_eq, integral_neg, smul_neg] at this
    rw [setAverage_eq]
    linarith
  have hav := abs_lt.1 havg
  have : |f x - h x| ≤ K + 2 * η := by
    rw [abs_le]; constructor <;> linarith [hav.1, hav.2]
  rw [hη] at this; linarith

namespace IIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  {scope : PoissonScope} (G : IIKernel X scope)

omit [ProperSpace X] in
/-- **Step 4 of Proposition `local-poisson`**: at approximate continuity points `x, y` with
`0 < d(x,y) ≤ r/9`, `|f(x) - f(y)| ≤ (K₂ + 18K₁rM) d(x,y)`. -/
theorem lipschitz_lebesgue {R0 c C cn : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hC : 0 ≤ C) (hCY : G.CY R0 C) (hcn : 0 < cn)
    (hndl : ∀ s : ℝ, 0 < s → s ≤ cn * R0 → ∀ z w : X, dist z w ≤ 4 * s →
      cn / (G.μ (ball z s)).toReal ≤ G.p (s ^ 2) z w)
    (hcont : ∀ (U : Set X) (h : X → ℝ), IsOpen U → G.S.Poisson U h (fun _ => 0) →
      ∃ h' : X → ℝ, ContinuousOn h' U ∧ ∀ᵐ x ∂G.μ, x ∈ U → h x = h' x)
    {x : X} {r : ℝ} (hr : 0 < r) (hrc : r ≤ cn * R0) (hrR : 2 * r ≤ R0) {y0 : X}
    (hy0 : 2 * r ≤ dist x y0) {f g : X → ℝ} (hP : G.S.Poisson (ball x r) f g) {S M : ℝ}
    (hS : ∀ y ∈ ball x r, |f y| ≤ S) (hM : ∀ y ∈ ball x r, |g y| ≤ M)
    (hx : ApproxCont G.μ f x) {y : X} (hy : ApproxCont G.μ f y) (hd0 : 0 < dist x y)
    (hd : dist x y ≤ r / 9) :
    |f x - f y| ≤ (4 * C * (S + c ^ 3 / cn * r ^ 2 * M) / r + 20 * C * (c ^ 3 / cn) * r * M +
      18 * (c ^ 3 / cn) * r * M) * dist x y := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_ball_self hr))
  set d := dist x y with hddef
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := r / (9 * d)) (y := (2 : ℝ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
  set s := r / 2 ^ (n + 1) with hs
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hs0 : 0 < s := by positivity
  have hsd : d ≤ 2 * s / 9 := by
    rw [le_div_iff₀ (by positivity)] at hn1
    rw [hs, pow_succ]; field_simp; nlinarith
  have hds : s < 9 * d := by
    rw [div_lt_iff₀ (by positivity)] at hn2
    rw [hs, div_lt_iff₀ (by positivity)]; linarith
  have hsr : s ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  obtain ⟨h, hhc, hhb, hlip⟩ := G.replacement hc hD hC hCY hcn hndl hcont hr hrc hrR hy0 hP hS hM
    (n + 1)
  rw [← hs] at hhc hhb hlip
  have hcb : closedBall y d ⊆ ball x (s / 2) := by
    intro z hz; rw [mem_closedBall] at hz; rw [mem_ball]
    have := dist_triangle z y x; rw [dist_comm y x] at this; linarith
  have hL := hlip y hcb
  have hyB : y ∈ ball x s := by rw [mem_ball, dist_comm]; linarith
  have hfx := hx h _ s hs0 (hhc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hs0))) (by
    filter_upwards [hhb] with z hz hzB; rw [abs_sub_comm]; exact hz hzB)
  have hfy := hy h _ (s - d) (by linarith) (hhc.continuousAt (isOpen_ball.mem_nhds hyB)) (by
    filter_upwards [hhb] with z hz hzB
    have hzx : z ∈ ball x s := by
      rw [mem_ball] at hzB ⊢; have := dist_triangle z y x
      rw [dist_comm y x] at this; linarith
    rw [abs_sub_comm]; exact hz hzx)
  have hs2 : s ^ 2 ≤ 9 * r * d := by nlinarith
  have hK1 : 0 ≤ c ^ 3 / cn := by positivity
  have tri : |f x - f y| ≤ |f x - h x| + |h x - h y| + |f y - h y| := by
    have e : f x - f y = (f x - h x) + (h x - h y) - (f y - h y) := by ring
    rw [e]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg hK1 hM0)]

end IIKernel

end LiYau
