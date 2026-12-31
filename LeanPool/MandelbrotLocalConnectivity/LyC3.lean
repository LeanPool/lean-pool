/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyC2
public import LeanPool.MandelbrotLocalConnectivity.BdJ
public import LeanPool.MandelbrotLocalConnectivity.DhD
public import LeanPool.MandelbrotLocalConnectivity.DhH
public import LeanPool.MandelbrotLocalConnectivity.DhK

/-! # Boundary parameters, III: `UniqLine` is a theorem

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P7b (revised).
* `inf_rigid`: over `y ∈ ∂M` the Cauchy transform of an invariant bounded coefficient on the
  filled Julia set is `0` outside it;
* `fin_aff`: the field `α` of `direction` is not affine; `dir_ne`: so `e ≠ 0`;
* `limit_eq`: the first order equation of a sequence of pairs of maps of one class on lines in the
  direction `e`;
* `uniqLine`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Str MLC.Lit NoWanderingDomains

variable {g : ℂ → ℂ} {V' V U Q : Set ℂ}

/-! ## 1. Cauchy transforms -/

lemma cau_mul (c : ℂ) (ν : ℂ → ℂ) (z : ℂ) :
    cauchyTransform (fun w => c * ν w) z = c * cauchyTransform ν z :=
  by
  have h : (fun ζ => c * ν ζ / (ζ - z)) = fun ζ => c * (ν ζ / (ζ - z)) :=
    funext fun ζ => mul_div_assoc _ _ _
  rw [cauchyTransform, cauchyTransform, h, integral_const_mul]; ring

lemma cau_add {ν ν' : ℂ → ℂ} {C R : ℝ} (h1 : Measurable ν) (h2 : ∀ z, ‖ν z‖ ≤ C)
    (h3 : ∀ z, R < ‖z‖ → ν z = 0) (h1' : Measurable ν') (h2' : ∀ z, ‖ν' z‖ ≤ C)
    (h3' : ∀ z, R < ‖z‖ → ν' z = 0) (z : ℂ) :
    cauchyTransform (fun w => ν w + ν' w) z = cauchyTransform ν z + cauchyTransform ν' z :=
  by
  have i1 :=
    integrable_div_sub_of_memLp_of_support (p := 4) (by norm_num) (by norm_num)
      (om_mem h1 h2 h3) h3 z
  have i2 :=
    integrable_div_sub_of_memLp_of_support (p := 4) (by norm_num) (by norm_num)
      (om_mem h1' h2' h3') h3' z
  rw [cauchyTransform, cauchyTransform, cauchyTransform, ← mul_add, ← integral_add i1 i2]
  have h : (fun ζ => (ν ζ + ν' ζ) / (ζ - z)) = fun ζ => ν ζ / (ζ - z) + ν' ζ / (ζ - z) :=
    funext fun ζ => add_div _ _ _
  rw [h]

/-- **no infinitesimal deformation on the filled Julia set over a boundary point** -/
theorem inf_rigid {y : M} {κ : ℂ → ℂ} {C : ℝ} (hy : (y : ℂ) ∈ frontier M) (hQ : QL g V' V)
    (hC : Cls y g V') (hm : Measurable κ) (hb : ∀ z, ‖κ z‖ ≤ C)
    (h0 : ∀ z ∉ Kf g V', κ z = 0)
    (hinv : ∀ᵐ z, z ∈ Kf g V' → κ (g z) * conj (deriv g z) = κ z * deriv g z) :
    ∀ z ∉ Kf g V', cauchyTransform κ z = 0 :=
  by
  obtain ⟨H, O, G⟩ := glob hQ hC
  obtain ⟨R, hR0, hR⟩ := hQ.isCompact_Kf.isBounded.subset_closedBall_lt 0 0
  have hsup : ∀ z, R < ‖z‖ → z ∉ Kf g V' := fun z hz h =>
    absurd (mem_closedBall_zero_iff.1 (hR h)) (not_le.2 hz)
  obtain ⟨C₁, k₀, hk₀, hF⟩ := Dh.firstOrder R hR0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  intro z hz
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖cauchyTransform κ z‖ ≤ C₁ * C ^ 2 * t :=
    by
    have h1 : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) :=
      by
      have : Continuous fun t : ℝ => t * C := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (gt_mem_nhds hk₀), h1.eventually (gt_mem_nhds one_pos),
      self_mem_nhdsWithin] with t a1 a2 (ht : 0 < t)
    have hbt : ∀ z, ‖(t : ℂ) * κ z‖ ≤ t * C := fun z => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le];
      exact mul_le_mul_of_nonneg_left (hb z) ht.le
    have htC : 0 ≤ t * C := mul_nonneg ht.le hC0
    have hs0 : ∀ z ∉ Kf g V', (t : ℂ) * κ z = 0 := fun z hz => by rw [h0 z hz, mul_zero]
    obtain ⟨b, hbμ, -⟩ :=
      exists_beltrami (μ := fun z => (t : ℂ) * κ z) (hm.const_mul _) htC a2
        (Eventually.of_forall hbt)
    obtain ⟨X, ⟨K, hX⟩, x1, x2⟩ :=
      rigid_g (ν := fun z => (t : ℂ) * κ z) hQ G hy (hm.const_mul _) htC a2
        (Eventually.of_forall hbt) hs0
        (by
          filter_upwards [hinv] with z h h'
          linear_combination (t : ℂ) * h h')
    obtain ⟨b', -, hb'⟩ := isQCAnalytic_of_isQCGeometric hX.1 hX
    have hXb : IsQCAnalytic X b :=
      ⟨hb'.1, hb'.2.1, x2.mono fun z hz => by rw [hbμ]; exact hz.2.2⟩
    have hp :=
      Dh.princ (R := R) hXb (fun z hz => x1 z (hsup z hz)) fun z hz => by
        rw [hbμ]
        exact hs0 z (hsup z hz)
    have h2 :=
      hF b X (t * C) a1.le (fun z => by rw [hbμ]; exact hbt z)
        (fun z hz => by rw [hbμ]; exact hs0 z (hsup z hz)) hp z
    rw [x1 z hz, sub_self, zero_sub, norm_neg, hbμ, cau_mul, norm_mul, norm_real,
      Real.norm_of_nonneg ht.le] at h2
    refine le_of_mul_le_mul_left ?_ ht
    calc
      _ ≤ _ := h2
      _ = _ := by ring
  have h2 : Tendsto (fun t : ℝ => C₁ * C ^ 2 * t) (𝓝[>] 0) (𝓝 0) :=
    by
    have : Continuous fun t : ℝ => C₁ * C ^ 2 * t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto h2 key)

/-! ## 2. The field `α` is not affine -/

/-- **an affine field with the equation of `direction` is `0`** -/
theorem fin_aff {e : Tan U} {α : ℂ → ℂ} {a b : ℂ} (hQ : QL g V' V) (hn : Nrm g) (h0 : (0 : ℂ)
    ∈ Kf g V') (hU : IsOpen U) (hUV : U ⊆ V') (hKU : Kf g V' ⊆ U) (heq : ∀ z ∈ U,
    z ∉ Kf g V' → fn e z - z ^ 2 = α (g z) - deriv g z * α z)
    (hα : ∀ z ∉ Kf g V', α z = a * z + b) : a = 0 ∧ b = 0 := by
  have hgd : DifferentiableOn ℂ g U := hQ.diff.mono hUV
  have hg'd : DifferentiableOn ℂ (deriv g) U := hgd.deriv hU
  have h0U := hKU h0
  have hnhd := hU.mem_nhds h0U
  have h1 : ∀ z ∈ U, fn e z - z ^ 2 = a * g z + b - deriv g z * (a * z + b) := by
    refine eq_across hQ.isCompact_Kf hU hKU ((fn_diff e).1.sub (differentiable_pow
        2).differentiableOn) (((hgd.const_mul a).add_const b).sub (hg'd.mul (by fun_prop)))
        fun z hz hzK => ?_
    have h2 : g z ∉ Kf g V' := fun h => hzK fun n => by
      cases n with
      | zero => exact hUV hz
      | succ n => exact h n
    rw [heq z hz hzK, hα z hzK, hα _ h2]
  have hga : AnalyticAt ℂ g 0 := hgd.analyticAt hnhd
  have hea : AnalyticAt ℂ (fn e) 0 := (fn_diff e).1.analyticAt hnhd
  have hen := fn_nrm hU h0U e
  -- the first derivative
  have h3 : (fun z => deriv (fn e) z - 2 * z) =ᶠ[𝓝 0] fun z => -(deriv (deriv g) z * (a * z + b))
      := by
    filter_upwards [hU.mem_nhds h0U, hga.eventually_analyticAt, hea.eventually_analyticAt]
        with z hz a1 a2
    have b1 : HasDerivAt (fun z => fn e z - z ^ 2) (deriv (fn e) z - 2 * z) z :=
        (a2.differentiableAt.hasDerivAt.sub (hasDerivAt_pow 2 z)).congr_deriv (by simp)
    have b0 : HasDerivAt (fun z : ℂ => a * z + b) a z :=
      by simpa using ((hasDerivAt_id z).const_mul a).add_const b
    have b2 := ((a1.differentiableAt.hasDerivAt.const_mul a).add_const b).sub
        (a1.deriv.differentiableAt.hasDerivAt.mul b0)
    have b3 := b1.unique (b2.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hz] with u hu using h1 u hu))
    rw [b3]; ring
  have h4 := h3.self_of_nhds
  simp only [hen.deriv.deriv, nrm_two hga hn, mul_zero, zero_add, sub_zero] at h4
  have hb : b = 0 := by linear_combination h4 / 2
  refine ⟨?_, hb⟩
  -- the second derivative
  have c1 : HasDerivAt (fun z => deriv (fn e) z - 2 * z) (deriv (deriv (fn e)) 0 - 2 * 1) 0 :=
      hea.deriv.differentiableAt.hasDerivAt.sub ((hasDerivAt_id (0 : ℂ)).const_mul 2)
  have c0 : HasDerivAt (fun z : ℂ => a * z + b) a 0 :=
    by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).add_const b
  have c2 := (hga.deriv.deriv.differentiableAt.hasDerivAt.mul c0).neg
  have c3 := c1.unique (c2.congr_of_eventuallyEq h3)
  rw [nrm_two hea hen, nrm_two hga hn, hb] at c3
  linear_combination c3 / 2

/-! ## 3. The first order equation -/

lemma fn_line (h e : Tan U) (l : ℂ) {w : ℂ} (hw : w ∈ closure U) :
    fn (h + l • e) w = fn h w + l * (fn e w - w ^ 2) :=
  by
  rw [fn_of _ hw, fn_of _ hw, fn_of _ hw]
  change h.val ⟨w, hw⟩ + l * e.val ⟨w, hw⟩ + w ^ 2 = _
  ring

/-- one quotient -/
lemma quot_bd {p w q l : ℂ} {ε : ℝ} (hl : l ≠ 0) (h : ‖p - w - l * q‖ ≤ ‖l‖ * ε) :
    ‖(p - w) / l - q‖ ≤ ε :=
  by
  have h4 : (p - w) / l - q = (p - w - l * q) / l := by field_simp
  rw [h4, norm_div, div_le_iff₀ (norm_pos_iff.2 hl)]
  exact h.trans_eq (mul_comm _ _)

/-- the quotients of `φ n - id` at moving points -/
lemma quot_lim {l : ℕ → ℂ} {φ F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} {ε : ℕ → ℝ} (hl0 : ∀ n, l n ≠ 0)
    (hF : TendstoLocallyUniformly F F₀ atTop) (hF₀ : Continuous F₀)
    (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ᶠ n in atTop, ∀ w, ‖φ n w - w - l n * F n w‖ ≤ ‖l n‖ * ε n) {w : ℕ → ℂ} {w₀ : ℂ}
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => (φ n (w n) - w n) / l n) atTop (𝓝 (F₀ w₀)) :=
  by
  have h1 : Tendsto (fun n => F n (w n)) atTop (𝓝 (F₀ w₀)) :=
    hF.tendsto_comp hF₀.continuousAt hw
  have h2 : Tendsto (fun n => (φ n (w n) - w n) / l n - F n (w n)) atTop (𝓝 0) :=
    squeeze_zero_norm' (hφ.mono fun n hn => quot_bd (hl0 n) (hn (w n))) hε
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- the difference quotient of maps that converge, with the denominators `l n` -/
lemma quot_diff {h : ℕ → Tan U} {h₀ : Tan U} {l : ℕ → ℂ} {w : ℕ → ℂ} {z B : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hh : Tendsto h atTop (𝓝 h₀)) (he : EqOn (fn h₀) g U)
    (hw : Tendsto w atTop (𝓝 z)) (hB : Tendsto (fun n => (w n - z) / l n) atTop (𝓝 B)) :
    Tendsto (fun n => (fn (h n) (w n) - fn (h n) z) / l n) atTop (𝓝 (deriv g z * B)) :=
  by
  have hgd : DifferentiableOn ℂ g U := (fn_diff h₀).1.congr fun w hw => (he hw).symm
  have h1 : Tendsto (fun n => (g (w n) - g z) / l n) atTop (𝓝 (deriv g z * B)) :=
    by
    have h2 : Tendsto (fun n => dslope g z (w n)) atTop (𝓝 (deriv g z)) :=
      by
      have h0 :=
        (continuousAt_dslope_same.2 (hgd.differentiableAt (hU.mem_nhds hz))).tendsto.comp hw
      rwa [dslope_same] at h0
    refine (h2.mul hB).congr fun n => ?_
    have h3 : (w n - z) * dslope g z (w n) = g (w n) - g z := by
      simpa [smul_eq_mul] using sub_smul_dslope g z (w n)
    rw [← h3]; ring
  have h2 :
    Tendsto (fun n => (fn (h n) (w n) - fn (h n) z) / l n - (g (w n) - g z) / l n) atTop
      (𝓝 0) :=
    by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
    have h3 : Tendsto (fun n => 2 * ‖h n - h₀‖ / r * ‖(w n - z) / l n‖) atTop (𝓝 0) :=
      by
      have h0 :=
        (((tendsto_iff_norm_sub_tendsto_zero.1 hh).const_mul 2).div_const r).mul hB.norm
      rwa [mul_zero, zero_div, zero_mul] at h0
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hw.eventually (ball_mem_nhds z hr)] with n hn
    have h4 :=
      lip (F := fun w => fn (h n) w - g w) (M := ‖h n - h₀‖)
        (((fn_diff (h n)).1.sub hgd).mono hrU)
        (fun w hw => by rw [← he (hrU hw)]; exact fn_sub_le _ _ (subset_closure (hrU hw)))
        hn
    rw [← sub_div, norm_div, norm_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rwa [show
        fn (h n) (w n) - fn (h n) z - (g (w n) - g z) =
          fn (h n) (w n) - g (w n) - (fn (h n) z - g z)
        by ring]
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- **the limit of the first order equation at one point** -/
theorem limit_eq {e h₀ : Tan U} {h : ℕ → Tan U} {l : ℕ → ℂ} {φ F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ}
    {ε : ℕ → ℝ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U) (hh : Tendsto h atTop (𝓝 h₀))
    (he : EqOn (fn h₀) g U) (hl0 : ∀ n, l n ≠ 0) (hl : Tendsto l atTop (𝓝 0))
    (hF : TendstoLocallyUniformly F F₀ atTop) (hF₀ : Continuous F₀)
    (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ᶠ n in atTop, ∀ w, ‖φ n w - w - l n * F n w‖ ≤ ‖l n‖ * ε n)
    (hc : ∀ n, φ n z ∈ U ∧ φ n (fn (h n) z) = fn (h n + l n • e) (φ n z)) :
    F₀ (g z) = deriv g z * F₀ z + (fn e z - z ^ 2) :=
  by
  have hhz : Tendsto (fun n => fn (h n) z) atTop (𝓝 (g z)) :=
    by
    rw [← he hz, tendsto_iff_norm_sub_tendsto_zero]
    exact
      squeeze_zero (fun _ => norm_nonneg _)
        (fun n => fn_sub_le (h n) h₀ (subset_closure hz))
        (tendsto_iff_norm_sub_tendsto_zero.1 hh)
  have q1 := quot_lim hl0 hF hF₀ hε hφ hhz
  have q2 := quot_lim hl0 hF hF₀ hε hφ (tendsto_const_nhds (x := z))
  have q3 : Tendsto (fun n => φ n z) atTop (𝓝 z) :=
    by
    have h1 := (hl.mul q2).add_const z
    rw [zero_mul, zero_add] at h1
    exact h1.congr fun n => by rw [mul_div_cancel₀ _ (hl0 n), sub_add_cancel]
  have q4 := quot_diff hU hz hh he q3 q2
  have q5 : Tendsto (fun n => fn e (φ n z) - φ n z ^ 2) atTop (𝓝 (fn e z - z ^ 2)) :=
    (((fn_diff e).1.differentiableAt (hU.mem_nhds hz)).continuousAt.tendsto.comp q3).sub
      (q3.pow 2)
  refine tendsto_nhds_unique q1 ((q4.add q5).congr fun n => ?_)
  obtain ⟨h1, h2⟩ := hc n
  rw [h2, fn_line _ _ _ (subset_closure h1), add_sub_right_comm, add_div,
    mul_div_cancel_left₀ _ (hl0 n)]

/-! ## 4. The proof -/

/-- **a solution of the first order equation makes the field `α` affine** -/
theorem fo_aff {y₀ : M} {e : Tan U} {α ω : ℂ → ℂ} {N : Set ℂ} {B R Cα : ℝ}
    (hy : (y₀ : ℂ) ∈ frontier M) (hQ : QL g V' V) (hC : Cls y₀ g V') (hNo : IsOpen N)
    (hKN : Kf g V' ⊆ N) (hNU : N ⊆ U) (hNV : N ⊆ V') (hα : DifferentiableOn ℂ α (Kf g V')ᶜ)
    (hαg : ∀ᶠ z in cocompact ℂ, ‖α z‖ ≤ Cα * ‖z‖)
    (heq : ∀ z ∈ U, z ∉ Kf g V' → fn e z - z ^ 2 = α (g z) - deriv g z * α z)
    (ω1 : Measurable ω) (ω2 : ∀ z, ‖ω z‖ ≤ B) (ω3 : ∀ z, R < ‖z‖ → ω z = 0)
    (ω4 : ∀ᵐ z, z ∈ N → ω (g z) * conj (deriv g z) = ω z * deriv g z)
    (hfo :
      ∀ z ∈ N,
        cauchyTransform ω (g z) = deriv g z * cauchyTransform ω z + (fn e z - z ^ 2)) :
    ∃ a b : ℂ, ∀ z ∉ Kf g V', α z = a * z + b :=
  by
  have hgK : ∀ z ∈ V', z ∉ Kf g V' → g z ∉ Kf g V' := fun z hz hzK h =>
    hzK fun n => by
      cases n with
      | zero => exact hz
      | succ n => exact h n
  have hKm : MeasurableSet (Kf g V') := hQ.isCompact_Kf.measurableSet
  have hib : ∀ (A : Set ℂ) z, ‖A.indicator ω z‖ ≤ B := fun A z =>
    (norm_indicator_le_norm_self _ _).trans (ω2 z)
  have his : ∀ (A : Set ℂ) z, R < ‖z‖ → A.indicator ω z = 0 := fun A z hz =>
    by
    by_cases h : z ∈ A
    · rw [indicator_of_mem h, ω3 z hz]
    · exact indicator_of_notMem h _
  have hsum :
    ∀ z,
      cauchyTransform ω z =
        cauchyTransform ((Kf g V').indicator ω) z +
          cauchyTransform ((Kf g V')ᶜ.indicator ω) z :=
    fun z =>
    by
    rw [←
      cau_add (ω1.indicator hKm) (hib _) (his _) (ω1.indicator hKm.compl) (hib _) (his _) z]
    congr 1; funext w; exact (indicator_self_add_compl_apply _ _ _).symm
  have hκ0 :=
    inf_rigid hy hQ hC (ω1.indicator hKm) (hib _) (fun z hz => indicator_of_notMem hz _)
      (by
        filter_upwards [ω4] with z hz hzK
        rw [indicator_of_mem hzK, indicator_of_mem (Kf_maps hzK)]; exact hz (hKN hzK))
  have hoff :
    ∀ z ∉ Kf g V', cauchyTransform ((Kf g V')ᶜ.indicator ω) z = cauchyTransform ω z :=
    fun z hz => by rw [hsum, hκ0 z hz, zero_add]
  exact
    linGlue y₀ g α _ V' V N (max Cα B) R hQ hC hNo hKN hNV (ω1.indicator hKm.compl)
      (fun z => (hib _ z).trans (le_max_right _ _)) (his _)
      (fun z hz => indicator_of_notMem (fun h : z ∈ (Kf g V')ᶜ => h hz) _) hα
      (hαg.mono fun z hz =>
        hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      fun z hz => by
      rw [hoff z hz.2, hoff _ (hgK z (hNV hz.1) hz.2), hfo z hz.1, heq z (hNU hz.1) hz.2];
      ring

/-- **the first order equation for a sequence of pairs** -/
theorem seq_fo {e h₀ : Tan U} {h : ℕ → Tan U} {l : ℕ → ℂ} {b : ℕ → BeltramiCoeff}
    {φ : ℕ → ℂ → ℂ} {N : Set ℂ} {B R : ℝ} (hU : IsOpen U) (hUV : U ⊆ V') (hQ : QL g V' V)
    (hNo : IsOpen N) (hNU : N ⊆ U) (he : EqOn (fn h₀) g U) (hh : Tendsto h atTop (𝓝 h₀))
    (hl0 : ∀ n, l n ≠ 0) (hl : Tendsto l atTop (𝓝 0))
    (hφ : ∀ n, IsPrincipalSolution (b n) (φ n)) (hb : ∀ n z, ‖(b n).μ z‖ ≤ B * ‖l n‖)
    (hs : ∀ n z, R < ‖z‖ → (b n).μ z = 0)
    (hi :
      ∀ n,
        ∀ᵐ z,
          z ∈ N →
            (b n).μ (fn (h n) z) * conj (deriv (fn (h n)) z) =
              (b n).μ z * deriv (fn (h n)) z)
    (hd : ∀ n, ∀ z ∈ N, φ n z ∈ U ∧ φ n (fn (h n) z) = fn (h n + l n • e) (φ n z)) :
    ∃ ω : ℂ → ℂ,
      Measurable ω ∧
        (∀ z, ‖ω z‖ ≤ B) ∧
          (∀ z, R < ‖z‖ → ω z = 0) ∧
            (∀ᵐ z, z ∈ N → ω (g z) * conj (deriv g z) = ω z * deriv g z) ∧
              ∀ z ∈ N,
                cauchyTransform ω (g z) =
                  deriv g z * cauchyTransform ω z + (fn e z - z ^ 2) :=
  by
  have hln : ∀ n, 0 < ‖l n‖ := fun n => norm_pos_iff.2 (hl0 n)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → ℂ → ℂ, ∀ n z, ν n z = (l n)⁻¹ * (b n).μ z :=
    ⟨_, fun _ _ => rfl⟩
  have hνl : ∀ n, (b n).μ = fun z => l n * ν n z := fun n => by
    funext z
    rw [hν, mul_inv_cancel_left₀ (hl0 n)]
  have hνb : ∀ n z, ‖ν n z‖ ≤ B := fun n z => by
    rw [hν, norm_mul, norm_inv, inv_mul_le_iff₀ (hln n), mul_comm]; exact hb n z
  have hlu : TendstoLocallyUniformlyOn (fun n => fn (h n)) g atTop N :=
    by
    refine
      TendstoUniformlyOn.tendstoLocallyUniformlyOn
        (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.1 hh ε hε] with n hn z hz
    rw [← he (hNU hz), dist_comm, dist_eq_norm]
    exact (fn_sub_le _ _ (subset_closure (hNU hz))).trans_lt (by rwa [← dist_eq_norm])
  obtain ⟨τ, ω, hτ, ω1, ω2, ω3, ω4, ω5⟩ :=
    Dh.weakLim g (fun n => fn (h n)) ν N B R hNo (fun n => (fn_diff (h n)).1.mono hNU)
      (hQ.diff.mono (hNU.trans hUV)) hlu
      (by
        have h00 : ∀ᵐ z : ℂ, z ≠ 0 :=
          measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
        filter_upwards [h00] with z hz hzN using ql_deriv hQ (hUV (hNU hzN)) hz)
      (fun n => by
        rw [show ν n = fun z => (l n)⁻¹ * (b n).μ z from funext (hν n)]
        exact (b n).measurable.const_mul _)
      hνb (fun n z hz => by rw [hν, hs n z hz, mul_zero]) fun n =>
      by
      filter_upwards [hi n] with z hz hzN
      rw [hν, hν]; linear_combination (l n)⁻¹ * hz hzN
  refine ⟨ω, ω1, ω2, ω3, ω4, fun z hz => ?_⟩
  obtain ⟨C₂, k₀, hk₀, hF⟩ := Dh.firstOrder (max R 1) (lt_max_of_lt_right one_pos)
  have hlτ := hl.comp hτ.tendsto_atTop
  have hk : Tendsto (fun n => B * ‖l (τ n)‖) atTop (𝓝 0) :=
    by
    have h1 := hlτ.norm.const_mul B
    rwa [norm_zero, mul_zero] at h1
  have hk' : Tendsto (fun n => C₂ * B * (B * ‖l (τ n)‖)) atTop (𝓝 0) :=
    by
    have h1 := hk.const_mul (C₂ * B)
    rwa [mul_zero] at h1
  refine
    limit_eq (h := fun n => h (τ n)) (l := fun n => l (τ n)) (φ := fun n => φ (τ n)) (F :=
      fun n => cauchyTransform (ν (τ n))) hU (hNU hz) (hh.comp hτ.tendsto_atTop) he
      (fun n => hl0 _) hlτ ω5 (cau_cont ω1 ω2 ω3) hk' ?_ fun n => hd (τ n) z hz
  filter_upwards [hk.eventually (gt_mem_nhds hk₀)] with n hn w
  have h1 :=
    hF (b (τ n)) (φ (τ n)) _ hn.le (hb (τ n))
      (fun z hz => hs _ z ((le_max_left _ _).trans_lt hz)) (hφ _) w
  rw [hνl, cau_mul] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **`UniqLine` is a theorem** -/
theorem uniqLine : UniqLine := by
  intro y₀ g V' V hy hQ hn hC
  obtain ⟨N₀, hN₀, hKN₀, hdir⟩ := direction hy hQ hn hC
  refine ⟨N₀, hN₀, hKN₀, fun U Q h₀ hU he S => ?_⟩
  obtain ⟨V₀, hUq⟩ := S.src
  have hUo := hUq.isOpen
  have hUV : U ⊆ V' := hU.trans inter_subset_right
  obtain ⟨e, α, hα, ⟨Cα, hαg⟩, ⟨zα, hzα, hαz⟩, heq⟩ := hdir U hU hUo hUq.zero_mem
  obtain ⟨N, R, C, d₀, hNo, hKN, hNU, hd₀, hcl⟩ := Dh.lyClose y₀ U Q h₀ S
  have hKe : Kf (fn h₀) (cs (fn h₀) U Q) = Kf g V' := by
    have hcU : cs (fn h₀) U Q ⊆ U := fun z hz => (connectedComponentIn_subset _ _ hz).1
    have e1 : EqOn (fn h₀) g (cs (fn h₀) U Q) := he.mono hcU
    rw [Kf_congr e1]
    exact McM.mcm511 g V' V _ _ hQ (S.ql.congr e1) (hcU.trans hUV)
  rw [hKe] at hKN
  have hKU : Kf g V' ⊆ U := hKN.trans hNU
  have hNV : N ⊆ V' := hNU.trans hUV
  have hnot : ∀ a b : ℂ, ¬ ∀ z ∉ Kf g V', α z = a * z + b := fun a b h => by
    obtain ⟨h1, h2⟩ := fin_aff hQ hn hC.1 hUo hUV hKU heq h
    exact hαz (by rw [h zα hzα, h1, h2]; ring)
  -- the direction is not `0`
  have he0 : e ≠ 0 := fun h0 => by
    have h1 : ∀ z, cauchyTransform (fun _ => (0 : ℂ)) z = 0 := fun z => by simp [cauchyTransform]
    obtain ⟨a, b, hab⟩ := linGlue y₀ g α (fun _ => 0) V' V N (max Cα 0) 0 hQ hC hNo hKN hNV
        measurable_const (fun _ => by rw [norm_zero]; exact le_max_right _ _) (fun _ _ => rfl)
        (fun _ _ => rfl) hα
      (hαg.mono fun z hz => hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _))) fun z hz => by
        have h2 := heq z (hNU hz.1) hz.2
        rw [h0, fn_of _ (subset_closure (hNU hz.1))] at h2
        have h3 : (0 : ℂ) = α (g z) - deriv g z * α z :=
          by rw [← h2]; change (0 : ℂ) = 0 + z ^ 2 - z ^ 2; ring
        rw [h1, h1]; linear_combination h3
    exact hnot a b hab
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he0
  by_contra hcon
  push Not at hcon
  -- the sequence of pairs
  have hρ : ∀ n : ℕ, 0 < d₀ / (n + 1 : ℝ) := fun n => by positivity
  have hρ' : ∀ n : ℕ, d₀ / (n + 1 : ℝ) ≤ d₀ := fun n => div_le_self hd₀.le (by
      linarith [Nat.cast_nonneg (α := ℝ) n])
  choose h hh l hl' x hx hx' hl0 using fun n => hcon e _ (hρ n)
  choose b φ hφp hbb hbs hbi hbK hφd using fun n => hcl (h n) (ball_subset_ball (hρ' n) (hh n))
      (h n + l n • e) (ball_subset_ball (hρ' n) (hl' n)) (x n) (hx n) (hx' n)
  have hρ0 : Tendsto (fun n : ℕ => d₀ / (n + 1 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hhl : Tendsto h atTop (𝓝 h₀) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ =>
      dist_nonneg) (fun n => (mem_ball.1 (hh n)).le) hρ0)
  have hle : ∀ n, ‖h n + l n • e - h n‖ = ‖l n‖ * ‖e‖ := fun n => by rw [add_sub_cancel_left,
      norm_smul]
  have hll : Tendsto l atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖l n‖ * ‖e‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => h n + l n • e) atTop (𝓝 h₀) := tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hl' n)).le) hρ0)
      have h3 := (h2.sub hhl).norm
      rw [sub_self, norm_zero] at h3
      exact h3.congr hle
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h2 := h1.div_const ‖e‖
    rw [zero_div] at h2
    exact h2.congr fun n => mul_div_cancel_right₀ _ hen.ne'
  obtain ⟨ω, ω1, ω2, ω3, ω4, hfo⟩ := seq_fo (B := C * ‖e‖) hUo hUV hQ hNo hNU he hhl hl0 hll hφp
      (fun n z => (hbb n z).trans (le_of_eq (by rw [hle]; ring))) hbs hbi hφd
  obtain ⟨a, b', hab⟩ := fo_aff hy hQ hC hNo hKN hNU hNV hα hαg heq ω1 ω2 ω3 ω4 hfo
  exact hnot a b' hab

end MLC.Ly
