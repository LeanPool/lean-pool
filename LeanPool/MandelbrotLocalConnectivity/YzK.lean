/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Normed.Affine.Convex
public import LeanPool.MandelbrotLocalConnectivity.YzI
public import LeanPool.MandelbrotLocalConnectivity.YzJ
public import LeanPool.MandelbrotLocalConnectivity.CaraB

/-! # The critical value nest shrinks (`Shrink`)

Paper proof: `notes-review/Yoccoz-proof.md`, section 8.
* `cutoff`: Lipschitz cutoff functions; `pull_lip`, `pull_deriv`: their pullbacks by holomorphic
  maps;
* `Pz.shrink`: the nest of the critical value is a point, from `cap_sum` and the times;
* `shrink : Shrink`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

lemma cutoff {K U : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (h : K ⊆ U) :
    ∃ (h : ℂ → ℝ) (L : ℝ≥0),
      LipschitzWith L h ∧
        (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧ (∀ y ∈ K, h y = 1) ∧ ∀ y, y ∉ U → h y = 0 :=
  by
  obtain ⟨δ, hδ, h1⟩ := hK.exists_thickening_subset_open hU h
  refine
    ⟨fun y => max (1 - δ⁻¹ * infDist y K) 0, ⟨δ⁻¹, (inv_pos.2 hδ).le⟩, ?_, fun y =>
      ⟨le_max_right _ _, max_le ?_ zero_le_one⟩, fun y hy => ?_, fun y hy =>
      max_eq_right ?_⟩
  · refine LipschitzWith.max_const (LipschitzWith.of_dist_le_mul fun x y => ?_) 0
    have h2 := (lipschitz_infDist_pt K).dist_le_mul x y
    rw [Real.dist_eq] at h2 ⊢
    rw [show
        1 - δ⁻¹ * infDist x K - (1 - δ⁻¹ * infDist y K) =
          -(δ⁻¹ * (infDist x K - infDist y K))
        by ring,
      abs_neg, abs_mul, abs_of_pos (inv_pos.2 hδ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hδ).le
    simpa using h2
  · have := mul_nonneg (inv_pos.2 hδ).le (infDist_nonneg (x := y) (s := K)); linarith
  · simp only [infDist_zero_of_mem hy, mul_zero, sub_zero]; exact max_eq_left zero_le_one
  · have h2 : δ ≤ infDist y K :=
      not_lt.1 fun h3 => hy (h1 ((mem_thickening_iff_infDist_lt hne).2 h3))
    have := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hδ).le
    rw [inv_mul_cancel₀ hδ.ne'] at this; linarith

section pull
variable {V : Set ℂ} {G : ℂ → ℂ} {h : ℂ → ℝ} {L : ℝ≥0}

/-- the pullback of a cutoff function, extended by `0`, is locally Lipschitz -/
lemma pull_lip (hG : Differentiable ℂ G) (hV : IsOpen V) (hL : LipschitzWith L h)
    (hf : ∀ z ∈ frontier V, h (G z) = 0) (B : ℝ) : ∃ K, LipschitzOnWith K (V.indicator fun z => h
    (G z)) (closedBall 0 B) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn (f := deriv G)
      (hG.deriv.continuous.continuousOn)
  have h1 : LipschitzOnWith C.toNNReal G (closedBall 0 B) := (convex_closedBall (0 : ℂ)
      B).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ => hG x) fun x hx => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hC x hx).trans (Real.le_coe_toNNReal C)
  have h2 := hL.comp_lipschitzOnWith h1
  -- from a point of `V` to a point outside
  have key : ∀ x ∈ closedBall (0 : ℂ) B, ∀ y ∈ closedBall (0 : ℂ) B, x ∈ V → y ∉ V → |h (G x)| ≤
      (L * C.toNNReal : ℝ≥0) * dist x y := fun x hx y hy hxV hyV => by
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ segment ℝ x y, w ∈ frontier V := by
      by_contra! hcon
      exact hyV (MLC.Cara.sub_of_meets (convex_segment x y).isPreconnected hV (disjoint_left.2
          hcon) ⟨x, left_mem_segment ℝ x y, hxV⟩ (right_mem_segment ℝ x y))
    have h3 := h2.dist_le_mul x hx w ((convex_closedBall (0 : ℂ) B).segment_subset hx hy hw)
    simp only [Function.comp, hf w hw', Real.dist_eq, sub_zero] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    have := dist_add_dist_of_mem_segment hw
    linarith [dist_nonneg (x := w) (y := y)]
  refine ⟨L * C.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V
  · rw [indicator_of_mem hxV, indicator_of_mem hyV]; exact h2.dist_le_mul x hx y hy
  · rw [indicator_of_mem hxV, indicator_of_notMem hyV, Real.dist_eq, sub_zero]; exact key x hx y
      hy hxV hyV
  · rw [indicator_of_notMem hxV, indicator_of_mem hyV, Real.dist_eq, zero_sub, abs_neg,
      dist_comm]; exact key y hy x hx hyV hxV
  · rw [indicator_of_notMem hxV, indicator_of_notMem hyV, dist_self]; positivity

/-- the derivative along a line -/
lemma pull_deriv (hG : Differentiable ℂ G) (hV : IsOpen V) (hL : LipschitzWith L h)
    (h01 : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (x y : ℝ) :
    |deriv (fun y : ℝ => V.indicator (fun z => h (G z)) (x + y * I)) y| ≤
      {z ∈ V | h (G z) ≠ 1}.indicator (fun z => L * ‖deriv G z‖) (x + y * I) :=
  by
  classical
  have h0 :
    ∀ z, 0 ≤ V.indicator (fun z => h (G z)) z ∧ V.indicator (fun z => h (G z)) z ≤ 1 :=
    fun z => by
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz]; exact h01 _
    · rw [indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
  by_cases hz : (x + y * I : ℂ) ∈ V
  swap
  · have h1 : IsLocalMin (fun y : ℝ => V.indicator (fun z => h (G z)) (x + y * I)) y :=
      Eventually.of_forall fun s => by simp only [indicator_of_notMem hz]; exact (h0 _).1
    rw [h1.deriv_eq_zero, abs_zero,
      indicator_of_notMem
        (show (x + y * I : ℂ) ∉ {z ∈ V | h (G z) ≠ 1} from fun h => hz h.1)]
  by_cases h1 : h (G (x + y * I)) = 1
  · have h2 : IsLocalMax (fun y : ℝ => V.indicator (fun z => h (G z)) (x + y * I)) y :=
      Eventually.of_forall fun s => by simp only [indicator_of_mem hz, h1]; exact (h0 _).2
    rw [h2.deriv_eq_zero, abs_zero,
      indicator_of_notMem
        (show (x + y * I : ℂ) ∉ {z ∈ V | h (G z) ≠ 1} from fun h => h.2 h1)]
  rw [indicator_of_mem (show (x + y * I : ℂ) ∈ {z ∈ V | h (G z) ≠ 1} from ⟨hz, h1⟩), ←
    Real.norm_eq_abs]
  refine
    le_of_forall_pos_le_add fun ε hε =>
      ?_
        -- a slightly larger constant
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ L * η ≤ ε :=
    ⟨ε / (L + 1), by positivity, by rw [mul_div_assoc',
      div_le_iff₀ (by positivity)]; nlinarith [NNReal.coe_nonneg L]⟩
  have hd : HasDerivAt (fun y : ℝ => G (x + y * I)) (deriv G (x + y * I) * I) y :=
    by
    have h2 : HasDerivAt (fun y : ℝ => (x + y * I : ℂ)) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
    exact (hG _).hasDerivAt.comp y h2
  have h3 := hd.isLittleO.bound hη
  have h4 : ∀ᶠ s : ℝ in 𝓝 y, (x + s * I : ℂ) ∈ V :=
    (Continuous.tendsto (f := fun s : ℝ => (x + s * I : ℂ)) (by fun_prop) y).eventually
      (hV.mem_nhds hz)
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [h3, h4] with s hs hs'
  simp only [indicator_of_mem hz, indicator_of_mem hs']
  have h5 := hL.dist_le_mul (G (x + s * I)) (G (x + y * I))
  rw [Real.dist_eq, dist_eq_norm] at h5
  rw [Real.norm_eq_abs]
  refine h5.trans ?_
  have h6 : ‖G (x + s * I) - G (x + y * I)‖ ≤ (‖deriv G (x + y * I)‖ + η) * ‖s - y‖ := by
    calc
      ‖G (x + s * I) - G (x + y * I)‖ =
          ‖(G (x + s * I) - G (x + y * I) - (s - y) • (deriv G (x + y * I) * I)) +
              (s - y) • (deriv G (x + y * I) * I)‖ :=
        by rw [sub_add_cancel]
      _ ≤ η * ‖s - y‖ + ‖s - y‖ * ‖deriv G (x + y * I)‖ :=
        by
        refine (norm_add_le _ _).trans (add_le_add hs ?_)
        rw [norm_smul, norm_mul, norm_I, mul_one]
      _ = _ := by ring
  calc
    (L : ℝ) * ‖G (x + s * I) - G (x + y * I)‖ ≤
        L * ((‖deriv G (x + y * I)‖ + η) * ‖s - y‖) :=
      mul_le_mul_of_nonneg_left h6 (NNReal.coe_nonneg L)
    _ = (L * ‖deriv G (x + y * I)‖ + L * η) * ‖s - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- the energy of a pullback -/
lemma pull_energy (hG : Differentiable ℂ G) {A U : Set ℂ} (hA : MeasurableSet A)
    (hU : MeasurableSet U) (hAU : MapsTo G A U) {N : ℕ}
    (hN : ∀ y, {z ∈ A | G z = y}.encard ≤ N) (L : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (A.indicator (fun z => L * ‖deriv G z‖) z ^ 2) ≤
      ENNReal.ofReal (L ^ 2) * (N * volume U) :=
  by
  set A' := {z ∈ A | deriv G z ≠ 0} with hA'
  have hAm : MeasurableSet A' :=
    hA.inter (measurableSet_eq_fun hG.deriv.continuous.measurable measurable_const).compl
  have h1 :=
    area_le hAm (F := G) (F' := fun z =>
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv G z)).restrictScalars ℝ)
      (fun z _ => (hG z).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      (fun z hz =>
        by
        have h2 : HasStrictDerivAt G (deriv G z) z := (hG.analyticAt z).hasStrictDerivAt
        obtain ⟨s, hs, hs'⟩ :=
          (h2.hasStrictFDerivAt_equiv hz.2).approximates_deriv_on_nhds (c :=
            ‖((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hz.2)).symm :
                    ℂ →L[ℂ] ℂ)‖₊⁻¹ /
              2)
            (Or.inr
              (by
                refine half_pos (inv_pos.2 ?_)
                exact (ContinuousLinearEquiv.nnNorm_symm_pos _)))
        exact
          ⟨s, hs,
            hs'.injOn
              (Or.inr
                (NNReal.half_lt_self
                  (inv_pos.2 (ContinuousLinearEquiv.nnNorm_symm_pos _)).ne'))⟩)
      (N := N)
      (fun y =>
        (encard_le_encard (s := {z ∈ A' | G z = y}) (t := {z ∈ A | G z = y}) fun z hz =>
              ⟨hz.1.1, hz.2⟩).trans
          (hN y))
      (g := U.indicator 1) (measurable_one.indicator hU)
  rw [lintegral_indicator_one hU] at h1
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hAm]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A'
  · rw [indicator_of_mem hz, indicator_of_mem hz.1, RayL.abs_det_deriv,
      indicator_of_mem (hAU hz.1), Pi.one_apply, mul_one, ←
      ENNReal.ofReal_mul (by positivity), mul_pow]
  · rw [indicator_of_notMem hz]
    by_cases h2 : z ∈ A
    · have h3 : deriv G z = 0 := by by_contra h; exact hz ⟨h2, h⟩
      rw [indicator_of_mem h2, h3]; simp
    · rw [indicator_of_notMem h2]; simp

end pull

variable {Θ : Finset ℝ} {c α : ℂ}

/-- **the nest of the critical value is a point** -/
theorem Pz.shrink (Z : Pz Θ c α) (ho : ∀ n, (f c)^[n] 0 ≠ α) {n r : ℕ} {w w' : ℂ} {S : Set ℕ}
    {N : ℕ → ℕ} (T : Times Θ c n r w w' S N) : ⋂ n, P Θ n c c ⊆ {c} := by
  classical
  intro x hx
  rw [mem_iInter] at hx
  by_contra hxc
  rw [mem_singleton_iff] at hxc
  have hcf : c ∈ fill c := by simpa [f] using Prim.fill_iter Z.zero_fill 1
  have hoc : ∀ n, (f c)^[n] c ≠ α := fun n => by rw [Pz.w_succ]; exact ho _
  have hcc : ∀ m, c ∈ P Θ m c c := fun m => P_mem (Z.orb_off hcf hoc 0 m)
  rcases S.eq_empty_or_nonempty with hS | ⟨k₀, hk₀⟩
  · exact T.div (by subst hS; exact summable_empty)
  -- a rotation that makes `x`, `c` differ in the real part
  obtain ⟨σ, hσ, hre⟩ : ∃ σ : ℂ, ‖σ‖ = 1 ∧ (σ⁻¹ * x).re < (σ⁻¹ * c).re := by
    have h1 : 0 < ‖c - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxc))
    have h1' : ((‖c - x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    refine ⟨(c - x) / ‖c - x‖, by rw [norm_div, norm_real, norm_norm, div_self h1.ne'], ?_⟩
    have h2 : ((c - x) / ‖c - x‖)⁻¹ * c - ((c - x) / ‖c - x‖)⁻¹ * x = ((‖c - x‖ : ℝ) : ℂ) := by
      have := sub_ne_zero.2 (Ne.symm hxc)
      field_simp
    have h3 := congrArg re h2
    rw [sub_re, ofReal_re] at h3; linarith
  have hσ0 : σ ≠ 0 := fun h => by rw [h, norm_zero] at hσ; exact zero_ne_one hσ
  -- the cutoff
  have hPw : P Θ (n + r) c w' ⊆ P Θ n c w := subset_closure.trans T.ring
  have hw'n : (f c)^[k₀] c ∈ P Θ (n + r) c w' := T.hit k₀ hk₀
  have hUb : Bornology.IsBounded (P Θ n c w) :=
    by rw [← P_same (hPw hw'n)]; exact Z.P_bdd (Prim.fill_iter hcf k₀)
  obtain ⟨h, L, hL, h01, h1, h0⟩ := cutoff (Metric.isCompact_of_isClosed_isBounded
      isClosed_closure (hUb.subset T.ring)) ⟨_, subset_closure hw'n⟩ Z.P_open T.ring
  set G : ℕ → ℂ → ℂ := fun k z => (f c)^[k] (σ * z) with hG
  have hGd : ∀ k, Differentiable ℂ (G k) := fun k => (Pseudo.f_iter_diff c k).comp
      (differentiable_id.const_mul σ)
  have hσc : Continuous fun z : ℂ => σ * z := continuous_const.mul continuous_id
  set V : ℕ → Set ℂ := fun m => (fun z => σ * z) ⁻¹' P Θ m c c with hV
  have hVo : ∀ m, IsOpen (V m) := fun m => Z.P_open.preimage hσc
  have hVa : ∀ {a b : ℕ}, a ≤ b → V b ⊆ V a := fun h => preimage_mono (Z.P_anti hcf h)
  have himg : ∀ k ∈ S, (f c)^[k] '' P Θ (n + k) c c = P Θ n c w ∧ (f c)^[k] '' P Θ (n + r + k)
      c c = P Θ (n + r) c w' := fun k hk =>
    ⟨by rw [Z.img_iter hcf hoc]; exact P_same (hPw (T.hit k hk)),
        by rw [Z.img_iter hcf hoc]; exact P_same (T.hit k hk)⟩
  have hfr : ∀ k ∈ S, ∀ z ∈ frontier (V (n + k)), h (G k z) = 0 := fun k hk z hz => h0 _ fun hGz
      => by
    rw [(hVo _).frontier_eq] at hz
    have h2 : σ * z ∈ closure (P Θ (n + k) c c) := by
      have : closure (V (n + k)) ⊆ (fun z => σ * z) ⁻¹' closure (P Θ (n + k) c c) :=
          closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hσc)
      exact this hz.1
    exact connectedComponentIn_subset _ _ hGz (Pz.G_add.1 (Z.P_clos h2 hz.2))
  set A : ℕ → Set ℂ := fun k => {z ∈ V (n + k) | h (G k z) ≠ 1} with hA
  have hAV : ∀ k ∈ S, ∀ z ∈ A k, z ∉ V (n + r + k) := fun k hk z hz hz' => hz.2 (h1 _
      (subset_closure (by rw [← (himg k hk).2]; exact mem_image_of_mem _ hz')))
  -- the nest
  set F : Set ℂ := (fun z => σ⁻¹ * z) '' ⋂ m, closure (P Θ m c c) with hF
  have hFc : IsPreconnected F := (TauCeti.isPreconnected_iInter_of_directed (Antitone.directed_ge
      fun a b hab => closure_mono (Z.P_anti hcf hab)) (fun m => (Z.P_bdd hcf).isCompact_closure)
    fun m => isPreconnected_connectedComponentIn.closure).image _ (continuous_const.mul
        continuous_id).continuousOn
  obtain ⟨R, hR⟩ := (Z.P_bdd (n := 0) hcf).exists_norm_le
  refine T.div (cap_sum (R := max R 0 + 1) hFc ⟨x, mem_iInter.2 fun m => subset_closure (hx m),
      rfl⟩ ⟨c, mem_iInter.2 fun m => subset_closure (hcc m), rfl⟩ hre (by positivity)
    (C := L ^ 2 * (volume (P Θ n c w)).toReal) (by positivity) (u := fun k => (V (n +
        k)).indicator fun z => h (G k z)) (v := fun k => (A k).indicator fun z => L * ‖deriv (G k)
        z‖)
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk z hz => ?_) (fun k hk => ?_) (fun k hk => ?_)
        (fun k hk => ?_) (fun k hk k' hk' hne z => ?_) (fun k hk => ?_))
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨K, hK⟩ := pull_lip (hGd k) (hVo (n + k)) hL (hfr k hk) (‖z‖ + 1)
    exact hK.continuousOn.continuousAt (closedBall_mem_nhds_of_mem (by simp))
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_iInter] at hz
    have e : σ * (σ⁻¹ * z) = z := mul_inv_cancel_left₀ hσ0 z
    have h2 : (f c)^[k] z ∈ closure (P Θ (n + r) c w') := by
      have := Z.clos_iter hcf hoc k (n + r) (hz _); rwa [P_same (T.hit k hk)] at this
    have h3 : σ⁻¹ * z ∈ V (n + k) := by
      change σ * (σ⁻¹ * z) ∈ P Θ (n + k) c c
      rw [e]
      by_contra h4
      exact connectedComponentIn_subset _ _ (T.ring h2) (Pz.G_add.1 (Z.P_clos (hz (n + k)) h4))
    simp only [indicator_of_mem h3, hG, e]
    exact (h1 _ h2).ge
  · refine indicator_of_notMem (fun h2 => ?_) _
    have h3 := hR _ (Z.P_anti hcf (Nat.zero_le _) h2)
    rw [norm_mul, hσ, one_mul] at h3
    linarith [le_max_left R 0]
  · refine Eventually.of_forall fun x => ?_
    obtain ⟨K, hK⟩ := pull_lip (hGd k) (hVo (n + k)) hL (hfr k hk) (|x| + (max R 0 + 1))
    have h2 : LipschitzWith 1 fun y : ℝ => (x + y * I : ℂ) := LipschitzWith.of_dist_le_mul fun a b
        => by
      rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, norm_I,
          mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    refine (hK.comp (h2.lipschitzOnWith (s := uIcc (-(max R 0 + 1)) (max R 0 + 1)))
        fun y hy => ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le (by linarith [le_max_right R 0])] at hy
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_real, Real.norm_eq_abs]) ?_)
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]; exact abs_le.2 hy
  · have hAm : MeasurableSet (A k) := (hVo _).measurableSet.inter (measurableSet_eq_fun
      (hL.continuous.comp (hGd k).continuous).measurable measurable_const).compl
    exact ((hGd k).deriv.continuous.norm.measurable.const_mul _).indicator hAm
  · exact Eventually.of_forall fun x => Eventually.of_forall fun y => pull_deriv (hGd k) (hVo _)
      hL h01 x y
  · have key : ∀ k ∈ S, ∀ k' ∈ S, k < k' → (A k).indicator (fun z => (L : ℝ) * ‖deriv (G k) z‖)
      z = 0 ∨ (A k').indicator (fun z => (L : ℝ) * ‖deriv (G k') z‖) z = 0 := fun k hk k' hk' hlt
      => by
      by_cases h2 : z ∈ A k
      · right; refine indicator_of_notMem (fun h3 : z ∈ A k' => hAV k hk z h2 (hVa ?_ h3.1)) _
        have := T.sep k hk k' hk' hlt; omega
      · exact Or.inl (indicator_of_notMem h2 _)
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact key k hk k' hk' h2
    · exact (key k' hk' k hk h2).symm
  · have hAm : MeasurableSet (A k) := (hVo _).measurableSet.inter (measurableSet_eq_fun
      (hL.continuous.comp (hGd k).continuous).measurable measurable_const).compl
    have hAU : MapsTo (G k) (A k) (P Θ n c w) :=
      fun z hz => by rw [← (himg k hk).1]; exact mem_image_of_mem _ hz.1
    refine (pull_energy (hGd k) hAm Z.P_open.measurableSet hAU (N := N k) (fun y => ?_)
        L).trans (le_of_eq ?_)
    · by_cases hy : y ∈ P Θ n c w
      · refine le_trans ?_ (T.deg k hk y hy)
        rw [← (mul_right_injective₀ hσ0).injOn.encard_image (s := {z ∈ A k | G k z = y})]
        refine encard_le_encard ?_
        rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨hz.1, hz'⟩
      · have : {z ∈ A k | G k z = y} = ∅ := eq_empty_of_forall_notMem fun z hz => hy (hz.2 ▸ hAU
          hz.1)
        rw [this]; simp
    · rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hUb.measure_lt_top.ne, ENNReal.ofReal_natCast, mul_comm (volume _)]

/-- **the target `Shrink`** -/
theorem shrink : Shrink := fun {Θ W α d} B hd hm hr => by
  obtain ⟨n, r, w, w', S, N, T⟩ := exTimes B hd hm hr
  exact (B.pz hd hm.1).shrink (B.orb_ne hd hm) T

end MLC.Yoc
