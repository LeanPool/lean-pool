/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform two-jet cancellation for the adjusted fixed-box coordinates -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def partialG (f : ℝ × ℝ → F) (p : ℝ × ℝ) : F := fderiv ℝ f p (1,0)

private theorem partialG_contDiffAt {m : ℕ} {f : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f p) : ContDiffAt ℝ (m : ℕ) (partialG f) p := by
  obtain ⟨D,⟨s,hs,hD⟩,hC⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  have hEq : partialG f =ᶠ[𝓝 p] fun x ↦ D x (1,0) :=
    Filter.mem_of_superset hs (fun x hx ↦ congrArg (fun L : (ℝ × ℝ) →L[ℝ] F ↦ L (1,0))
      (hD x hx).fderiv)
  have h := ((ContinuousLinearMap.apply ℝ F ((1,0) : ℝ × ℝ)).contDiff.contDiffAt).comp p hC
  exact h.congr_of_eventuallyEq hEq

private theorem sliceG_continuous (k : ℝ) : Continuous (fun t : ℝ ↦ (t,k)) :=
  continuous_id.prodMk continuous_const

private theorem sliceG_hasDerivAt {f : ℝ × ℝ → F} {t k : ℝ}
    (h : DifferentiableAt ℝ f (t, k)) :
    HasDerivAt (fun u ↦ f (u,k)) (partialG f (t,k)) t := by
  exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t k))

/-- A jointly (C^3) chart whose first two horizontal jets are independent
of spring has a uniform (g^2|k-κ|) bound on its spring difference.
The proof compares the true second horizontal derivatives at two springs
by a local Lipschitz bound, then uses the one-dimensional Taylor theorem.
No mixed-partial commutation or higher-order profile coefficient is assumed. -/
theorem nativeProfile_quadratic_spring_difference {f : ℝ × ℝ → F} {κ : ℝ}
    (hf : ContDiffAt ℝ 3 f (0, κ))
    (hJet : ∀ᶠ k in 𝓝 κ,
      f (0, k) = f (0, κ) ∧ deriv (fun t ↦ f (t, k)) 0 = deriv (fun t ↦ f (t, κ)) 0) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ g k : ℝ, 0 ≤ g → g ≤ ε → |k-κ| ≤ ε →
      ‖f (g,k)-f (g,κ)‖ ≤ L*g^2*|k-κ| := by
  let G := partialG f
  let B := partialG G
  have hG : ContDiffAt ℝ 2 G (0,κ) := partialG_contDiffAt (m := 2) hf
  have hB : ContDiffAt ℝ 1 B (0,κ) := partialG_contDiffAt (m := 1) hG
  obtain ⟨L,s,hs,hLip⟩ := hB.exists_lipschitzOnWith
  let S := {p : ℝ × ℝ | ContDiffAt ℝ 2 f p ∧ ContDiffAt ℝ 1 G p ∧ p ∈ s}
  have hS : S ∈ 𝓝 ((0,κ) : ℝ × ℝ) := by
    have hf' := (hf.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).eventually
      (by decide : (2 : ℕ∞ω) ≠ ∞)
    have hG' := (hG.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).eventually
      (by decide : (1 : ℕ∞ω) ≠ ∞)
    filter_upwards [hf',hG',hs] with p ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨r',hr',hJets⟩ := Metric.mem_nhds_iff.mp hJet
  let ε := min r r'/2
  have hε : 0 < ε := div_pos (lt_min hr hr') (by norm_num)
  have hεr : ε < r := by unfold ε; linarith [min_le_left r r']
  have hεr' : ε < r' := by unfold ε; linarith [min_le_right r r']
  refine ⟨ε,L,hε,L.coe_nonneg,?_⟩
  intro g k hg hge hke
  have hK : k ∈ Metric.ball κ r' := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact hke.trans_lt hεr'
  obtain ⟨hZero,hFirst⟩ := hJets hK
  have hIn (t a : ℝ) (ht : t ∈ Icc (0:ℝ) ε) (ha : |a-κ| ≤ ε) :
      (t,a) ∈ Metric.ball ((0,κ) : ℝ × ℝ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact max_lt (ht.2.trans_lt hεr) (ha.trans_lt hεr)
  have hκ : |κ-κ| ≤ ε := by simp [hε.le]
  let u (t : ℝ) := f (t,k)-f (t,κ)
  let d (t : ℝ) := G (t,k)-G (t,κ)
  have hU0 : u 0 = 0 := sub_eq_zero.mpr hZero
  have hU1 : deriv u 0 = 0 := by
    have ht : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl,hε.le⟩
    have ha := (hrS (hIn 0 k ht hke)).1.differentiableAt (by decide)
    have hb := (hrS (hIn 0 κ ht hκ)).1.differentiableAt (by decide)
    exact ((sliceG_hasDerivAt ha).sub (sliceG_hasDerivAt hb)).deriv.trans
      (sub_eq_zero.mpr (((sliceG_hasDerivAt ha).deriv).symm.trans
        (hFirst.trans (sliceG_hasDerivAt hb).deriv)))
  have hUd (t : ℝ) (ht : t ∈ Icc (0:ℝ) ε) : ContDiffAt ℝ 2 u t := by
    have hline (a : ℝ) : ContDiffAt ℝ 2 (fun w : ℝ ↦ (w,a)) t :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    have ha : ContDiffAt ℝ 2 (fun w ↦ f (w,k)) t :=
      (hrS (hIn t k ht hke)).1.comp t (hline k)
    have hb : ContDiffAt ℝ 2 (fun w ↦ f (w,κ)) t :=
      (hrS (hIn t κ ht hκ)).1.comp t (hline κ)
    exact ha.sub hb
  have h2 (t : ℝ) (ht : t ∈ Icc (0:ℝ) ε) :
      ‖iteratedDerivWithin 2 u (Icc 0 ε) t‖ ≤ (L:ℝ)*|k-κ| := by
    have htk := hIn t k ht hke
    have htκ := hIn t κ ht hκ
    have hGd : HasDerivAt d (B (t,k)-B (t,κ)) t :=
      (sliceG_hasDerivAt ((hrS htk).2.1.differentiableAt (by decide))).sub
        (sliceG_hasDerivAt ((hrS htκ).2.1.differentiableAt (by decide)))
    have hkEv : ∀ᶠ w in 𝓝 t, (w,k) ∈ Metric.ball ((0,κ) : ℝ × ℝ) r :=
      (sliceG_continuous k).continuousAt (Metric.isOpen_ball.mem_nhds htk)
    have hκEv : ∀ᶠ w in 𝓝 t, (w,κ) ∈ Metric.ball ((0,κ) : ℝ × ℝ) r :=
      (sliceG_continuous κ).continuousAt (Metric.isOpen_ball.mem_nhds htκ)
    have hEv : deriv u =ᶠ[𝓝 t] d := by
      filter_upwards [hkEv,hκEv] with w hw hw'
      exact ((sliceG_hasDerivAt ((hrS hw).1.differentiableAt (by decide))).sub
        (sliceG_hasDerivAt ((hrS hw').1.differentiableAt (by decide)))).deriv
    have he := (hGd.congr_of_eventuallyEq hEv).deriv
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hε) (hUd t ht) ht]
    have hEv' : iteratedDeriv 2 u t = deriv (deriv u) t := by
      rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [hEv',he]
    have hl := hLip.dist_le_mul (t,k) (hrS htk).2.2 (t,κ) (hrS htκ).2.2
    rw [dist_eq_norm,dist_eq_norm] at hl
    change ‖B (t,k)-B (t,κ)‖ ≤ (L:ℝ)*max ‖t-t‖ ‖k-κ‖ at hl
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg (k-κ)),Real.norm_eq_abs] at hl
    exact hl
  have hDer : derivWithin u (Icc (0:ℝ) ε) 0 = 0 := by
    have ht : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl,hε.le⟩
    rw [((hUd 0 ht).differentiableAt (by decide)).derivWithin ((uniqueDiffOn_Icc hε) _ ht),hU1]
  have hT := taylor_mean_remainder_bound (n := 1)
    (fun t ht ↦ (hUd t ht).contDiffWithinAt) (x := g) ⟨hg,hge⟩ h2
  have hTaylor : taylorWithinEval u 1 (Icc (0:ℝ) ε) 0 g = 0 := by
    rw [show 1 = 0+1 from rfl,taylorWithinEval_succ,iteratedDerivWithin_one,hDer,smul_zero,add_zero]
    simp [taylorWithinEval,taylorWithin,taylorCoeffWithin,hU0]
  rw [hTaylor,sub_zero] at hT
  change ‖u g‖ ≤ _
  convert hT using 1
  norm_num
  ring

end C173.Call47
