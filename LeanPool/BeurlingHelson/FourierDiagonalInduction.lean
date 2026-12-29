/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalDepth
public import LeanPool.BeurlingHelson.FourierStandardizedTerminal
public import LeanPool.BeurlingHelson.FourierTerminalGrouped
public import LeanPool.BeurlingHelson.FourierExactSeriesTransfer
public import LeanPool.BeurlingHelson.FourierRobustDepth
public import LeanPool.BeurlingHelson.FourierRobustGrouped

/-! # Induction on depth and the real-line eighth-power bound -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalInduction
open MeasureTheory FourierDiagonalDepth FourierDiagonalCapacity FourierMaskList
open FourierMeasureTransfer FourierMeasureGates FourierHitCover FourierConcreteGates
open FourierStandardizedTerminal FourierTerminalGrouped FourierStandardizedHistory
open FourierTerminalCover FourierMassDrop FourierListCompression FourierSmoothSelfCharge
    FourierSmoothGate FourierActualScan FourierListTermination
open FourierExactSeriesTransfer FourierRobustDepth FourierRobustGrouped

/-- The sequence with `0` at depth zero and next value `diagonalA M c * (previous + diagonalD M
(8π))`. -/
def depthValue (M c : ℝ) : ℕ→ℝ
  | 0=>0
  | k+1=>diagonalA M c*(depthValue M c k+diagonalD M (8*Real.pi))

theorem depthValue_nonneg (M c : ℝ) (hM : 1 ≤ M) (k : ℕ) : 0≤depthValue M c k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [depthValue]
    have hD : 0≤diagonalD M (8*Real.pi):=by
      unfold diagonalD
      have hd : 0<m8delta M:=by unfold m8delta;positivity
      have H:=Real.log_nonpos (smoothEps_pos _ hd).le (smoothEps_le_one _ hd)
      positivity [Real.pi_pos,show 0≤1-Real.log (smoothEps (m8delta M)) by linarith]
    unfold diagonalA diagonalB
    positivity

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem actual_depth_bound_of_nearunit (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (hcmp : RobustComparison ν θ M)
    (n d : ℕ) (hd : d + n = diagonalDepth M)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base)
    (q : ℝ → ℝ) (hq : UniformContinuous q)
    (harg : ∀ x, rawSignal ν θ base x = (‖rawSignal ν θ base x‖ : ℂ) * phaseExp (q x)) :
    ∀ t,phaseDefect q t≤depthValue M c n := by
  classical
  induction n generalizing d base q with
  | zero =>
    have h : d=diagonalDepth M:=by omega
    subst d
    exact False.elim (depth_base_vacuous ν M c hM base B)
  | succ n ih =>
    have hdc : d≤diagonalDepth M:=by omega
    have hdnext : d+1≤diagonalDepth M:=by omega
    have hgood x := robust_depth_base_signal_good ν M c d hM hc hc1 hdc hν θ hθm hθ ω hω hω1 hne
        base B x
    have he := diagonalClip_pos M hM
    have he1 : diagonalClip M≤1 := diagonalClip_le_one M hM
    have hclip : (⌊M/m8eta M⌋₊:ℝ)*diagonalClip M≤m8delta M :=
      (diagonal_level_clip M ⌊M/m8eta M⌋₊ hM (by unfold levelCap;omega)).trans (by
        have h : 0<m8delta M:=by unfold m8delta;positivity
        linarith)
    obtain ⟨L,hL,hLen,hNo,hClosed,nCover,hnCover,s,hs,hcover⟩ :=
      actual_std_terminal_cover ν θ base q M c (diagonalLambda M c) (diagonalClip M)
      (1/20) (diagonalR M c) (diagonalQ0 M) hM hc hc1
      (diagonalLambda_pos M c hM hc) he he1 (diagonal_lambda_ordinary_cap M c hM) hclip
      (by norm_num) hν hθm hθ B.measurable B.bounds (fun x=>(hgood x).2)
      hq harg (fun x=>(hgood x).1) le_rfl
    have child (V : Finset (Fin L.length)) (hv : V.card≤diagonalQ0 M) (hne : V.Nonempty) :
        DepthBase ν M c (d+1) (rawMask base L V) :=
      child_depth_base ν M c d hM hc base B L hL.masks hL.witnesses V hne hv
    have rank (A : Finset (Fin L.length)) : (accepted ν base L (1/20) A).card≤diagonalDepth M :=
      depth_accepted_rank ν M c d hM base B L hL.masks A
    have hq0 : diagonalDepth M≤diagonalQ0 M := by unfold diagonalQ0;omega
    have existsPhase (V : Finset (Fin L.length)) (hv : V.card≤diagonalQ0 M) :
        ∃ p : ℝ→ℝ,UniformContinuous p ∧
          (∀ x,rawSignal ν θ (rawMask base L V) x =
            (‖rawSignal ν θ (rawMask base L V) x‖:ℂ)*phaseExp (p x)) := by
      by_cases hV : V=∅
      · subst V
        exact ⟨q,hq,by simpa only [rawMask_empty] using harg⟩
      · obtain ⟨p,hp,ha,_,_⟩:=robust_depth_base_phase_exists ν M c (d+1) hM hc hc1 hdnext hν θ hθm
            hθ ω hω hω1 hne
          (rawMask base L V) (child V hv (Finset.nonempty_iff_ne_empty.mpr hV))
        exact ⟨p,hp,ha⟩
    let p (V : Finset (Fin L.length)) : ℝ→ℝ :=
      if V=∅ then q else if hV : V.card≤diagonalQ0 M then Classical.choose (existsPhase V hV) else
          fun _=>0
    have hp0 : p ∅=q:=by simp [p]
    have hp (V : Finset (Fin L.length)) : UniformContinuous (p V) := by
      by_cases hV : V=∅
      · simpa [p,hV] using hq
      · by_cases hv : V.card≤diagonalQ0 M
        · simp only [p,ite_eq_right hV,dite_eq_left hv]
          exact (Classical.choose_spec (existsPhase V hv)).1
        · simp only [p,ite_eq_right hV,dite_eq_right hv]
          exact uniformContinuous_const
    have hpr (V : Finset (Fin L.length)) (hv : V.card≤diagonalQ0 M) :
        ∀ x,rawSignal ν θ (rawMask base L V) x =
          (‖rawSignal ν θ (rawMask base L V) x‖:ℂ)*phaseExp (p V x) := by
      by_cases hV : V=∅
      · subst V
        simpa only [rawMask_empty,hp0] using harg
      · simp only [p,ite_eq_right hV,dite_eq_left hv]
        exact (Classical.choose_spec (existsPhase V hv)).2
    have hnorm (V : Finset (Fin L.length)) (hv : V.card≤diagonalQ0 M) (x : ℝ) :
        3/4≤‖rawSignal ν θ (rawMask base L V) x‖ := by
      by_cases hV : V=∅
      · subst V
        simpa only [rawMask_empty] using (hgood x).1
      · exact (robust_depth_base_signal_good ν M c (d+1) hM hc hc1 hdnext hν θ hθm hθ ω hω hω1 hne _
          (child V hv (Finset.nonempty_iff_ne_empty.mpr hV)) x).1
    have hnormalized (V : Finset (Fin L.length)) (hv : V.card≤diagonalQ0 M) (x : ℝ) :
        phaseExp (p V x)=maskedFourier ν θ (fun y=>(rawMask base L V y:ℂ)) x /
          (‖maskedFourier ν θ (fun y=>(rawMask base L V y:ℂ)) x‖:ℂ) := by
      change phaseExp (p V x)=rawSignal ν θ (rawMask base L V) x /
          (‖rawSignal ν θ (rawMask base L V) x‖:ℂ)
      have hden : (‖rawSignal ν θ (rawMask base L V) x‖:ℂ)≠0 := by
        exact_mod_cast (show ‖rawSignal ν θ (rawMask base L V) x‖≠0 by linarith [hnorm V hv x])
      apply (eq_div_iff hden).mpr
      rw [mul_comm]
      exact (hpr V hv x).symm
    have hdef (A : Finset (Fin L.length)) (hA : accepted ν base L (1/20) A≠∅) :
        ∀ t,phaseDefect (p (accepted ν base L (1/20) A)) t≤depthValue M c n := by
      let V:=accepted ν base L (1/20) A
      have hv : V.card≤diagonalQ0 M:=(rank A).trans hq0
      exact ih (d+1) (by omega) (rawMask base L V)
        (child V hv (Finset.nonempty_iff_ne_empty.mpr hA)) (p V) (hp V) (hpr V hv)
    have hr : M/(1/20:ℝ)≤(diagonalDepth M:ℝ) := by
      unfold diagonalDepth
      push_cast
      have H:=Nat.lt_floor_add_one (20*M)
      linarith
    have hbud : depthClip M d+((4*diagonalDepth M+2:ℕ):ℝ)*
        (((levelCap M:ℝ)+1)*diagonalClip M)≤1 := by
      have H:=depthClip_add_budget M d hM hdc
      have hδ:=m8delta_le_one M hM
      change depthClip M d+((diagonalQ0 M:ℕ):ℝ)*rowClip M≤1
      linarith
    have hB : (((diagonalDepth M+1)*(levelCap M*diagonalR M c+1)^diagonalDepth M:ℕ):ℝ)≤diagonalB M
        c := by
      have H:=diagonalB_enough M c hM (diagonalJ M c) le_rfl
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,diagonalJ] using H
    have hN : ¬SeparatedIn (concreteHit ν θ base L (4*diagonalDepth M+2) M)
        (phaseDefect (p ∅)) (2*Real.pi) (diagonalN M c) := by
      simpa only [hp0,diagonalQ0,diagonalN,diagonalT,diagonalJ] using hNo
    have out := robust_terminal_grouped_step ν θ base M (diagonalLambda M c) (diagonalClip M) (1/20)
      (depthClip M d) (diagonalR M c) (diagonalDepth M) L hM (by norm_num) (by norm_num)
      hr hν (diagonalLambda_pos M c hM hc).le (diagonal_lam_small M c hM hc.le hc1) he.le
      (depthClip_nonneg M d hM) hbud hθm hθ B.measurable B.bounds hL ω hω hω1 hne hcmp B.atzero
          B.witness
      p hp hnormalized (depthValue M c n) (2*Real.pi) (diagonalB M c)
      (depthValue_nonneg M c hM n) (by positivity [Real.pi_pos]) hB hdef (diagonalN M c) hN
    intro t
    have H:=out t
    rw [hp0] at H
    rw [depthValue]
    apply H.trans
    unfold diagonalA
    apply mul_le_mul_of_nonneg_left _
    · unfold diagonalB
      positivity
    · have H:=group_D_le_diagonalD M hM
      nlinarith only [H]

theorem actual_depth_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (n d : ℕ) (hd : d + n = diagonalDepth M)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base)
    (q : ℝ → ℝ) (hq : UniformContinuous q)
    (harg : ∀ x, rawSignal ν θ base x = (‖rawSignal ν θ base x‖ : ℂ) * phaseExp (q x)) :
    ∀ t,phaseDefect q t≤depthValue M c n := by
  refine actual_depth_bound_of_nearunit ν M c hM hc hc1 hν θ hθm hθ 0 le_rfl
    (by norm_num) ?_ (robust_comparison_of_unimodular ν θ M hM hθm hθ hunit)
    n d hd base B q hq harg
  intro x
  simp only [hunit x, sub_self, abs_zero, le_refl]

/-- Universal explicit constant from the fully instantiated diagonal recursion. -/
def realLineConstant : ℝ := 84*(diagonalConstant (1/10^6) (8*Real.pi))^4

theorem realLineConstant_ge_one : 1≤realLineConstant := by
  unfold realLineConstant diagonalConstant
  have h : 0≤Real.exp 12:=Real.exp_nonneg _
  have hC : (1:ℝ)≤10^9*(1+1/(1/10^6:ℝ)^2+Real.exp 12+8*Real.pi):=by
    norm_num
    nlinarith [Real.pi_pos]
  have hp := one_le_pow₀ (n:=4) hC
  linarith

/-- Actual real-line theorem: the phase and finite measure are arbitrary.
No selector, gate, geometry, topology, recurrence or analytic inequality
is assumed beyond the stated observation and mass conditions. -/
theorem real_line_m8 (M : ℝ) (p : ℝ → ℝ) (hM : 1 ≤ M)
    (hMass : ν Set.univ ≤ ENNReal.ofReal M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hp : UniformContinuous p)
    (hphase : ∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x) :
    ∀ t, Real.log (2+phaseDefect p t)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let c : ℝ:=1/10^6
  have hc : 0<c:=by norm_num [c]
  have hc1 : c≤1/10^6:=le_rfl
  have hν : ν.real Set.univ≤M := by
    unfold Measure.real
    simpa [ENNReal.toReal_ofReal (show 0≤M by linarith)] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hMass
  have hunit (x : ℝ) : ‖maskedFourier ν θ (fun _=>1) x‖=1:=by
    rw [←hphase]
    unfold phaseExp
    rw [Complex.norm_exp]
    simp
  have harg (x : ℝ) : rawSignal ν θ (fun _=>1) x=
      (‖rawSignal ν θ (fun _=>1) x‖:ℂ)*phaseExp (p x) := by
    change maskedFourier ν θ (fun _=>1) x =
      (‖maskedFourier ν θ (fun _=>1) x‖:ℂ)*phaseExp (p x)
    rw [hunit,Complex.ofReal_one,one_mul, hphase]
  have H:=actual_depth_bound ν M c hM hc hc1 hν θ hθm hθ hunit
    (diagonalDepth M) 0 (by simp) (fun _=>1) (depth_base_zero ν M c hν) p hp harg
  have Hrec:=diagonal_recursion_m8 M c (8*Real.pi) hM hc (by positivity [Real.pi_pos])
    (depthValue M c) le_rfl (depthValue_nonneg M c hM) (fun _=>le_rfl)
  intro t
  apply le_trans _ Hrec
  apply Real.log_le_log
  · have h := defect_nonneg p hp t
    linarith
  · linarith only [H t]

end FourierDiagonalInduction


end
end FourierBank
