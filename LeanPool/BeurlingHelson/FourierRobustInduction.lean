/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import LeanPool.BeurlingHelson.FourierRobustDepth
public import LeanPool.BeurlingHelson.FourierRobustGrouped
public import LeanPool.BeurlingHelson.FourierDiagonalDepth
public import LeanPool.BeurlingHelson.FourierStandardizedTerminal
public import LeanPool.BeurlingHelson.FourierTerminalGrouped
public import LeanPool.BeurlingHelson.FourierExactSeriesTransfer

/-! # Robust depth induction for positive measures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierRobustInduction
open MeasureTheory FourierDiagonalDepth FourierDiagonalCapacity FourierMaskList
open FourierMeasureTransfer FourierMeasureGates FourierHitCover FourierConcreteGates
open FourierStandardizedTerminal FourierTerminalGrouped FourierStandardizedHistory
open FourierTerminalCover FourierMassDrop FourierListCompression FourierSmoothSelfCharge
    FourierSmoothGate FourierActualScan FourierListTermination
open FourierExactSeriesTransfer FourierDiagonalInduction FourierRobustDepth FourierRobustGrouped
    FourierGlobalDefect

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem robust_actual_depth_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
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

theorem robust_positive_measure_global (M : ℝ) (hM : 1 ≤ M)
    (hMass : ν Set.univ ≤ ENNReal.ofReal M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (hcmp : RobustComparison ν θ M)
    (p : ℝ → ℝ) (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x /
      (‖maskedFourier ν θ (fun _ => 1) x‖ : ℂ)) :
    BddAbove (Set.range (phaseDefect p)) ∧
    Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let c : ℝ:=1/10^6
  have hc : 0<c:=by norm_num [c]
  have hc1 : c≤1/10^6:=le_rfl
  have hν : ν.real Set.univ≤M := by
    unfold Measure.real
    simpa [ENNReal.toReal_ofReal (show 0≤M by linarith)] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hMass
  have hbase := depth_base_zero ν M c hν
  have hg := robust_depth_base_signal_good ν M c 0 hM hc hc1 (Nat.zero_le _) hν θ hθm hθ ω hω hω1
      hne (fun _=>1) hbase
  have harg (x : ℝ) : rawSignal ν θ (fun _=>1) x =
      (‖rawSignal ν θ (fun _=>1) x‖:ℂ)*phaseExp (p x) := by
    change maskedFourier ν θ (fun _=>1) x =
      (‖maskedFourier ν θ (fun _=>1) x‖:ℂ)*phaseExp (p x)
    have hn : (‖maskedFourier ν θ (fun _=>1) x‖:ℂ)≠0 := by
      have hh := abs_le.mp (hne x)
      exact_mod_cast (show ‖maskedFourier ν θ (fun _=>1) x‖≠0 by linarith)
    rw [hphase]
    field_simp
  have hu := maskedFourier_uniformContinuous ν θ (fun _=>1) hθm measurable_const hθ (by intro;simp)
  have hpUC := uniform_nonzero_signal_phase p _ hp hu (3/4) (by norm_num)
    (fun x=>by change 3/4≤‖rawSignal ν θ (fun _=>1) x‖;exact (hg x).1) hphase
  have H:=robust_actual_depth_bound ν M c hM hc hc1 hν θ hθm hθ ω hω hω1 hne hcmp
    (diagonalDepth M) 0 (by simp) (fun _=>1) hbase p hpUC harg
  have Hrec:=diagonal_recursion_m8 M c (8*Real.pi) hM hc (by positivity [Real.pi_pos])
    (depthValue M c) le_rfl (depthValue_nonneg M c hM) (fun _=>le_rfl)
  have hD := bounded_range p _ H
  exact ⟨hD,(log_global_of_pointwise p hpUC _ H).trans Hrec⟩

end FourierRobustInduction

end
end FourierBank
