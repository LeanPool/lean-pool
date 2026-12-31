/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.PhaseDefectBridge
public import LeanPool.BeurlingHelson.UniformPhaseLift
public import LeanPool.BeurlingHelson.LogLift

/-! # Global phase defect of a real function -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierGlobalDefect
open FourierHitCover
open Set
open scoped ENNReal

/-- The extended supremum of the real per-shift defects. When each shift's range of
increment differences is bounded above, as for a uniformly continuous phase, the
supremum across shifts can still be infinite. -/
def extendedDefect (p : ℝ → ℝ) : ℝ≥0∞ := ⨆ t, ENNReal.ofReal (phaseDefect p t)

/-- The supremum over all shifts `t` of the phase defect of `p`. -/
def globalDefect (p : ℝ → ℝ) : ℝ := sSup (Set.range (phaseDefect p))

theorem bounded_range (p : ℝ → ℝ) (C : ℝ) (H : ∀ t, phaseDefect p t ≤ C) :
    BddAbove (Set.range (phaseDefect p)) := ⟨C,fun _ ⟨t,ht⟩=>ht ▸ H t⟩

theorem global_le (p : ℝ → ℝ) (C : ℝ) (H : ∀ t, phaseDefect p t ≤ C) :
    globalDefect p≤C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact H t

theorem defect_le_global (p : ℝ → ℝ) (H : BddAbove (Set.range (phaseDefect p))) (t : ℝ) :
    phaseDefect p t≤globalDefect p := le_csSup H (Set.mem_range_self t)

theorem extended_le_iff (p : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    extendedDefect p≤ENNReal.ofReal C ↔ ∀ t,phaseDefect p t≤C := by
  unfold extendedDefect
  rw [iSup_le_iff]
  exact forall_congr' (fun t=>ENNReal.ofReal_le_ofReal_iff hC)

theorem global_nonneg (p : ℝ → ℝ) (hp : UniformContinuous p)
    (H : BddAbove (Set.range (phaseDefect p))) : 0≤globalDefect p :=
  (defect_nonneg p hp 0).trans (defect_le_global p H 0)

theorem real_extended_equivalence (p : ℝ → ℝ) (hp : UniformContinuous p)
    (H : BddAbove (Set.range (phaseDefect p))) :
    extendedDefect p=ENNReal.ofReal (globalDefect p) := by
  have hD := global_nonneg p hp H
  apply le_antisymm
  · exact (extended_le_iff p _ hD).mpr (defect_le_global p H)
  · have hfin : extendedDefect p<⊤ :=
      lt_of_le_of_lt ((extended_le_iff p _ hD).mpr (defect_le_global p H)) ENNReal.ofReal_lt_top
    have hpoint (t:ℝ) : phaseDefect p t≤(extendedDefect p).toReal := by
      have h := le_iSup (fun s=>ENNReal.ofReal (phaseDefect p s)) t
      have hh := ENNReal.toReal_mono hfin.ne h
      rwa [ENNReal.toReal_ofReal (defect_nonneg p hp t)] at hh
    have h := ENNReal.ofReal_le_ofReal (global_le p _ hpoint)
    simpa only [ENNReal.ofReal_toReal hfin.ne] using h

theorem global_zero_iff_affine (p : ℝ → ℝ) (hp : UniformContinuous p)
    (H : BddAbove (Set.range (phaseDefect p))) :
    globalDefect p=0 ↔ ∃ a b:ℝ,∀ x,p x=a*x+b := by
  constructor
  · intro h
    apply zero_defect_affine p hp
    intro t
    exact le_antisymm (h ▸ defect_le_global p H t) (defect_nonneg p hp t)
  · intro ha
    have hh := affine_zero_defect p hp ha
    exact le_antisymm (global_le p 0 (fun t=>(hh t).le)) (global_nonneg p hp H)

theorem global_scale (p : ℝ → ℝ) (hp : UniformContinuous p)
    (H : BddAbove (Set.range (phaseDefect p))) (c : ℝ) :
    globalDefect (fun x=>c*p x)=|c| *globalDefect p := by
  have hu := uniform_scaled p hp c
  have hb (t:ℝ) : phaseDefect (fun x=>c*p x) t≤|c| *globalDefect p := by
    rw [defect_scale p hp]
    exact mul_le_mul_of_nonneg_left (defect_le_global p H t) (abs_nonneg c)
  have HS := bounded_range (fun x=>c*p x) _ hb
  apply le_antisymm (global_le _ _ hb)
  by_cases hc:c=0
  · simpa [hc] using global_nonneg (fun x=>c*p x) hu HS
  have hc' : 0 < |c| :=abs_pos.mpr hc
  have h : globalDefect p≤globalDefect (fun x=>c*p x)/|c| := by
    apply global_le
    intro t
    apply (le_div_iff₀ hc').mpr
    have hh := defect_le_global (fun x=>c*p x) HS t
    rw [defect_scale p hp] at hh
    rwa [mul_comm]
  have hh := (le_div_iff₀ hc').mp h
  rwa [mul_comm] at hh

theorem log_global_of_pointwise (p : ℝ → ℝ) (hp : UniformContinuous p) (C : ℝ)
    (H : ∀ t, phaseDefect p t ≤ C) :
    Real.log (2+globalDefect p)≤Real.log (2+C) :=
  Real.log_le_log (by linarith [global_nonneg p hp (bounded_range p C H)])
      (by linarith [global_le p C H])

/-- Every continuous normalized lift of a uniformly continuous nonvanishing
signal with a uniform positive lower norm is uniformly continuous. -/
theorem normalized_uniform_lift_exists (f : ℝ → ℂ) (hf : UniformContinuous f)
    (m : ℝ) (hm : 0 < m) (hb : ∀ x, m ≤ ‖f x‖) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧ (∀ x,phaseExp (p x)=f x/(‖f x‖:ℂ)) := by
  obtain ⟨p,hp,harg⟩:=continuous_argument_real f hf.continuous
      (fun x=>norm_pos_iff.mp (hm.trans_le (hb x)))
  exact ⟨p,uniform_nonzero_signal_phase p f hp hf m hm hb harg,harg⟩

theorem lift_difference_constant (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (he : ∀ x, phaseExp (p x) = phaseExp (q x)) :
    ∀ x,p x-p 0=q x-q 0 := by
  intro x
  have h := edge_lift_increment_unique (fun t=>p (t*x)) (fun t=>q (t*x))
    (hp.comp (continuous_id.mul continuous_const)).continuousOn
    (hq.comp (continuous_id.mul continuous_const)).continuousOn
    (fun t _=>he (t*x))
  simpa only [one_mul,zero_mul] using h

theorem same_phase_defect (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (he : ∀ x, phaseExp (p x) = phaseExp (q x)) (t : ℝ) :
    phaseDefect p t=phaseDefect q t := by
  have h := lift_difference_constant p q hp hq he
  have hi (x:ℝ) : incr p t x=incr q t x := by
    unfold incr
    linarith only [h (x+t),h x]
  simp only [phaseDefect,hi]

theorem normalized_lift_unique (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (he : ∀ x, phaseExp (p x) = phaseExp (q x)) (h0 : p 0 = q 0) :
    p=q := by
  funext x
  linarith only [lift_difference_constant p q hp hq he x,h0]

end FourierGlobalDefect

end
end FourierBank
