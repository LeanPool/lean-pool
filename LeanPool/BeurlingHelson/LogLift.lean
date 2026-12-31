/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! # Continuous logarithms and arguments -/

@[expose] public section
namespace FourierBank

open Set
namespace FourierHitCover

theorem continuous_log_exists {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (f : X → ℂ) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = f x := by
  have hUc : IsSimplyConnected (univ : Set X) := by
    exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  have hU₀ : (0:ℂ) ∉ f '' (univ : Set X) := by
    rintro ⟨x, hx, he⟩
    exact hn x he
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    hf.continuousOn hU₀
  exact ⟨g, continuousOn_univ.mp hg, fun x => he (mem_univ x)⟩

theorem continuous_argument_exists {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (f : X → ℂ) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ p : X → ℝ, Continuous p ∧ ∀ x,
      Complex.exp ((p x:ℂ)*Complex.I) = f x / (‖f x‖:ℂ) := by
  obtain ⟨g, hg, he⟩ := continuous_log_exists f hf hn
  refine ⟨fun x => (g x).im, Complex.continuous_im.comp hg, ?_⟩
  intro x
  have hh := Complex.re_add_im (g x)
  have hnorm : ‖f x‖ = Real.exp (g x).re := by rw [←he x,Complex.norm_exp]
  have hprod : Complex.exp ((g x).re:ℂ)*Complex.exp ((g x).im*Complex.I) = f x := by
    rw [← Complex.exp_add,hh,he]
  have hden : (‖f x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hn x)
  have hh2 : Complex.exp ((g x).re:ℂ) = (‖f x‖:ℂ) := by
    rw [hnorm,Complex.ofReal_exp]
  apply (eq_div_iff hden).mpr
  rw [mul_comm,←hh2,hprod]

theorem continuous_argument_real (f : ℝ → ℂ) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ p : ℝ→ℝ, Continuous p ∧ ∀ x,
      Complex.exp ((p x:ℂ)*Complex.I) = f x / (‖f x‖:ℂ) :=
  continuous_argument_exists f hf hn

/-- The projection of a real number onto the interval `[0,1]`. -/
def clamp01 (x : ℝ) := max 0 (min 1 x)
theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)
theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem clamp01_eq (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp only [clamp01,min_eq_right h.2,max_eq_right h.1]

theorem continuous_argument_square (F : ℝ × ℝ → ℂ)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F x ≠ 0) :
    ∃ p : ℝ×ℝ → ℝ, Continuous p ∧ ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      Complex.exp ((p x:ℂ)*Complex.I) = F x/(‖F x‖:ℂ) := by
  let c : ℝ×ℝ → ℝ×ℝ := fun x => (clamp01 x.1,clamp01 x.2)
  have hc : Continuous c := (continuous_clamp01.comp continuous_fst).prodMk
    (continuous_clamp01.comp continuous_snd)
  have hmem : ∀ x,c x∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := fun x =>
    ⟨clamp01_mem x.1,clamp01_mem x.2⟩
  have hF' : Continuous (F ∘ c) := hF.comp_continuous hc hmem
  obtain ⟨p,hp,he⟩ := continuous_argument_exists (F ∘ c) hF' (fun x => hn (c x) (hmem x))
  refine ⟨p,hp,?_⟩
  intro x hx
  have hcx : c x=x := Prod.ext (clamp01_eq x.1 hx.1) (clamp01_eq x.2 hx.2)
  simpa only [Function.comp_apply,hcx] using he x

theorem equal_phase_integer (p q : ℝ)
    (h : Complex.exp ((p : ℂ) * Complex.I) = Complex.exp ((q : ℂ) * Complex.I)) :
    ∃ n : ℤ, p-q=2*Real.pi*(n:ℝ) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n,?_⟩
  have hh := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.add_im] at hh
  linarith

theorem lattice_continuous_constant (d : ℝ → ℝ)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1))
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, d t = (n : ℝ)) :
    d 0=d 1 := by
  obtain ⟨a,ha⟩ := hl 0 (by simp)
  obtain ⟨b,hb⟩ := hl 1 (by simp)
  by_contra! h
  have hab : a≠b := by intro e; apply h; rw [ha,hb,e]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hstep : a+1≤b := by omega
    have hr : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast hstep
    have hm : (a:ℝ)+1/2∈Icc (d 0) (d 1) := by rw [ha,hb]; constructor <;> linarith
    obtain ⟨t,ht,hte⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hd hm
    obtain ⟨n,hn⟩ := hl t ht
    rw [hn] at hte
    have hn1 : a<n := by exact_mod_cast (show (a:ℝ)<(n:ℝ) by linarith)
    have hn2 : n<a+1 := by exact_mod_cast (show (n:ℝ)<(a:ℝ)+1 by linarith)
    omega
  · have hstep : b+1≤a := by omega
    have hr : (b:ℝ)+1≤(a:ℝ) := by exact_mod_cast hstep
    have hm : (b:ℝ)+1/2∈Icc (d 1) (d 0) := by rw [ha,hb]; constructor <;> linarith
    obtain ⟨t,ht,hte⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) hd hm
    obtain ⟨n,hn⟩ := hl t ht
    rw [hn] at hte
    have hn1 : b<n := by exact_mod_cast (show (b:ℝ)<(n:ℝ) by linarith)
    have hn2 : n<b+1 := by exact_mod_cast (show (n:ℝ)<(b:ℝ)+1 by linarith)
    omega

theorem edge_lift_increment_unique (p q : ℝ → ℝ)
    (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    (he : ∀ x ∈ Icc (0 : ℝ) 1,
      Complex.exp ((p x : ℂ) * Complex.I) = Complex.exp ((q x : ℂ) * Complex.I)) :
    p 1-p 0 = q 1-q 0 := by
  let d : ℝ→ℝ := fun t => (p t-q t)/(2*Real.pi)
  have hd : ContinuousOn d (Icc (0:ℝ) 1) := (hp.sub hq).div_const _
  have hpi : 2*Real.pi ≠ 0 := by positivity
  have hl : ∀ t∈Icc (0:ℝ) 1, ∃ n : ℤ, d t=(n:ℝ) := by
    intro t ht
    obtain ⟨n,hn⟩ := equal_phase_integer _ _ (he t ht)
    refine ⟨n, ?_⟩
    dsimp [d]
    rw [hn,mul_comm, mul_div_cancel_right₀ _ hpi]
  have h := lattice_continuous_constant d hd hl
  dsimp [d] at h
  have hh := (div_left_inj₀ hpi).mp h
  linarith

/-- Nonvanishing on the entire square forces exact equality of the
two edge-increment sums for arbitrary continuous lifts on each edge. -/
theorem square_edge_coherence
    (F : ℝ × ℝ → ℂ)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F x ≠ 0)
    (bottom right left top : ℝ → ℝ)
    (hb : ContinuousOn bottom (Icc (0 : ℝ) 1))
    (hr : ContinuousOn right (Icc (0 : ℝ) 1))
    (hl : ContinuousOn left (Icc (0 : ℝ) 1))
    (ht : ContinuousOn top (Icc (0 : ℝ) 1))
    (heb : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp ((bottom t : ℂ) * Complex.I) = F (t, 0) /
        (‖F (t, 0)‖ : ℂ))
    (her : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp ((right t : ℂ) * Complex.I) = F (1, t) /
        (‖F (1, t)‖ : ℂ))
    (hel : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp ((left t : ℂ) * Complex.I) = F (0, t) /
        (‖F (0, t)‖ : ℂ))
    (het : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp ((top t : ℂ) * Complex.I) = F (t, 1) /
        (‖F (t, 1)‖ : ℂ)) :
    (bottom 1-bottom 0)+(right 1-right 0)=(left 1-left 0)+(top 1-top 0) := by
  obtain ⟨p,hp,he⟩ := continuous_argument_square F hF hn
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := by simp
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by simp
  have e1 := edge_lift_increment_unique bottom (fun t => p (t,0)) hb
    (hp.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => (heb t ht).trans (he (t,0) ⟨ht,h0⟩).symm)
  have e2 := edge_lift_increment_unique right (fun t => p (1,t)) hr
    (hp.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => (her t ht).trans (he (1,t) ⟨h1,ht⟩).symm)
  have e3 := edge_lift_increment_unique left (fun t => p (0,t)) hl
    (hp.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => (hel t ht).trans (he (0,t) ⟨h0,ht⟩).symm)
  have e4 := edge_lift_increment_unique top (fun t => p (t,1)) ht
    (hp.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => (het t ht).trans (he (t,1) ⟨ht,h1⟩).symm)
  linarith

end FourierHitCover

end FourierBank
