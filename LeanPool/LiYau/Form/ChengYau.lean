/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicAP
public import LeanPool.LiYau.Form.Stationary
public import LeanPool.LiYau.Form.WeakLocalLY

/-! # The Cheng–Yau estimate for arbitrary representatives of positive weakly harmonic functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

/-- The estimate by itself, used in the reverse implication and for time changes. -/
def HasCYBound (R C : ℝ) : Prop :=
  ∀ (z : X) (r : ℝ), 0 < r → r ≤ R → ∀ u : X → ℝ,
    D.WeakPoisson (ball z (2*r)) u (fun _ => 0) →
    (∀ᵐ y ∂μ, y ∈ ball z (2*r) → 0 < u y) →
    ∀ᵐ y ∂μ.restrict (ball z r), √(h.localGamma d (fun x => log (u x)) y) ≤ C/r

/-- Condition C(ii) includes membership on 2B and the gradient bound on B. -/
def HasCY (R C : ℝ) : Prop :=
  ∀ (z : X) (r : ℝ), 0 < r → r ≤ R → ∀ u : X → ℝ,
    D.WeakPoisson (ball z (2*r)) u (fun _ => 0) →
    (∀ᵐ y ∂μ, y ∈ ball z (2*r) → 0 < u y) →
    D.LocalDomain (ball z (2*r)) (Real.log ∘ u) ∧
    ∀ᵐ y ∂μ.restrict (ball z r), √(h.localGamma d (Real.log ∘ u) y) ≤ C/r

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem HasCY.bound (Y : h.HasCY d R C) : h.HasCYBound d R C :=
  fun z r hr j u e n => (Y z r hr j u e n).2

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem HasCY.mono (Y : h.HasCY d R c) (l : c ≤ C) : h.HasCY d R C := by
  intro z r hr j u e n
  obtain ⟨dom, bound⟩ := Y z r hr j u e n
  exact ⟨dom, bound.mono fun _ hx => hx.trans (div_le_div_of_nonneg_right l hr.le)⟩

include d m in
/-- A positive weakly harmonic function has a logarithm in the local form domain on
the entire open set. The positive continuous version is needed only on each patch. -/
theorem harmonic_log_local {U : Set X} {u : X → ℝ} (phi : D.WeakPHI R C)
    (hR : 0 < R) (hc : 0 < C) (o : IsOpen U) (q : D.WeakPoisson U u (fun _ => 0))
    (n : ∀ᵐ y ∂μ, y ∈ U → 0 < u y) : D.LocalDomain U (Real.log ∘ u) := by
  let : ProperSpace X := h.intrinsic_proper d m
  intro x hx
  obtain ⟨V,oV,sub,cl,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=x)) o (singleton_subset_iff.mpr hx)
  have hxV : x ∈ V := sub (mem_singleton x)
  obtain ⟨a,E,L⟩ := q.harmonic_patch oV ⟨x,hxV⟩ k cl
  have E' := (ae_restrict_iff' oV.measurableSet).mp E
  obtain ⟨v,hv,cv,pp⟩ := stationary_positive h phi hR hc oV L (by
    filter_upwards [n,E'] with y hy he hyV
    rw [he hyV]
    exact hy (cl (subset_closure hyV)))
  have lv : D.LocalDomain V v := fun y hy => ⟨V,oV,hy,a,(ae_restrict_iff' oV.measurableSet).mp hv⟩
  have dom := (h.localGamma_chain_on d oV (S := Ioi (0:ℝ)) isOpen_Ioi pp
    (φ := Real.log) (φ' := fun z => z⁻¹)
    (fun z hz => Real.hasDerivAt_log (ne_of_gt hz))
    (continuousOn_id.inv₀ (fun _ hz => ne_of_gt hz)) cv lv).1
  have eq : (Real.log ∘ v) =ᵐ[μ.restrict V] (Real.log ∘ u) := by
    filter_upwards [hv,E] with y hy he
    exact congrArg Real.log (hy.symm.trans he)
  exact (dom.congr_open oV eq) x hxV

namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

theorem wbe_cheng_yau : h.HasCY d R (2*√(reverseCost hc hC)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  intro z r hr j u e n
  have phi := K.wbe_weak_phi h d m hc Dbl hC W hR
  have pos := lt_of_lt_of_le one_pos (le_max_left 1 (phiCost hc hC))
  refine ⟨h.harmonic_log_local d m phi hR pos isOpen_ball e n, ?_⟩
  apply patch_ae
  intro o ho
  have i : closure (ball o r) ⊆ ball z (2*r) := by
    intro x hx
    rw [mem_ball] at ho ⊢
    linarith [mem_closedBall.mp (closure_ball_subset_closedBall hx),dist_triangle x o z]
  have compactClosure :=
    (isCompact_closedBall o r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  obtain ⟨a,E,L⟩ := e.harmonic_patch isOpen_ball (nonempty_ball.mpr hr) compactClosure i
  have d₀ := (ae_restrict_iff' measurableSet_ball).mp E
  obtain ⟨v,hv,cv,pp⟩ := stationary_positive h phi hR pos isOpen_ball L (by
      filter_upwards [n,d₀] with x hx hx' hxo
      rw [hx' hxo]
      exact hx (i (subset_closure hxo)))
  have S := stationary_classical hv cv L
  have k : closedBall o (r/2) ⊆ ball o r := closedBall_subset_ball (by linarith)
  have f : D.LocalSol (cyl 0 o (r/2)) (fun _ => v) (fun _ _ => 0) :=
    ⟨univ,ball o r,isOpen_univ,isOpen_ball,fun _ hx => ⟨trivial,k hx.2⟩,S⟩
  have A := K.wbe_local_LY h d m hc Dbl hC W hR (by positivity) (by linarith) f
    (fun q hq => pp _ (k hq.2)) (s:=0) (by nlinarith) le_rfl
  have H := h.localGamma_local d (f:=log ∘ u) (g:=fun y => log (v y))
    (c:=0) (isOpen_ball (x:=o) (ε:=r)) (by
      filter_upwards [d₀,(ae_restrict_iff' measurableSet_ball).mp hv] with y hy hy' hy₀
      rw [Function.comp_apply,← hy hy₀,← hy' hy₀,add_zero])
  refine ⟨ball o (r/2/4),isOpen_ball,mem_ball_self (by positivity),?_⟩
  filter_upwards [A,ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : r/2/4 ≤ r)) H] with y hy he
  rw [he]
  simp only [zero_div,mul_zero,sub_zero] at hy
  refine (sqrt_le_sqrt hy).trans_eq ?_
  rw [sqrt_div' _ (sq_nonneg _),sqrt_sq (by positivity)]
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
