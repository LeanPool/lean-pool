/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaConstant

/-! # Strong locality for arbitrary global elements -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


omit [SigmaFinite μ] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] in
include h in
theorem clip_tendsto (u : F) (c : ℝ) (a : ℕ → F)
    (b : ∀ n, D.energy (a n) (a n) ≤ D.energy u u)
    (e : ∀ n, ∀ᵐ x ∂μ, |D.j (a n) x| ≤ (n : ℝ) + |c| ∧
      (|D.j u x| ≤ (n : ℝ) + |c| → D.j (a n) x = D.j u x)) :
    Tendsto a atTop (𝓝 u) := by
  refine h.graph_limit ?_ (tendsto_const_nhds (x := u)) b
  let f := fun (n : ℕ) (x : X) => (D.j (a n) x - D.j u x)^2
  have t (n : ℕ) := sq_L2 (D.j (a n) - D.j u) (Lp.coeFn_sub _ _)
  have l : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4*(D.j u x)^2)
      (fun n => (t n).1.1) (((sq_L2 (D.j u) EventuallyEq.rfl).1).const_mul _) ?_ ?_
    · intro n
      filter_upwards [e n] with x hx
      have j : |D.j (a n) x| ≤ |D.j u x| := by
        by_cases k : |D.j u x| ≤ (n:ℝ)+|c|
        · exact (congrArg abs (hx.2 k)).le
        exact hx.1.trans (le_of_not_ge k)
      have i := pow_le_pow_left₀ (abs_nonneg _) j 2
      rw [sq_abs,sq_abs] at i
      unfold f
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (D.j (a n) x + D.j u x)]
    filter_upwards [ae_all_iff.mpr e] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |D.j u x|)]
      with n hn
    unfold f
    rw [(hx n).2 (by linarith [abs_nonneg c]),sub_self,zero_pow (by decide : 2 ≠ 0)]
  rw [integral_zero] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have p := l.sqrt
  rw [Real.sqrt_zero] at p
  apply p.congr'
  filter_upwards with n
  exact (congrArg Real.sqrt (t n).2).trans (Real.sqrt_sq (norm_nonneg _))

omit [SigmaFinite μ] in
include h in
theorem clip_seq (u : F) (c : ℝ) :
    ∃ a : ℕ → F, Tendsto a atTop (𝓝 u) ∧ ∀ n, ∀ᵐ x ∂μ,
      |D.j (a n) x| ≤ (n:ℝ)+|c| ∧ (|D.j u x| ≤ (n:ℝ)+|c| → D.j (a n) x = D.j u x) := by
  choose a e b using fun n : ℕ => h.bounded_clip u (show 0 ≤ (n:ℝ)+|c| by positivity)
  exact ⟨a,h.clip_tendsto u c a b e,e⟩

variable {O : Set X} {u v : F} {c : ℝ}

theorem formGamma_const (ho : IsOpen O) (e : ∀ᵐ x ∂μ, x ∈ O → D.j u x = c) :
    ∀ᵐ x ∂μ.restrict O, h.formGamma d u x = 0 := by
  obtain ⟨a,l,b⟩ := h.clip_seq u c
  obtain ⟨p,_,t⟩ := h.formGamma_subseq d l
  have z (n) : ∀ᵐ x ∂μ.restrict O, h.formGamma d (a n) x = 0 := by
    apply h.formGamma_const_bounded d ho ((b n).mono fun _ hx => hx.1) (c := c)
    filter_upwards [e,b n] with x hx he hi
    exact (he.2 (by rw [hx hi]; simp)).trans (hx hi)
  filter_upwards [ae_restrict_of_ae t,ae_all_iff.mpr z] with x hx he
  exact tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds
    (Eventually.of_forall fun n => he (p n))

theorem formGamma_local (ho : IsOpen O) (e : ∀ᵐ x ∂μ, x ∈ O → D.j u x = D.j v x + c) :
    h.formGamma d u =ᵐ[μ.restrict O] h.formGamma d v := by
  have k : ∀ᵐ x ∂μ, x ∈ O → D.j (u-v) x = c := by
    rw [map_sub]
    filter_upwards [e,Lp.coeFn_sub (D.j u) (D.j v)] with x he hx hi
    rw [hx,Pi.sub_apply,he hi]
    ring
  filter_upwards [h.formGamma_const d ho k,ae_restrict_of_ae (h.formGamma_add d (u-v) v),
    ae_restrict_of_ae (h.formGamma_add d ((-1:ℝ) • (u-v)) u),
    ae_restrict_of_ae (h.formGamma_smul d (u-v) (-1))] with x hx ha hb hc
  rw [sub_add_cancel,hx,Real.sqrt_zero,zero_add] at ha
  rw [hc,hx,mul_zero,Real.sqrt_zero,zero_add,neg_one_smul,show -(u-v)+u = v by abel] at hb
  exact Real.sqrt_inj (h.formGamma_nonneg d _ _) (h.formGamma_nonneg d _ _) |>.mp
    (le_antisymm ha hb)

end
end LiYau.FormData.IsDirichlet
