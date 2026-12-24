/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpBounded
public import LeanPool.LiYau.Form.BoundedLift
public import LeanPool.LiYau.Form.ClosedLevel

/-! # Same-set jump bound for arbitrary local representatives -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}

variable (d : h.EnergyDominant) {M : ℝ}

include o in
omit [μ.IsOpenPosMeasure] in
theorem jump_approx (hf : D.LocalDomain V f) (k : IsCompact (closure U))
    (i : closure U ⊆ V) (n : ℕ) :
    ∃ a : F, (∀ᵐ x ∂μ, |D.j a x| ≤ (2:ℝ)*n) ∧ (∀ᵐ x ∂μ.restrict U,
      D.j a x = min ((2:ℝ)*n) (max (f x - -(n:ℝ)) 0)) ∧
      h.formGamma d a ≤ᵐ[μ.restrict U] h.localGamma d f := by
  obtain ⟨l,r⟩ := h.localGamma_trunc d hf (-(n:ℝ)) (show (0:ℝ) ≤ (2:ℝ)*n by positivity)
  have b (x : X) : |min ((2:ℝ)*n) (max (f x - -(n:ℝ)) 0)| ≤ (2:ℝ)*n := by
    rw [abs_of_nonneg (le_min (by positivity) (le_max_right _ _))]
    exact min_le_left _ _
  obtain ⟨g,u,e,c,j⟩ := h.bounded_extension l b (by positivity) k i
  have q : ∀ᵐ x ∂μ, x ∈ U → D.j u x = min ((2:ℝ)*n) (max (f x - -(n:ℝ)) 0) :=
    e.mono (fun _ hx y => hx.trans (j (subset_closure y)))
  refine ⟨u,e.mono (fun x hx => by rw [hx];exact c x),
    (ae_restrict_iff' o.measurableSet).mpr q,?_⟩
  exact (h.localGamma_rep d o q).symm.le.trans
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans i) r)

theorem energy (k : IsCompact (closure U)) (i : closure U ⊆ V)
    (hf : D.LocalDomain V f) (ht : 0 < t) :
    R.jumpIntegral t f ≤ ENNReal.ofReal (2*t) *
      ∫⁻ x in U, ENNReal.ofReal (h.localGamma d f x) ∂μ := by
  choose a b e r using jump_approx (o := o) d hf k i
  let g (n : ℕ) (x : X) := D.j (a n) x - n
  have l : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_all_iff.mpr e] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)] with n hn
    unfold g
    rw [hx n,max_eq_left (by linarith [(abs_le.mp hn).1]),
      min_eq_right (by linarith [(abs_le.mp hn).2])]
    ring
  apply (R.jump_fatou (a :=
    g) (fun n => (Lp.stronglyMeasurable _).measurable.sub measurable_const) l).trans
  refine liminf_le_of_le (h := ?_)
  intro y hy
  obtain ⟨n,hn⟩ := hy.exists
  apply hn.trans
  have j : R.jumpIntegral t (g n) = R.jumpIntegral t (D.j (a n)) := by
    simp only [jumpIntegral,g,sub_sub_sub_cancel_right]
  rw [j]
  apply (R.jump_bounded d (b n) (by positivity)
    ((measure_mono subset_closure).trans_lt k.measure_lt_top) ht).trans
  rw [ENNReal.ofReal_mul (by positivity),← h.formGamma_lintegral d]
  exact mul_le_mul_right (lintegral_mono_ae ((r n).mono fun _ hx =>
    ENNReal.ofReal_le_ofReal hx)) _

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
