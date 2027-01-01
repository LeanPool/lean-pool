/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.PDE
public import LeanPool.LiYau.OU.Smoothing
public import LeanPool.LiYau.Form.HeatUniqueness

/-! # Identifying the Mehler evolution with the Dirichlet heat flow on a core -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff
namespace LiYau.OU
noncomputable section

theorem heat_core {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    {w : H} (e : ⇑w =ᵐ[γ] f) {t : ℝ} (h : 0 < t) :
    ⇑(dir.heat t w) =ᵐ[γ] P t f := by
  obtain ⟨B,b⟩ := bounded c.continuous k
  obtain ⟨C,d⟩ := derivative_bound c k
  have m (r) (i : 0 < r) : MemLp (P r f) 2 γ :=
    MemLp.of_bound (smooth i c k).continuous.aestronglyMeasurable B (ae_of_all _ (b r i))
  let u := fun r => if i : 0 < r then (m r i).toLp _ else w
  have U (r) (i : 0 < r) : ⇑(u r) =ᵐ[γ] P r f := by
    rw [show u r = _ from dite_eq_left i]
    exact (m r i).coeFn_toLp
  let M := fun x : ℝ => C + ‖x‖ * C
  have L : MemLp M 2 γ := (memLp_const C).add
    ((memLp_id_gaussianReal' 2 (by norm_num) (μ:=0) (v:=1)).norm.mul_const C)
  have D₀ (r) (i : 0 < r) (x) : ‖generator (P r f) x‖ ≤ M x := by
    unfold generator
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (d r i x).2 (mul_le_mul_of_nonneg_left (d r i x).1 (norm_nonneg _))
  have E (r) (i : 0 < r) : ∃ v, D.HasOperator (u r) v ∧ HasDerivAt u (-v) r := by
    have S := smooth i c k
    have G := (contDiff_infty_iff_deriv.mp S).2
    have Y := G.continuous_deriv (by simp)
    have J : Continuous (generator (P r f)) := Y.sub (continuous_id.mul G.continuous)
    have N : MemLp (generator (P r f)) 2 γ :=
      L.mono' J.aestronglyMeasurable (ae_of_all _ (D₀ r i))
    have R : MemLp (deriv (P r f)) 2 γ :=
      MemLp.of_bound G.continuous.aestronglyMeasurable C (ae_of_all _ fun x => (d r i x).1)
    have Q : MemLp (deriv (deriv (P r f))) 2 γ :=
      MemLp.of_bound Y.aestronglyMeasurable C (ae_of_all _ fun x => (d r i x).2)
    refine ⟨-(N.toLp _),operator S (m r i) R Q (U r i) N.coeFn_toLp,?_⟩
    rw [neg_neg]
    exact Book.dominated_deriv (f:=fun r => P r f) (g:=fun r => generator (P r f))
      isOpen_Ioi (convex_Ioi (0:ℝ)) i L U N.coeFn_toLp (fun _ j => pde j c.continuous k) D₀
  have Z : u 0 = w := by simp [u]
  have cont : ContinuousOn u (Icc 0 t) := by
    intro r hr
    rcases hr.1.eq_or_lt with hr|hr
    · subst r
      apply ContinuousWithinAt.mono _ (show Icc 0 t ⊆ Ici 0 from fun _ H => H.1)
      rw [← insert_Ioi,continuousWithinAt_insert_self,ContinuousWithinAt,Z]
      exact Book.dominated (f:=fun r => P r f) (memLp_const B)
        (by filter_upwards [self_mem_nhdsWithin] with r hr;exact U r hr) e
        (by filter_upwards [self_mem_nhdsWithin] with r j;exact ae_of_all _ (b r j))
        (ae_of_all _ (initial c.continuous k))
    obtain ⟨_,_,a⟩ := E r hr
    exact a.continuousAt.continuousWithinAt
  have R := dir.strong_unique h cont (fun r hr => E r hr.1)
  rw [Z,sub_zero] at R
  rw [R]
  exact U t h
end
end LiYau.OU
