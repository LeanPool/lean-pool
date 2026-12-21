/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SolClass
public import LeanPool.LiYau.Form.SliceWeak
public import LeanPool.LiYau.Form.Harnack
public import LeanPool.LiYau.PHIWeak

/-! # Regular solutions satisfy the integrated equation on their full neighborhood -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [SecondCountableTopology X] [BorelSpace X]
  {I : Set ℝ} {U : Set X} {v vt : ℝ → X → ℝ}

theorem ClassicalOn.weak (q : D.ClassicalOn I U v vt) (hi : IsOpen I) (ho : IsOpen U) :
    D.Weak I U v := by
  constructor
  · apply measurable_of_restrict_of_restrict_compl (hi.prod ho).measurableSet
    · convert q.cont.1.domRestrict.measurable using 1
      ext x
      exact indicator_of_mem x.property _
    · convert (measurable_const (a:=(0:ℝ))) using 1
      ext x
      exact indicator_of_notMem x.property _
  intro J hj _ j V hv k l
  obtain ⟨f,w⟩ := q.2 V hv k l
  have cg : ContDiffOn ℝ 1 (deriv f) I := w.smooth.deriv_of_isOpen hi (by simp)
  exact patch_of_slice hj (f:=f) (g:=deriv f)
    (Eventually.of_forall fun t ht =>
      (ae_restrict_iff' hv.measurableSet).mp (w.matches_on t (j ht)))
    (fun t ht => w.diff hi (j ht))
    (cg.continuousOn.mono j)
    (fun t ht => w.equation t (j ht))

variable [CompleteSpace F] [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ]
  [ProperSpace X] [μ.IsOpenPosMeasure] (h : D.IsDirichlet) (d : h.EnergyDominant)

theorem IsDirichlet.phi_of_weak_phi {R C : ℝ} (phi : D.WeakPHI R C) :
    (h.solutionClass d).PHI R C := by
  intro s z r hr hrr v vt hv hv0 q hq q' hq'
  have hcyl : cyl s z (2 * r) = Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    rw [cyl, mul_pow]; norm_num
  obtain ⟨hvc, -, -⟩ := (h.solutionClass d).sol_cont hv
  have hAK : Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ⊆
      Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩,
      ball_subset_closedBall (ball_subset_ball (by linarith) h3)⟩
  have hBK : Icc (s - r ^ 2) s ×ˢ ball z r ⊆ Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, h2⟩,
      ball_subset_closedBall (ball_subset_ball (by linarith) h3)⟩
  rw [← hcyl] at hv
  obtain ⟨I,U,hi,hu,hs,p⟩ := (show D.LocalSol (cyl s z (2*r)) v vt from hv)
  have hw := p.weak hi hu
  have hae := phi s z r hr hrr hi hu hs hw (ae_of_all _ fun q hq => hv0 q (hcyl ▸ hq))
  have hU : IsOpen (Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r) := isOpen_Ioo.prod isOpen_ball
  have hV : IsOpen (Ioo (s - r ^ 2) s ×ˢ ball z r) := isOpen_Ioo.prod isOpen_ball
  have hUA : Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ⊆
      Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hVB : Ioo (s - r ^ 2) s ×ˢ ball z r ⊆ Icc (s - r ^ 2) s ×ˢ ball z r :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hpt := le_of_ae_ae ((volume : Measure ℝ).prod μ) hU hV
    (hvc.mono (hUA.trans hAK)) (hvc.mono (hVB.trans hBK)) hae
  exact le_extend_closure (f := fun p : ℝ × X => v p.1 p.2)
    (g := fun p : ℝ × X => C * v p.1 p.2)
    (Icc_prod_subset_closure (by nlinarith) (ball z r))
    (Icc_prod_subset_closure (by nlinarith) (ball z r))
    (fun x hx => ((hvc x (hAK hx)).mono (hUA.trans hAK)))
    (fun y hy => ((continuousOn_const.mul hvc) y (hBK hy)).mono (hVB.trans hBK)) hpt q hq q' hq'

end
end LiYau.FormData
