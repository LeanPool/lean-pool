/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.One
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealificationModuleTopology

/-! # Eliminating a common horizontal obstruction

The dimension decreases strictly. Both the new step and the enlarged
logarithmic budget are fixed before the scene and its geometry are given.
-/

@[expose] public noncomputable section

open OAI.Erdos3 Module Finset Real Filter
open scoped TensorProduct
namespace Chowla.Horizontal
open Direct Terminal

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d a A : ℕ} {D : Scene} {p q : ℝ}

theorem geometry_of_many {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
    (hy : 0 < D.Y)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V, _, hs, hV⟩ := h.data
  have hn : V.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at hs
    exact hy.not_ge hs
  obtain ⟨u, hu⟩ := hn
  obtain ⟨_, ⟨_, hf, _⟩, _⟩ := hV u hu
  exact hf.complexity.1

theorem many (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ)
    (hc : Subdirect.Horizontal χ) (hn : χ ≠ 0)
    (hb : ∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ p)
    (hy : 0 < D.Y) (hp : 0 ≤ p) (hq : cost a (s + A) p ≤ q)
    (hL : G.model.GeometryComplexityLE p → PullBound G.model p a)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
      D.Many (exp q) (NativeTest G' D.h q) := by
  have hD := geometry_of_many hy h
  obtain ⟨U, k, hU, hk, hk', hu, hg⟩ := pivot G.model.basis hn hp hb
  obtain ⟨E, hl, hE, he⟩ := model G.model hc hp hD hb hU hu
  have hdim := kernel_lt G.model hc hn
  have hcommon : Common G.model p hc E := ⟨hdim, hl, hE, he⟩
  let : FiniteDimensional ℚ (kernel hc) := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (kernel hc))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (kernel hc)) := realification_moduleTopology_t2 E.basis
  have hpq : p ≤ q := (price hp hq (M := 0) (by rw [Nat.cast_zero]; exact (exp_pos _).le)).1
  refine ⟨_, hdim, lowerGeometry (G := G) E A, h.transfer (exp_le_exp.mpr hpq) ?_⟩
  rintro u f hlarge ⟨T, hf, ha⟩
  exact one hcommon hp hq (hL hD) hU hk hk' hu hg hf hlarge ha

/-- A single common obstruction is enough, with no common observable,
period, orbit or rational approximation required. -/
theorem descent (a b B C : ℝ) (j s d k A : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ), Subdirect.Horizontal χ → χ ≠ 0 →
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) →
        D.Many (rate D.x k) (fun u f => ∃ T : Nil G,
          Native G D.h (log (rate D.x k)) u f T ∧ Approx χ T A u D.h (rate D.x k)) →
        ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
          D.Many (rate D.x k') (NativeTest G' D.h (log (rate D.x k'))) := by
  obtain ⟨r, hL⟩ := pull_bound s
  obtain ⟨m, _, hm⟩ := uniform_cost r (s + A)
  refine ⟨(k + 1) * m, ?_⟩
  filter_upwards [window, large_x.eventually (rate_comp k m)] with D hw hcost
  intro G χ hc hn hb hmany
  have hp := log_nonneg hmany.one
  have hq := (hm _ hp).trans hcost
  have he := exp_log (rate_pos D.x k)
  have h := many G χ hc hn hb (Scene.y_pos hw.1) hp hq (hL G.model _ hp)
    (by simpa only [he] using hmany)
  simpa only [exp_log (rate_pos D.x ((k + 1) * m))] using h

end Chowla.Horizontal
