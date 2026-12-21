/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# First-hit decomposition of NQR's hitting integrand

For a finite wedge, `epi(−h₀⁻)` meets the time axis only at the reflected sites, so the hitting
time `τ` is the reflected site of the unique first hit, and `1_{τ<∞}` splits over sites.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

/-- `B = v + f` first enters `epi(−h₀⁻)` at the reflected time `−s` of the site `s`. -/
def nqrFirstHitAt (h : FiniteWedge) (v : ℝ) (f : C(ℝ, ℝ)) (s : h.sites) : Prop :=
  0 ≤ -(s : ℝ) ∧ -h.height s ≤ v + f (-(s : ℝ)) ∧
    ∀ s' : h.sites, 0 ≤ -(s' : ℝ) → -(s' : ℝ) < -(s : ℝ) → v + f (-(s' : ℝ)) < -h.height s'

theorem nqrEpiHitSet_finite (h : FiniteWedge) (v : ℝ) (f : C(ℝ, ℝ)) :
    (nqrEpiHitSet h v f).Finite := by
  apply (Set.finite_range (fun s : h.sites => -(s : ℝ))).subset
  rintro y ⟨_, s, hs, _⟩
  exact ⟨s, by simp only [hs, neg_neg]⟩

open Classical in
theorem nqrEpiHitIntegrand_eq_sum (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ)
    (f : C(ℝ, ℝ)) :
    nqrEpiHitIntegrand h t x v u f = ∑ s : h.sites,
      if nqrFirstHitAt h v f s then nqrAiryOp t (x + s) (v + f (-(s : ℝ))) u else 0 := by
  by_cases hne : (nqrEpiHitSet h v f).Nonempty
  · have hfin := nqrEpiHitSet_finite h v f
    have hle : ∀ y ∈ nqrEpiHitSet h v f, sInf (nqrEpiHitSet h v f) ≤ y :=
      fun y hy => csInf_le hfin.bddBelow hy
    obtain ⟨hτ0, s₀, hs₀, hhit⟩ := hne.csInf_mem hfin
    set τ := sInf (nqrEpiHitSet h v f) with hτ
    have hτs : -(s₀ : ℝ) = τ := by rw [hs₀, neg_neg]
    have hfirst : nqrFirstHitAt h v f s₀ := by
      refine ⟨hτs ▸ hτ0, hτs ▸ hhit, fun s' hs'0 hs'lt => ?_⟩
      by_contra hcon
      have hmem : -(s' : ℝ) ∈ nqrEpiHitSet h v f :=
        ⟨hs'0, s', by rw [neg_neg], not_lt.mp hcon⟩
      linarith [hle _ hmem]
    have huniq : ∀ s, nqrFirstHitAt h v f s → s = s₀ := by
      intro s ⟨hs0, hshit, hsfirst⟩
      have hmem : -(s : ℝ) ∈ nqrEpiHitSet h v f := ⟨hs0, s, by rw [neg_neg], hshit⟩
      have hτle := hle _ hmem
      rcases hτle.lt_or_eq with hlt | heq
      · have := hsfirst s₀ (hτs ▸ hτ0) (hτs ▸ hlt)
        rw [hτs] at this
        linarith
      · apply Subtype.ext
        linarith
    rw [Finset.sum_eq_single s₀ (fun s _ hs => ite_eq_right fun h' => hs (huniq s h'))
      (fun h' => (h' (Finset.mem_univ _)).elim), ite_eq_left hfirst]
    unfold nqrEpiHitIntegrand
    rw [ite_eq_left hne, ← hτ, ← hτs, sub_neg_eq_add]
  · unfold nqrEpiHitIntegrand
    rw [ite_eq_right hne]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [ite_eq_right]
    intro hs
    exact hne ⟨-(s : ℝ), hs.1, s, by rw [neg_neg], hs.2.1⟩

end KPZIdentification.RBM.LimitKernel

end
