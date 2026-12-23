/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Boxes
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.CoordinateBoxes

/-!
# The Lipschitz chain rule for Sobolev jets

For a globally `K`-Lipschitz `F: ℝ → ℝ` and Mathlib's totalized derivative `deriv F`, a local
`W^{1,r}` jet `(u, G)` on an open `Ω` gives the local jet `(F ∘ u, F'(u) G)`
`lipschitz_comp_locJet`, and a global jet with `F ∘ u ∈ Lʳ(Ω)` gives the global jet
(`lipschitz_comp_jet`, no assumption `F 0 = 0`).

* Bounds. `|F (u x) - F 0| ≤ K |u x|` and constants are in `Lʳ` of a set of finite measure, so
  `F ∘ u ∈ Lʳ_loc` (`T3_memLpLoc_comp`); `|deriv F| ≤ K` gives the `Lʳ` bound on `F'(u) G`
  (`T3_memLp_grad`).
* One point (`T3_hasDerivAt_comp`). If a function `l` of one variable has derivative `l'` at `t`,
  then `F ∘ l` has derivative `F'(l t) l'` at `t` provided `F` is differentiable at `l t` or
  `l' = 0`; in the second case `|F (l s) - F (l t)| ≤ K |l s - l t| = o(s - t)`.
* Boxes (`T3_acl`). On a box, compose the ACL representative `v` of `u` with `F`: slices stay
  absolutely continuous (`LipschitzWith.comp_absolutelyContinuousOnInterval`). By Rademacher
  `F` is differentiable off a null set `N`, and `G = 0` a.e. on `u⁻¹(N)`
  (`grad_zero_on_null_preimage`); on a.e. line this holds at a.e. parameter, so the one-point
  lemma gives the slice derivative `F'(u) Gᵢ`. Then `locJet_iff_acl_on_boxes` closes the local
  claim for `1 ≤ n`; for `n = 0` the weak gradient identity is vacuous.
* The global claim takes the given `Lʳ` bound on `F ∘ u`, the global bound on `F'(u) G`, and the
  weak gradient identity from the local claim.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T3Helpers

open Set

variable {n : ℕ}

/-- Chain rule at one point for a Lipschitz outer function: it holds with the totalized
derivative when `F` is differentiable at `l t` or the inner derivative vanishes. -/
theorem T3_hasDerivAt_comp {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F) {l : ℝ → ℝ}
    {l' t : ℝ} (hl : HasDerivAt l l' t) (h : DifferentiableAt ℝ F (l t) ∨ l' = 0) :
    HasDerivAt (F ∘ l) (deriv F (l t) * l') t := by
  rcases h with hd | rfl
  · exact hd.hasDerivAt.comp t hl
  rw [mul_zero]
  rw [hasDerivAt_iff_isLittleO] at hl ⊢
  simp only [Function.comp_apply, smul_zero, sub_zero] at hl ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hl
  refine Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun s => ?_)
  simpa [dist_eq_norm] using hF.dist_le_mul (l s) (l t)

/-- A Lipschitz function of a locally `Lʳ` function is locally `Lʳ`. -/
theorem T3_memLpLoc_comp {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → ℝ} (hu : MemLpLoc Ω r hr u) {K : NNReal} {F : ℝ → ℝ}
    (hF : LipschitzWith K F) : MemLpLoc Ω r hr (F ∘ u) := by
  intro V hV hVΩ
  have huV := hu V hV hVΩ
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hV.measure_lt_top⟩
  have h1 : MemLp (fun x => F (u x) - F 0) (ENNReal.ofReal r)
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    MemLp.of_le_mul (c := K) huV
      ((hF.continuous.comp_aestronglyMeasurable huV.aestronglyMeasurable).sub
          aestronglyMeasurable_const)
      (Eventually.of_forall fun x => by simpa [dist_eq_norm] using hF.dist_le_mul (u x) 0)
  convert h1.add (memLp_const (F 0)) using 1
  funext x
  simp

/-- `|deriv F| ≤ K` bounds `F'(u) G` by `K |G|`. -/
theorem T3_memLp_grad {μ : Measure (Fin n → ℝ)} {p : ENNReal} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : AEStronglyMeasurable u μ) (hG : MemLp G p μ)
    {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F) :
    MemLp (fun x => deriv F (u x) • G x) p μ :=
  MemLp.of_le_mul (c := K) hG
    (((measurable_deriv F).comp_aemeasurable hu.aemeasurable).aestronglyMeasurable.smul
        hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hF) (norm_nonneg _))

/-- The local version of `T3_memLp_grad`. -/
theorem T3_memLpLoc_grad {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemLpLoc Ω r hr u)
    (hG : MemLpLoc Ω r hr G) {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F) :
    MemLpLoc Ω r hr (fun x => deriv F (u x) • G x) :=
  fun V hV hVΩ => T3_memLp_grad (hu V hV hVΩ).aestronglyMeasurable (hG V hV hVΩ) hF

/-- ACL representatives on boxes pass to `(F ∘ u, F'(u) G)`, given that `G` vanishes a.e. where
`F` is not differentiable at `u`. -/
theorem T3_acl {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F)
    (hacl : HasACLRepsOnBoxes Ω u G)
    (hN : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      u x ∈ {y : ℝ | ¬DifferentiableAt ℝ F y} → G x = 0) :
    HasACLRepsOnBoxes Ω (F ∘ u) (fun x => deriv F (u x) • G x) := by
  intro a b hab hcl
  obtain ⟨v, hvu, hv⟩ := hacl a b hab hcl
  refine ⟨F ∘ v, hvu.fun_comp F, fun i => ?_⟩
  have hsub : (openBox a b : Set (Fin n → ℝ)) ⊆ Ω := subset_closure.trans hcl
  have hbox : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      (u y ∈ {y : ℝ | ¬DifferentiableAt ℝ F y} → G y = 0) ∧ v y = u y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hN, hvu] with y h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hv i, ae_on_box_lines hab i hbox] with x hx hline
  obtain ⟨hAC, hder⟩ := hx
  refine ⟨fun c d hc hcd hd => hF.comp_absolutelyContinuousOnInterval (hAC c d hc hcd hd), ?_⟩
  filter_upwards [hder, hline] with t ht hlt
  obtain ⟨hNt, hvt⟩ := hlt
  have hor : DifferentiableAt ℝ F (v (Function.update x i t)) ∨
      G (Function.update x i t) i = 0 := by
    by_cases hd : DifferentiableAt ℝ F (v (Function.update x i t))
    · exact Or.inl hd
    · right
      rw [hNt (by rw [← hvt]; exact hd)]
      rfl
  have key := T3_hasDerivAt_comp hF ht hor
  have hval : (deriv F (u (Function.update x i t)) • G (Function.update x i t)) i =
      deriv F (v (Function.update x i t)) * G (Function.update x i t) i := by
    rw [hvt]
    rfl
  change HasDerivAt _ ((deriv F (u (Function.update x i t)) • G (Function.update x i t)) i) t
  rw [hval]
  exact key

end T3Helpers

/-- Local chain rule for a globally Lipschitz outer function: `(F ∘ u, F'(u) G)` is a local
`W^{1,r}` jet, with Mathlib's totalized derivative of `F`. -/
theorem lipschitz_comp_locJet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr u G) {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F) :
    MemSobolevLoc Ω r hr (F ∘ u) (fun x => deriv F (u x) • G x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨T3_memLpLoc_comp h.1 hF, T3_memLpLoc_grad h.1 h.2.1 hF, fun i => i.elim0⟩
  obtain ⟨hu, hG, hacl⟩ := (locJet_iff_acl_on_boxes hn r hr Ω u G).1 h
  have hN : volume {y : ℝ | ¬DifferentiableAt ℝ F y} = 0 := by
    have := hF.ae_differentiableAt (μ := volume)
    rwa [ae_iff] at this
  exact (locJet_iff_acl_on_boxes hn r hr Ω _ _).2
    ⟨T3_memLpLoc_comp hu hF, T3_memLpLoc_grad hu hG hF,
      T3_acl hF hacl (grad_zero_on_null_preimage hr h hN)⟩

/-- Global chain rule: a global `W^{1,r}` jet and `F ∘ u ∈ Lʳ(Ω)` give the global jet
`(F ∘ u, F'(u) G)` on an arbitrary open set, even if `F 0 ≠ 0`. -/
theorem lipschitz_comp_jet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev Ω r hr u G) {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F)
    (hv : MemLp (F ∘ u) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    MemSobolev Ω r hr (F ∘ u) (fun x => deriv F (u x) • G x) := by
  obtain ⟨hu, hG, hw⟩ := h
  have hloc : MemSobolevLoc Ω r hr u G :=
    ⟨fun _ _ hVΩ => hu.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl),
      fun _ _ hVΩ => hG.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl),
      hw⟩
  exact ⟨hv, T3_memLp_grad hu.aestronglyMeasurable hG hF, (lipschitz_comp_locJet hr hloc hF).2.2⟩

end PLaplace

end
