/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Paper.Prelim.Centered
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Paper.Prelim.Chain

/-!
# Consequences of (growth) and `a(x, 0) = 0` (`eq:a0#calculus`)

In the paper: "By (growth) and (eq:a0), for almost every `x ∈ Ω`, all `z ∈ ℝⁿ`,
every `w ∈ W^{1,1}_loc(Ω)` and every `k > 0`, it holds that
`a(x, z)·z ≥ ν|z|^p`, `a(x, DT_k w) = 1_{|w| < k} a(x, Dw)` almost everywhere (eq:a0-cons).
The conjugate field `a⁻(x, z) := -a(x, -z)` satisfies the same assumptions."

The standing assumptions of Section 7 used here: `Ω` open, `2 < p < n`,
`0 < ν < Λ`, `a` Carathéodory with (growth) and `a(x, 0) = 0` for a.e. `x ∈ Ω`. The boundedness
and the Lipschitz boundary of `Ω`, and the problem, play no role and are not arguments.

* The pointwise inequality holds for a.e. `x ∈ Ω` and all `z`.
* `w ∈ W^{1,1}_loc(Ω)` with gradient `Dw = G` is `MemSobolevLoc Ω 1 le_rfl w G`. `DT_k w` is
  every weak gradient `H` on `Ω` of every function `v` equal to `T_k w` a.e. in `Ω` (all of them
  agree a.e.); so a class of `T_k ū` in `W^{1,p}(Ω)` with its gradient can be inserted directly.
  `1_{|w| < k} a(x, Dw)` is `if |w x| < k then a x (G x) else 0`.
* "The same assumptions" for `a⁻` (`conjugateField a`) are the ones at the start of Section 7:
  Carathéodory, (growth) with the same `p, ν, Λ`, and `a⁻(x, 0) = 0` for a.e. `x ∈ Ω`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

private theorem locallyIntegrable_weakGradient_coord {n : ℕ}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hH : HasWeakGradient Ω v H) (i : Fin n) :
    LocallyIntegrableOn (fun x => H x i) (Ω : Set (Fin n → ℝ)) volume := by
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let φ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hclosed : Metric.closedBall x φ.rOut ⊆ Ω :=
    (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrΩ
  have hs : tsupport φ ⊆ Ω := φ.tsupport_eq ▸ hclosed
  have hball : Metric.ball x φ.rIn ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        φ.rIn_lt_rOut.le)).trans
      hclosed
  refine ⟨Metric.ball x φ.rIn, nhdsWithin_le_nhds (Metric.ball_mem_nhds x φ.rIn_pos), ?_⟩
  have hint : IntegrableOn (fun y => H y i * φ y) (Ω : Set (Fin n → ℝ)) volume :=
    (hH i φ φ.contDiff φ.hasCompactSupport hs).2.1
  apply (hint.mono_set hball).congr_fun _ Metric.isOpen_ball.measurableSet
  intro y hy
  change H y i * φ y = H y i
  rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]

/-- `eq:a0#calculus`: (eq:a0-cons), and the conjugate field `a⁻`
satisfies the assumptions of Section 7. -/
theorem eq_a0.calculus {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0) :
    -- (eq:a0-cons), first part
    (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z) ∧
    -- (eq:a0-cons), second part
    (∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Ω 1 le_rfl w G →
      ∀ (k : ℝ) (hk : 0 < k) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w x)) →
        HasWeakGradient Ω v H →
        (fun x => a x (H x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => if |w x| < k then a x (G x) else 0) ∧
    -- `a⁻` satisfies the same assumptions
    IsCaratheodory Ω (conjugateField a) ∧
    SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (conjugateField a) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), conjugateField a x 0 = 0 := by
  unfold SatisfiesGrowth at _hgrowth
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [_hgrowth, _ha0] with x hx hx0 z
    simpa only [hx0, sub_zero] using (hx z z 0).2
  · intro w G hw k hk v H hv hH
    have htrunc := ((lem_chain Ω p hp hpn).2.1 w G hw).2 k hk
    have hcanonical := hasWeakGradient_congr_ae htrunc.2.2 hv.symm Filter.EventuallyEq.rfl
    have hgrad : H =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |w x| < k then G x else 0 := by
      refine weakGradient_ae_eq (locallyIntegrable_weakGradient_coord hH)
        (locallyIntegrable_gradient htrunc.2.1) ?_
      intro i φ hφ hc hs
      exact neg_injective ((hH i φ hφ hc hs).2.2.symm.trans (hcanonical i φ hφ hc hs).2.2)
    filter_upwards [hgrad, _ha0] with x hx hx0
    rw [hx]
    by_cases h : |w x| < k
    · simp only [ite_eq_left h]
    · simpa only [ite_eq_right h] using hx0
  · refine ⟨fun z => (_ha.1 (-z)).neg, ?_⟩
    filter_upwards [_ha.2] with x hx
    exact continuous_neg.comp (hx.comp continuous_neg)
  · unfold SatisfiesGrowth
    filter_upwards [_hgrowth] with x hx z z₁ z₂
    simpa only [conjugateField, len_neg, neg_sub_neg] using hx (-z) (-z₂) (-z₁)
  · filter_upwards [_ha0] with x hx
    simp only [conjugateField, neg_zero, hx]

end PLaplace.Paper

end
