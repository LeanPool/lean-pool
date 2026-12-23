/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Density
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Morrey
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction

/-!
# Morrey's embedding on bounded Lipschitz domains

`exists_holder_rep`: on a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `n < s < ∞`, every
`u ∈ W^{1,s}(Ω)` has a representative continuous on `closure Ω`, unique there, with a supremum
bound `B` and a `(1 - n/s)`-Hölder constant `M` on `closure Ω`, `B + M ≤ C ‖u‖`.

Route. `closure Ω` is compact, so it has a diameter bound `D` and lies in a Euclidean ball
`B(0, R)` (`DT6_bounds`). Extend `u` by the reflection extension operator
`exists_reflection_extension` to `W^{1,s}(ℝⁿ)` and restrict it to `B(0, R)`
`exists_sobolev_restrict`; the composite `T` is a bounded linear map with `T u = u` a.e. on `Ω`
`DT6_exists_ballExtension`. Morrey on the ball (`morrey_closedBall`) gives a representative `f`
continuous on the closed ball with Hölder constant `M = C₀ ‖D(T u)‖ ≤ C₀ ‖T‖ ‖u‖`. For the
supremum, `|f x| ≤ |f y| + M D^α` for `x ∈ closure Ω`, `y ∈ Ω`; if `|f x| - M D^α > 0`, then
`|u| ≥ |f x| - M D^α` a.e. on `Ω`, so the `Lˢ(Ω)` norm of `u` is at least
`(|f x| - M D^α) |Ω|^{1/s}`; hence `|f x| ≤ M D^α + ‖u‖_{Lˢ(Ω)} |Ω|^{-1/s}` (`DT6_sup_le`).
Uniqueness: two representatives continuous on `closure Ω` agree a.e. on the open set `Ω`, hence
on `Ω`, hence on `closure Ω` (`DT6_eqOn_closure`).
-/

public section

open MeasureTheory

namespace PLaplace

section DT6Helpers

open Filter

/-- Extension to `ℝⁿ` followed by restriction to an open `V ⊇ Ω`: a bounded linear map
`W^{1,s}(Ω) → W^{1,s}(V)` which is the identity a.e. on `Ω`. -/
theorem DT6_exists_ballExtension {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (V : TopologicalSpace.Opens (Fin n → ℝ)) (hΩV : (Ω : Set (Fin n → ℝ)) ⊆ V) :
    ∃ T : SobolevSpace Ω s →L[ℝ] SobolevSpace V s,
      ∀ u, (T u).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value := by
  obtain ⟨E, K, -, hE⟩ := exists_reflection_extension Ω hb hΩ s
  have hVU : (V : Set (Fin n → ℝ)) ⊆
      ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ _
  obtain ⟨ρ, hρ⟩ := exists_sobolev_restrict hVU s
  refine ⟨ρ ∘L E, fun u => ?_⟩
  have h1 : (ρ (E u)).value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] (E u).value := hρ (E u)
  have h2 : (ρ (E u)).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (E u).value :=
    ae_restrict_of_ae_restrict_of_subset hΩV h1
  exact h2.trans (hE u).1

/-- A compact set has a diameter bound and lies in a Euclidean ball around `0`. -/
theorem DT6_bounds {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    ∃ D R : ℝ, 0 ≤ D ∧ 0 < R ∧ (∀ x ∈ K, ∀ y ∈ K, len (x - y) ≤ D) ∧
      ∀ x ∈ K, len (x - 0) < R := by
  have hlen : Continuous (fun z : Fin n → ℝ => len z) := by unfold len dot; fun_prop
  obtain ⟨D₀, hD₀⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (hlen.comp (continuous_fst.sub continuous_snd)).continuousOn
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    (hlen.comp (continuous_id.sub (continuous_const (y := (0 : Fin n → ℝ))))).continuousOn
  have hR := le_max_right R₀ 0
  refine ⟨max D₀ 0, max R₀ 0 + 1, le_max_right _ _, by linarith, fun x hx y hy => ?_,
    fun x hx => ?_⟩
  · have h := hD₀ (x, y) ⟨hx, hy⟩
    rw [Function.comp_apply, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  · have h := hR₀ x hx
    rw [Function.comp_apply, Real.norm_eq_abs] at h
    have h' : len (x - 0) ≤ R₀ := (le_abs_self _).trans h
    have := le_max_left R₀ 0
    linarith

/-- Two functions continuous on `closure Ω` and a.e. equal on the open set `Ω` agree on
`closure Ω`. -/
theorem DT6_eqOn_closure {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {f g : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (Fin n → ℝ))))
    (hg : ContinuousOn g (closure (Ω : Set (Fin n → ℝ))))
    (h : g =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f) :
    Set.EqOn g f (closure (Ω : Set (Fin n → ℝ))) :=
  (Measure.eqOn_open_of_ae_eq h Ω.isOpen (hg.mono subset_closure)
    (hf.mono subset_closure)).of_subset_closure hg hf subset_closure subset_rfl

/-- The supremum bound by the `Lˢ` norm: if `|f x| ≤ |f y| + A` for all `y ∈ Ω` and `f = v` a.e.
on `Ω`, then `|f x| ≤ A + ‖v‖_{Lˢ(Ω)} |Ω|^{-1/s}`. -/
theorem DT6_sup_le {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {s : ℝ} [Fact (1 ≤ s)] (hs0 : 0 < s)
    (v : Lp ℝ (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {f : (Fin n → ℝ) → ℝ} (hfv : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v)
    {x : Fin n → ℝ} (hx : x ∈ closure (Ω : Set (Fin n → ℝ))) {A : ℝ}
    (hA : ∀ y ∈ (Ω : Set (Fin n → ℝ)), |f x| ≤ |f y| + A) :
    |f x| ≤ A + ‖v‖ * (volume (Ω : Set (Fin n → ℝ))).toReal ^ (-(1 / s)) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨V, hV_def⟩ : ∃ V : ℝ, V = (volume (Ω : Set (Fin n → ℝ))).toReal := ⟨_, rfl⟩
  rw [← hV_def] at hlt
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = |f x| - A := ⟨_, rfl⟩
  have hVi : 0 ≤ V ^ (-(1 / s)) := by
    rw [hV_def]
    exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hc0 : 0 < c := by
    have := mul_nonneg (norm_nonneg v) hVi
    rw [hc_def]
    linarith
  have hne : (Ω : Set (Fin n → ℝ)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hx
    exact hx
  have hpos : 0 < volume (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measure_pos volume hne
  have hfin : volume (Ω : Set (Fin n → ℝ)) < ⊤ := hb.measure_lt_top
  have hV : 0 < V := by
    rw [hV_def]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hae : ∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖c‖ ≤ ‖v y‖ := by
    filter_upwards [hfv, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    rw [Real.norm_eq_abs, abs_of_pos hc0, Real.norm_eq_abs, ← hy, hc_def]
    linarith [hA y hyΩ]
  have hle := eLpNorm_mono_ae (p := ENNReal.ofReal s) aestronglyMeasurable_const hae
  have hμ : volume.restrict (Ω : Set (Fin n → ℝ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact hpos.ne'
  rw [eLpNorm_const c (by simpa using hs0) hμ, Measure.restrict_apply_univ,
    ENNReal.toReal_ofReal hs0.le] at hle
  have hle' := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
  rw [← Lp.norm_def, ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow, ← hV_def,
    Real.norm_eq_abs, abs_of_pos hc0] at hle'
  have hVs : 0 < V ^ (1 / s) := Real.rpow_pos_of_pos hV _
  have hc_le : c ≤ ‖v‖ * V ^ (-(1 / s)) := by
    rw [Real.rpow_neg hV.le, ← div_eq_mul_inv, le_div_iff₀ hVs]
    exact hle'
  rw [hc_def] at hc_le
  linarith

end DT6Helpers

/-- Morrey on a bounded Lipschitz domain: for `n ≥ 2` and `n < s < ∞` there is `C > 0` such that
every `u ∈ W^{1,s}(Ω)` has a representative continuous on `closure Ω`, unique there, with
supremum bound `B` and `(1 - n/s)`-Hölder constant `M` on `closure Ω`, `B + M ≤ C ‖u‖`. -/
theorem exists_holder_rep {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hs : (n : ℝ) < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s, ∃ f : (Fin n → ℝ) → ℝ,
      ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value ∧
      (∀ g : (Fin n → ℝ) → ℝ, ContinuousOn g (closure (Ω : Set (Fin n → ℝ))) →
        g =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value →
        Set.EqOn g f (closure (Ω : Set (Fin n → ℝ)))) ∧
      ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧ B + M ≤ C * ‖u‖ ∧
        (∀ x ∈ closure (Ω : Set (Fin n → ℝ)), |f x| ≤ B) ∧
        ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ∀ y ∈ closure (Ω : Set (Fin n → ℝ)),
          |f x - f y| ≤ M * len (x - y) ^ (1 - (n : ℝ) / s) := by
  have hs1 : (1 : ℝ) ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  have hα : 0 ≤ 1 - (n : ℝ) / s := by
    have := (div_lt_one hs0).2 hs
    linarith
  obtain ⟨D, R, hD0, hR, hD, hball⟩ := DT6_bounds hb.isCompact_closure
  have hcl : closure (Ω : Set (Fin n → ℝ)) ⊆ {y | len (y - 0) ≤ R} :=
    fun x hx => (hball x hx).le
  have hΩB : (Ω : Set (Fin n → ℝ)) ⊆ (euclidBall (0 : Fin n → ℝ) R : Set (Fin n → ℝ)) :=
    fun x hx => hball x (subset_closure hx)
  obtain ⟨T, hT⟩ := DT6_exists_ballExtension Ω hb hΩ s _ hΩB
  obtain ⟨C₀, hC₀, hMor⟩ := morrey_closedBall hn s hs
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume (Ω : Set (Fin n → ℝ))).toReal ^ (-(1 / s)) :=
    ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = D ^ (1 - (n : ℝ) / s) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Real.rpow_nonneg hD0 _
  have hA : 0 ≤ C₀ * ‖T‖ * (P + 1) :=
    mul_nonneg (mul_nonneg hC₀.le T.opNorm_nonneg) (by linarith)
  refine ⟨C₀ * ‖T‖ * (P + 1) + V + 1, by linarith, fun u => ?_⟩
  obtain ⟨f, hfae, hfc, hfH⟩ := hMor 0 R hR (T u)
  have hfc' : ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) := hfc.mono hcl
  have hfu : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value := by
    have h1 : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (T u).value :=
      ae_restrict_of_ae_restrict_of_subset hΩB hfae
    exact h1.trans (hT u)
  have hgrad : ‖(T u).grad‖ ≤ ‖T‖ * ‖u‖ := (WithLp.norm_snd_le _ _).trans (T.le_opNorm u)
  have hval : ‖u.value‖ ≤ ‖u‖ := WithLp.norm_fst_le _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C₀ * ‖(T u).grad‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hC₀.le (norm_nonneg _)
  have hHol : ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ∀ y ∈ closure (Ω : Set (Fin n → ℝ)),
      |f x - f y| ≤ M * len (x - y) ^ (1 - (n : ℝ) / s) := by
    intro x hx y hy
    have h := hfH x (hcl hx) y (hcl hy)
    rw [← Lp.norm_def] at h
    calc |f x - f y| ≤ C₀ * len (x - y) ^ (1 - (n : ℝ) / s) * ‖(T u).grad‖ := h
      _ = M * len (x - y) ^ (1 - (n : ℝ) / s) := by rw [hM]; ring
  refine ⟨f, hfc', hfu, fun g hg hgu => DT6_eqOn_closure Ω hfc' hg (hgu.trans hfu.symm),
    M * P + ‖u.value‖ * V, M,
    add_nonneg (mul_nonneg hM0 hP0) (mul_nonneg (norm_nonneg _) hV0), hM0, ?_,
    fun x hx => ?_, hHol⟩
  · have hMle : M ≤ C₀ * ‖T‖ * ‖u‖ := by
      rw [hM, mul_assoc C₀]
      exact mul_le_mul_of_nonneg_left hgrad hC₀.le
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    calc M * P + ‖u.value‖ * V + M = M * (P + 1) + ‖u.value‖ * V := by ring
      _ ≤ C₀ * ‖T‖ * ‖u‖ * (P + 1) + ‖u‖ * V :=
          add_le_add (mul_le_mul_of_nonneg_right hMle (by linarith))
            (mul_le_mul_of_nonneg_right hval hV0)
      _ = (C₀ * ‖T‖ * (P + 1) + V) * ‖u‖ := by ring
      _ ≤ (C₀ * ‖T‖ * (P + 1) + V + 1) * ‖u‖ := by nlinarith
  · have hAx : ∀ y ∈ (Ω : Set (Fin n → ℝ)), |f x| ≤ |f y| + M * P := by
      intro y hy
      have hy' := subset_closure hy
      have h1 := hHol x hx y hy'
      have h2 : len (x - y) ^ (1 - (n : ℝ) / s) ≤ P := by
        rw [hP]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hD x hx y hy') hα
      have h3 : |f x| ≤ |f x - f y| + |f y| := by
        have := abs_add_le (f x - f y) (f y)
        rwa [sub_add_cancel] at this
      have h4 := mul_le_mul_of_nonneg_left h2 hM0
      linarith
    rw [hV]
    exact DT6_sup_le Ω hb hs0 u.value hfu hx hAx

end PLaplace

end
