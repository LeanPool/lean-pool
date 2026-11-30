/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Uniform patches in the supplied moving section coordinates

Source: manuscript §2.4, lines 269–274; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Hilbert16.HostSectionGaps
open HostSourceFamily

/-- A smooth stable center admits a uniform section patch with the original
parametrization, injectivity and transversality.

Source: manuscript §2.4, lines 269–274. DAG: G11_SourceCenteredSectionPatch.
Proof: continuity of the center, which vanishes at zero, bounds its absolute value
by half the section radius on an open parameter neighborhood. Take the input radius
to be the same half-radius. The triangle inequality keeps the translated input in
the original section interval. Compose its smooth parametrization with the smooth
translation. Its left inverse gives injectivity. The scalar translation has
derivative one, so the original transverse determinant is unchanged.
-/
theorem sourceCenteredSectionPatch {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : Data d T) (e : Edge s)
    (hsmooth : ContDiffOn ℝ ∞ (D.localData e).stableCoordinate D.parameters) :
    ∃ (U : Set (Parameters s)) (r : ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ D.parameters ∧ 0 < r ∧
      (∀ p ∈ U, Ioo (-r) r ⊆ centeredInterval D p e) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ centeredParametrization D z.1 e z.2)
        (U ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ U, InjOn (centeredParametrization D p e) (Ioo (-r) r)) ∧
      (∀ p ∈ U, ∀ x ∈ Ioo (-r) r,
        (deriv (centeredParametrization D p e) x) 0 *
            parameterField d T p (centeredParametrization D p e x) 1 -
          (deriv (centeredParametrization D p e) x) 1 *
            parameterField d T p (centeredParametrization D p e x) 0 ≠ 0) := by
  let S := (D.localData e).crossSection
  let r := S.radius / 2
  have hr : 0 < r := half_pos S.radius_pos
  have hcont : ContinuousAt (movingCenter D · e) 0 :=
    hsmooth.continuousOn.continuousAt
      ((D.localData e).parameters_open.mem_nhds (D.localData e).zero_mem)
  have hnear : {p : Parameters s | movingCenter D p e ∈ Ioo (-r) r} ∈ nhds 0 :=
    hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
      change (D.localData e).stableCoordinate 0 ∈ Ioo (-r) r
      rw [(D.localData e).stable_zero]
      exact ⟨neg_neg_of_pos hr, hr⟩))
  obtain ⟨U, hUsub, hU, h0U⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((D.localData e).parameters_open.mem_nhds (D.localData e).zero_mem)
      hnear)
  have hUp : U ⊆ D.parameters := fun p hp ↦ (hUsub hp).1
  have htranslate (p : Parameters s) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      movingCenter D p e + x ∈ Ioo (-S.radius) S.radius := by
    have hm := (hUsub hp).2
    dsimp only [mem_Ioo, r] at hm hx
    constructor <;> linarith [hm.1, hm.2, hx.1, hx.2]
  have hderiv (p : Parameters s) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      deriv (centeredParametrization D p e) x =
        deriv S.parametrization (movingCenter D p e + x) := by
    have hd := ((S.parametrization_smooth.contDiffAt
      (isOpen_Ioo.mem_nhds (htranslate p hp x hx))).differentiableAt
        (by simp)).hasDerivAt
    exact (hd.comp_const_add (movingCenter D p e) x).deriv
  refine ⟨U, r, hU, h0U, hUp, hr, ?_, ?_, ?_, ?_⟩
  · intro p hp x hx
    have ht := htranslate p hp x hx
    change -S.radius - movingCenter D p e < x ∧ x < S.radius - movingCenter D p e
    constructor <;> linarith [ht.1, ht.2]
  · apply S.parametrization_smooth.comp
      (((hsmooth.mono hUp).comp (s := U ×ˢ Ioo (-r) r) contDiffOn_fst (fun _ hz ↦ hz.1)).add
        contDiffOn_snd)
    intro z hz
    exact htranslate z.1 hz.1 z.2 hz.2
  · intro p hp x hx y hy heq
    have hcoords := congrArg S.coordinate heq
    change S.coordinate (S.parametrization (movingCenter D p e + x)) =
      S.coordinate (S.parametrization (movingCenter D p e + y)) at hcoords
    rw [S.left_inverse _ (htranslate p hp x hx),
      S.left_inverse _ (htranslate p hp y hy)] at hcoords
    exact add_left_cancel hcoords
  · intro p hp x hx
    rw [hderiv p hp x hx]
    exact (D.localData e).transverse p (hUp hp) _ (htranslate p hp x hx)

end Hilbert16.HostSectionGaps
