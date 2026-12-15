/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Maps.Basic

/-! # Geometry of stable-hit-centered sections
Source: manuscript §2.4, lines 269–280. Translation of the scalar coordinate leaves
the physical section unchanged, and preserves smoothness, embedding and transversality.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Stable-hit recentering preserves the smooth embedded transverse section.

Source: §2.4, lines 269–280; G11_FirstReturnTube step 5.
Proof: translation maps the centered interval into the original interval. Compose the
smooth parametrization with translation. On its image the continuous coordinate minus
the center is a left inverse; factoring through coordinateDomain and using the subtype
embedding proves that the parametrization is an embedding. The scalar chain rule shows
its derivative equals the old derivative at the translated point, so the original
nonzero transversality determinant applies. No regularity of the center in p is needed
because p is fixed throughout this assertion.
-/
theorem centeredSection_geometry {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (p : Parameters s) (hp : p ∈ D.parameters) (k : Edge s) :
    ContDiffOn ℝ ∞ (centeredParametrization D p k) (centeredInterval D p k) ∧
      Topology.IsEmbedding (fun x : centeredInterval D p k ↦ centeredParametrization D p k x) ∧
      ∀ x ∈ centeredInterval D p k,
        deriv (centeredParametrization D p k) x 0 *
            parameterField d T p (centeredParametrization D p k x) 1 -
          deriv (centeredParametrization D p k) x 1 *
            parameterField d T p (centeredParametrization D p k x) 0 ≠ 0 := by
  let S := (D.localData k).crossSection
  let c := movingCenter D p k
  have hshift : ∀ x ∈ centeredInterval D p k, c + x ∈ Ioo (-S.radius) S.radius := by
    intro x hx
    change -S.radius - c < x ∧ x < S.radius - c at hx
    constructor <;> linarith [hx.1, hx.2]
  have hsmooth : ContDiffOn ℝ ∞ (centeredParametrization D p k)
      (centeredInterval D p k) :=
    S.parametrization_smooth.comp (contDiffOn_const.add contDiffOn_id) hshift
  have hmem : ∀ x ∈ centeredInterval D p k,
      centeredParametrization D p k x ∈ S.coordinateDomain := by
    intro x hx
    exact S.image_in_domain (c + x) (hshift x hx)
  let f : centeredInterval D p k → S.coordinateDomain :=
    fun x ↦ ⟨centeredParametrization D p k x, hmem x x.property⟩
  have hf : Continuous f := hsmooth.continuousOn.domRestrict.subtype_mk _
  have hg : Continuous (fun z : S.coordinateDomain ↦ S.coordinate z - c) :=
    S.coordinate_smooth.continuousOn.domRestrict.sub continuous_const
  have hcomp : (fun z : S.coordinateDomain ↦ S.coordinate z - c) ∘ f =
      (fun x : centeredInterval D p k ↦ (x : ℝ)) := by
    funext x
    change S.coordinate (S.parametrization (c + x)) - c = x
    rw [S.left_inverse (c + x) (hshift x x.property)]
    ring
  have hembed : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hf hg (by rw [hcomp]; exact Topology.IsEmbedding.subtypeVal)
  refine ⟨hsmooth, Topology.IsEmbedding.subtypeVal.comp hembed, ?_⟩
  intro x hx
  have hdiff := (S.parametrization_smooth.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds (hshift x hx))
  have hderiv : deriv (centeredParametrization D p k) x =
      deriv S.parametrization (c + x) := by
    change deriv (fun y ↦ S.parametrization (c + y)) x = deriv S.parametrization (c + x)
    simpa only [one_smul, Function.comp_def] using
      (hdiff.hasDerivAt.scomp x ((hasDerivAt_id x).const_add c)).deriv
  rw [hderiv]
  exact (D.localData k).transverse p hp (c + x) (hshift x hx)

end Hilbert16.HostCyclicPassage
