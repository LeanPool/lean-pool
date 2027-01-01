/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountA
public import LeanPool.MandelbrotLocalConnectivity.UzC

/-!
# Rectangles between homotopic arcs, part C: uniformization

`PlaneUniformization`: uniformization of plane domains, PROVED (`uniformization`, from
`Uz.exists_dcov`). The covering of a surface by the plane is `Uz.exists_univ`.
-/

@[expose] public section

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section
namespace MLC.RectF
open MLC.SCov

/--
**Uniformization of plane domains**: an open set that omits two points has, for each of its points
`y`, a holomorphic covering `P` by the unit disk with `P 0 = y`. PROVED: `uniformization`.
(Until `mlc₅₅` the hypothesis here was the theorem of Koebe and Poincaré on all simply connected
Riemann surfaces.)
-/
def PlaneUniformization : Prop :=
  ∀ Y : Set ℂ,
    IsOpen Y → Yᶜ.Nontrivial → ∀ y ∈ Y, ∃ P : ℂ → ℂ, P 0 = y ∧ Uz.DCov (Metric.ball 0 1) P Y

theorem uniformization : PlaneUniformization := fun _ hY h _ hy => Uz.exists_dcov hY h hy

/-- the plane is a surface -/
lemma hsurf_plane : HSurf ℂ := fun y =>
  by
  let f : ℂ → HP := fun z => ⟨(z.re, Real.exp z.im), (Real.exp_pos _).le⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im)
  have hi : Injective f := fun z w h =>
    by
    have h1 : (z.re, Real.exp z.im) = (w.re, Real.exp w.im) := congrArg Subtype.val h
    exact Complex.ext (Prod.ext_iff.1 h1).1 (Real.exp_injective (Prod.ext_iff.1 h1).2)
  have hr : range f = {z : HP | 0 < z.val.2} :=
    by
    ext z; constructor
    · rintro ⟨w, rfl⟩; exact Real.exp_pos _
    · intro hz;
      exact ⟨⟨z.val.1, Real.log z.val.2⟩, Subtype.ext (Prod.ext rfl (Real.exp_log hz))⟩
  have ho : IsOpen (range f) := by
    rw [hr]
    exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)
  have hind : IsInducing f := by
    refine
      isInducing_iff_nhds.2 fun z => le_antisymm (map_le_iff_le_comap.1 hf.continuousAt) ?_
    let k : HP → ℂ := fun w => ⟨w.val.1, Real.log w.val.2⟩
    have hk : ContinuousAt k (f z) :=
      by
      have h1 :
        k = fun w : HP => ((w.val.1 : ℝ) : ℂ) + ((Real.log w.val.2 : ℝ) : ℂ) * Complex.I := by
        funext w; exact Complex.mk_eq_add_mul_I _ _
      rw [h1]
      have h2 : ContinuousAt (fun w : HP => Real.log w.val.2) (f z) :=
        ContinuousAt.log (continuous_snd.comp continuous_subtypeVal).continuousAt
          (Real.exp_pos _).ne'
      exact
        ((Complex.continuous_ofReal.comp
                (continuous_fst.comp continuous_subtypeVal)).continuousAt).add
          ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const)
    have hkf : ∀ w, k (f w) = w := fun w => Complex.ext rfl (Real.log_exp _)
    intro V hV
    refine ⟨k ⁻¹' V, hk (by rw [hkf]; exact hV), fun w hw => ?_⟩
    have : k (f w) ∈ V := hw
    rwa [hkf] at this
  have hemb : IsOpenEmbedding f := ⟨⟨hind, hi⟩, ho⟩
  exact ⟨hemb.toOpenPartialHomeomorph f, trivial⟩

end MLC.RectF
