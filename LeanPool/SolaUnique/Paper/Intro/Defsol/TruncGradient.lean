/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.Product.Global

/-! # Defsol: Trunc Gradient -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `defsol#trunc-gradient`: under (R1), `G` is the Sobolev gradient of
`u`, and the gradient of every Sobolev representative of `T_k u` is
`1_{|u| < k} G` almost everywhere. -/
theorem defsol.trunc_gradient {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
    (htrunc : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) :
    HasWeakGradient Ω u G ∧
      ∀ (k : ℝ) (hk : 0 < k),
        MemSobolev Ω p Fact.out (fun x => trunc k hk (u x))
          (fun x => if |u x| < k then G x else 0) ∧
        ∀ w : SobolevSpace Ω p,
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x => if |u x| < k then G x else 0 := by
  have hs : 1 < sStar n p hp hpn :=
    (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have hu₁ := hu 1 le_rfl hs
  have huLoc : MemSobolevLoc Ω 1 le_rfl u G :=
    ⟨fun _ _ hVΩ => P2_memLp_restrict hu₁.1 hVΩ,
      fun _ _ hVΩ => P2_memLp_restrict hu₁.2.1 hVΩ, hu₁.2.2⟩
  refine ⟨hu₁.2.2, ?_⟩
  intro k hk
  have hgrad (w : SobolevSpace Ω p)
      (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0 := by
    have hwLoc := memSobolevLoc_of_sobolevSpace Fact.out w
    have hjet : MemSobolevLoc Ω p Fact.out (fun x => trunc k hk (u x))
        (fun x => WithLp.ofLp (w.grad x)) :=
      ⟨fun V hV hVΩ => (hwLoc.1 V hV hVΩ).ae_eq
          (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hw),
        hwLoc.2.1, hasWeakGradient_congr_ae hwLoc.2.2 hw (Filter.EventuallyEq.refl _ _)⟩
    exact weakGradient_ae_eq_of_memLpLoc hjet
      (((lem_chain Ω p hp hpn).2.1 u G huLoc).2 k hk)
  obtain ⟨w, hw⟩ := htrunc k hk
  have hjet := memSobolev_of_sobolevSpace w
  exact ⟨⟨hjet.1.ae_eq hw, hjet.2.1.ae_eq (hgrad w hw),
    hasWeakGradient_congr_ae hjet.2.2 hw (hgrad w hw)⟩, hgrad⟩

end PLaplace.Paper

end
