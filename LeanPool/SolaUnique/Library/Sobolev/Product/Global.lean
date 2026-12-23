/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Products of bounded global Sobolev jets

On an arbitrary open `Ω ⊆ ℝⁿ` (possibly of infinite volume) and for `1 ≤ r < ∞`, two global
`W^{1,r}(Ω)` jets `(u, G)`, `(v, H)` with `u`, `v ∈ L^∞(Ω)` give the global jet
`(u v, u H + v G)`, and `u v ∈ L^∞(Ω)` (`bounded_mul_jet`).

* Restriction. A global quantity in `Lᵖ(Ω)` is in `Lᵖ(V)` for every open `V ⊆ Ω`
  (`P2_memLp_restrict`), so global jets and global bounds give the hypotheses of the local
  product `bounded_mul_locJet`, which supplies the weak-gradient identity of the product.
* Global bounds. Hölder on `volume.restrict Ω` (`MemLp.mul`, `MemLp.smul`): `u v ∈ Lʳ` by the
  exponents `(∞, r, r)`, `u v ∈ L^∞` by `(∞, ∞, ∞)`, `u H + v G ∈ Lʳ` by `(∞, r, r)`. No
  finite-volume assumption is used.
-/

public section

open MeasureTheory

namespace PLaplace

section P2Helpers

variable {n : ℕ}

/-- A function in `Lᵖ(Ω)` is in `Lᵖ(V)` for every `V` whose closure lies in `Ω`. -/
theorem P2_memLp_restrict {F : Type*} [NormedAddCommGroup F] {p : ENNReal}
    {Ω V : TopologicalSpace.Opens (Fin n → ℝ)} {f : (Fin n → ℝ) → F}
    (hf : MemLp f p (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hVΩ : closure (V : Set (Fin n → ℝ)) ⊆ Ω) :
    MemLp f p (volume.restrict (V : Set (Fin n → ℝ))) :=
  hf.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)

end P2Helpers

/-- Global algebra: two bounded global `W^{1,r}` jets on an arbitrary open set have a bounded
global `W^{1,r}` product with gradient `u H + v G`, including `r = 1`. -/
theorem bounded_mul_jet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω r hr u G) (hv : MemSobolev Ω r hr v H)
    (bu : MemLp u ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (bv : MemLp v ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    MemSobolev Ω r hr (fun x => u x * v x) (fun x => u x • H x + v x • G x) ∧
      MemLp (fun x => u x * v x) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hloc := bounded_mul_locJet hr
    ⟨fun _ _ hVΩ => P2_memLp_restrict hu.1 hVΩ, fun _ _ hVΩ => P2_memLp_restrict hu.2.1 hVΩ,
      hu.2.2⟩
    ⟨fun _ _ hVΩ => P2_memLp_restrict hv.1 hVΩ, fun _ _ hVΩ => P2_memLp_restrict hv.2.1 hVΩ,
      hv.2.2⟩
    (fun _ _ hVΩ => P2_memLp_restrict bu hVΩ) (fun _ _ hVΩ => P2_memLp_restrict bv hVΩ)
  exact ⟨⟨bu.mul hv.1, (bu.smul hv.2.1).add (bv.smul hu.2.1), hloc.1.2.2⟩, bu.mul bv⟩

end PLaplace

end
