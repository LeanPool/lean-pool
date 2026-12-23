/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The endpoint Sobolev embedding on bounded Lipschitz domains

On a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < n`, the value map
`W^{1,s}(Ω) → L^{s*}(Ω)`, `s* = ns/(n-s)`, is a bounded real linear map whose value is a.e. the
original value (`exists_endpoint_embedding`).

The map sends `u` to the class in `L^{s*}(Ω)` of the Lipschitz-domain extension `E u ∈ W^{1,s}(ℝⁿ)`
`exists_reflection_extension`. The extension vanishes off a fixed compact set, so it lies in
`W^{1,s}_0(ℝⁿ)` (`mem_zeroTraceSubspace_of_isCompact` with `Ω = ⊤`), and the zero-trace Sobolev
inequality `sobolev_zero` on `D = ⊤` bounds its `L^{s*}(ℝⁿ)` norm by `C ‖D(E u)‖_{Lˢ} ≤ C ‖E‖ ‖u‖`.
Restriction to `Ω` does not increase the norm. The helper `DC1_exists_embedding_bound` also
records the explicit bound `‖I u‖ ≤ C ‖u‖` with a named constant.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- The value of a sum of Sobolev elements is the sum of the values. -/
theorem DC1_value_add {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (a b : SobolevSpace D s) : (a + b).value = a.value + b.value :=
  rfl

/-- The value of a scalar multiple of a Sobolev element is the scalar multiple of the value. -/
theorem DC1_value_smul {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (c : ℝ) (a : SobolevSpace D s) : (c • a).value = c • a.value :=
  rfl

/-- The `Lˢ` norm of the gradient is at most the `W^{1,s}` norm. -/
theorem DC1_norm_grad_le {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (a : SobolevSpace D s) : ‖a.grad‖ ≤ ‖a‖ :=
  WithLp.norm_snd_le (x := (a : WithLp (ENNReal.ofReal s)
    (Lp ℝ (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))) ×
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))))))

/-- The endpoint embedding with an explicit constant: a continuous linear
`I : W^{1,s}(Ω) → L^{ns/(n-s)}(Ω)` with `I u = u.value` a.e. on `Ω` and `‖I u‖ ≤ C ‖u‖`. -/
theorem DC1_exists_embedding_bound {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))] :
    ∃ (I : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))) (C : ℝ), 0 ≤ C ∧
      (∀ u : SobolevSpace Ω s, I u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value) ∧
      ∀ u : SobolevSpace Ω s, ‖I u‖ ≤ C * ‖u‖ := by
  obtain ⟨E, K, hK, hE⟩ := exists_reflection_extension Ω hb hΩ s
  obtain ⟨C, hC, hemb⟩ := sobolev_zero hn s hsn
  have hle : volume.restrict (Ω : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (fun x _ => by simp) le_rfl
  have hzero : ∀ u : SobolevSpace Ω s,
      E u ∈ zeroTraceSubspace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) s := fun u =>
    mem_zeroTraceSubspace_of_isCompact (E u) hK (fun x _ => by simp)
      (ae_restrict_of_ae (hE u).2.1)
  have hmem : ∀ u : SobolevSpace Ω s,
      MemLp (⇑(E u).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s))) (volume.restrict (Ω :
          Set (Fin n → ℝ))) := fun u =>
    (hemb ⊤ ⟨E u, hzero u⟩).1.mono_measure hle
  have hbound : ∀ u : SobolevSpace Ω s,
      eLpNorm (⇑(E u).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal (C * ‖(E u).grad‖) := fun u => by
    calc eLpNorm (⇑(E u).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ eLpNorm (⇑(E u).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
            (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) :=
          eLpNorm_mono_measure _ hle
      _ ≤ ENNReal.ofReal C * eLpNorm (⇑(E u).grad) (ENNReal.ofReal s)
            (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) :=
          (hemb ⊤ ⟨E u, hzero u⟩).2
      _ = ENNReal.ofReal (C * ‖(E u).grad‖) := by
          rw [ENNReal.ofReal_mul hC.le, ofReal_norm, Lp.eNorm_def]
  let L : SobolevSpace Ω s →ₗ[ℝ] Lp ℝ (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    { toFun := fun u => (hmem u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_add, DC1_value_add]
        exact (Lp.coeFn_add _ _).filter_mono (ae_mono hle)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_smul, DC1_value_smul]
        exact (Lp.coeFn_smul _ _).filter_mono (ae_mono hle) }
  have hL : ∀ u : SobolevSpace Ω s, ‖L u‖ ≤ (C * ‖E‖) * ‖u‖ := fun u => by
    change ‖(hmem u).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound u)).trans ?_
    have h1 : ‖(E u).grad‖ ≤ ‖E u‖ := DC1_norm_grad_le (E u)
    have h2 : ‖E u‖ ≤ ‖E‖ * ‖u‖ := E.le_opNorm u
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
  refine ⟨L.mkContinuous (C * ‖E‖) hL, C * ‖E‖, by positivity, fun u => ?_,
    fun u => by rw [LinearMap.mkContinuous_apply]; exact hL u⟩
  rw [LinearMap.mkContinuous_apply]
  exact (MemLp.coeFn_toLp (hmem u)).trans (hE u).1

/-- On a bounded Lipschitz domain, `n ≥ 2`, `1 ≤ s < n`, the value map
`W^{1,s}(Ω) → L^{ns/(n-s)}(Ω)` is a bounded real linear map with the original value a.e.. -/
theorem exists_endpoint_embedding {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))] :
    ∃ I : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ u : SobolevSpace Ω s, I u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value := by
  obtain ⟨I, -, -, hI, -⟩ := DC1_exists_embedding_bound hn Ω hb hΩ s hsn
  exact ⟨I, hI⟩

end PLaplace

end
