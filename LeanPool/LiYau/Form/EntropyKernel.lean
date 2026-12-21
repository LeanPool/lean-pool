/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EntropyPair
public import LeanPool.LiYau.Form.IntrinsicLY

/-! # The entropy interface on compact spaces and under the kernel estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

namespace Kernel

/-- The intrinsic heat kernel equipped with entropy identities. -/
def intrinsicEntropy (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : EntropyKernel X where
  toBridgeKernel := K.intrinsicBridge h d m
  ibp_kernel t ht x y r hr :=
    (K.intrinsicHeat_kernel h d m).pair_ibp h d
      ((K.intrinsicHeat_kernel h d m).row_rep h ht y) x hr
  Γb_chain _ _ _ _ _ a b _ c i j k := h.localBilin_chain d a b isOpen_Ioi i j k c
  Γb_prod_chain _ _ _ _ _ a b c e i j k := h.localBilin_prod_chain d a b isOpen_Ioi i j k c e
  ent_pair_deriv ε he t _ x y s hs := by
    have q : RowBound (K.intrinsicHeat h d m).p := by
      intro r hr
      rw [K.intrinsicHeat_pos_eq h d m hr]
      exact B r hr
    exact (K.intrinsicHeat_kernel h d m).entropy_derivative h d q he x y hs.1 hs.2

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [μ.Regular] [SigmaFinite μ] in
include K in
theorem rowBound_compact [CompactSpace X] : RowBound p := by
  intro t ht x
  have a : Continuous (p t x) := (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,j⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  exact ⟨M,fun z => (le_abs_self _).trans (j z (mem_univ _))⟩

include K m in
theorem rowBound_LY {A Λ δ : ℝ} (hδ : 0 < δ) (L : h.HasLY d p A Λ δ) : RowBound p := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  intro s hs x
  have j := G.V_pos x (show 0 < 2 * Real.sqrt s by positivity)
  refine ⟨2 ^ (A / δ) * Real.exp (Λ * s / δ + δ) / G.V x (2 * Real.sqrt s),fun z => ?_⟩
  apply (le_div_iff₀ j).mpr
  rw [← K.intrinsicHeat_pos_eq h d m hs]
  exact G.row_sup hδ a hs x z

/-- The entropy kernel using the row bound supplied by the Li–Yau estimate. -/
def entropyOfLY (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    {A Λ δ : ℝ} (hδ : 0 < δ) (L : h.HasLY d p A Λ δ) : EntropyKernel X :=
  K.intrinsicEntropy h d m (K.rowBound_LY h d m hδ L)

end Kernel
end
end LiYau.FormData.IsDirichlet
