/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187NativeMehlerForcingCutoff
public import LeanPool.C187.C187CompactResolventHeatSymmetry
public import LeanPool.C187.C187DualHeatApproximation

/-! At positive time the exact native cutoff heat images have an L² limit. -/

@[expose] public section

open Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace C187.PassB

attribute [local irreducible] compactResolventHeat in
private theorem exists_heat_limit_of_graph_cutoffs {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (j : W →L[ℝ] H) (T : H →L[ℝ] W) (R : H →L[ℝ] H)
    (hR : R = j.comp T) (hc : IsCompactOperator R) (hs : R.IsSymmetric)
    (s : ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (F : ℕ → H) {f : StrongDual ℝ W}
    (hCut : Tendsto (fun n => (toDual ℝ H (F n)).comp j) atTop (𝓝 f))
    {S : Set H} (hClosed : IsClosed S)
    (hSector : ∀ n, compactResolventHeat R hc hs s t (F n) ∈ S) :
    let heat := compactResolventHeat R hc hs s t
    ∃ (lift : H →L[ℝ] W) (D : StrongDual ℝ W →L[ℝ] H),
      j.comp lift = heat ∧ (∀ (g : StrongDual ℝ W) (v : H), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      Tendsto (fun n => heat (F n)) atTop (𝓝 (D f)) ∧ D f ∈ S := by
  intro heat
  obtain ⟨B, hB⟩ := exists_compactResolventHeat_factor R hc hs s t ht
  have hSym : heat.IsSymmetric := compactResolventHeat_isSymmetric R hc hs s t
  let lift : H →L[ℝ] W := T.comp B
  have hLift : j.comp lift = heat :=
    (congrArg (fun A : H →L[ℝ] H => A.comp B) hR).symm.trans hB
  obtain ⟨D, hD⟩ := exists_dual_of_heat_graph_lift lift
  have hLimit := tendsto_heat_of_graphDual_cutoffs j lift heat D hLift hSym hD F hCut
  exact ⟨lift, D, hLift, hD, hLimit, hClosed.mem_of_tendsto hLimit
    (Eventually.of_forall hSector)⟩

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

private theorem isClosed_configurationSubmodule :
    IsClosed (antisymmetricConfigurationSubmodule N M : Set State) := by
  convert isClosed_antisymmetricSector (N := N) (M := M) using 1
  exact Set.ext fun u => mem_antisymmetricConfigurationSubmodule u

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The native positive-time heat of actual square-integrable approximants
converges in L² to the form-dual heat. The limit is still in the physical sector. -/
theorem exists_native_heat_limit_of_form_cutoffs {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (F : ℕ → State) {f : StrongDual ℝ G}
    (hCut : Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f)) :
    let heat := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t
    ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
      (J).comp lift = heat ∧ (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      Tendsto (fun n => heat (F n)) atTop (𝓝 (D f)) ∧ D f ∈ antisymmetricConfigurationSubmodule
          N M := by
  exact exists_heat_limit_of_graph_cutoffs (H := State) (W := G) J T R hR hCompact
    hPos.isSymmetric s t ht F hCut isClosed_configurationSubmodule
    (fun n => @native_positive_heat_mem_sector N M ωx ωy s w hrel T R hR hPos hCompact t ht (F n))

end C187.PassB
