/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidComponents
public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidTransport

/-!
# Nonseparating cocircuits

Matroidal characterization and transport under equivalences of ground types.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section NonseparatingCocircuits

variable {E : Type*}

/-- A cocircuit whose complement induces a connected restriction. -/
def whitneyNonseparatingCocircuit (M : Matroid E) (B : Set E) : Prop :=
  M.IsCocircuit B ∧ MatroidCircuitConnected (M ＼ B)

end NonseparatingCocircuits

section WhitneyConnectivityTransport

variable {α β : Type*}

theorem whitney_mapEquiv_connected_iff (M : Matroid α) (f : α ≃ β) :
    MatroidCircuitConnected (M.mapEquiv f) ↔ MatroidCircuitConnected M := by
  exact matroid_mapEmbedding_connected_iff M f.toEmbedding

theorem whitney_mapEquiv_delete_connected_iff (M : Matroid α)
    (f : α ≃ β) (B : Set α) :
    MatroidCircuitConnected ((M.mapEquiv f) ＼ (Set.image f B)) ↔
      MatroidCircuitConnected (M ＼ B) := by
  rw [← Matroid.mapEquiv_delete M f B]
  exact whitney_mapEquiv_connected_iff (M ＼ B) f

end WhitneyConnectivityTransport

section WhitneyCocircuitTransport

variable {α β : Type*}

theorem whitney_mapEquiv_image_isCocircuit_iff (M : Matroid α)
    (f : α ≃ β) (B : Set α) (hB : B ⊆ M.E) :
    (M.mapEquiv f).IsCocircuit (Set.image f B) ↔ M.IsCocircuit B := by
  have hdual : (M.mapEquiv f)✶ = M✶.mapEquiv f := by
    simp only [Matroid.mapEquiv_eq_map, Matroid.map_dual]
  rw [Matroid.isCocircuit_def, Matroid.isCocircuit_def, hdual]
  have hd : B ⊆ M✶.E := by
    rw [Matroid.dual_ground]
    exact hB
  exact matroid_mapEmbedding_image_isCircuit_iff M✶ f.toEmbedding B hd

theorem whitney_mapEquiv_nonseparatingCocircuit_iff (M : Matroid α)
    (f : α ≃ β) (B : Set α) (hB : B ⊆ M.E) :
    whitneyNonseparatingCocircuit (M.mapEquiv f) (Set.image f B) ↔
      whitneyNonseparatingCocircuit M B := by
  unfold whitneyNonseparatingCocircuit
  rw [whitney_mapEquiv_image_isCocircuit_iff M f B hB,
    whitney_mapEquiv_delete_connected_iff M f B]

end WhitneyCocircuitTransport

end Theorie.Reseaux
