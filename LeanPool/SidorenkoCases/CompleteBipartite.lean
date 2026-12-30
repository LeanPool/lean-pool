/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Positivity

/-! Sidorenko’s inequality for complete bipartite graphs, by two applications of the power mean. -/

@[expose] public section

namespace SidorenkoCases.CB

open Finset SimpleGraph TauCeti.DenseGraphLimits

theorem bipartiteEdgeCount (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj] :
    (completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card = s * t := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := Fin s) (W₂ := Fin t)
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at h
  simpa using congrArg ENat.toNat h

theorem normalizedPowerMean {X : Type} [Fintype X] [Nonempty X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ((∑ x, f x) / ((Fintype.card X : ℝ) * r)) ^ k ≤
      (∑ x, (f x) ^ k) / ((Fintype.card X : ℝ) * r ^ k) := by
  have hx : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  cases k with
  | zero => simp [hx.ne']
  | succ k =>
    have H := pow_sum_div_card_le_sum_pow (s := (univ : Finset X)) (f := f)
      (fun x _ => hf x) k
    rw [card_univ, div_le_iff₀ (pow_pos hx k)] at H
    rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((∑ x, f x ^ (k + 1)) * (Fintype.card X : ℝ) ^ k) *
          ((Fintype.card X : ℝ) * r ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring

theorem proved (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    homDensityFin (completeGraph (Fin 2)) G ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      homDensityFin (completeBipartiteGraph (Fin s) (Fin t)) G := by
  classical
  let C (f : Fin s → W) := { w : W // ∀ i, G.Adj w (f i) }
  let c (f : Fin s → W) := Fintype.card (C f)
  have count : Nat.card (completeBipartiteGraph (Fin s) (Fin t) →g G) =
      ∑ f : Fin s → W, c f ^ t := by
    let e : (completeBipartiteGraph (Fin s) (Fin t) →g G) ≃
        Σ f : Fin s → W, Fin t → C f :=
      { toFun := fun h => ⟨fun i => h (.inl i),
            fun j => ⟨h (.inr j), fun i => h.map_adj (by simp [completeBipartiteGraph_adj])⟩⟩
        invFun := fun ⟨f, g⟩ =>
          { toFun := Sum.elim f (fun j => (g j).val)
            map_rel' := by
              rintro (i | j) (a | b) h
              · simp [completeBipartiteGraph_adj] at h
              · exact ((g b).property i).symm
              · exact (g j).property a
              · simp [completeBipartiteGraph_adj] at h }
        left_inv := by
          intro h
          ext x
          cases x <;> rfl
        right_inv := by rintro ⟨f, g⟩; rfl }
    rw [Nat.card_congr e]
    simp [Nat.card_eq_fintype_card, c]
  have swap : (∑ f : Fin s → W, c f) = ∑ w : W, G.degree w ^ s := by
    let e : (Σ f : Fin s → W, C f) ≃ Σ w : W, Fin s → G.neighborSet w :=
      { toFun := fun ⟨f, w⟩ => ⟨w.val, fun i => ⟨f i, w.property i⟩⟩
        invFun := fun ⟨w, g⟩ => ⟨fun i => (g i).val, ⟨w, fun i => (g i).property⟩⟩
        left_inv := by rintro ⟨f, w⟩; rfl
        right_inv := by rintro ⟨w, g⟩; rfl }
    simpa only [Fintype.card_sigma, Fintype.card_fun, card_neighborSet_eq_degree,
      Fintype.card_fin, c] using Fintype.card_congr e
  let N := (Fintype.card W : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  have first := normalizedPowerMean (fun w : W => (G.degree w : ℝ)) (fun _ => by positivity)
    N hN s
  have second := normalizedPowerMean (fun f : Fin s → W => (c f : ℝ)) (fun _ => by positivity)
    N hN t
  have swapR : (∑ f : Fin s → W, (c f : ℝ)) = ∑ w : W, (G.degree w : ℝ) ^ s := by
    exact_mod_cast swap
  have countR : (Nat.card (completeBipartiteGraph (Fin s) (Fin t) →g G) : ℝ) =
      ∑ f : Fin s → W, (c f : ℝ) ^ t := by exact_mod_cast count
  have edge : homDensityFin (completeGraph (Fin 2)) G =
      (∑ w : W, (G.degree w : ℝ)) / (N * N) := by
    simpa only [N, sq] using SidorenkoConjecture.edgeDensity_eq_sum_degrees G
  rw [bipartiteEdgeCount, pow_mul, edge, homDensityFin_def]
  rw [countR]
  simp only [Fintype.card_sum, Fintype.card_fin, pow_add]
  have hnonneg : 0 ≤ (∑ w : W, (G.degree w : ℝ)) / (N * N) := by positivity
  apply le_trans (pow_le_pow_left₀ (pow_nonneg hnonneg s) first t)
  rw [← swapR, mul_comm (Fintype.card W : ℝ)]
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, N] using second

end SidorenkoCases.CB
