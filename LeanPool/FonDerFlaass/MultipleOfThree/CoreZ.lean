/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CorePhi
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreSplit

/-! # Core Z -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
theorem core_adj_arcs {G : V → V → Prop} (ho : oriented G) (S : Finset V) :
    arcs (adj G) S = 2 * arcs G S := by
  unfold arcs deg
  simp only [bit_adj ho, sum_add_distrib]
  rw [show (∑ u ∈ S, ∑ v ∈ S, bit (G v u)) =
      ∑ u ∈ S, ∑ v ∈ S, bit (G u v) from sum_comm]
  ring

open scoped Classical in
theorem core_tri6_nonneg (R : V → V → Prop) (S : Finset V) : 0 ≤ tri6 R S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)

open scoped Classical in
theorem corePhi_total {G : V → V → Prop} (ho : oriented G) {A B : Finset V}
    (hd : Disjoint A B) (D r : ℤ) (hD : 0 < D)
    (hDr : err G A B ≤ D * (r - D))
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ D) :
    phi2 (jj G A B) (A ∪ B) ≤ 2 * r * err G A B := by
  have hs : symm0 (jj G A B) := by
    rw [← coreJ_adj G A B]
    exact coreJ_symm0 (adj_symm0 ho) hd
  have he := coreJ_arcs_adj ho hd
  have hh := core_phi2_le (A ∪ B) D (err G A B) hs he hD hcap
  have hprod := mul_le_mul_of_nonneg_right hDr (err_nonneg G A B)
  have hh' : D * phi2 (jj G A B) (A ∪ B) ≤ D * (2 * r * err G A B) := by
    nlinarith only [hh, hprod]
  exact le_of_mul_le_mul_left hh' hD

open scoped Classical in
theorem corePhi_sides {G : V → V → Prop} (ho : oriented G) {A B : Finset V}
    (hd : Disjoint A B) (DA DB : ℤ) (hDA : 0 < DA) (hDB : 0 < DB)
    (hcapA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA)
    (hcapB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB) :
    DA * phi2 (adj G) A ≤ 2 * (DA ^ 2 * arcs G A + (arcs G A) ^ 2) ∧
      DB * phi2 (adj G) B ≤ 2 * (DB ^ 2 * arcs G B + (arcs G B) ^ 2) := by
  rw [← coreJ_adj G A B] at hcapA hcapB
  constructor
  · apply core_phi2_le A DA (arcs G A) (adj_symm0 ho) (core_adj_arcs ho A) hDA
    intro u hu
    have h := hcapA u hu
    rw [coreJ_deg_left (adj G) hd hu] at h
    linarith only [h, deg_nonneg (fun v w => ¬adj G v w) B u]
  · apply core_phi2_le B DB (arcs G B) (adj_symm0 ho) (core_adj_arcs ho B) hDB
    intro u hu
    have h := hcapB u hu
    rw [coreJ_deg_right (adj G) hd hu] at h
    linarith only [h, deg_nonneg (fun v w => ¬adj G v w) A u]

open scoped Classical in
theorem coreZ_sides {G : V → V → Prop} (ho : oriented G) {A B : Finset V}
    (hd : Disjoint A B) (DA DB : ℤ)
    (hcapA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA)
    (hcapB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB) :
    6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) ≤
      3 * phi2 (adj G) A + 3 * phi2 (adj G) B + (12 * (DA + DB) - 12) * miss G A B := by
  rw [← coreJ_adj G A B] at hcapA hcapB ⊢
  have h := coreJ_phi2_split (adj_symm0 ho) hd DA DB hcapA hcapB
  change _ ≤ _ + _ + (4 * (DA + DB) - 4) * miss G A B at h
  unfold phi2 at h ⊢
  nlinarith only [h, core_tri6_nonneg (coreJ (adj G) A B) (A ∪ B)]

end Fdf
