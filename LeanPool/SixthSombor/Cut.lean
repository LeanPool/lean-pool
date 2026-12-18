/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Basic

/-!
The cut inequality for the degree orientation. Contributions of equal-degree
edges vanish. Saturation of the bound, together with the local equality
conditions, forces a complete split graph.
-/

@[expose] public section


namespace SixthSombor
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem flow_antisymm (v w : V) : flow G v w = -flow G w v := by
  by_cases h : G.Adj v w
  · rcases lt_trichotomy (G.degree v) (G.degree w) with hlt | heq | hgt
    · simp [flow, h, h.symm, hlt, hlt.not_gt]
    · simp [flow, h, h.symm, heq]
    · simp [flow, h, h.symm, hgt, hgt.not_gt]
  · have h' : ¬ G.Adj w v := fun h' => h h'.symm
    simp [flow, h, h']

omit [DecidableEq V] in
private theorem flow_le_one (v w : V) : flow G v w ≤ 1 := by
  unfold flow
  split_ifs <;> norm_num

omit [DecidableEq V] in
private theorem bal_neighbors (v : V) :
    bal G v = ∑ w ∈ G.neighborFinset v, flow G v w := by
  symm
  apply sum_subset (subset_univ _)
  intro w _ hw
  simp [flow, mt (G.mem_neighborFinset v w).mpr hw]

omit [DecidableEq V] in
theorem bal_le (v : V) : (bal G v).toNat ≤ G.degree v := by
  rw [Int.toNat_le, bal_neighbors]
  calc
    _ ≤ ∑ _w ∈ G.neighborFinset v, (1 : ℤ) := sum_le_sum (fun w _ => flow_le_one G v w)
    _ = _ := by simp

omit [DecidableEq V] in
private theorem full_inflow {v w : V}
    (hpos : 0 < bal G v) (heq : (bal G v).toNat = G.degree v) (hvw : G.Adj v w) :
    flow G v w = 1 := by
  have he : ∑ w ∈ G.neighborFinset v, flow G v w = ∑ _w ∈ G.neighborFinset v, (1 : ℤ) := by
    rw [← bal_neighbors]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree,
      ← heq, Int.toNat_of_nonneg hpos.le]
  exact (sum_eq_sum_iff_of_le (fun w _ => flow_le_one G v w)).mp he w
    ((G.mem_neighborFinset v w).mpr hvw)

omit [DecidableEq V] in
private theorem internal_zero (s : Finset V) :
    (∑ v ∈ s, ∑ w ∈ s, flow G v w) = 0 := by
  have h : (∑ v ∈ s, ∑ w ∈ s, flow G v w) = -(∑ v ∈ s, ∑ w ∈ s, flow G v w) := by
    calc
      _ = ∑ v ∈ s, ∑ w ∈ s, -flow G w v :=
        sum_congr rfl fun v _ => sum_congr rfl fun w _ => flow_antisymm G v w
      _ = _ := by rw [sum_comm]; simp only [sum_neg_distrib]
  omega

private theorem cut_identity :
    ((∑ v ∈ pos G, (bal G v).toNat : ℕ) : ℤ) =
      ∑ v ∈ pos G, ∑ w ∈ (pos G)ᶜ, flow G v w := by
  rw [Nat.cast_sum]
  calc
    _ = ∑ v ∈ pos G, ((∑ w ∈ pos G, flow G v w) + ∑ w ∈ (pos G)ᶜ, flow G v w) := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_add_sum_compl]
      exact Int.toNat_of_nonneg (le_of_lt (mem_filter.mp hv).2)
    _ = _ := by rw [sum_add_distrib, internal_zero, zero_add]

theorem cut_le : (∑ v ∈ pos G, (bal G v).toNat) ≤ (pos G).card * (pos G)ᶜ.card := by
  apply Int.ofNat_le.mp
  rw [cut_identity]
  calc
    _ ≤ ∑ _v ∈ pos G, ∑ _w ∈ (pos G)ᶜ, (1 : ℤ) :=
      sum_le_sum fun v _ => sum_le_sum fun w _ => flow_le_one G v w
    _ = _ := by simp

private theorem crossing_eq
    (hcut : (∑ v ∈ pos G, (bal G v).toNat) = (pos G).card * (pos G)ᶜ.card) :
    ∀ v ∈ pos G, ∀ w ∈ (pos G)ᶜ, flow G v w = 1 := by
  have he : (∑ v ∈ pos G, ∑ w ∈ (pos G)ᶜ, flow G v w) =
      ∑ _v ∈ pos G, ∑ _w ∈ (pos G)ᶜ, (1 : ℤ) := by
    rw [← cut_identity, hcut]
    simp
  intro v hv
  apply (sum_eq_sum_iff_of_le (s := (pos G)ᶜ) (fun w _ => flow_le_one G v w)).mp
  exact (sum_eq_sum_iff_of_le (fun x _ =>
    sum_le_sum (s := (pos G)ᶜ) (fun y _ => flow_le_one G x y))).mp he v hv

/-- A vertex opposite the positive side of a saturated cut has negative
balance when the positive side is at least as large. Its self-pair gives
the strict loss even for a cut whose two sides have the same size. -/
private theorem outside_neg
    (hcut : (∑ v ∈ pos G, (bal G v).toNat) = (pos G).card * (pos G)ᶜ.card)
    (hhalf : (pos G)ᶜ.card ≤ (pos G).card) (w : V) (hw : w ∈ (pos G)ᶜ) :
    bal G w < 0 := by
  have hleft : (∑ v ∈ pos G, flow G w v) = -((pos G).card : ℤ) := by
    calc
      _ = ∑ _v ∈ pos G, (-1 : ℤ) := by
        refine sum_congr rfl fun v hv => ?_
        rw [flow_antisymm, crossing_eq G hcut v hv w hw]
      _ = _ := by simp
  have hright : (∑ v ∈ (pos G)ᶜ, flow G w v) < ((pos G)ᶜ.card : ℤ) := by
    calc
      _ < ∑ _v ∈ (pos G)ᶜ, (1 : ℤ) :=
        sum_lt_sum (fun v _ => flow_le_one G w v)
          ⟨w, hw, by simp [flow]⟩
      _ = _ := by simp
  rw [bal, ← sum_add_sum_compl (pos G), hleft]
  omega

/-- At equality every edge inside the positive side would have to
contribute one at both ends, contradicting antisymmetry. All other
vertices are universal by the strict sign of their balances. -/
theorem cut_split
    (hcut : (∑ v ∈ pos G, (bal G v).toNat) = (pos G).card * (pos G)ᶜ.card)
    (hhalf : (pos G)ᶜ.card ≤ (pos G).card)
    (hin : ∀ v ∈ pos G, (bal G v).toNat = G.degree v)
    (hout : ∀ v : V, bal G v < 0 → G.degree v = Fintype.card V - 1) :
    IsSplit G (pos G)ᶜ := by
  have hu : ∀ v ∈ (pos G)ᶜ, G.IsUniversal v := fun v hv =>
    (G.degree_eq_card_sub_one v).mp (hout v (outside_neg G hcut hhalf v hv))
  intro v w
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    by_cases hv : v ∈ pos G
    · by_cases hw : w ∈ pos G
      · have hvw := full_inflow G (mem_filter.mp hv).2 (hin v hv) h
        have hwv := full_inflow G (mem_filter.mp hw).2 (hin w hw) h.symm
        have hanti := flow_antisymm G v w
        omega
      · exact Or.inr (mem_compl.mpr hw)
    · exact Or.inl (mem_compl.mpr hv)
  · rintro ⟨hne, hv | hw⟩
    · exact hu v hv hne
    · exact (hu w hw hne.symm).symm

end SixthSombor
