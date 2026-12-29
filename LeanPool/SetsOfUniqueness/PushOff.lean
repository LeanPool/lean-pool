/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Dual

/-!
# The push-off lemma (PROOF.md, 8.3)

Let `K_0, K_1, …` be sets none of which carries a nonzero product `v • S`. Then arbitrarily close to
`S` there is a pseudofunction supported in a closed set that is disjoint from all the `K_j`. The
proof multiplies `S` successively by functions that vanish near `K_0, K_1, …`; by Hahn–Banach (1.5)
each step can be made arbitrarily small. In the Interior theorem `K_j` is the set where all partial
sums are at most `j`.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- One step of (8.3): `T = v • S` is close to `h • T` for some `h` that is `0` near `K`. -/
theorem push_off_step_aux (S : PF) (K : Set 𝕋)
    (hS : ∀ v : Wiener, SuppIn (v • S) K → v • S = 0) (v : Wiener) (η : ℝ) (hη : 0 < η) :
    ∃ (h : Wiener) (O : Set 𝕋), IsOpen O ∧ K ⊆ O ∧ (∀ x ∈ O, ev h x = 0) ∧
      ‖(h • (v • S) - v • S : PF)‖ < η := by
  let V : Submodule ℂ PF :=
    { carrier := {R | ∃ h : Wiener, (∀ᶠ x in 𝓝ˢ K, ev h x = 0) ∧ h • (v • S) = R}
      zero_mem' := ⟨0, Eventually.of_forall ev_zero, zero_smul Wiener _⟩
      add_mem' := by
        rintro _ _ ⟨h, h1, rfl⟩ ⟨k, k1, rfl⟩
        refine ⟨h + k, ?_, add_smul h k _⟩
        filter_upwards [h1, k1] with x hx hx'
        rw [ev_add, hx, hx', add_zero]
      smul_mem' := by
        rintro c _ ⟨h, h1, rfl⟩
        refine ⟨c • h, ?_, smul_assoc c h _⟩
        filter_upwards [h1] with x hx
        rw [ev_smul, hx, mul_zero] }
  have hV : v • S ∈ closure (V : Set PF) := by
    by_contra hcon
    obtain ⟨f, hf1, hf2⟩ := exists_pair_ne_zero V (v • S) hcon
    have h1 : SuppIn ((f * v) • S) K := fun h hh => by
      rw [mul_smul, pair_comm_smul]
      exact hf2 _ ⟨h, hh, rfl⟩
    apply hf1
    rw [pair, ← mul_smul, hS _ h1]; rfl
  obtain ⟨_, ⟨h, h1, rfl⟩, h2⟩ := Metric.mem_closure_iff.1 hV η hη
  obtain ⟨O, hO, hKO, hO'⟩ := eventually_nhdsSet_iff_exists.1 h1
  exact ⟨h, O, hO, hKO, hO', by rwa [← dist_eq_norm, dist_comm]⟩

/-- (8.3) The push-off lemma: if none of the sets `K j` carries a nonzero product `v • S`, then
within every `ε > 0` of `S` there is a `T` supported in a closed set disjoint from all the `K j`. -/
theorem push_off (S : PF) (K : ℕ → Set 𝕋)
    (hS : ∀ (j : ℕ) (v : Wiener), SuppIn (v • S) (K j) → v • S = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : PF) (F : Set 𝕋), IsClosed F ∧ SuppIn T F ∧ ‖T - S‖ ≤ ε ∧ ∀ j, Disjoint F (K j) := by
  choose h O hO1 hO2 hO3 hO4 using fun (j : ℕ) (v : Wiener) =>
    push_off_step_aux S (K j) (hS j) v (ε / 2 / 2 ^ j) (by positivity)
  -- `v (j + 1) = h j * v j`, and `F (j + 1)` is `F j` without the open set where `h j = 0`
  let v : ℕ → Wiener := fun n => Nat.rec 1 (fun j w => h j w * w) n
  have v1 (j : ℕ) : v (j + 1) = h j (v j) * v j := rfl
  let F : ℕ → Set 𝕋 := fun n => Nat.rec univ (fun j A => A ∩ (O j (v j))ᶜ) n
  have F1 (j : ℕ) : F (j + 1) = F j ∩ (O j (v j))ᶜ := rfl
  have hFc (n : ℕ) : IsClosed (F n) := by
    induction n with
    | zero => exact isClosed_univ
    | succ j ih => rw [F1]; exact ih.inter (hO1 j (v j)).isClosed_compl
  have hFa : Antitone F := antitone_nat_of_succ_le fun j => by rw [F1]; exact inter_subset_left
  have hT (n : ℕ) : SuppIn (v n • S) (F n) := by
    induction n with
    | zero => exact suppIn_univ _
    | succ j ih =>
      rw [v1, mul_smul, F1]
      exact ih.smul_inter (hO1 j (v j)).isClosed_compl _ fun x hx => hO3 j (v j) x (not_not.1 hx)
  have hd (n : ℕ) : dist (v n • S : PF) (v (n + 1) • S : PF) ≤ ε / 2 / 2 ^ n := by
    rw [v1, mul_smul, dist_comm, dist_eq_norm]; exact (hO4 n (v n)).le
  obtain ⟨T, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
  refine ⟨T, ⋂ n, F n, isClosed_iInter hFc, suppIn_iInter_of_tendsto _ T F hFc hFa hT hlim, ?_,
    fun j => ?_⟩
  · have h0 := dist_le_of_le_geometric_two_of_tendsto₀ hd hlim
    have v0 : (v 0 • S : PF) = S := one_smul Wiener S
    rwa [v0, dist_comm, dist_eq_norm] at h0
  · rw [Set.disjoint_left]
    intro x hx hxK
    have h1 := mem_iInter.1 hx (j + 1)
    rw [F1] at h1
    exact h1.2 (hO2 j (v j) hxK)

end Uniq
