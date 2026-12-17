/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Thermal Geometric Bridge -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {Γ V W : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Convert a simple witness list to the sum of physical masses of its distinct sites. -/
def contourPathMass (m : Γ → ℕ) (xs : List Γ) : ℕ :=
  ∑ i ∈ xs.toFinset, m i

omit [Fintype Γ] in
theorem contourPathMass_nodup (m : Γ → ℕ) (xs : List Γ) (hxs : xs.Nodup) :
    contourPathMass m xs = (xs.map m).sum := by
  classical
    induction xs with
  | nil => simp [contourPathMass]
  | cons x xs ih =>
    obtain ⟨hm, hn⟩ := List.nodup_cons.mp hxs
    simp only [contourPathMass, List.toFinset_cons, List.map_cons, List.sum_cons]
    rw [sum_insert (by simpa)]
    exact congrArg (m x + ·) (ih hn)

theorem real_hasSum_geometric_after (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (N : ℕ) :
    HasSum (fun n : ℕ => if N ≤ n then a ^ n else 0) (a ^ N / (1 - a)) :=
  by
  let f : ℕ → ℝ := fun n => if N ≤ n then a ^ n else 0
  have hsum : HasSum (fun n : ℕ => a ^ N * a ^ n) (a ^ N * (1 - a)⁻¹) :=
    (hasSum_geometric_of_lt_one ha ha').mul_left _
  have hf (n : ℕ) : f (n + N) = a ^ N * a ^ n := by simp [f, pow_add, mul_comm]
  have hh : HasSum (fun n : ℕ => f (n + N)) (a ^ N / (1 - a)) := by
    simpa [hf, div_eq_mul_inv] using hsum
  have hs := (hasSum_nat_add_iff (f := f) N).mp hh
  have hzero : ∑ i ∈ range N, f i = 0 :=
    by
    apply sum_eq_zero
    intro i hi
    dsimp [f]
    exact ite_eq_right (Nat.not_le_of_gt (mem_range.mp hi))
  rw [hzero, add_zero] at hs
  exact hs

/-- Invalid pairs have exactly zero probability, so the finite bridge event may be
replaced by its restriction to compatible configurations. -/
theorem gas_bridge_mass_restrict (C : Γ → Γ → Prop) (act : Γ → ℝ) (fill : Γ → V → Bit)
    (root : V) (remote : W → V) :
    finiteEventMass (doubleMass (gasMass (pairAllowed C) act))
        (clusterBridge C fill root remote) =
      finiteEventMass (doubleMass (gasMass (pairAllowed C) act))
        (fun p =>
          (pairAllowed C p.1 ∧ pairAllowed C p.2) ∧ clusterBridge C fill root remote p) :=
  by
  classical
  unfold finiteEventMass
  apply sum_congr rfl
  intro p _
  by_cases h1 : pairAllowed C p.1 <;> by_cases h2 : pairAllowed C p.2 <;>
    simp [h1, h2, doubleMass, gasMass, gasWeight]

/-- Rooted-bridge probability decays geometrically with the minimal bridge mass,
given the deterministic rooted path census. Both copies may be correlated
internally. The bound has no factor for the size of the remote set. -/
theorem gas_bridge_geometric_of_census (C : Γ → Γ → Prop) (m : Γ → ℕ) (hm : ∀ γ, 0 < m γ)
    (fill : Γ → V → Bit) (root : V) (remote : W → V) (u D : ℝ) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hsmall : D * (2 * u) < 1) (N : ℕ) (P : Finset (List Γ))
    (hMass : ∀ xs ∈ P, N ≤ contourPathMass m xs) (hNodup : ∀ xs ∈ P, xs.Nodup)
    (hCensus : ∀ k, ((P.filter (fun xs => contourPathMass m xs = k)).card : ℝ) ≤ D ^ k)
    (hCover :
      ∀ (p : Finset Γ × Finset Γ),
        pairAllowed C p.1 ∧ pairAllowed C p.2 →
          clusterBridge C fill root remote p → ∃ xs ∈ P, xs.toFinset ⊆ p.1 ∪ p.2) :
    finiteEventMass (doubleMass (gasMass (pairAllowed C) (fun γ => u ^ m γ)))
        (clusterBridge C fill root remote) ≤
      (D * (2 * u)) ^ N / (1 - D * (2 * u)) :=
  by
  classical
  let μ := gasMass (pairAllowed C) (fun γ => u ^ m γ)
  have hμ :=
    gasMass_nonneg _ (pairAllowed_empty C) (fun γ => u ^ m γ) (fun γ => pow_nonneg hu _)
  have hdouble (p : Finset Γ × Finset Γ) : 0 ≤ doubleMass μ p := mul_nonneg (hμ _) (hμ _)
  rw [gas_bridge_mass_restrict]
  have hu2 : 0 ≤ 2 * u := by positivity
  let T := P.image (contourPathMass m)
  have ht : ∀ xs ∈ P, contourPathMass m xs ∈ T := fun _ h => mem_image_of_mem _ h
  refine
    (finiteEventMass_cover_sum _ hdouble _ P (fun xs p => xs.toFinset ⊆ p.1 ∪ p.2)
          (fun p h => hCover p h.1 h.2)).trans
      ?_
  calc
    _ ≤ ∑ xs ∈ P, (2 * u) ^ (contourPathMass m xs) :=
      sum_le_sum fun xs hx => simple_path_gas_mass C m hm u hu xs (hNodup xs hx)
    _ =
        ∑ k ∈ T,
          ∑ xs ∈ P.filter (fun xs => contourPathMass m xs = k),
            (2 * u) ^ (contourPathMass m xs) :=
      by rw [sum_fiberwise_of_maps_to ht]
    _ ≤ ∑ k ∈ T, if N ≤ k then (D * (2 * u)) ^ k else 0 :=
      by
      apply sum_le_sum
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      rw [ite_eq_left (hMass x hx), mul_pow]
      have he :
        (∑ xs ∈ P.filter (fun xs => contourPathMass m xs = contourPathMass m x),
            (2 * u) ^ (contourPathMass m xs)) =
          ((P.filter (fun xs => contourPathMass m xs = contourPathMass m x)).card : ℝ) *
            (2 * u) ^ (contourPathMass m x) :=
        by
        calc
          _ =
              ∑ _xs ∈ P.filter (fun xs => contourPathMass m xs = contourPathMass m x),
                (2 * u) ^ (contourPathMass m x) :=
            sum_congr rfl (fun xs hxs => by rw [(mem_filter.mp hxs).2])
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [he]
      exact mul_le_mul_of_nonneg_right (hCensus _) (pow_nonneg hu2 _)
    _ ≤ _ := by
      have hs := real_hasSum_geometric_after _ (mul_nonneg hD hu2) hsmall N
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum T (fun _ _ => by split <;> positivity)

end
end U1.OpenFace
