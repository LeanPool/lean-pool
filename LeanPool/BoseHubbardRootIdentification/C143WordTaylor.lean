/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.List.Induction
public import Mathlib.Tactic.Abel

/-!
# Finite Taylor expansions for chronological contractions

A positive-duration expansion on each input coefficient propagates through
a finite product. Only the coefficients reachable along prefixes need a
common core expansion.
-/

@[expose] public section

open Asymptotics Filter Finset Set
open scoped BigOperators Topology

noncomputable section
namespace C143WordTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Order-`m` vector polynomial. Coefficients already include any factorial. -/
def polynomial (m : ℕ) (a : ℕ → E) (h : ℝ) : E :=
  ∑ k ∈ range (m + 1), h ^ k • a k

/-- Convolution of the current prefix coefficients with the next segment. -/
def nextCoefficients {C : Type*} [AddCommMonoid C]
    (b : ℕ → C → C) (a : ℕ → C) (j : ℕ) : C :=
  ∑ k ∈ range (j + 1), b (j - k) (a k)

private theorem polynomial_convolution (m : ℕ) (c : ℕ → ℕ → E) (h : ℝ) :
    (∑ k ∈ range (m + 1), h ^ k • polynomial (m - k) (c k) h) =
      polynomial m (fun j => ∑ k ∈ range (j + 1), c k (j - k)) h := by
  unfold polynomial
  simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => ⟨p.1 + p.2, p.1⟩)
    (fun p : Σ _ : ℕ, ℕ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨n, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨k, j⟩ _
    simp
  · rintro ⟨n, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    simp only
    rw [Nat.add_sub_of_le (by omega : k ≤ n)]
  · rintro ⟨k, j⟩ _
    simp

/-- Bounded propagation of the incoming remainder and the triangle of
remaining segment orders give one full-order expansion. -/
theorem segment_step (m : ℕ) (U : ℝ → E →L[ℝ] E)
    (hU : ∀ h x, ‖U h x‖ ≤ ‖x‖) (x : ℝ → E)
    (a : ℕ → E) (c : ℕ → ℕ → E)
    (hx : (fun h => x h - polynomial m a h) =o[𝓝[>] 0] fun h => h ^ m)
    (hc : ∀ k ≤ m,
      (fun h => U h (a k) - polynomial (m - k) (c k) h) =o[𝓝[>] 0] fun h => h ^ (m - k)) :
    (fun h => U h (x h) -
      polynomial m (fun j => ∑ k ∈ range (j + 1), c k (j - k)) h)
      =o[𝓝[>] 0] fun h => h ^ m := by
  have hu : (fun h => U h (x h - polynomial m a h)) =o[𝓝[>] 0] fun h => h ^ m :=
    (isBigO_of_le _ (fun h => hU h _)).trans_isLittleO hx
  have hs : (fun h => ∑ k ∈ range (m + 1),
      h ^ k • (U h (a k) - polynomial (m - k) (c k) h))
      =o[𝓝[>] 0] fun h => h ^ m := by
    apply IsLittleO.fun_sum
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ht := (isBigO_refl (fun h : ℝ => h ^ k) (𝓝[>] 0)).smul_isLittleO (hc k hkm)
    simpa only [smul_eq_mul, ← pow_add, Nat.add_sub_of_le hkm] using ht
  refine (hu.add hs).congr (fun h => ?_) (fun _ => rfl)
  have hmap : U h (polynomial m a h) =
      ∑ k ∈ range (m + 1), h ^ k • U h (a k) := by
    simp [polynomial, map_sum]
  rw [map_sub, hmap, ← polynomial_convolution m c h]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

section Word

variable {K C : Type*} [AddCommMonoid C] [Module ℝ C]

/-- In chronological order, the last segment acts on the result of all earlier ones. -/
def state (U : K → ℝ → E →L[ℝ] E) (x : E) (w : List K) (h : ℝ) : E :=
  w.foldl (fun y k => U k h y) x

/-- Taylor coefficients before any segment has run. -/
def initialCoefficients (x : C) (j : ℕ) : C := if j = 0 then x else 0

/-- Shared core coefficients after the given chronological prefix. -/
def coefficients (b : K → ℕ → C → C) (x : C) (w : List K) : ℕ → C :=
  w.foldl (fun a k => nextCoefficients (b k) a) (initialCoefficients x)

/-- It suffices that the segment expansions hold on the actual reachable
coefficients of each prefix. The core need not be invariant under the propagator. -/
theorem word_expansion (m : ℕ) (e : C →ₗ[ℝ] E) (U : K → ℝ → E →L[ℝ] E)
    (b : K → ℕ → C → C) (x : C) (w : List K)
    (hU : ∀ k h y, ‖U k h y‖ ≤ ‖y‖)
    (hB : ∀ p k, p ++ [k] <+: w → ∀ j ≤ m,
      (fun h => U k h (e (coefficients b x p j)) -
        polynomial (m - j) (fun n => e (b k n (coefficients b x p j))) h)
        =o[𝓝[>] 0] fun h => h ^ (m - j)) :
    (fun h => state U (e x) w h - polynomial m (fun j => e (coefficients b x w j)) h)
      =o[𝓝[>] 0] fun h => h ^ m := by
  induction w using List.reverseRecOn with
  | nil =>
    have hz (h : ℝ) :
        polynomial m (fun j => e (coefficients b x [] j)) h = e x := by
      unfold polynomial
      rw [Finset.sum_eq_single 0]
      · simp [coefficients, initialCoefficients]
      · intro j _ hj
        simp [coefficients, initialCoefficients, hj]
      · simp
    simp only [state, List.foldl_nil, hz, sub_self]
    exact isLittleO_zero _ _
  | append_singleton p k ih =>
    have hp := ih (fun p' k' hprefix => hB p' k' (hprefix.trans (List.prefix_append p [k])))
    have h := segment_step m (U k) (hU k) (state U (e x) p)
      (fun j => e (coefficients b x p j))
      (fun j n => e (b k n (coefficients b x p j))) hp
      (hB p k (List.prefix_refl (p ++ [k])))
    simpa only [state, coefficients, List.foldl_append, List.foldl_cons, List.foldl_nil,
      nextCoefficients, map_sum] using h

/-- The common core polynomial cancels for two realizations of one word. -/
theorem state_sub_state_of_shared_coefficients
    (m : ℕ) (e : C →ₗ[ℝ] E) (U V : K → ℝ → E →L[ℝ] E)
    (b : K → ℕ → C → C) (x : C) (w : List K)
    (hU : ∀ k h y, ‖U k h y‖ ≤ ‖y‖) (hV : ∀ k h y, ‖V k h y‖ ≤ ‖y‖)
    (hB : ∀ T ∈ ({U, V} : Set (K → ℝ → E →L[ℝ] E)), ∀ p k, p ++ [k] <+: w → ∀ j ≤ m,
      (fun h => T k h (e (coefficients b x p j)) -
        polynomial (m - j) (fun n => e (b k n (coefficients b x p j))) h)
        =o[𝓝[>] 0] fun h => h ^ (m - j)) :
    (fun h => state U (e x) w h - state V (e x) w h)
      =o[𝓝[>] 0] fun h => h ^ m := by
  have h1 := word_expansion m e U b x w hU (hB U (by simp))
  have h2 := word_expansion m e V b x w hV (hB V (by simp))
  exact (h1.sub h2).congr (fun _ => by abel) (fun _ => rfl)

end Word

end C143WordTaylor
