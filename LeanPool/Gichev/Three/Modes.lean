/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Legendre
public import LeanPool.Gichev.Angular.Realization

/-!
# Angular modes from derivatives of Legendre polynomials
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

open Real Finset
/-- A degree-n harmonic expansion represents `f` at all heights and azimuths on the sphere. -/
def Has (n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ A : Expansion n, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, A.value h t = f h t
variable {n k : ℕ} {f g : ℝ → ℝ → ℝ}

lemma Has.add (hf : Has n f) (hg : Has n g) : Has n (fun h t => f h t + g h t) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨⟨A.zonal + B.zonal, fun i =>
    ⟨(A.modes i).a + (B.modes i).a, (A.modes i).b + (B.modes i).b⟩⟩, ?_⟩
  intro h hh t
  dsimp only
  rw [←hA h hh t, ←hB h hh t]
  simp only [Expansion.value, ForgetDB.Harmonics.Angular.harmonic, wave, mode,
    add_mul, mul_add, sum_add_distrib]
  ring

lemma zonal (n : ℕ) : Has n (fun h _ => (L n).eval h) := by
  refine ⟨⟨1, fun _ => ⟨0, 0⟩⟩, ?_⟩
  intro h _ t
  simp [Expansion.value, ForgetDB.Harmonics.Angular.harmonic, wave, mode, L]

/-- The k-th derivative of the normalized Legendre polynomial of degree n. -/
def jet (n k : ℕ) : ℝ[X] := derivative^[k] (L n)

lemma jet_ode (n k : ℕ) : ode (jet n k) k (spec n - (k : ℝ) * (k + 1)) := by
  induction k with
  | zero => simpa [jet] using leg n
  | succ k ih =>
    rw [Nat.cast_succ, show spec n - (↑k + 1 : ℝ) * (↑k + 1 + 1) =
           (spec n - ↑k * (↑k + 1)) - 2 * (↑k + 1) by ring]
    rw [show jet n (k + 1) = (jet n k).derivative from Function.iterate_succ_apply' _ _ _]
    exact differentiate ih

lemma jet_span (h : k ≤ n) : ∃ c : ℝ, jet n k = C c * base (n - k) k := by
  apply residual_span
  have E : eigen (n - k) k = spec n - (k : ℝ) * (k + 1) := by
    unfold spec eigen; rw [Nat.cast_sub h]; push_cast; ring
  rw [ForgetDB.Harmonics.Angular.residual, E]
  exact jet_ode n k

lemma mode_ok (n k : ℕ) (hk : 0 < k) (c : ℝ) :
    Has n (fun h t => c * (radius h ^ k * cos ((k : ℝ) * t)) * (jet n k).eval h) := by
  by_cases he : k ≤ n
  · obtain ⟨b, hb⟩ := jet_span he
    let j : Fin n := ⟨k - 1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j];omega
    refine ⟨⟨0, fun i => if i = j then ⟨b * c, 0⟩ else ⟨0, 0⟩⟩, ?_⟩
    intro h _ t
    rw [Expansion.value, ForgetDB.Harmonics.Angular.harmonic, wave, sum_eq_single j]
    · simp [amplitude, radialPart, q, hj, mode, hb]
      ring
    · intro i _ hi
      simp [mode, hi]
    simp
  have hz : jet n k = 0 := by
    apply iterate_derivative_eq_zero
    rw [L, base_degree];omega
  refine ⟨⟨0, fun _ => ⟨0, 0⟩⟩, ?_⟩
  intro h _ t
  simp [Expansion.value, ForgetDB.Harmonics.Angular.harmonic, wave, mode, hz]
end SplitRoots
