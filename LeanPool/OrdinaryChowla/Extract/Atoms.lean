/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Energy
public import LeanPool.OrdinaryChowla.Raising.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short progression tests pulled back from local words

The only direct estimate needed is the single-atom implication. The
correlation bound then passes to arbitrary closed convex mixtures. The
underlying row is selected once for all t in the short progression. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Levels Chowla.Raise

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ} {W : IntegerWaves}

/-- Correlation with any atom forces a lower bound for the finite Gowers norm. -/
def Direct (W : IntegerWaves) (s K : ℕ) (δ τ : ℝ) : Prop :=
  ∀ (F U : ℤ → ℂ), (∀ x ∈ window K, ‖F x‖ ≤ 1) → U ∈ W.atoms →
    δ ≤ ‖finiteCorrelation (window K) F U‖ → τ ≤ finiteSupportGowersNorm s (window K) F

/-- This formulation asks only about values inside the original finite word. -/
def HasRows (W : IntegerWaves) (N : ℕ) (S : Finset ℕ) (C : ℕ → ℤ → ℂ) : Prop :=
  ∀ p ∈ S, ∀ b : Fin p, ∃ a ∈ W.toWaves.hull, ∀ n ∈ window N,
    n.toNat % p = b.val → C p n = a (n.toNat / p)

private lemma corr_hull {V : Waves} (F : ℤ → ℂ) (K : ℕ) (r : ℤ → ℕ)
    {a : Word} (ha : a ∈ V.hull) {c : ℝ}
    (h : ∀ U ∈ V.atoms, ‖finiteCorrelation (window K) F (fun t => U (r t))‖ ≤ c) :
    ‖finiteCorrelation (window K) F (fun t => a (r t))‖ ≤ c := by
  let ℓ (U : Word) := finiteCorrelation (window K) F (fun t => U (r t))
  have hℓ : Continuous ℓ := by
    unfold ℓ finiteCorrelation
    simp only [expect_eq_sum_div_card]
    refine Continuous.div_const (continuous_finsetSum _ fun t _ => ?_) _
    exact continuous_const.mul (continuous_apply _).star
  have hlin (u v : ℝ) (x y : Word) :
      ℓ (u • x + v • y) = u • ℓ x + v • ℓ y := by
    simp only [ℓ, finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal, mul_expect,
      ← expect_add_distrib]
    exact expect_congr rfl fun t _ => by ring
  let A := {U : Word | ‖ℓ U‖ ≤ c}
  have hA : V.atoms ⊆ A := fun U hU => h U hU
  have hc : IsClosed A := isClosed_le hℓ.norm continuous_const
  have hv : Convex ℝ A := by
    intro x hx y hy u v hu hv huv
    change ‖ℓ x‖ ≤ c at hx
    change ‖ℓ y‖ ≤ c at hy
    change ‖ℓ (u • x + v • y)‖ ≤ c
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * c) huv]
  exact closedConvexHull_min hA hv hc ha

private lemma congr_pair (hsup : Supported N B) (K p j : ℕ) (x : ℤ) (F G : ℤ → ℂ)
    (he : ∀ t ∈ window K, x + (p : ℤ) * j * t ∈ window N → F t = G t) :
    finiteCorrelation (window K) (slice p j x B) F =
      finiteCorrelation (window K) (slice p j x B) G := by
  unfold finiteCorrelation
  refine expect_congr rfl fun t ht => ?_
  by_cases h : x + (p : ℤ) * j * t ∈ window N
  · rw [he _ ht h]
  · simp only [slice, hsup _ h, zero_mul]

theorem HasRows.detect (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hp : p ∈ S) (hp' : 0 < p) (hj : 0 < j) (x : ℤ) :
    Detects s K δ τ (slice p j x B) (slice p j x (C p)) := by
  have hn : (p : ℤ) ≠ 0 := by positivity
  have hr := Int.emod_lt_of_pos x (show 0 < (p : ℤ) by positivity)
  let b : Fin p := ⟨(x % (p : ℤ)).toNat, by omega⟩
  obtain ⟨a, ha, he⟩ := hc _ hp b
  let r (t : ℤ) := (x + (p : ℤ) * j * t).toNat / p
  have heq : finiteCorrelation (window K) (slice p j x B) (slice p j x (C p)) =
      finiteCorrelation (window K) (slice p j x B) (fun t => a (r t)) := by
    refine congr_pair hsup _ _ _ _ _ _ (fun t _ ht => he _ ht ?_)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_emod_self_left]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hn)).symm
  unfold Detects
  rw [heq, ← le_div_iff₀' (pow_pos hτ (2 ^ s))]
  apply corr_hull _ _ _ ha
  rintro _ ⟨U, hU, rfl⟩
  let V (t : ℤ) := U (x / (p : ℤ) + j * t)
  have hv : V ∈ W.atoms := W.affine _ j hj hU
  have hf : ∀ t ∈ window K, ‖slice p j x B t‖ ≤ 1 := fun _ _ => hB _
  have hw := detects_of_direct hs hK hδ hτ.le hf (fun t _ => W.bound hv t)
    (hd _ _ hf hv)
  have hx : finiteCorrelation (window K) (slice p j x B) (fun t => U (r t)) =
      finiteCorrelation (window K) (slice p j x B) V := by
    refine congr_pair hsup _ _ _ _ _ _ ?_
    intro t _ ht
    unfold r V
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_ediv_left _ _ hn]
  rw [hx, le_div_iff₀' (pow_pos hτ (2 ^ s))]
  exact hw

/-- A correlation with arbitrary mixtures of local words gives an energy
bound independent of K whenever the single-atom estimate is uniform in K. -/
theorem HasRows.energy (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hp : ∀ p ∈ S, 0 < p) (hj : ∀ j ∈ T, 0 < j)
    (hspan : ∀ p ∈ S, ∀ j ∈ T, p * j * K ≤ L)
    (hl : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ ^ (2 ^ s) * δ) ≤ Extract.energy s K N L S T B :=
  energy_of_corr hsup hN hK hS hT hL hspan hδ hτ.le
    (fun p hp₀ j hj₀ x _ => hc.detect hsup hB hs hK hδ hτ hd hp₀ (hp p hp₀) (hj j hj₀) x) hl

/-- Extend a finite family of words to integer arguments by zero. -/
def extend (v : ∀ _p : S, Fin N → ℂ) (p : ℕ) (n : ℤ) : ℂ :=
  if hp : p ∈ S then
    if hn : 0 ≤ n ∧ n < N then v ⟨p, hp⟩ ⟨n.toNat, by omega⟩ else 0
  else 0

theorem hasRows_of_localRows {v : ∀ _p : S, Fin N → ℂ}
    (h : Raise.LocalRows W.toWaves S N 1 v) : HasRows W N S (extend v) := by
  intro p hp b
  obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := h ⟨p, hp⟩ b
  refine ⟨a, ha, ?_⟩
  intro n hn hb
  obtain ⟨hu, hv⟩ := mem_Ico.mp hn
  let i : Fin N := ⟨n.toNat, by omega⟩
  have hi := hx i hb
  rw [one_smul] at hi
  rw [extend, dite_eq_left hp, dite_eq_left ⟨hu, hv⟩]
  exact hi

end Chowla.Extract
