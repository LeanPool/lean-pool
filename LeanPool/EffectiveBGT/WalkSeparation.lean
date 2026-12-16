/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkScale
public import LeanPool.EffectiveBGT.WalkPath

/-! A code of L words whose products with long words in small
projected translations are uniquely decodable at the first letter. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {L u : ℕ}

theorem flatten {S T : Finset G} {m n : ℕ} (h : T ⊆ S ^ m) : T ^ n ⊆ S ^ (m * n) := by
  rw [pow_mul]
  exact pow_subset_pow_left h

theorem flatten_le {S T : Finset G} {m n k : ℕ} (unit : 1 ∈ S) (h : T ⊆ S ^ m)
    (le : m * n ≤ k) : T ^ n ⊆ S ^ k := (flatten h).trans (pow_subset_pow_right unit le)

/-- A family of words that witnesses separation even after all specified allowable shifts. -/
def Separates (S : Finset G) (L : ℕ) (quiet : G → Prop) : Prop :=
  ∃ f : Fin L → G, (∀ i, f i ∈ S ^ (L ^ 24)) ∧
    ∀ T : Finset G, T ⊆ S ^ L → (∀ t ∈ T, quiet t) →
    ∀ i j x, x ∈ T ^ (L ^ 28) → ∀ y ∈ T ^ (L ^ 28), f i * x = f j * y → i = j


namespace Slice
variable {O : Orbit P ι (L ^ entropyEndpointExponent) L (((L : ℝ) ^ 5000)⁻¹)}
  (Z : Slice O (u ^ 6) (((L : ℝ) ^ 200)⁻¹))

/-- The small-displacement condition at the inverse sixtieth-power cutoff. -/
def Quiet (x : G) : Prop := Z.d x ≤ ((L : ℝ) ^ 60)⁻¹

theorem quiet_power (lo : 4 ≤ (L : ℝ)) {T : Finset G} (sub : T ⊆ P.dom ^ L)
    (quiet : ∀ t ∈ T, Z.Quiet t) {x : G} (hx : x ∈ T ^ (L ^ 28)) :
    x ∈ P.dom ^ (L ^ 32) ∧ Z.d x ≤ 1 := by
  have lp : 0 < L := by exact_mod_cast (show 0 < (L : ℝ) by linarith)
  have one : 1 ≤ (L : ℝ) := by linarith
  have room (i : ℕ) (h : i ≤ L ^ 28) : T ^ i ⊆ P.dom ^ (L ^ 32) :=
    flatten_le O.unit sub ((Nat.mul_le_mul_left L h).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right lp (by decide)))
  have piece : ((L : ℝ) ^ 135)⁻¹ ≤ ((L : ℝ) ^ 60)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by decide))
  have aux {i : ℕ} (hi : i ≤ L ^ 28) {y : G} (hy : y ∈ T ^ i) :
      Z.d y ≤ i * (2 * ((L : ℝ) ^ 60)⁻¹) := by
    induction i generalizing y with
    | zero =>
      rw [pow_zero, mem_one] at hy
      simp [hy, Z.d_one]
    | succ i ih =>
      rw [pow_succ] at hy
      obtain ⟨z, hz, t, ht, rfl⟩ := mem_mul.mp hy
      have b := Z.d_mul (Nat.pow_le_pow_right lp (by decide : 32 ≤ entropyEndpointExponent))
        (room i (by omega) hz) (O.pad (sub ht) (Nat.le_self_pow (by decide) _))
      rw [distortion_cost lo] at b
      rw [Nat.cast_succ]
      have c : Z.d t ≤ ((L : ℝ) ^ 60)⁻¹ := quiet _ ht
      linarith only [b, c, piece, ih (by omega) hz]
  refine ⟨room _ le_rfl hx, (aux le_rfl hx).trans ?_⟩
  push_cast
  field_simp
  exact (by linarith : 2 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))

theorem perturbed_radius (lo : 4 ≤ (L : ℝ)) {x y : G} (hx : x ∈ P.dom ^ (L ^ 24))
    (hy : y ∈ P.dom ^ (L ^ 32)) (sm : Z.d y ≤ 1) : |Z.d (x * y) - Z.d x| ≤ 2 := by
  have lp : 0 < L := by exact_mod_cast (show 0 < (L : ℝ) by linarith)
  have one : 1 ≤ (L : ℝ) := by linarith
  have cost := Z.c_step (Nat.pow_le_pow_right lp (by decide : 32 ≤ entropyEndpointExponent))
    (O.pad hx (Nat.pow_le_pow_right lp (by decide))) hy
  rw [distortion_cost lo] at cost
  have a : ((L : ℝ) ^ 135)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  have b := len_diff (Z.c x) (Z.c (x * y))
  rw [len_comm] at b
  rw [abs_le]
  unfold d at *
  constructor <;> linarith only [cost, sm, a, b, len_diff (Z.c (x * y)) (Z.c x)]

theorem separated_path (hu : 1048576 ≤ u) (ul : u ≤ L) :
    Separates P.dom L Z.Quiet := by
  have lp : 0 < L := by omega
  have up : 0 < u := by omega
  have lo : 4 ≤ (L : ℝ) := by exact_mod_cast (show 4 ≤ L by omega)
  have path (i : Fin L) : ∃ x ∈ P.dom ^ (L ^ 24),
      4 * (L : ℝ) * i.val ≤ Z.d x ∧ Z.d x ≤ 4 * (L : ℝ) * i.val + L :=
    Z.crossing (Nat.pow_le_pow_right lp (by decide)) (path_budget lo ul) (by positivity)
      (by positivity) (path_capacity lo i)
  choose f hf r using path
  refine ⟨f, hf,?_⟩
  intro T sub quiet
  have both (i : Fin L) (x : G) (hx : x ∈ T ^ (L ^ 28)) :
      4 * (L : ℝ) * i.val - 2 ≤ Z.d (f i * x) ∧ Z.d (f i * x) ≤ 4 * (L : ℝ) * i.val + L + 2 := by
    obtain ⟨h, s⟩ := Z.quiet_power lo sub quiet hx
    obtain ⟨p, q⟩ := abs_le.mp (Z.perturbed_radius lo (hf i) h s)
    constructor <;> linarith only [(r i).1, (r i).2, p, q]
  have ord (i j : Fin L) (ij : i < j) (x : G) (hx : x ∈ T ^ (L ^ 28))
      (y : G) (hy : y ∈ T ^ (L ^ 28)) : Z.d (f i * x) < Z.d (f j * y) := by
    have le : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from ij)
    linarith only [(both i x hx).2, (both j y hy).1, lo,
      mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) L)]
  intro i j x hx y hy eq
  rcases lt_trichotomy i j with ij|ij|ji
  · exact ((ord i j ij x hx y hy).ne (congrArg Z.d eq)).elim
  · exact ij
  exact ((ord j i ji y hy x hx).ne (congrArg Z.d eq.symm)).elim

end Slice
end BGT.Walks
