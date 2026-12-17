/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativePlanarFill

/-! # Cubic Native Hit Census -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

/-- All signed directions within a cubic integer window are represented by three
independent centered indices. -/
def cubicCenteredVector (s : ℕ) (i : Fin (2 * s + 1) × Fin (2 * s + 1) × Fin (2 * s + 1)) :
    Site :=
  ((i.1 : ℤ) - s, (i.2.1 : ℤ) - s, (i.2.2 : ℤ) - s)

theorem cubicCenteredVector_covers (s : ℕ) (p : Site) (hp : cubicShort s p) :
    ∃ i, cubicCenteredVector s i = p :=
  by
  refine
    ⟨(centeredStepIndex s p.1 (hp .x), centeredStepIndex s p.2.1 (hp .y),
        centeredStepIndex s p.2.2 (hp .z)),
      ?_⟩
  rcases p with ⟨a, b, c⟩
  have h₁ := centeredStepIndex_exact s a (hp .x)
  have h₂ := centeredStepIndex_exact s b (hp .y)
  have h₃ := centeredStepIndex_exact s c (hp .z)
  change
    (((centeredStepIndex s a (hp .x)) : ℤ) - s, ((centeredStepIndex s b (hp .y)) : ℤ) - s,
        ((centeredStepIndex s c (hp .z)) : ℤ) - s) =
      (a, b, c)
  rw [h₁, h₂, h₃]
  simp

/-- Candidate roots of any species reaching the designated physical site.
Colors are explicitly counted and periodic collisions can only reduce the count. -/
def possibleFillRoots (N s : ℕ) (p : TorusSite N) : Finset (TypedTorusCheck N) :=
  (univ : Finset (Bool × Fin (2 * s + 1) × Fin (2 * s + 1) × Fin (2 * s + 1))).image
    (fun i => (i.1, -p - torusProject N (cubicCenteredVector s i.2)))

theorem possibleFillRoots_card (N s : ℕ) (p : TorusSite N) :
    (possibleFillRoots N s p).card ≤ 2 * (2 * s + 1) ^ 3 :=
  by
  apply card_image_le.trans
  simp [Fintype.card_prod, pow_three]

theorem twice_size_add_one_le_pow (s : ℕ) : 2 * s + 1 ≤ 3 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    have he := Nat.mul_le_mul_right 3 ih
    omega

theorem possibleFillRoots_exponential (N s : ℕ) (p : TorusSite N) (hs : 0 < s) :
    (possibleFillRoots N s p).card ≤ 54 ^ s := by
  refine (possibleFillRoots_card N s p).trans ?_
  calc
    _ ≤ 2 * (3 ^ s) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (twice_size_add_one_le_pow s) _)
    _ = 2 * (27 : ℕ) ^ s := by rw [pow_right_comm]; rfl
    _ ≤ (2 ^ s) * (27 ^ s) := Nat.mul_le_mul_right _
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs)
    _ = _ := by rw [←mul_pow]; rfl

theorem nativeSmallRoot_census (N : ℕ) (ell m : ℕ) (a : TypedTorusCheck N)
    (P : Finset (TorusSmallSpec N ell))
    (hP : ∀ U ∈ P, U.val.card = m ∧ a = torusSmallRoot N ell U) : P.card ≤ 2916 ^ m := by
  classical
  let X := P.image Subtype.val
  have hX : X.card = P.card := card_image_of_injOn Subtype.val_injective.injOn
  have hRoot : X.card ≤ 54 ^ (2 * (m - 1)) :=
    by
    apply torusRootedContour_census N a m
    intro S hS
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
    obtain ⟨hs, ha⟩ := hP U hU
    have hm : a ∈ U.val := ha.symm ▸ torusSmallRoot_mem N ell U
    refine ⟨hs, hm, fun b hb => ?_⟩
    have hMono :
      (fun x y => x ∈ U.val ∧ y ∈ U.val ∧ torusRuleEdge N x y) ≤
        (fun x y => x ∈ U.val ∧ y ∈ U.val ∧ shortTorusCheckEdge N x y) :=
      by
      intro x y he
      obtain ⟨hx, hy, p, hxp, hyp⟩ := he
      exact ⟨hx, hy, torusIncidentChecks_short_edge N p x y hxp hyp⟩
    exact Relation.ReflTransGen.mono hMono a b (U.property.2.1.2 a hm b hb)
  rw [← hX]
  refine hRoot.trans ?_
  rw [pow_mul, show (54 : ℕ) ^ 2 = 2916 from rfl]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- The exact number of native small species of mass m whose physical fill
reaches a specified site is bounded by D₂^m, with D₂=54·2916. -/
theorem nativeSmallFill_hit_census (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (p : TorusSite N) (m : ℕ) :
    ((univ : Finset (TorusSmallSpec N ell)).filter
      (fun U => torusSmallFill N ell hEll U p ≠ 0 ∧ U.val.card = m)).card ≤ 157464 ^ m := by
  classical
  let T := (univ : Finset (TorusSmallSpec N ell)).filter
    (fun U => torusSmallFill N ell hEll U p ≠ 0 ∧ U.val.card = m)
  by_cases ht : T.Nonempty
  · obtain ⟨V, hV⟩ := ht
    have hm : 0 < m := ((mem_filter.mp hV).2.2) ▸ card_pos.mpr V.property.2.1.1
    let W := possibleFillRoots N m p
    let rootBin (a : TypedTorusCheck N) := T.filter (fun U => a = torusSmallRoot N ell U)
    have hCov : T ⊆ W.biUnion rootBin := by
      intro U hU
      obtain ⟨hF, hM⟩ := (mem_filter.mp hU).2
      obtain ⟨d, hd, hp⟩ := torusSmallFill_local N ell hEll U p hF
      rw [hM] at hd
      obtain ⟨i, hi⟩ := cubicCenteredVector_covers m d hd
      let a := torusSmallRoot N ell U
      have hh : a∈W := mem_image.mpr ⟨(a.1, i), mem_univ _, Prod.ext rfl (by
        change -p - torusProject N (cubicCenteredVector m i) = a.2
        rw [hi, hp, add_sub_cancel_right])⟩
      exact mem_biUnion.mpr ⟨a, hh, mem_filter.mpr ⟨hU, rfl⟩⟩
    calc
      _ ≤ (W.biUnion rootBin).card := card_le_card hCov
      _ ≤ ∑ a ∈ W, (rootBin a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ W, 2916 ^ m := sum_le_sum fun a _ =>
        nativeSmallRoot_census N ell m a _
          (fun U hU => ⟨(mem_filter.mp (mem_filter.mp hU).1).2.2, (mem_filter.mp hU).2⟩)
      _ = W.card * 2916 ^ m := by simp
      _ ≤ (54 ^ m) * (2916 ^ m) := Nat.mul_le_mul_right _ (possibleFillRoots_exponential N m p hm)
      _ = _ := by rw [←mul_pow]; rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    change T.card ≤ _
    rw [ht, card_empty]
    exact Nat.zero_le _

end
end U1.Chi
