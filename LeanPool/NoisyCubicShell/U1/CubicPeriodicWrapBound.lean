/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPeriodicWrapCover
public import LeanPool.NoisyCubicShell.U1.ThermalGeometricBridge

/-! # Cubic Periodic Wrap Bound -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

/-- Exact count of possible connected supports of one size over all typed roots. -/
theorem torusLargeSpec_mass_count (N : ℕ) [NeZero N] (ell m : ℕ) :
    ((univ : Finset (TorusLargeSpec N ell)).filter (fun S => S.val.card=m)).card ≤
      Fintype.card (TypedTorusCheck N)*2916^m := by
  classical
  let P := (univ : Finset (TorusLargeSpec N ell)).filter (fun S => S.val.card=m)
  let R (a : TypedTorusCheck N) := P.filter (fun S => a∈S.val ∧ ∀ b ∈ S.val,
    Relation.ReflTransGen (fun x y => x∈S.val ∧ y∈S.val ∧ shortTorusCheckEdge N x y) a b)
  have hSub : P⊆(univ : Finset (TypedTorusCheck N)).biUnion R := by
    intro S hS
    obtain ⟨a,ha,hconn⟩ := S.property.2
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hS,ha,hconn⟩⟩
  have hRoot (a : TypedTorusCheck N) : (R a).card ≤ 2916^m := by
    let V := (R a).image Subtype.val
    have hcard : V.card=(R a).card := card_image_of_injOn Subtype.val_injective.injOn
    have hbnd : V.card≤54^(2*(m-1)) := by
      apply torusRootedContour_census N a m
      intro U hU
      obtain ⟨I,hI,rfl⟩ := mem_image.mp hU
      obtain ⟨hp,hroot,hcon⟩ := mem_filter.mp hI
      exact ⟨(mem_filter.mp hp).2,hroot,hcon⟩
    have hh : 54^(2*(m-1)) ≤ 2916^m := by
      rw [pow_mul,show (54:ℕ)^2=2916 from rfl]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact hcard ▸ hbnd.trans hh
  calc
    _ ≤ ((univ : Finset (TypedTorusCheck N)).biUnion R).card := card_le_card hSub
    _ ≤ ∑ a : TypedTorusCheck N, (R a).card := card_biUnion_le
    _ ≤ ∑ _a : TypedTorusCheck N, 2916^m := sum_le_sum fun a _ => hRoot a
    _ = _ := by simp

theorem typedTorus_sites_card (N : ℕ) [NeZero N] :
    Fintype.card (TypedTorusCheck N) = 2 * N ^ 3 := by
  simp [TypedTorusCheck, TorusSite, Fintype.card_prod, ZMod.card, pow_three]

/-- The finite activities of the possible wrapped supports have the original
volume factor (2 N³) times a geometric tail in the cutoff. -/
theorem torusLargeSpec_activities_bound (N : ℕ) [NeZero N] (ell : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hsmall : (2916 : ℝ) * u < 1) :
    (∑ I : TorusLargeSpec N ell, u ^ I.val.card) ≤
      (2 * (N : ℝ) ^ 3) * (((2916 : ℝ) * u) ^ ell / (1 - (2916 : ℝ) * u)) :=
  by
  classical
  let n : TorusLargeSpec N ell → ℕ := fun I => I.val.card
  let T := (univ : Finset (TorusLargeSpec N ell)).image n
  let C : ℝ := 2 * (N : ℝ) ^ 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : ∀ I ∈ (univ : Finset (TorusLargeSpec N ell)), n I ∈ T := fun _ h =>
    mem_image_of_mem _ h
  change (∑ I : TorusLargeSpec N ell, u ^ n I) ≤ C * _
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ ≤ ∑ k ∈ T, if ell ≤ k then C * ((2916 : ℝ) * u) ^ k else 0 :=
      by
      apply sum_le_sum
      intro k hk
      obtain ⟨I, _, rfl⟩ := mem_image.mp hk
      rw [ite_eq_left I.property.1, mul_pow, ← mul_assoc]
      have hh := torusLargeSpec_mass_count N ell (n I)
      rw [typedTorus_sites_card] at hh
      have hr :
        (((univ : Finset (TorusLargeSpec N ell)).filter (fun S => n S = n I)).card : ℝ) ≤
          C * (2916 : ℝ) ^ n I :=
        by dsimp [C]; exact_mod_cast hh
      calc
        _ = ∑ _S ∈ univ.filter (fun S : TorusLargeSpec N ell => n S = n I), u ^ n I :=
          sum_congr rfl (fun S hS => by rw [(mem_filter.mp hS).2])
        _ = _ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (pow_nonneg hu _)
    _ = C * (∑ k ∈ T, if ell ≤ k then ((2916 : ℝ) * u) ^ k else 0) :=
      by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by split <;> simp
    _ ≤ _ :=
      by
      have hs := real_hasSum_geometric_after _ (by positivity : 0 ≤ (2916 : ℝ) * u) hsmall ell
      rw [← hs.tsum_eq]
      exact
        mul_le_mul_of_nonneg_left
          (hs.summable.sum_le_tsum T (fun _ _ => by split <;> positivity)) hC

/-- Quantitative finite-volume wrapping suppression for the actual physical cubic
Gibbs torus. For the paper's cube-root cutoff it tends to zero at low fixed u.
No connected-support census, event cover or wrapping occupation premise remains. -/
theorem torus_wrapping_probability_native (N : ℕ) [NeZero N] (ell : ℕ)
    (hell : 2 * ell + 1 ≤ N) (u : ℝ) (hu : 0 ≤ u) (hsmall : (2916 : ℝ) * u < 1) :
    finiteEventMass (torusSyndromeLaw N u) (hasLargeTorusComponent N ell) ≤
      Real.exp ((2 * (N : ℝ) ^ 3) * (((2916 : ℝ) * u) ^ ell / (1 - (2916 : ℝ) * u))) - 1 :=
  (torus_native_wrapping_bound N ell hell u hu).trans
    (sub_le_sub_right
      (Real.exp_le_exp.mpr (torusLargeSpec_activities_bound N ell u hu hsmall)) _)

end
end U1.Chi
