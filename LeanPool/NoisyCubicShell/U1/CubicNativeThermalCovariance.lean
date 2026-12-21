/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeBridgeTail

/-! # Cubic Native Thermal Covariance -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact gas mass of a forbidden collection is zero. -/
theorem torusNativeGasMass_forbidden (N : ℕ) [NeZero N] (ell : ℕ) (u : ℝ)
    (G : Finset (TorusSmallSpec N ell))
    (hG :
      ¬pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) G) :
    torusNativeGasMass N ell u G = 0 := by simp [torusNativeGasMass, gasMass, gasWeight, hG]

/-- Constructive exponential bridge bound in the exact native good gas.
It depends on the separation but not on the size of the distant observation set. -/
theorem native_thermal_bridge_mass {W : Type*} (N : ℕ) [NeZero N] (ell : ℕ)
    (hEll : 2 * ell + 1 ≤ N)
    (p : TorusSite N) (q : W → TorusSite N) (M : ℕ)
    (hFar : ∀ w, ¬torusPhysicalNear N (3 * M) p (q w))
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hSmall : 629856 * u < 1) :
    finiteEventMass (doubleMass (torusNativeGasMass N ell u))
      (clusterBridge (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
        (torusSmallFill N ell hEll) p q) ≤ (629856*u)^M/(1-629856*u) := by
  let C (U V : TorusSmallSpec N ell) := torusContourConflict N U.val V.val
  let μ := torusNativeGasMass N ell u
  let ν := doubleMass μ
  let valid (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) :=
    pairAllowed C G.1 ∧ pairAllowed C G.2
  let bridge := clusterBridge C (torusSmallFill N ell hEll) p q
  let K := (range (Fintype.card (TypedTorusCheck N)+1)).filter (fun m => M≤m)
  have hμ := torusNativeGasMass_nonneg N ell u hu
  have hν (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) : 0≤ν G :=
    mul_nonneg (hμ _) (hμ _)
  have he : finiteEventMass ν bridge=finiteEventMass ν (fun G => valid G ∧ bridge G) := by
    unfold finiteEventMass
    apply sum_congr rfl
    intro G _
    by_cases h : valid G
    · simp [h]
    · have hz : ν G=0 := by
        change ¬(pairAllowed C G.1 ∧ pairAllowed C G.2) at h
        rcases not_and_or.mp h with ha|hb
        · simp only [ν,doubleMass,μ,torusNativeGasMass_forbidden N ell u G.1 ha,zero_mul]
        · simp only [ν,doubleMass,μ,torusNativeGasMass_forbidden N ell u G.2 hb,mul_zero]
      simp [hz]
  rw [he]
  have hCov : ∀ G, (valid G ∧ bridge G) → ∃ m∈K,
      ∃ T∈torusRootedOverlays N m p,torusOverlayOccupied N ell T G := by
    intro G hG
    obtain ⟨T,hT,hR,hO⟩ := torusBridge_overlay N ell hEll p q M hFar G hG.1.1 hG.1.2 hG.2
    exact ⟨T.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),hT⟩,T,hR,hO⟩
  refine (finiteEventMass_cover_sum ν hν _ K
    (fun m G => ∃ T∈torusRootedOverlays N m p,torusOverlayOccupied N ell T G) hCov).trans ?_
  calc
    _ ≤ ∑ m ∈ K,(629856*u)^m := by
      apply sum_le_sum
      intro m _
      refine (finiteEventMass_cover_sum ν hν _ (torusRootedOverlays N m p)
        (torusOverlayOccupied N ell) (fun _ h => h)).trans ?_
      calc
        _ ≤ ∑ _T ∈ torusRootedOverlays N m p,(4*u)^m := by
          apply sum_le_sum
          intro T hT
          have hSize : T.card=m := (mem_filter.mp hT).2.1
          rw [←hSize]
          exact torusOverlayOccupied_mass N ell T u hu hu₁
        _ = ((torusRootedOverlays N m p).card:ℝ)*(4*u)^m := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (157464:ℝ)^m*(4*u)^m := mul_le_mul_of_nonneg_right
          (by exact_mod_cast torusRootedOverlays_card N m p) (pow_nonneg (by positivity) _)
        _ = _ := by rw [←mul_pow]; congr 1; ring
    _ ≤ _ := by
      have hs := real_hasSum_geometric_after (629856*u) (by positivity) hSmall M
      rw [←hs.tsum_eq]
      have hK : (∑ m ∈ K,(629856*u)^m) =
          ∑ m ∈ K,if M≤m then (629856*u)^m else 0 :=
        sum_congr rfl fun m hm => (ite_eq_left (mem_filter.mp hm).2).symm
      rw [hK]
      exact hs.summable.sum_le_tsum K (fun m _ => by split <;> positivity)

/-- The exact native finite gas satisfies scale-independent thermal covariance
for any uniformly bounded observable of the remote thermal coordinate vector. -/
theorem native_thermal_covariance {W : Type*} (N : ℕ) [NeZero N] (ell : ℕ)
    (hEll : 2 * ell + 1 ≤ N) (p : TorusSite N) (q : W → TorusSite N) (M : ℕ)
    (hFar : ∀ w, ¬torusPhysicalNear N (3 * M) p (q w)) (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hSmall : 629856 * u < 1) (g : (W → Bit) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |fCovariance (torusNativeGasMass N ell u) (fun G => bitSign (torusGasFill N ell hEll G p))
          (fun G => g (fun w => torusGasFill N ell hEll G (q w)))| ≤
      2 * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  have hc :=
    gas_cluster_covariance_bound
      (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
      (torusSpeciesConflict_symm N ell) (fun U => u ^ U.val.card) (fun _ => pow_nonneg hu _)
      (torusSmallFill N ell hEll) p q g hg
  dsimp only at hc
  have h :=
    hc.trans
      (mul_le_mul_of_nonneg_left
        (native_thermal_bridge_mass N ell hEll p q M hFar u hu hu₁ hSmall) (by norm_num))
  unfold torusNativeGasMass torusGasFill
  simp only [Finset.sum_apply]
  simpa only [fillParity] using h

end
end U1.Chi
