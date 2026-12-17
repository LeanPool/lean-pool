/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeRestrictedBoundary

/-! # Cubic Native Restricted Compare -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

variable (N : ℕ) [NeZero N] (ell : ℕ)

/-- A rooted cluster failing the box swap produces an occupied connected overlay
of mass at least M when the deterministic observation box has a 2M buffer. -/
theorem torusRestrictedFailure_overlay {W : Type*} (hEll : 2 * ell + 1 ≤ N)
    (box : Finset (TypedTorusCheck N)) (q : W → TorusSite N) (M : ℕ)
    (hBuffer : ∀ w, possibleFillRoots N (2 * M) (q w) ⊆ box)
    (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell))
    (hG₁ :
      pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) G.1)
    (hG₂ :
      restrictedAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
        (fun U => U.val ⊆ box) G.2)
    (hFail :
      ¬restrictedSwapGood
          (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
          (fun U => U.val ⊆ box) (fun U => ∃ w, torusSmallFill N ell hEll U (q w) ≠ 0) G) :
    ∃ w,
      ∃ T : Finset (TypedTorusCheck N),
        M ≤ T.card ∧
          T ∈ torusRootedOverlays N T.card (q w) ∧ torusOverlayOccupied N ell T G :=
  by
  classical
  by_contra hn
  apply hFail
  refine ⟨⟨hG₁, hG₂⟩, ?_⟩
  intro V _hV hCluster
  obtain ⟨U, hU, ⟨w, hHit⟩, hPath⟩ := hCluster
  let S := G.1 ∪ G.2
  let X := torusReachSpecies N ell S U
  let T := torusGasSupport N ell X
  let a := torusSmallRoot N ell U
  have hUX : U ∈ X := mem_filter.mpr ⟨hU, .refl⟩
  have hVX : V ∈ X := (torusReachSpecies_walk_inside N ell S U V hU hPath).1
  obtain ⟨ha, hConn⟩ :=
    torusReachSpecies_support_connected N ell S U hU a (torusSmallRoot_mem N ell U)
  have hT := (card_le_card (torusSpecies_support_le N ell hUX))
  have hRoot := torusSmallRoot_mem_possibleFillRoots N ell hEll U (q w) hHit T.card hT
  have hRooted : T ∈ torusRootedOverlays N T.card (q w) :=
    mem_filter.mpr ⟨mem_univ _, rfl, a, hRoot, ha, hConn⟩
  have hO := torusOverlayOccupied_of_subunion N ell G hG₁ hG₂.1 X (filter_subset _ _)
  have hM : T.card ≤ M := by
    by_contra h
    exact hn ⟨w, T, by omega, hRooted, hO⟩
  intro b hb
  have hbT : b ∈ T := torusSpecies_support_le N ell hVX hb
  exact
    hBuffer w
      (possibleFillRoots_mono N (Nat.mul_le_mul_left 2 hM) (q w)
        (torusOverlay_near_filled_site N ell hEll X U hUX (q w) hHit b hbT (hConn b hbT)))

/-- The deterministic rooted census and geometric tail work for the mixed
full/restricted gas anchored at any one observation. -/
theorem torusRestrictedRootedTail (box : Finset (TypedTorusCheck N)) (q : TorusSite N)
    (M : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hSmall : 629856 * u < 1) :
    finiteEventMass (mixedGasMass (torusNativeGasMass N ell u) (torusGasBoxMass N ell box u))
      (fun G => ∃ T, M≤T.card ∧ T∈torusRootedOverlays N T.card q ∧ torusOverlayOccupied N ell T G) ≤
      (629856*u)^M/(1-629856*u) := by
  let ν := mixedGasMass (torusNativeGasMass N ell u) (torusGasBoxMass N ell box u)
  let K := (range (Fintype.card (TypedTorusCheck N)+1)).filter (fun m => M≤m)
  have hν (G : Finset (TorusSmallSpec N ell)×Finset (TorusSmallSpec N ell)) : 0≤ν G :=
    mul_nonneg (torusNativeGasMass_nonneg N ell u hu _) (torusGasBoxMass_nonneg N ell box u hu _)
  have hCov : ∀ G,
      (∃ T, M ≤ T.card ∧ T ∈ torusRootedOverlays N T.card q ∧ torusOverlayOccupied N ell T G) →
      ∃ m∈K,∃ T∈torusRootedOverlays N m q,torusOverlayOccupied N ell T G := by
    rintro G ⟨T,hT,hR,hO⟩
    exact ⟨T.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),hT⟩,T,hR,hO⟩
  refine (finiteEventMass_cover_sum ν hν _ K
    (fun m G => ∃ T∈torusRootedOverlays N m q,torusOverlayOccupied N ell T G) hCov).trans ?_
  calc
    _ ≤ ∑ m ∈ K,(629856*u)^m := by
      apply sum_le_sum
      intro m _
      refine (finiteEventMass_cover_sum ν hν _ (torusRootedOverlays N m q)
        (torusOverlayOccupied N ell) (fun _ h => h)).trans ?_
      calc
        _ ≤ ∑ _T ∈ torusRootedOverlays N m q,(4*u)^m := by
          apply sum_le_sum
          intro T hT
          have hSize : T.card=m := (mem_filter.mp hT).2.1
          rw [←hSize]
          exact torusOverlayOccupied_mixed_mass N ell box T u hu hu₁
        _ = ((torusRootedOverlays N m q).card:ℝ)*(4*u)^m := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (157464:ℝ)^m*(4*u)^m := mul_le_mul_of_nonneg_right
          (by exact_mod_cast torusRootedOverlays_card N m q) (pow_nonneg (by positivity) _)
        _ = _ := by rw [←mul_pow]; congr 1; ring
    _ ≤ _ := by
      have hs := real_hasSum_geometric_after (629856*u) (by positivity) hSmall M
      rw [←hs.tsum_eq]
      have hK : (∑ m ∈ K,(629856*u)^m) =
          ∑ m ∈ K,if M≤m then (629856*u)^m else 0 :=
        sum_congr rfl fun m hm => (ite_eq_left (mem_filter.mp hm).2).symm
      rw [hK]
      exact hs.summable.sum_le_tsum K (fun m _ => by split <;> positivity)

/-- The conditional torus gas locally approximates the fixed-box restricted gas.
Error is the observable's coordinate count times the explicit geometric tail. -/
theorem native_thermal_restricted_compare {W : Type*} [Fintype W] (hEll : 2 * ell + 1 ≤ N)
    (box : Finset (TypedTorusCheck N)) (q : W → TorusSite N) (M : ℕ)
    (hBuffer : ∀ w, possibleFillRoots N (2 * M) (q w) ⊆ box) (u : ℝ) (hu : 0 ≤ u)
    (hu₁ : u ≤ 1) (hSmall : 629856 * u < 1) (f : (W → Bit) → ℝ) (hf₀ : ∀ x, 0 ≤ f x)
    (hf₁ : ∀ x, f x ≤ 1) :
    let e (G : Finset (TorusSmallSpec N ell)) := f (fun w => torusGasFill N ell hEll G (q w))
    |(∑ G, torusNativeGasMass N ell u G * e G) - (∑ G, torusGasBoxMass N ell box u G * e G)| ≤
      (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  let C (U V : TorusSmallSpec N ell) := torusContourConflict N U.val V.val
  let inside (U : TorusSmallSpec N ell) := U.val ⊆ box
  let root (U : TorusSmallSpec N ell) := ∃ w, torusSmallFill N ell hEll U (q w) ≠ 0
  let ν := mixedGasMass (torusNativeGasMass N ell u) (torusGasBoxMass N ell box u)
  let v (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) :=
    pairAllowed C G.1 ∧ restrictedAllowed C inside G.2
  let E (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) :=
    ¬restrictedSwapGood C inside root G
  have hν (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell)) : 0 ≤ ν G :=
    mul_nonneg (torusNativeGasMass_nonneg N ell u hu _)
      (torusGasBoxMass_nonneg N ell box u hu _)
  have hc :=
    restricted_thermal_compare C (torusSpeciesConflict_symm N ell) inside
      (fun U => u ^ U.val.card) (fun _ => pow_nonneg hu _) (torusSmallFill N ell hEll) q f hf₀
      hf₁
  dsimp only at hc
  have hE : finiteEventMass ν E = finiteEventMass ν (fun G => v G ∧ E G) :=
    by
    unfold finiteEventMass
    apply sum_congr rfl
    intro G _
    by_cases h : v G
    · simp [h]
    · have hz : ν G = 0 :=
        by
        change ¬(pairAllowed C G.1 ∧ restrictedAllowed C inside G.2) at h
        rcases not_and_or.mp h with ha | hb
        · simp only [ν, mixedGasMass, torusNativeGasMass_forbidden N ell u G.1 ha, zero_mul]
        · simp only [ν, mixedGasMass, torusGasBoxMass_forbidden N ell box u G.2 hb, mul_zero]
      simp [hz]
  have hBound :
    finiteEventMass ν E ≤ (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
    by
    rw [hE]
    refine
      (finiteEventMass_cover_sum ν hν _ (univ : Finset W)
            (fun w G =>
              ∃ T,
                M ≤ T.card ∧
                  T ∈ torusRootedOverlays N T.card (q w) ∧ torusOverlayOccupied N ell T G)
            ?_).trans
        ?_
    · intro G hG
      obtain ⟨w, h⟩ :=
        torusRestrictedFailure_overlay N ell hEll box q M hBuffer G hG.1.1 hG.1.2 hG.2
      exact ⟨w, mem_univ _, h⟩
    · refine
        (sum_le_sum
              (fun w _ =>
                torusRestrictedRootedTail N ell box (q w) M u hu hu₁ hSmall)).trans_eq
          ?_
      rw [sum_const, nsmul_eq_mul, card_univ]
  have h := hc.trans hBound
  unfold torusNativeGasMass torusGasBoxMass torusGasFill
  simp only [Finset.sum_apply]
  simpa only [fillParity] using h

end
end U1.Chi
