/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeGradedFeasibility
public import LeanPool.C173.C173NativeProfileFiniteResidualMinimum
public import LeanPool.C173.C173Call10FixedBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The original fixed-box no-half profile,
conditional only on the graded expansion/competitor gates -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Literal normalized squared root error in the same fixed rectangle.
The infimum is over all physical alternatives, not the bounded
graded-coordinate recovery family. -/
def nativeProfileFixedBoxCost {s : Set NativeGraphParams}
    (fR : ℝ → F) (fS : NativeGraphParams → F) (g : ℝ) : ℝ :=
  sInf (Set.range fun θ : s ↦ ‖fR g-fS θ.val‖^2/g ^ 8)

omit [CompleteSpace F] in
private theorem squaredInfimum_box {s : Set NativeGraphParams} (hs : s.Nonempty)
    (fR : ℝ → F) (fS : NativeGraphParams → F) {g : ℝ} (hg : 0 < g) :
    Call10.SquaredInfimum (fun θ : s ↦ ‖(g ^ 4)⁻¹ • (fR g-fS θ.val)‖)
      (nativeProfileFixedBoxCost (s := s) fR fS g) := by
  have hEq (θ : s) : ‖(g ^ 4)⁻¹ • (fR g-fS θ.val)‖^2 = ‖fR g-fS θ.val‖^2/g ^ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [hg.ne']
  let W := Set.range fun θ : s ↦ ‖fR g-fS θ.val‖^2/g ^ 8
  have hB : BddBelow W := ⟨0, by
    rintro _ ⟨θ, rfl⟩
    positivity⟩
  have hW : W.Nonempty := by
    obtain ⟨θ, hθ⟩ := hs
    exact ⟨_, ⟨⟨θ, hθ⟩, rfl⟩⟩
  constructor
  · intro θ
    rw [hEq]
    exact csInf_le hB ⟨θ, rfl⟩
  · intro b hb
    apply le_csInf hW
    rintro _ ⟨θ, rfl⟩
    simpa only [hEq θ] using hb θ

private theorem right_limit_of_bounds {F : ℝ → ℝ} {m : ℝ}
    (h : Call10.RightLimitZero F m) : Tendsto F (𝓝[Ioi (0 : ℝ)] 0) (𝓝 m) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hB⟩ := h ε hε
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with g hg hgd
  obtain ⟨hl, hu⟩ := hB g hg hgd
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Uniform proof-side transfer from actual graded vector expansion and
arbitrary-competitor localization to the normalized fixed-box profile
limit, with an attained positive finite-dimensional nuisance residual.
Here (q) is the actual (q_4/2), and (A,U,K) are the corresponding
half-score vectors. Physical positive recovery follows from the exact
native graded parametrization, and is not a premise. This theorem does
not assert native expansion or F7 secant merely from their consumers. -/
theorem nativeProfile_fixed_box_limit_from_graded {α κ T alo ahi klo khi Umax : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hU : 0 < Umax)
    (fR : ℝ → F) (fS : NativeGraphParams → F) (A U K q : F) (probe : F →L[ℝ] ℝ)
    (hA : probe A = 0) (hU' : probe U = 0) (hK : probe K = 0) (hq : probe q ≠ 0)
    (hLoc : ∀ C : ℝ, ∃ M : ℝ, ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0,
      ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax),
        ‖(g ^ 4)⁻¹ • (fR g-fS θ)‖ ≤ C →
          ‖nativeProfileGradedCoordinates α κ T g θ‖ ≤ M)
    (hExp : ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M → ‖(g ^ 4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z))-
        (q-nativeProfileNuisance A U K z)‖ ≤ ε) :
    ∃ z : ℝ × ℝ × ℝ,
      let m := ‖q-nativeProfileNuisance A U K z‖
      0 < m ∧ (∀ w, m ≤ ‖q-nativeProfileNuisance A U K w‖) ∧
      Tendsto (nativeProfileFixedBoxCost
        (s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax)) fR fS)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (m ^ 2)) := by
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax)
  let D (g : ℝ) (θ : s) := ‖(g ^ 4)⁻¹ • (fR g-fS θ.val)‖
  let cost := nativeProfileFixedBoxCost (s := s) fR fS
  let r (z : ℝ × ℝ × ℝ) := ‖q-nativeProfileNuisance A U K z‖
  let enc (g : ℝ) (θ : s) := nativeProfileGradedCoordinates α κ T g θ.val
  have hs : s.Nonempty := ⟨(α, κ, 0), ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, ⟨le_rfl, hU.le⟩⟩⟩
  obtain ⟨z, hm, hMin⟩ := nativeProfile_nuisance_residual_minimum A U K q probe hA hU' hK hq
  let m := r z
  let C := m + 1
  obtain ⟨M₀, hM⟩ := hLoc C
  let M := max M₀ ‖z‖
  have hz : ‖z‖ ≤ M := le_max_right _ _
  have hC : m ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨z, hm, hMin, right_limit_of_bounds ?_⟩
  apply Call10.fixed_box_right_limit D cost enc norm r (M := M) hm hC hMin
  intro e he _
  have hP := nativeProfile_graded_path_eventually_physical (T := T) hal hah hkl hkh hU z
  have hE := hExp M e he
  have hR : ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, Call10.SquaredInfimum (D g) (cost g) ∧
      (∀ θ : s, 0 ≤ D g θ) ∧ (∀ θ : s, D g θ ≤ C → ‖enc g θ‖ ≤ M) ∧
      (∀ θ : s, ‖enc g θ‖ ≤ M → r (enc g θ)-e ≤ D g θ) ∧ ∃ p : s, D g p ≤ m + e := by
    filter_upwards [hM, hP, hE, self_mem_nhdsWithin] with g hMg hPg hEg hg
    change 0 < g at hg
    refine ⟨squaredInfimum_box hs fR fS hg, fun _ ↦ norm_nonneg _,
      (fun θ ht ↦ (hMg θ.val θ.property ht).trans (le_max_left _ _)), ?_, ?_⟩
    · intro θ ht
      have hInv : nativeProfileGradedPath α κ T g (enc g θ) = θ.val :=
        (nativeProfile_gradedCoordinates_reconstruct hg.ne' θ.val).symm
      have hErr := hEg (enc g θ) ht
      rw [hInv] at hErr
      have hh := norm_sub_norm_le (q-nativeProfileNuisance A U K (enc g θ))
        ((g ^ 4)⁻¹ • (fR g-fS θ.val))
      rw [norm_sub_rev (q-nativeProfileNuisance A U K (enc g θ))
        ((g ^ 4)⁻¹ • (fR g-fS θ.val))] at hh
      change r (enc g θ)-D g θ ≤ _ at hh
      linarith
    · let p : s := ⟨nativeProfileGradedPath α κ T g z, hPg.1⟩
      refine ⟨p, ?_⟩
      have hErr := hEg z hz
      have hh := norm_sub_norm_le ((g ^ 4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z)))
        (q-nativeProfileNuisance A U K z)
      change D g p-m ≤ _ at hh
      linarith
  obtain ⟨V, hVo, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hR
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.mp hVo
  refine ⟨d, hd, fun g hg hgd ↦ ?_⟩
  exact hVs ⟨hD (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hg]; exact hgd), hg⟩

end C173.Call47
