/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Aff
import LeanPool.FPPFluctuations.Gate.Locality
import LeanPool.FPPFluctuations.Gate.Join.Geometry
import LeanPool.FPPFluctuations.Strip.Metric

/-! # Preservation of old arrival times and strict types -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- Arrival times and strict types below a common first-visit bound survive a change. -/
theorem gate_arrival_of_agree {m M : ℝ} (Fr Fr' : Frame m M)
    (hn : Fr'.n = Fr.n) (ha : Fr'.a = Fr.a) (hb : Fr'.b = Fr.b)
    {S : Set (Pt 1)} (hS : IsClosed S) (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x)
    {c T : ℝ} (hA : ∀ z ∈ S ∩ strip Fr.n, T ≤ Fr.A z)
    (hB : ∀ z ∈ S ∩ strip Fr.n, T ≤ Fr.B z + c)
    {x : Pt 1} (hx : x ∈ strip Fr.n) (hD : Fr.D c x < T) :
    Fr'.D c x = Fr.D c x ∧ (Fr.IsTypeA c x → Fr'.IsTypeA c x) ∧
      (Fr.IsTypeB c x → Fr'.IsTypeB c x) := by
  have hsa := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a
  have hsb := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b
  have hA' : ∀ z ∈ S ∩ strip Fr.n, T ≤ Fr.d (pt 0 Fr.a) z := hA
  have hB' : ∀ z ∈ S ∩ strip Fr.n, T - c ≤ Fr.d (pt 0 Fr.b) z := by
    intro z hz
    have hlo := hB z hz
    change T ≤ Fr.d (pt 0 Fr.b) z + c at hlo
    linarith only [hlo]
  have hAe (h : Fr.A x < T) : Fr'.A x = Fr.A x := by
    unfold Frame.A
    rw [ha]
    exact stripDist_eq_of_lt_of_agree Fr Fr' hn hS hagree hsa hA' hx h
  have hBe (h : Fr.B x + c < T) : Fr'.B x = Fr.B x := by
    unfold Frame.B
    rw [hb]
    apply stripDist_eq_of_lt_of_agree Fr Fr' hn hS hagree hsb hB' hx
    change Fr.B x < T - c
    linarith only [h]
  have hAl : min (Fr.A x) T ≤ Fr'.A x := by
    unfold Frame.A
    rw [ha]
    exact min_stripDist_le_of_agree Fr Fr' hn hS hagree hsa hA' hx
  have hBl : min (Fr.B x + c) T ≤ Fr'.B x + c := by
    have hlo := min_stripDist_le_of_agree Fr Fr' hn hS hagree hsb hB' hx
    change min (Fr.B x) (T - c) ≤ Fr'.d (pt 0 Fr.b) x at hlo
    unfold Frame.B
    rw [hb, ← sub_add_cancel T c, min_add_add_right]
    change min (Fr.B x) (T - c) + c ≤ Fr'.d (pt 0 Fr.b) x + c
    linarith only [hlo]
  change min (Fr.A x) (Fr.B x + c) < T at hD
  change min (Fr'.A x) (Fr'.B x + c) = min (Fr.A x) (Fr.B x + c) ∧
    (Fr.A x < Fr.B x + c → Fr'.A x < Fr'.B x + c) ∧
    (Fr.B x + c < Fr.A x → Fr'.B x + c < Fr'.A x)
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total (Fr.A x) (Fr.B x + c) with hab | hba
    · rw [min_eq_left hab] at hD ⊢
      rw [hAe hD, min_eq_left ((le_min hab hD.le).trans hBl)]
    · rw [min_eq_right hba] at hD ⊢
      rw [hBe hD, min_eq_right ((le_min hba hD.le).trans hAl)]
  · intro hab
    rw [min_eq_left hab.le] at hD
    rw [hAe hD]
    exact (lt_min hab hD).trans_le hBl
  · intro hba
    rw [min_eq_right hba.le] at hD
    rw [hBe hD]
    exact (lt_min hba hD).trans_le hAl

/-- Eq. `oldkeep` (l.603–607), using the affine profiles on the gate box. -/
theorem keep_of_regular (m M : ℝ) : ∀ K P : ℝ, 2 ≤ K → 20 ≤ P →
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      σ ∈ ({-1, 1} : Finset ℝ) →
      ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
        (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
        ∀ x ∈ strip Fr.n, Fr.D c x ≤ Fr.D c (label p) + (P - 1) * ℓ →
          Fr'.D c x = Fr.D c x ∧ (Fr.IsTypeA c x → Fr'.IsTypeA c x) ∧
            (Fr.IsTypeB c x → Fr'.IsTypeB c x) := by
  intro K P hK hP
  let γ := min 1 (K ^ 2 / (1000 * P))
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos (sq_pos_of_pos (by linarith)) (by linarith))
  have hγ₁ : γ ≤ 1 := min_le_left _ _
  obtain ⟨Λ₀, hΛ₀⟩ := aff_box_of_regular m M K P γ (by linarith) hP hγ
  refine ⟨Λ₀, fun Λ hΛ => ?_⟩
  obtain ⟨δ₀, hδ₀, hΛδ⟩ := hΛ₀ Λ hΛ
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hΛδε⟩ := hΛδ δ hδ
  refine ⟨min ε₀ (1 / 4), lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε Fr h ℓ H c p θ σ hh hhH hHℓ hleft hright hp hreg htail hσ
    Fr' hn ha hb hagree x hx htime
  have hε₄ : ε ≤ 1 / 4 := hε.2.trans (min_le_right _ _)
  obtain ⟨hH, hℓ, hH₂, hHle, hw⟩ :=
    gate_scales_of_small hε.1 (by linarith) hh hhH hHℓ
  have hquarter : H ≤ ℓ / 4 := by
    linarith only [hHℓ, mul_le_mul_of_nonneg_right hε₄ hℓ.le]
  have hsep : 2 + H < ℓ := by linarith only [hquarter, hH₂]
  let T := Fr.D c (label p) + P * ℓ - 2 - γ * H
  have hbound (z : Pt 1) (hz : z ∈ gateBox (label p) θ σ K P ℓ H) :
      T ≤ Fr.A z ∧ T ≤ Fr.B z + c := by
    obtain ⟨hxz, hez⟩ := gate_box_in_profile_region hz hσ hK hP (hH₂.trans hHle) hw
    have haffz := hΛδε ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ Fr h ℓ H c p θ
      hh hhH hHℓ hleft hright hp hreg htail z hxz hez
    have hxi := (gateBox_coordinate_bounds hz hσ (by linarith)).1
    dsimp [T]
    exact ⟨by linarith only [(abs_le.mp haffz.1).1, hxi],
      by linarith only [(abs_le.mp haffz.2.1).1, hxi]⟩
  apply gate_arrival_of_agree Fr Fr' hn ha hb isClosed_cthickening hagree
    (T := T) (fun z hz => (hbound z hz.1).1) (fun z hz => (hbound z hz.1).2) hx
  dsimp [T]
  linarith only [htime, hsep, mul_le_of_le_one_left hH.le hγ₁]

end FPPFluctuations.Gate
