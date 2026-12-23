/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Step2
public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Step3
public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.MovingArguments
public import LeanPool.SolaUnique.Paper.Prelim.Centered
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Centerlem: Step4 -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem rescale_bounds {p H ν₁ Λ₁ C_P : ℝ} (hH : 0 < H)
    (bScaled PScaled : (Fin n → ℝ) → (Fin n → ℝ))
    (hGrowth : ∀ z, len (bScaled z) ≤ Λ₁ * len z ^ (p - 1))
    (hMono : ∀ u v, ν₁ * len (u - v) ^ p ≤ dot (bScaled u - bScaled v) (u - v))
    (hBound : ∀ z, len (PScaled z) ≤ C_P) (z u v : Fin n → ℝ) :
    let b := fun z => H ^ (p - 1) • bScaled (H⁻¹ • z)
    let P := fun z => H ^ (p - 1) • PScaled (H⁻¹ • z)
    len (b z) ≤ Λ₁ * len z ^ (p - 1) ∧
    ν₁ * len (u - v) ^ p ≤ dot (b u - b v) (u - v) ∧
    len (P z) ≤ C_P * H ^ (p - 1) := by
  intro b P
  let w := fun z : Fin n → ℝ => H⁻¹ • z
  have hK : 0 ≤ H ^ (p - 1) := Real.rpow_nonneg hH.le _
  have hw (q : ℝ) (z : Fin n → ℝ) : len (w z) ^ q = (H⁻¹) ^ q * len z ^ q := by
    change len (H⁻¹ • z) ^ q = _
    rw [len_smul_of_nonneg (inv_nonneg.mpr hH.le), Real.mul_rpow (inv_nonneg.mpr hH.le)
      (len_nonneg z)]
  have hcancel (q : ℝ) : H ^ q * (H⁻¹) ^ q = 1 := by
    rw [← Real.mul_rpow hH.le (inv_nonneg.mpr hH.le), mul_inv_cancel₀ hH.ne', Real.one_rpow]
  have dot_scale (u v : Fin n → ℝ) (c : ℝ) : dot (c • u) v = c * dot u v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · change len (H ^ (p - 1) • bScaled (w z)) ≤ _
    rw [len_smul_of_nonneg hK]
    calc
      _ ≤ H ^ (p - 1) * (Λ₁ * len (w z) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (hGrowth (w z)) hK
      _ = _ := by
        rw [hw]
        linear_combination Λ₁ * len z ^ (p - 1) * hcancel (p - 1)
  · have hdiff : w u - w v = w (u - v) := (smul_sub H⁻¹ u v).symm
    have hundo : H • (w u - w v) = u - v := by
      rw [hdiff]
      change H • (H⁻¹ • (u - v)) = _
      rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
    have hpow : H ^ (p - 1) * H = H ^ p := by
      rw [← Real.rpow_add_one hH.ne', show p - 1 + 1 = p by ring]
    change _ ≤ dot (H ^ (p - 1) • bScaled (w u) - H ^ (p - 1) • bScaled (w v)) (u - v)
    calc
      _ = H ^ p * (ν₁ * len (w u - w v) ^ p) := by
        rw [hdiff, hw]
        linear_combination -ν₁ * len (u - v) ^ p * hcancel p
      _ ≤ H ^ p * dot (bScaled (w u) - bScaled (w v)) (w u - w v) :=
        mul_le_mul_of_nonneg_left (hMono (w u) (w v)) (Real.rpow_nonneg hH.le _)
      _ = _ := by
        conv_rhs => rw [← smul_sub, ← hundo, dot_smul, dot_scale]
        rw [← hpow]
        ring
  · change len (H ^ (p - 1) • PScaled (w z)) ≤ _
    rw [len_smul_of_nonneg hK, mul_comm C_P]
    exact mul_le_mul_of_nonneg_left (hBound (w z)) hK

private theorem remainder_rate {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p Λ C_P : ℝ}
    (a b P A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ω : ℝ → ℝ)
    (hdecomp : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, a x z = b x z + P x z)
    (hP : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (P x z) ≤ C_P)
    (hRate : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, 1 ≤ len z →
      len (a x z - A x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, 1 ≤ len z →
      len (b x z - A x z) ≤ Λ + C_P + len z ^ (p - 1) * ω (len z) := by
  filter_upwards [hdecomp, hP, hRate] with x hx hxP hxRate z hz
  have hd : b x z - A x z = (a x z - A x z) - P x z := by rw [hx z]; abel
  rw [hd]
  calc
    _ ≤ len (a x z - A x z) + len (P x z) := by
      simpa only [sub_zero, zero_sub, len_neg] using len_sub_le (a x z - A x z) 0 (P x z)
    _ ≤ (Λ + len z ^ (p - 1) * ω (len z)) + C_P := add_le_add (hxRate z hz) (hxP z)
    _ = _ := by ring

/-- `centerlem#step4`: undo the scaling for (sc2), obtain (sc3)
for the same weight, and retain the original rate function in the unshifted case. -/
theorem step4 (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let M₁ : ℝ := max ((2 : ℝ) ^ p * cStar) 1
    let ν₁ : ℝ := (2 : ℝ) ^ (2 - p) * min ν (min cStar 1)
    let Λ₁ : ℝ := 3 * Λ' + (3 : ℝ) ^ (p - 1) * M₁
    ∃ C_P : ℝ, 0 < ν₁ ∧ ν₁ ≤ 1 ∧ 1 ≤ Λ₁ ∧ 1 ≤ C_P ∧
    ∃ (Λ₂ : ℝ) (hν₁ : 0 < ν₁) (hνΛ₂ : ν₁ < Λ₂),
      ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
      Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
      IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      ∀ H : (Fin n → ℝ) → ℝ, AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x) →
      let aScaled := fun (ξ : (Fin n → ℝ) → (Fin n → ℝ)) x z => H x ^ (1 - p) • a x (ξ x + H x • z)
      let bScaled := fun ξ x z => cutoff (len z) • (aScaled ξ x z - aScaled ξ x 0) + M₁ •
          cappedPower p z
      let PScaled := fun ξ x z => aScaled ξ x z - bScaled ξ x z
      let b := fun ξ x z => H x ^ (p - 1) • bScaled ξ x ((H x)⁻¹ • z)
      let P := fun ξ x z => H x ^ (p - 1) • PScaled ξ x ((H x)⁻¹ • z)
      (∀ ξ : (Fin n → ℝ) → (Fin n → ℝ),
        AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ H x) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z z₁ z₂ : Fin n → ℝ,
          len (b ξ x z) ≤ Λ₁ * len z ^ (p - 1) ∧
          ν₁ * len (z₁ - z₂) ^ p ≤ dot (b ξ x z₁ - b ξ x z₂) (z₁ - z₂) ∧
          len (P ξ x z) ≤ C_P * H x ^ (p - 1)) ∧
      (∀ (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (ξs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
        AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ H x) →
        (∀ j, AEMeasurable (ξs j) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
        (∀ j, ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξs j x) ≤ H x) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), Tendsto (fun j => ξs j x) atTop (𝓝 (ξ x))) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
          ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
            Tendsto (fun j => b (ξs j) x (zs j)) atTop (𝓝 (b ξ x z)) ∧
            Tendsto (fun j => P (ξs j) x (zs j)) atTop (𝓝 (P ξ x z))) ∧
      ((∀ x ∈ (Ω : Set (Fin n → ℝ)), H x = 1) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, len (P (fun _ => 0) x z)
            ≤ C_P) ∧
        ∀ A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
          IsCaratheodory Ω A → SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A →
        ∀ ω : ℝ → ℝ, BddAbove (ω '' Set.Ici 1) → AntitoneOn ω (Set.Ici 1) →
          (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) →
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
            len (a x z - A x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) →
          ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ (p / (p - 1)) / r) < ⊤ →
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
            len (b (fun _ => 0) x z - A x z) ≤ Λ + C_P + len z ^ (p - 1) * ω (len z)) ∧
          SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₂ (b (fun _ => 0)) ∧
          IsCaratheodory Ω (fun x z => b (fun _ => 0) x z - A x z) ∧
          SatisfiesHomogeneity Ω p hp hpn ν₁ Λ₂ hν₁ hνΛ₂ A ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
            len (b (fun _ => 0) x z - A x z) ≤ Λ₂ + len z ^ (p - 1) * ω (len z)) ∧
          IsCenteredFieldWithRecessionRate Ω p hp hpn (b (fun _ => 0))) := by
  intro Λ' cStar M₁ ν₁ Λ₁
  let C_P : ℝ := max 1 (max (Λ' + (3 : ℝ) ^ (p - 1) * M₁)
    (Λ' * (1 + (2 : ℝ) ^ (p - 1)) + Λ₁ * (2 : ℝ) ^ (p - 1)))
  let Λ₂ : ℝ := Λ₁ + (Λ + C_P)
  have hΛ : 0 < Λ := hν.trans hνΛ
  have hc : 0 < cStar := by dsimp [cStar, Λ']; positivity
  have hν₁ : 0 < ν₁ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (lt_min hν (lt_min hc zero_lt_one))
  have hν₁min : ν₁ ≤ min ν (min cStar 1) :=
    mul_le_of_le_one_left (le_min hν.le (le_min hc.le zero_le_one))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hν₁ν : ν₁ ≤ ν := hν₁min.trans (min_le_left _ _)
  have hν₁one : ν₁ ≤ 1 := hν₁min.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hΛ₁, hC_P, hStep3⟩ := step3 p hp ν Λ hν hνΛ
  have hC_P' : 1 ≤ C_P := hC_P
  have hΛ₁' : 1 ≤ Λ₁ := hΛ₁
  have hΛ₂ : Λ₁ ≤ Λ₂ := le_add_of_nonneg_right (add_nonneg hΛ.le (zero_le_one.trans hC_P'))
  have hΛrate : Λ + C_P ≤ Λ₂ := le_add_of_nonneg_left (zero_le_one.trans hΛ₁')
  have hΛorig : Λ ≤ Λ₂ := (le_add_of_nonneg_right (zero_le_one.trans hC_P')).trans hΛrate
  have hνΛ₂ : ν₁ < Λ₂ := hν₁ν.trans_lt (hνΛ.trans_le hΛorig)
  refine ⟨C_P, hν₁, hν₁one, hΛ₁', hC_P', Λ₂, hν₁, hνΛ₂, ?_⟩
  intro n hpn Ω hΩb hΩc hΩL a ha haGrowth H hHm hH aScaled bScaled PScaled b P
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hEst (ξ : (Fin n → ℝ) → (Fin n → ℝ))
      (hξm : AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))))
      (hξ : ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ H x) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z u v : Fin n → ℝ,
        len (b ξ x z) ≤ Λ₁ * len z ^ (p - 1) ∧
        ν₁ * len (u - v) ^ p ≤ dot (b ξ x u - b ξ x v) (u - v) ∧
        len (P ξ x z) ≤ C_P * H x ^ (p - 1) := by
    have hAdmissible (x : Fin n → ℝ) (hx : x ∈ (Ω : Set (Fin n → ℝ))) :
        1 ≤ H x ∧ len (ξ x) ≤ H x :=
      ⟨hH x hx, hξ x hx⟩
    have hMonotone := step2 p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL
      a ha haGrowth H ξ hHm hξm hAdmissible
    have hSize := hStep3 hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm hAdmissible
    filter_upwards [hMonotone, hSize, ae_restrict_mem Ω.isOpen.measurableSet] with x hxM hxS hxΩ
        z u v
    have hPos : 0 < H x := zero_lt_one.trans_le (hH x hxΩ)
    exact rescale_bounds hPos (bScaled ξ x) (PScaled ξ x) (fun w => (hxS w).1)
      (fun r s => (hxM r s).2.2) (fun w => (hxS w).2) z u v
  refine ⟨hEst, moving_arguments p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H hHm hH, ?_⟩
  intro hHone
  let ξ₀ : (Fin n → ℝ) → (Fin n → ℝ) := fun _ => 0
  have hξ₀m : AEMeasurable ξ₀ (volume.restrict (Ω : Set (Fin n → ℝ))) := aemeasurable_const
  have hξ₀ : ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ₀ x) ≤ H x := by
    intro x hx
    change len (0 : Fin n → ℝ) ≤ H x
    rw [len_zero]
    exact zero_le_one.trans (hH x hx)
  obtain ⟨_, _, _, _, _, _, _, hb₀, _, hConstruction⟩ :=
    construction p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ₀ hHm hξ₀m
      (fun x hx => ⟨hH x hx, hξ₀ x hx⟩) M₁ hM₁
  have hDecomp : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z,
      a x z = b ξ₀ x z + P ξ₀ x z :=
    hConstruction.mono fun x hx z => by
      have h := (hx z).1
      change a x (0 + z) = b ξ₀ x z + P ξ₀ x z at h
      rwa [zero_add] at h
  have hEst₀ := hEst ξ₀ hξ₀m hξ₀
  have hP₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (P ξ₀ x z) ≤ C_P := by
    filter_upwards [hEst₀, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ z
    have h := (hx z 0 0).2.2
    rwa [hHone x hxΩ, Real.one_rpow, mul_one] at h
  refine ⟨hP₀, ?_⟩
  intro A hA hAHom ω hωb hωanti hωnonneg hRate hDini
  let E := fun x z => b ξ₀ x z - A x z
  have hE : IsCaratheodory Ω E := by
    refine ⟨fun z => (hb₀.1 z).sub (hA.1 z), ?_⟩
    filter_upwards [hb₀.2, hA.2] with x hb hAc
    exact hb.sub hAc
  have hSharp := remainder_rate a (b ξ₀) (P ξ₀) A ω hDecomp hP₀ hRate
  have hRateE : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, 1 ≤ len z →
      len (E x z) ≤ Λ₂ + len z ^ (p - 1) * ω (len z) :=
    hSharp.mono fun _ hx z hz => (hx z hz).trans (add_le_add hΛrate le_rfl)
  have hCentered : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₂ (b ξ₀) := by
    refine ⟨hb₀, hν₁, hν₁one, hΛ₁'.trans hΛ₂, ?_⟩
    filter_upwards [hEst₀] with x hx z u v
    exact ⟨(hx z u v).1.trans (mul_le_mul_of_nonneg_right hΛ₂
      (Real.rpow_nonneg (len_nonneg z) _)), (hx z u v).2.1⟩
  have hHom : SatisfiesHomogeneity Ω p hp hpn ν₁ Λ₂ hν₁ hνΛ₂ A := by
    unfold SatisfiesHomogeneity at hAHom ⊢
    filter_upwards [hAHom] with x hx z u v t ht
    obtain ⟨hMono, hScale, hLip⟩ := hx z u v t ht
    refine ⟨(mul_le_mul_of_nonneg_right hν₁ν (Real.rpow_nonneg (len_nonneg _) _)).trans hMono,
      hScale, hLip.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛorig
      (Real.rpow_nonneg (add_nonneg (len_nonneg _) (len_nonneg _)) _)) (len_nonneg _)
  refine ⟨hSharp, hCentered, hE, hHom, hRateE,
    ⟨ν₁, Λ₂, hν₁, hνΛ₂, hCentered, A, E, ω, ?_, hA, hE, hHom, hωb, hωanti, hωnonneg, hRateE, hDini⟩⟩
  intro x _hx z
  dsimp only [E]
  abel

end PLaplace.Paper.centerlem

end
