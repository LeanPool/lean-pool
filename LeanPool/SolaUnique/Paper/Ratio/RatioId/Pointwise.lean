/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Jc
public import LeanPool.SolaUnique.Paper.Ratio.Je
public import LeanPool.SolaUnique.Paper.Ratio.PiN
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Ratio Id: Pointwise -/

public section

open Filter MeasureTheory

namespace PLaplace.Paper

private theorem dot_swap {n : ℕ} (a z : Fin n → ℝ) : dot a z = dot z a := by
  simp only [dot, mul_comm]

private theorem weighted_remainder {n : ℕ} {a d : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hd : d ∈ Set.Icc 0 1) (u v z : Fin n → ℝ) :
    -((len u + len v) * len z) ≤ dot (a • u - d • v) z := by
  have hu := abs_dot_le u z
  have hv := abs_dot_le v z
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hu) ha.1
  have h₂ := mul_le_mul_of_nonneg_left (le_of_abs_le hv) hd.1
  have h₃ := mul_le_mul_of_nonneg_right ha.2 (mul_nonneg (len_nonneg u) (len_nonneg z))
  have h₄ := mul_le_mul_of_nonneg_right hd.2 (mul_nonneg (len_nonneg v) (len_nonneg z))
  rw [dot_swap, ← dot_sub_right, dot_smul, dot_smul, dot_swap z u, dot_swap z v]
  nlinarith only [h₁, h₂, h₃, h₄]

/-- `lem:ratio-id#pointwise`: the weighted energy lower bound and
the two flux bounds hold on a common full-measure set for all `t₀ ∈ [0,1]`. -/
theorem lem_ratio_id.pointwise (p : ℝ) (hp : 2 < p) (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, ∀ {n : ℕ} (hpn : p < n) (Q : TopologicalSpace.Opens (Fin n → ℝ)) (Λ : ℝ)
      (hνΛ : ν < Λ) (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
      (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
      (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
      (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ),
      IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar →
      SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A →
      IsRecessionDecomposition Q p hp hpn b A E →
      -- `(eq:eb-lower)`
      (∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
        ν * len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p / (2 * ratioS v₁ v₂ cStar x) -
            c / ratioS v₁ v₂ cStar x *
              (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
                len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) ≤
          ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x ∧
        ∀ t₀ : unitInterval,
          len (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) ≤
              |ratioT v₁ v₂ cStar x - t₀| *
                (len (b x (ratioXi H₁ x)) + len (b x (ratioZeta H₂ x))) ∧
            |ratioT v₁ v₂ cStar x - t₀| *
                (len (b x (ratioXi H₁ x)) + len (b x (ratioZeta H₂ x))) ≤
              Λ * ratioGradSum H₁ H₂ x ^ (p - 1)) := by
  obtain ⟨c, _, hy⟩ := young_mul_le_with_constant
    (Real.HolderConjugate.conjExponent (show 1 < p by linarith))
    (ε := ν / 4) (by positivity)
  refine ⟨c, ?_⟩
  intro n hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hb hA hAE
  obtain ⟨_, _, _, _, _, _, hsplit, _⟩ := hAE
  have hQQ' : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hμ : volume.restrict (Q' : Set (Fin n → ℝ)) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hQQ' le_rfl
  filter_upwards [hset.ae_bounds, ae_mono hμ hb.2.2.2.2, ae_mono hμ hA,
    ae_restrict_mem Q'.isOpen.measurableSet] with x hx hbg hAg hxQ'
  obtain ⟨_, _, hS, ht0, ht1⟩ := hx
  let t := ratioT v₁ v₂ cStar x
  let S := ratioS v₁ v₂ cStar x
  let ξ := ratioXi H₁ x
  let ζ := ratioZeta H₂ x
  let Z := ratioZ v₁ v₂ cStar H₁ H₂ x
  have ht : t ∈ Set.Icc 0 1 := ⟨ht0.le, ht1.le⟩
  have ht' : 1 - t ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hSpos : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hpow : 0 ≤ p - 1 := by linarith
  constructor
  · have hhom₁ := (hAg ξ ((1 - t) • ξ) (t • ζ) (1 - t) ht'.1).2.1
    have hhom₂ := (hAg ζ ((1 - t) • ξ) (t • ζ) t ht.1).2.1
    have hmain : ν * len Z ^ p ≤
        dot ((1 - t) ^ (p - 1) • A x ξ - t ^ (p - 1) • A x ζ) Z := by
      rw [← hhom₁, ← hhom₂]
      exact (hAg ξ _ _ t ht.1).1
    have herror := weighted_remainder
      (show (1 - t) ^ (p - 1) ∈ Set.Icc 0 1 from
        ⟨Real.rpow_nonneg ht'.1 _, Real.rpow_le_one ht'.1 ht'.2 hpow⟩)
      (show t ^ (p - 1) ∈ Set.Icc 0 1 from
        ⟨Real.rpow_nonneg ht.1 _, Real.rpow_le_one ht.1 ht.2 hpow⟩)
      (E x ξ) (E x ζ) Z
    have hy₁ := hy (len Z) (len (E x ξ)) (len_nonneg _) (len_nonneg _)
    have hy₂ := hy (len Z) (len (E x ζ)) (len_nonneg _) (len_nonneg _)
    have hsum : (1 - t) ^ (p - 1) • b x ξ - t ^ (p - 1) • b x ζ =
        ((1 - t) ^ (p - 1) • A x ξ - t ^ (p - 1) • A x ζ) +
        ((1 - t) ^ (p - 1) • E x ξ - t ^ (p - 1) • E x ζ) := by
      rw [hsplit x (hQQ' hxQ') ξ, hsplit x (hQQ' hxQ') ζ, smul_add, smul_add]
      abel
    change ν * len Z ^ p / (2 * S) - c / S *
      (len (E x ξ) ^ Real.conjExponent p + len (E x ζ) ^ Real.conjExponent p) ≤
      (1 / S) * dot ((1 - t) ^ (p - 1) • b x ξ - t ^ (p - 1) • b x ζ) Z
    rw [hsum, dot_swap _ Z, dot_add_right, dot_swap Z, dot_swap Z]
    have h := mul_le_mul_of_nonneg_left
      (show ν * len Z ^ p / 2 -
            c * (len (E x ξ) ^ Real.conjExponent p + len (E x ζ) ^ Real.conjExponent p) ≤
          dot ((1 - t) ^ (p - 1) • A x ξ - t ^ (p - 1) • A x ζ) Z +
            dot ((1 - t) ^ (p - 1) • E x ξ - t ^ (p - 1) • E x ζ) Z by
        nlinarith only [hmain, herror, hy₁, hy₂]) (one_div_nonneg.mpr hSpos.le)
    convert h using 1; ring
  · intro t₀
    let τ : unitInterval := ⟨t, ht⟩
    obtain ⟨hg, hh⟩ := (lem_jc p hp t₀ τ).1
    have hdiff : |t - (t₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, t₀.property.2],
      by linarith [ht.2, t₀.property.1]⟩
    constructor
    · change len (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) ≤
        |t - (t₀ : ℝ)| * (len (b x ξ) + len (b x ζ))
      unfold ratioFluxJ
      rw [show Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x) = τ from
        Set.projIcc_of_mem zero_le_one ht]
      calc
        _ ≤ |ratioG p hp t₀ τ| * len (b x ξ) + |ratioH p hp t₀ τ| * len (b x ζ) := by
          simpa only [len_smul] using len_add_le (ratioG p hp t₀ τ • b x ξ)
            (ratioH p hp t₀ τ • b x ζ)
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hg (len_nonneg _))
            (mul_le_mul_of_nonneg_right hh (len_nonneg _))
    · change |t - (t₀ : ℝ)| * (len (b x ξ) + len (b x ζ)) ≤
        Λ * (len ξ + len ζ) ^ (p - 1)
      calc
        _ ≤ len (b x ξ) + len (b x ζ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff
            (add_nonneg (len_nonneg _) (len_nonneg _))
        _ ≤ Λ * len ξ ^ (p - 1) + Λ * len ζ ^ (p - 1) :=
          add_le_add (hbg ξ ξ ξ).1 (hbg ζ ζ ζ).1
        _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (Real.add_rpow_le_rpow_add (len_nonneg _) (len_nonneg _) (by linarith))
            (zero_le_one.trans hb.2.2.2.1)

end PLaplace.Paper

end
