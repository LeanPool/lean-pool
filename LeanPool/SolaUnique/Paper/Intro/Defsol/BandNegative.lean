/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Negative parts of the band measures (`defsol#band-negative`)

In the paper: "(growth) only gives `a(x,z)·z ≥ c₀|z|^p - C₀`, with
`c₀, C₀ ≡ c₀, C₀(ν,Λ,p)`, see Lemma `lem:coercive` below, and the measures appearing on the
left-hand side of (bands) may be signed at finite height, with negative parts of total mass not
exceeding `C₀|Ω|/N`."

* The setting: `Ω` bounded, connected, with Lipschitz boundary, `2 < p < n`, `a`
  Carathéodory with (growth) for `0 < ν < Λ`, and `u` measurable on `Ω` with (R1) and gradient
  `G = Du`, written as in the frozen `SatisfiesAbsoluteRenormalizedConditions`.
* The band measure of (bands) for the sign `σ` and the height `N > 0` is
  `N⁻¹ 1_{N < σu < 2N} a(x,Du)·Du dx`, with the band sets written as in the frozen (R5)
  (`N < u < 2N` and `N < -u < 2N`). Its negative part is `N⁻¹ 1_{N < σu < 2N} (a(x,Du)·Du)₋ dx`; its
  total mass is written as in `lem_tail` (i), a lower integral over the band, so no integrability
  is presupposed.
* `C₀` is the constant of (eq:coercive) in `lem:coercive` (with `c₀ = ν/2`, as in
  `lem_coercive`): the bound is stated for every `C₀` for which that inequality holds for `a`, in
  particular for the one of `lem_coercive`, which depends only on `p, ν, Λ`. `|Ω|` is
  `(volume Ω).toReal`, finite since `Ω` is bounded.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `defsol#band-negative`: with the constant `C₀` of (eq:coercive), the
negative part of each band measure `N⁻¹ 1_{N < σu < 2N} a(x,Du)·Du dx`, `σ ∈ {1, -1}`, has total
mass at most `C₀ |Ω| / N`. -/
theorem defsol.band_negative {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    -- (R1)
    (hR1s : ∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      MemSobolev Ω s hs u G)
    (hR1k : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    -- the constant `C₀` of (eq:coercive)
    (C₀ : ℝ) (hC₀ : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν / 2 * len z ^ p - C₀ ≤ dot (a x z) z) :
    ∀ N : ℝ, 0 < N →
      -- sign `+1`
      ENNReal.ofReal N⁻¹ *
          ∫⁻ x in {x | N < u x ∧ u x < 2 * N}, ENNReal.ofReal (-dot (a x (G x)) (G x))
            ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal (C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal / N) ∧
      -- sign `-1`
      ENNReal.ofReal N⁻¹ *
          ∫⁻ x in {x | N < -u x ∧ -u x < 2 * N}, ENNReal.ofReal (-dot (a x (G x)) (G x))
            ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal (C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal / N) := by
  -- The frozen statement includes the coercivity inequality as a hypothesis.
  have _ := hΩc
  have _ := hΩL
  have _ := ha
  have _ := hgrowth
  have _ := hu
  have _ := hR1s
  have _ := hR1k
  intro N hN
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  have hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (-dot (a x (G x)) (G x)) ≤ ENNReal.ofReal C₀ := by
    filter_upwards [hC₀] with x hx
    apply ENNReal.ofReal_le_ofReal
    have hnonneg := mul_nonneg (by positivity : 0 ≤ ν / 2)
      (Real.rpow_nonneg (len_nonneg (G x)) p)
    linarith [hx (G x)]
  have hmass (S : Set (Fin n → ℝ)) :
      ENNReal.ofReal N⁻¹ *
          ∫⁻ x in S, ENNReal.ofReal (-dot (a x (G x)) (G x))
            ∂volume.restrict (Ω : Set (Fin n → ℝ)) ≤
        ENNReal.ofReal (C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal / N) := calc
    _ ≤ ENNReal.ofReal N⁻¹ *
        ∫⁻ x, ENNReal.ofReal C₀ ∂volume.restrict (Ω : Set (Fin n → ℝ)) :=
      mul_le_mul_right
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono_ae hbound)) _
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, div_eq_mul_inv, mul_comm _ N⁻¹,
        ENNReal.ofReal_mul (inv_nonneg.mpr hN.le),
        ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΩfin]
  exact ⟨hmass _, hmass _⟩

end PLaplace.Paper

end
