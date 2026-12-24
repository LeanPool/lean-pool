/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor

/-! # The unit-slab Brownian field in DOV's `(x, s)_n` coordinates

DOV §11 reads Brownian last passage percolation through the map
`(x, t)_n = (t + 2 x n^{-1/3}, -⌊t n⌋)`. On the unit slab `t = 0`, `s = 1` at scale `k` the
rows are `0, -1, …, -k`, exactly the rows of the preliminary Airy sheet of DOV §8 with
`N = k + 1` rows, but read at scale `k` rather than `N`. This file writes the unit readout
as an explicit affine reparametrization of the preliminary Airy sheet, so it is a
continuous field in the spatial pair. -/

public section

open PathLaws PathLaws.DL

namespace KPZIdentification.BLPPLandscape

/-- The affine reparametrization `f ↦ α f(c a, c b) + β + γ (b - a)` with parameter
`p = (α, c, β, γ)`. -/
@[expose] noncomputable def unitSheetTransform (p : ℝ × ℝ × ℝ × ℝ) (f : C(ℝ × ℝ, ℝ)) :
    C(ℝ × ℝ, ℝ) :=
  ⟨fun q => p.1 * f (p.2.1 * q.1, p.2.1 * q.2) + p.2.2.1 + p.2.2.2 * (q.2 - q.1), by
    fun_prop⟩

theorem unitSheetTransform_apply (p : ℝ × ℝ × ℝ × ℝ) (f : C(ℝ × ℝ, ℝ)) (q : ℝ × ℝ) :
    unitSheetTransform p f q =
      p.1 * f (p.2.1 * q.1, p.2.1 * q.2) + p.2.2.1 + p.2.2.2 * (q.2 - q.1) := rfl

/-- The reparametrization is jointly continuous in the field and the parameter. -/
theorem continuous_unitSheetTransform :
    Continuous (fun x : C(ℝ × ℝ, ℝ) × (ℝ × ℝ × ℝ × ℝ) => unitSheetTransform x.2 x.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun y : (C(ℝ × ℝ, ℝ) × (ℝ × ℝ × ℝ × ℝ)) × (ℝ × ℝ) =>
    y.1.2.1 * y.1.1 (y.1.2.2.1 * y.2.1, y.1.2.2.1 * y.2.2) + y.1.2.2.2.1 +
      y.1.2.2.2.2 * (y.2.2 - y.2.1))
  have he : Continuous (fun y : (C(ℝ × ℝ, ℝ) × (ℝ × ℝ × ℝ × ℝ)) × (ℝ × ℝ) =>
      y.1.1 (y.1.2.2.1 * y.2.1, y.1.2.2.1 * y.2.2)) :=
    continuous_eval.comp (continuous_fst.fst.prodMk (by fun_prop))
  fun_prop

/-- The identity parameter. -/
theorem unitSheetTransform_one (f : C(ℝ × ℝ, ℝ)) :
    unitSheetTransform (1, 1, 0, 0) f = f := by
  ext q
  simp [unitSheetTransform_apply]

/-- The four parameters at scale `k`, with `N = k + 1`: the height factor `(k/N)^{1/6}`,
the spatial factor `(N/k)^{1/3}`, the constant correction `k^{1/6}(2√N - 2√k)` and the
slope correction `2 (c N^{1/6} k^{1/6} - k^{1/6} √k k^{-1/3})`. -/
@[expose] noncomputable def unitScaleParams (k : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let K : ℝ := k
  let N : ℝ := k + 1
  let c : ℝ := N ^ (1 / 3 : ℝ) * K ^ (-(1 : ℝ) / 3)
  (K ^ ((1 : ℝ) / 6) * N ^ (-(1 / 6 : ℝ)), c,
    K ^ ((1 : ℝ) / 6) * (2 * Real.sqrt N - 2 * Real.sqrt K),
    2 * c * N ^ (1 / 6 : ℝ) * K ^ ((1 : ℝ) / 6) -
      2 * K ^ ((1 : ℝ) / 6) * Real.sqrt K * K ^ (-(1 : ℝ) / 3))

/-- The Brownian environment of a sample, as one point of `ℤ → C(ℝ, ℝ)`. -/
@[expose] def environmentOf {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω) : SheetBrownianEnvironment :=
  fun j => W j ω

/-- The unit-slab field at scale `k`: the reparametrized preliminary Airy sheet of the
rows `0, -1, …, -k`. -/
@[expose] noncomputable def blppUnitField {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (k : ℕ) (ω : Ω) :
    C(ℝ × ℝ, ℝ) :=
  unitSheetTransform (unitScaleParams k) (preliminaryAirySheet (sheetBrownianRows k
    (environmentOf W ω)))

/-- Last passage is unchanged by a reindexing of the rows along an equality of counts. -/
theorem blpp_lastPassage_eq_of_reindexed_rows {b c : ℕ} (h : b = c)
    (f : RowProfiles b) (g : RowProfiles c)
    (he : ∀ (i : Fin (b + 1)) (j : Fin (c + 1)), i.val = j.val → f i = g j)
    (xy : TimeInterval) : lastPassage f xy = lastPassage g xy := by
  subst c
  exact congrArg (fun a => lastPassage a xy) (funext fun i => he i i rfl)

/-- The spatial factor turns the sheet's start clock at `N = k + 1` into the readout's
start clock at scale `k`. -/
theorem unitScale_start_eq (k : ℕ) (hk : 1 ≤ k) (a : ℝ) :
    airySheetPhysicalStart ⟨k + 1, Nat.succ_pos k⟩ ((unitScaleParams k).2.1 * a) =
      0 + 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hc : ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  simp only [airySheetPhysicalStart, unitScaleParams, PNat.mk_coe, Nat.cast_add, Nat.cast_one]
  calc
    _ = 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3) *
        (((k : ℝ) + 1) ^ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 3 : ℝ))) := by ring
    _ = _ := by rw [hc]; ring

/-- The spatial factor turns the sheet's end clock at `N = k + 1` into the readout's
end clock at scale `k`. -/
theorem unitScale_end_eq (k : ℕ) (hk : 1 ≤ k) (b : ℝ) :
    rescaledMelonTime ⟨k + 1, Nat.succ_pos k⟩ ((unitScaleParams k).2.1 * b) =
      1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hc : ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  simp only [rescaledMelonTime, unitScaleParams, PNat.mk_coe, Nat.cast_add, Nat.cast_one]
  calc
    _ = 1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3) *
        (((k : ℝ) + 1) ^ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 3 : ℝ))) := by ring
    _ = _ := by rw [hc]; ring

/-- The rows of the unit readout at scale `k` are the sheet rows `0, -1, …, -k`. -/
theorem unitReadout_lastPassage_eq {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (k : ℕ) (ω : Ω)
    (xy : TimeInterval) :
    lastPassage (fun i : Fin (((-⌊(0 : ℝ) * (k : ℝ)⌋) - (-⌊(1 : ℝ) * (k : ℝ)⌋)).toNat + 1) =>
        W ((-⌊(0 : ℝ) * (k : ℝ)⌋) - i.val) ω) xy =
      lastPassage (sheetBrownianRows k (environmentOf W ω)) xy := by
  apply blpp_lastPassage_eq_of_reindexed_rows
  · simp
  · intro i j hij
    simp only [sheetBrownianRows, environmentOf, zero_mul, Int.floor_zero, neg_zero, zero_sub,
      hij]

/-- DOV (112) on the unit slab: at every scale `k ≥ 1` and ordered pair, the unit field is
the literal Brownian last-passage readout. This is the `hread` input of the package's
`brownian_fixed_slab_marginal_limit`. -/
theorem blppUnitField_eq_readout {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (k : ℕ) (hk : 1 ≤ k)
    (a b : ℝ)
    (ho : 0 + 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3))
    (ω : Ω) :
    blppUnitField W k ω (a, b) = brownianPublicContinuumReadout W k a b 0 1
      (by exact_mod_cast hk) (by norm_num)
      (by simp only [one_mul, zero_mul, Int.floor_natCast, Int.floor_zero]; omega) ho ω := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set N : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩ with hNdef
  set c := (unitScaleParams k).2.1 with hcdef
  have hs := unitScale_start_eq k hk a
  have he := unitScale_end_eq k hk b
  have hxy : airySheetPhysicalStart N (c * a) ≤ rescaledMelonTime N (c * b) := by
    rw [hs, he]; exact ho
  -- The sheet's ordered interval is the readout's interval.
  have hint : (⟨(airySheetPhysicalStart N (c * a), rescaledMelonTime N (c * b)), hxy⟩ :
      TimeInterval) = ⟨(0 + 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3),
        1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3)), ho⟩ := by
    apply Subtype.ext
    exact Prod.ext hs he
  have hpre := preliminaryAirySheet_apply (sheetBrownianRows k (environmentOf W ω))
    (c * a) (c * b) hxy
  simp only at hpre
  rw [hint] at hpre
  have hlp := unitReadout_lastPassage_eq W k ω ⟨(0 + 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3),
    1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3)), ho⟩
  -- Solve the sheet identity for the last-passage value and substitute.
  set LP := lastPassage (sheetBrownianRows k (environmentOf W ω))
    ⟨(0 + 2 * a * (k : ℝ) ^ (-(1 : ℝ) / 3), 1 + 2 * b * (k : ℝ) ^ (-(1 : ℝ) / 3)), ho⟩
  have hscale : rescaledMelonScale N = ((k : ℝ) + 1) ^ (1 / 6 : ℝ) := by
    simp [rescaledMelonScale, hNdef]
  have hNc : ((N : ℕ) : ℝ) = (k : ℝ) + 1 := by simp [hNdef]
  rw [hscale, hNc] at hpre
  have hinv : ((k : ℝ) + 1) ^ (-(1 / 6 : ℝ)) * ((k : ℝ) + 1) ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  simp only [blppUnitField, unitSheetTransform_apply, brownianPublicContinuumReadout]
  rw [hpre, hlp]
  set M := ((k : ℝ) + 1) ^ (1 / 6 : ℝ)
  set M' := ((k : ℝ) + 1) ^ (-(1 / 6 : ℝ))
  set Kp := (k : ℝ) ^ ((1 : ℝ) / 6)
  set Km := (k : ℝ) ^ (-(1 : ℝ) / 3)
  have h1 : (unitScaleParams k).1 = Kp * M' := rfl
  have h3 : (unitScaleParams k).2.2.1 =
      Kp * (2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt (k : ℝ)) := rfl
  have h4 : (unitScaleParams k).2.2.2 =
      2 * c * M * Kp - 2 * Kp * Real.sqrt (k : ℝ) * Km := rfl
  rw [h1, h3, h4]
  calc
    _ = Kp * (M' * M) * LP - Kp * (M' * M) * (2 * Real.sqrt ((k : ℝ) + 1)) -
        Kp * (M' * M) * (2 * (c * b - c * a) * M) +
        Kp * (2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt (k : ℝ)) +
        (2 * c * M * Kp - 2 * Kp * Real.sqrt (k : ℝ) * Km) * (b - a) := by ring
    _ = _ := by rw [hinv]; ring

end KPZIdentification.BLPPLandscape

end
