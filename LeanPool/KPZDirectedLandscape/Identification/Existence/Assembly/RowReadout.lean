/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Readout
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling

/-!
# Reflected Brownian motion from DOV's Brownian environment

DOV's rows decrease along a path and their field at scale `N` lives on unit times; Nica–Quastel–
Remenik's rows increase and their time is `N r`. For DOV's environment `W` the rows
`nqrRowEnv W N l j = √N · W(−(j − 1 + l))(· / N)` are again independent two-sided Brownian motions
(`l` is the row shift of NQR's data), and NQR's last passage value over the rows `ℓ, …, n` is a
readout (112) of `W` between the grid points `nqrGridPoint` (`rbmLastPassage_nqrRowEnv`).
-/

public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open KPZIdentification.BLPPLandscape KPZIdentification.RBM.TasepLimit

namespace KPZIdentification.Existence.Assembly

/-- NQR's row `j` (after the shift by `l`) at scale `N`, built from DOV's row `−(j − 1 + l)`. -/
@[expose] noncomputable def nqrRowEnv {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (N l : ℕ) (j : ℤ) (ω : Ω) :
    C(ℝ, ℝ) :=
  rescaleBrownianPath (N : ℝ)⁻¹ (Real.sqrt N) (W (-(j - 1 + l)) ω)

theorem nqrRowEnv_apply {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (N l : ℕ) (j : ℤ) (ω : Ω) (u : ℝ) :
    nqrRowEnv W N l j ω u = Real.sqrt N * W (-(j - 1 + l)) ω ((N : ℝ)⁻¹ * u) := rfl

theorem isTwoSidedBrownianReal_nqrRowEnv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    {N : ℕ} (hN : 1 ≤ N) (l : ℕ) (j : ℤ) : IsTwoSidedBrownianReal (nqrRowEnv W N l j) μ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := is_two_sided_brownian_with_drift_rescale_provider μ _ 1 0
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider μ _).mp (hW (-(j - 1 + l))))
    (N : ℝ)⁻¹ (Real.sqrt N) (inv_ne_zero hN0.ne') (Real.sqrt_pos.mpr hN0).ne'
  have hv : Real.sqrt N ^ 2 * |(N : ℝ)⁻¹| * 1 = 1 := by
    rw [Real.sq_sqrt hN0.le, abs_of_pos (inv_pos.mpr hN0), mul_one, mul_inv_cancel₀ hN0.ne']
  rw [hv, mul_zero] at h
  exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider μ _).mpr h

theorem iIndepFun_nqrRowEnv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℤ → Ω → C(ℝ, ℝ)) (hind : iIndepFun W μ) (N l : ℕ) :
    iIndepFun (nqrRowEnv W N l) μ := by
  have hinj : Function.Injective fun j : ℤ => -(j - 1 + l) := fun a b h => by
    simp only at h
    omega
  refine (hind.precomp hinj).comp
    (fun _ => rescaleBrownianPath (N : ℝ)⁻¹ (Real.sqrt N)) fun _ => ?_
  let e : C(ℝ, ℝ) := ⟨fun u => (N : ℝ)⁻¹ * u, continuous_const.mul continuous_id⟩
  have hc : Continuous fun w : C(ℝ, ℝ) => Real.sqrt N • w.comp e :=
    (ContinuousMap.continuous_precomp e).const_smul (Real.sqrt N)
  exact hc.measurable

/-- The DOV point read by a path from `(0, row p)` to `(r, row q)` at scale `N`: its times are
`p / N` and `q / N`, its physical endpoints are `0` and `r`. -/
@[expose] noncomputable def nqrGridPoint (N : ℕ) (r : ℝ) (p q : ℕ) (h : (p : ℝ) / N < (q : ℝ) / N) :
    DirectedLandscapeDomain :=
  ⟨![-((p : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / 3) / 2,
    (r - (q : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / 3) / 2, (p : ℝ) / N, (q : ℝ) / N], h⟩

private theorem lastPassage_rows_congr (B : ℤ → C(ℝ, ℝ)) {m m' : ℕ} (hm : m = m') {ℓ ℓ' : ℤ}
    (hℓ : ℓ = ℓ') {A A' Y Y' : ℝ} (hA : A = A') (hY : Y = Y') (h : A ≤ Y) (h' : A' ≤ Y') :
    lastPassage (fun i : Fin (m + 1) => B (ℓ - i.val)) ⟨(A, Y), h⟩ =
      lastPassage (fun i : Fin (m' + 1) => B (ℓ' - i.val)) ⟨(A', Y'), h'⟩ := by
  subst hm hℓ hA hY
  rfl

private theorem third_mul_neg_third {N : ℝ} (hN : 0 < N) :
    N ^ ((1 : ℝ) / 3) * N ^ (-(1 : ℝ) / 3) = 1 := by
  rw [← Real.rpow_add hN]
  norm_num

/-- DOV's readout (112) at `nqrGridPoint`. -/
theorem blppLandscapeReadout_nqrGridPoint {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 ≤ r) {p q : ℕ} (h : (p : ℝ) / N < (q : ℝ) / N) (ω : Ω) :
    blppLandscapeReadout W N (nqrGridPoint N r p q h) ω =
      (N : ℝ) ^ ((1 : ℝ) / 6) *
        (lastPassage (fun i : Fin (q - p + 1) => W (-(p : ℤ) - i.val) ω) ⟨(0, r), hr⟩ -
          Real.sqrt N * (((q : ℝ) / N - (p : ℝ) / N) + r)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : (p : ℝ) / N + 2 * (-((p : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / 3) / 2) *
      (N : ℝ) ^ (-(1 : ℝ) / 3) = 0 := by
    linear_combination (-((p : ℝ) / N)) * third_mul_neg_third hN0
  have hY : (q : ℝ) / N + 2 * ((r - (q : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / 3) / 2) *
      (N : ℝ) ^ (-(1 : ℝ) / 3) = r := by
    linear_combination (r - (q : ℝ) / N) * third_mul_neg_third hN0
  have hfl (k : ℕ) : ⌊(k : ℝ) / N * N⌋ = (k : ℤ) := by
    rw [div_mul_cancel₀ _ hN0.ne']
    exact_mod_cast Int.floor_natCast k
  have hg : BlppGuard N (nqrGridPoint N r p q h) := by
    refine ⟨by exact_mod_cast hN, ?_⟩
    change (p : ℝ) / N + 2 * (-((p : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / 3) / 2) *
      (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ (q : ℝ) / N + 2 * ((r - (q : ℝ) / N) *
        (N : ℝ) ^ ((1 : ℝ) / 3) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3)
    rw [hA, hY]
    exact hr
  rw [blppLandscapeReadout_of_guard W N _ hg]
  unfold brownianPublicContinuumReadout
  have hm : (-⌊(p : ℝ) / N * N⌋ - -⌊(q : ℝ) / N * N⌋).toNat = q - p := by
    rw [hfl, hfl]
    omega
  have hℓ : -⌊(p : ℝ) / N * N⌋ = -(p : ℤ) := by rw [hfl]
  have hL := lastPassage_rows_congr (fun j => W j ω) hm hℓ hA hY hg.2 hr
  change (N : ℝ) ^ ((1 : ℝ) / 6) * (lastPassage (fun i : Fin ((-⌊(p : ℝ) / N * N⌋ -
      -⌊(q : ℝ) / N * N⌋).toNat + 1) => W (-⌊(p : ℝ) / N * N⌋ - i.val) ω) _ -
      Real.sqrt N * (((q : ℝ) / N - (p : ℝ) / N) +
        (((q : ℝ) / N + 2 * ((r - (q : ℝ) / N) * (N : ℝ) ^ ((1 : ℝ) / 3) / 2) *
          (N : ℝ) ^ (-(1 : ℝ) / 3)) - ((p : ℝ) / N + 2 * (-((p : ℝ) / N) *
            (N : ℝ) ^ ((1 : ℝ) / 3) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3))))) = _
  rw [hA, hY, sub_zero]
  congr 2

/-- NQR's last passage value over the rows `ℓ, …, n` up to time `N r`, in terms of DOV's readout
between the rows `ℓ − 1 + l` and `n − 1 + l`:
`G[(0, ℓ) → (N r, n)] = N^{1/3} L_N + (n − ℓ) + N r`. -/
theorem rbmLastPassage_nqrRowEnv {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) {N : ℕ} (hN : 1 ≤ N) (l : ℕ)
    {r T : ℝ} (hr : 0 ≤ r) (hTr : T = N * r) (hT : 0 ≤ T) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (h : ((ℓ - 1 + l : ℕ) : ℝ) / N < ((n - 1 + l : ℕ) : ℝ) / N) (ω : Ω) :
    rbmLastPassage (fun j => nqrRowEnv W N l j ω) hT ℓ n =
      (N : ℝ) ^ ((1 : ℝ) / 3) * blppLandscapeReadout W N
        (nqrGridPoint N r (ℓ - 1 + l) (n - 1 + l) h) ω + ((n : ℝ) - ℓ) + N * r := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.mpr hN0
  set G := lastPassage (fun i : Fin (n - ℓ + 1) => W (-((ℓ - 1 + l : ℕ) : ℤ) - i.val) ω)
    ⟨(0, r), hr⟩ with hG
  have h1 : rbmLastPassage (fun j => nqrRowEnv W N l j ω) hT ℓ n = Real.sqrt N * G := by
    have ha := brownian_fixed_slab_lastPassage_affine (k := n - ℓ)
      (fun j => nqrRowEnv W N l ((ℓ : ℤ) + j) ω)
      (fun i => W (-((ℓ - 1 + l : ℕ) : ℤ) - i.val) ω) 0 N 0 r (Real.sqrt N) hN0 hs hr
      (fun _ => 0) (fun i u => by
        have hrow : -((ℓ : ℤ) + (i.val : ℤ) - 1 + l) = -((ℓ - 1 + l : ℕ) : ℤ) - i.val := by
          omega
        rw [nqrRowEnv_apply, hrow, zero_add, inv_mul_cancel_left₀ hN0.ne',
          mul_div_cancel_left₀ _ hs.ne', sub_zero])
    rw [← ha]
    unfold rbmLastPassage
    congr 1
    apply Subtype.ext
    simp only [mul_zero, add_zero, zero_add, hTr]
  have h2 : G = lastPassage (fun i : Fin ((n - 1 + l) - (ℓ - 1 + l) + 1) =>
      W (-((ℓ - 1 + l : ℕ) : ℤ) - i.val) ω) ⟨(0, r), hr⟩ :=
    lastPassage_rows_congr (fun j => W j ω) (by omega) rfl rfl rfl hr hr
  rw [h1, blppLandscapeReadout_nqrGridPoint W hN hr h ω, ← h2]
  have hp : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt N := by
    rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]
    norm_num
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hc : ((n - 1 + l : ℕ) : ℝ) / N - ((ℓ - 1 + l : ℕ) : ℝ) / N = ((n : ℝ) - ℓ) / N := by
    rw [← sub_div]
    push_cast [Nat.cast_sub hℓ, Nat.cast_sub (hℓ.trans hℓn)]
    ring
  have hd : (N : ℝ) * (((n : ℝ) - ℓ) / N) = (n : ℝ) - ℓ := by field_simp
  rw [hc, ← mul_assoc, hp]
  linear_combination (((n : ℝ) - ℓ) / N + r) * hss + hd

end KPZIdentification.Existence.Assembly

end
