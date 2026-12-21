/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PosteriorCapacity
public import LeanPool.ConservedThermalRegister.C200FundedPhysical

/-! # An explicit O(log(1/(C-R))) report count for the very same funded native physical code -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Filter Finset Polynomial
open scoped NNReal ENNReal Topology
noncomputable section
/-- The number of *additional* reports beyond the first; the physical report vector has
length k+1. The β=0 convention yields k=0 and the code takes one report. -/
def logExtra (C r : ℝ) : ℕ :=
  ⌊Real.log (1 / (C - r)) / (-Real.log (Real.sqrt (1 - C ^ 2)))⌋₊
private theorem enough {C r : ℝ} (rp : 0 < r) (rc : r < C) :
    Real.sqrt (1 - C ^ 2) ^ (logExtra C r + 1) < C - r :=
  by
  let b := Real.sqrt (1 - C ^ 2)
  have cp := rp.trans rc; have ep := sub_pos.mpr rc
  have bn : 0 ≤ b := Real.sqrt_nonneg _
  by_cases bz : b = 0
  · change b ^ (_ + 1) < _; rw [bz, zero_pow (by omega)]; exact ep
  have bp := bn.lt_of_ne (Ne.symm bz)
  have b1 : b < 1 := by
    by_cases h : 0 ≤ 1 - C ^ 2
    · have s := Real.sq_sqrt h; change Real.sqrt (1 - C ^ 2) < 1
      nlinarith only [s, sq_pos_of_pos cp, Real.sqrt_nonneg (1 - C ^ 2)]
    · change Real.sqrt (1 - C ^ 2) < 1; simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  have sign := neg_pos.mpr (Real.log_neg bp b1)
  have k : Real.log (1 / (C - r)) / (-Real.log b) < ((logExtra C r : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [div_lt_iff₀ sign, Real.log_div one_ne_zero ep.ne', Real.log_one, zero_sub] at k
  apply (Real.log_lt_log_iff (pow_pos bp _) ep).mp
  rw [Real.log_pow]; push_cast; linarith only [k]
/-- Native coding theorem at *each specified* positive report count whose exponential
capacity gap lies inside the target's slack; this avoids any nonconstructive choice of K. -/
theorem funded_fixed_reports {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) (k : ℕ) {r : ℝ} (rp : 0 < r)
    (margin :
      Real.sqrt (1 - (integerCapacity (thermalSite u T)) ^ 2) ^ (k + 1) <
        integerCapacity (thermalSite u T) - r) :
    ∃ A : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              FundedPhysicalAt U Temp tp k r c ri ro M prec num den A 1 D :=
  by
  let name := Parameter.Dyadic.box U.fn Temp.fn
  let names := fun _ : Fin (k + 2) => name
  have valid := Parameter.Dyadic.valid U.correct Temp.correct
  obtain ⟨A, fit⟩ := Parameter.Dyadic.box_height U.correct Temp.correct
  obtain ⟨hj, hs, joint, side, _, go⟩ :=
    cold_native_threshold (R := k + 2) (k := k) (fun _ => u) (fun _ => T) (fun _ => tp) names
      (fun _ => valid) 0 Fin.succ
  let w := thermalSite u T
  have lim :
    Tendsto (fun d => siteRate (chargeMass w d) (k + 1)) atTop
      (𝓝 (1 - (hj - hs) / Real.log 2)) :=
    by
    apply
      Tendsto.congr' (f₁ := fun d =>
        1 -
          ((shannon
                  (directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T)
                    (shared 0 Fin.succ)) /
                d) -
              (shannon
                  (directLaw (k + 2) k d (fun _ => u) (fun _ => T) (sideProfile Fin.succ)) /
                d)) /
            Real.log 2)
        ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with d hd;
      exact (original_site_rate hd k u tp).symm
    · exact tendsto_const_nhds.sub ((joint.sub side).div_const _)
  have gap := capacity_deficit_beta w (thermalSite_norm u tp) (k + 1) lim
  have avail : r < 1 - (hj - hs) / Real.log 2 := by
    change _ < integerCapacity w - r at margin; linarith only [gap, margin]
  obtain ⟨ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, work⟩ := go r rp avail
  have actual :=
    work.mono (fun D h => literal_cold_transfer name u tp k r ri ro c M prec num den D h)
  have cache := cached_at_same_count name u tp valid ip op iu mp pp actual
  have wire := wired_at_same_count name u tp valid ip op iu ou mp pp cache
  refine ⟨A, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, ?_⟩
  filter_upwards [wire, wiredPost_ready name u tp valid k ip iu mp pp num den,
    memo_eventual names (fun _ => u) (fun _ => T) (fun _ => tp) (fun _ => valid) mp pp] with D
    io post hot
  let p := 2 * (prec * geom M D)
  have bound : p ≤ (2 * prec) * (((D + 1).log2 + 1) * M) := by
    dsimp [p, geom, bitWindow]
    rw [Nat.mul_assoc]
  obtain ⟨v, sz, fee⟩ :=
    Parameter.original_parameter_row (d := D) (A := A) (E := 1) (fit p) (hot 0).1 (hot 0).2
      bound le_rfl
  have param : ParameterReady name k M prec A 1 D := ⟨v, sz, Nat.mul_le_mul_left _ fee⟩
  exact
    funded_of_routed U Temp tp
      (routedAt_of_source
        (source_of_mapped tp fit (mappedAt_of_same ip iu io post param) hot))
      hot
/-- Explicit frozen logarithmic attainment on the actual same funded physical code:
K=1+floor(log(1/(C−R))/(-log β)). The strict inequality is deliberate. The code still
uniformly serves every original stationary hold and allowed nonzero contact rate. -/
theorem funded_log_reports {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (rc : r < integerCapacity (thermalSite u T)) :
    let k := logExtra (integerCapacity (thermalSite u T)) r
    ∃ A : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              FundedPhysicalAt U Temp tp k r c ri ro M prec num den A 1 D :=
  funded_fixed_reports U Temp tp _ rp (enough rp rc)
end
end C200.Physical.Patch.Array
