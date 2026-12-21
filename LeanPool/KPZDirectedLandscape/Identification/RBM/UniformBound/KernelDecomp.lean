/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.ModeFourier
public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.PhiLimit
public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.Volterra
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer2
public import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.ModeIdent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conjugated rescaled TASEP kernel and its factors

`ubKernel` is `r` times the host's `biorthogonalKernel` at time `r²t`, read at the sites
`⌊r²t + rz⌋`. The conjugation `ubConj` combines the host's `2^x` gauge, the level weight `r^i` and
the exponential weight `e^{−c_i z}`, `c_i = n_i + 1`, of the continuum envelope.
`conjugate_ubKernel_eq` writes the result as a Volterra block plus a sum of products of the
rescaled modes `ubPsi` and `ubPhi`; here are the bound and the limit of `ubPsi`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

/-- The rescaled mode. -/
@[expose] noncomputable def ubPsi {N : ℕ} (t r : ℝ) (y : TASEP.Config N) (n j : Fin N) (x : ℤ) :
    ℝ :=
  r ^ ((n.val : ℤ) - j.val + 1) *
    ubMode (r ^ 2 * t) ((n.val : ℤ) - j.val) (x + ((n.val : ℤ) - j.val) - y.val j)

/-- The weight `c_i = n_i + 1`, where `n_i = label + 1`. -/
@[expose] noncomputable def ubWeight {N m : ℕ} (labels : Fin m → Fin N) (i : Fin m) : ℝ :=
  ((labels i).val : ℝ) + 2

/-- The rescaled TASEP kernel on the line. -/
@[expose] noncomputable def ubKernel {N m : ℕ} (t r : ℝ) (y : TASEP.Config N)
    (labels : Fin m → Fin N) (p q : Fin m × ℝ) : ℝ :=
  r * TASEP.biorthogonalKernel (r ^ 2 * t) y (labels p.1, ubSite r t p.2)
    (labels q.1, ubSite r t q.2)

/-- The conjugation. -/
@[expose] noncomputable def ubConj {N m : ℕ} (t : ℝ) {r : ℝ} (hr : 0 < r)
    (labels : Fin m → Fin N) (p : Fin m × ℝ) : ℝˣ :=
  Units.mk0 ((2 : ℝ) ^ ubSite r t p.2 * r ^ (labels p.1).val *
    Real.exp (-ubWeight labels p.1 * p.2)) (by positivity)

theorem conjugate_ubKernel_eq {N m : ℕ} (t : ℝ) {r : ℝ} (hr : 0 < r) (y : TASEP.Config N)
    (labels : Fin m → Fin N) (p q : Fin m × ℝ) :
    Fredholm.conjugate (ubConj t hr labels) (ubKernel t r y labels) p q =
      -(if labels p.1 < labels q.1 then Real.exp (-ubWeight labels p.1 * p.2) *
          ubVolt r ((labels q.1).val - (labels p.1).val) (ubSite r t p.2) (ubSite r t q.2) *
            Real.exp (ubWeight labels q.1 * q.2) else 0) +
        ∑ j : Finset.Iic (labels q.1),
          (Real.exp (-ubWeight labels p.1 * p.2) *
            ubPsi t r y (labels p.1) j.val (ubSite r t p.2)) *
          (Real.exp (ubWeight labels q.1 * q.2) *
            ubPhi t r y (labels q.1) j.val (Finset.mem_Iic.mp j.property) (ubSite r t q.2)) := by
  set x := ubSite r t p.2
  set x' := ubSite r t q.2
  set a := labels p.1
  set b := labels q.1
  set e := Real.exp (-ubWeight labels p.1 * p.2)
  set e' := Real.exp (ubWeight labels q.1 * q.2)
  have hinv : (((ubConj t hr labels q)⁻¹ : ℝˣ) : ℝ) = (2 : ℝ) ^ (-x') * (r ^ b.val)⁻¹ * e' := by
    rw [Units.val_inv_eq_inv_val]
    simp only [ubConj, Units.val_mk0, e', x', b]
    rw [mul_inv, mul_inv, ← zpow_neg, ← Real.exp_neg, neg_mul, neg_neg]
  have hd : ((ubConj t hr labels p : ℝˣ) : ℝ) = (2 : ℝ) ^ x * r ^ a.val * e := rfl
  have h2 (u v : ℤ) : (2 : ℝ) ^ (u - v) = (2 : ℝ) ^ u * (2 : ℝ) ^ (-v) := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]
  have h2' (u : ℤ) : (2 : ℝ) ^ u * (2 : ℝ) ^ (-u) = 1 := by
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  unfold Fredholm.conjugate
  rw [← Units.val_inv_eq_inv_val, hinv, hd]
  unfold ubKernel TASEP.biorthogonalKernel
  dsimp only
  rw [mul_add, mul_add, add_mul]
  congr 1
  · split_ifs with h
    · have hab : a.val < b.val := h
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_lt hab
      have h1 : b.val - a.val = m' + 1 := by omega
      rw [h1, ubVolt, Nat.add_sub_cancel, hm', h2]
      have hr' := hr.ne'
      field_simp
      ring
    · simp
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val.val ≤ b.val := Fin.le_def.mp (Finset.mem_Iic.mp j.property)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hj
    have h1 : b.val - j.val.val = l := by omega
    have hz : r ^ ((a.val : ℤ) - j.val.val + 1) = r ^ a.val * (r ^ j.val.val)⁻¹ * r := by
      rw [zpow_add₀ hr.ne', zpow_sub₀ hr.ne', zpow_one, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [psiMode_eq_ubMode, ubPsi, ubPhi, h1, hz, h2, hl, pow_add, mul_inv]
    linear_combination (r ^ a.val * e * r * ((2 : ℝ) ^ y.val j.val *
      ubMode (r ^ 2 * t) ((a.val : ℤ) - j.val.val) (x + ((a.val : ℤ) - j.val.val) - y.val j.val)) *
      TASEP.phiMode (r ^ 2 * t) y b j.val (Finset.mem_Iic.mp j.property) x' *
        ((2 : ℝ) ^ (-x') * ((r ^ j.val.val)⁻¹ * (r ^ l)⁻¹) * e')) * h2' x

/-- **Uniform bound for the weighted modes**: a constant, on the whole line. -/
theorem ubPsi_bound {N : ℕ} (X0 : ℕ → ℝ) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) {r : ℕ → ℝ}
    (hr1 : ∀ κ, 1 ≤ r κ) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (n j : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ κ in atTop, ∀ z : ℝ,
      |Real.exp (-c * z) * ubPsi t (r κ) (y κ) n j (ubSite (r κ) t z)| ≤ C := by
  set k : ℤ := (n.val : ℤ) - j.val
  obtain ⟨C, hC, h⟩ := ubMode_bound ht hc k
  refine ⟨C * Real.exp (c * (|(k : ℝ)| + (1 - X0 (j + 1)))), by positivity, ?_⟩
  filter_upwards [(hy j).eventually_const_le (sub_one_lt (X0 (j + 1)))] with κ hκ z
  have hr0 : 0 < r κ := by linarith [hr1 κ]
  have hu : (((ubSite (r κ) t z + k - (y κ).val j : ℤ) : ℝ) - r κ ^ 2 * t) / r κ ≤
      z + (|(k : ℝ)| + (1 - X0 (j + 1))) := by
    have h1 := ubSite_le hr0 t z
    have h2 : (k : ℝ) / r κ ≤ |(k : ℝ)| :=
      ((le_abs_self _).trans (le_of_eq (abs_div _ _))).trans (by
        rw [abs_of_pos hr0]; exact div_le_self (abs_nonneg _) (hr1 κ))
    have h3 : (((ubSite (r κ) t z + k - (y κ).val j : ℤ) : ℝ) - r κ ^ 2 * t) / r κ =
        ((ubSite (r κ) t z : ℝ) - r κ ^ 2 * t) / r κ + k / r κ - ((y κ).val j : ℝ) / r κ := by
      push_cast
      ring
    linarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ubPsi]
  calc _ ≤ Real.exp (-c * z) *
        (C * Real.exp (c * (z + (|(k : ℝ)| + (1 - X0 (j + 1)))))) := by
        refine mul_le_mul_of_nonneg_left ((h (r κ) (hr1 κ) _).trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hu hc.le)) hC
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- **Limit of the modes**: NQR's `Ψ^{n+1}_{n−j}`. -/
theorem tendsto_ubPsi {N : ℕ} (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (n j : Fin N) (z : ℝ) :
    Tendsto (fun κ => ubPsi t (r κ) (y κ) n j (ubSite (r κ) t z)) atTop
      (𝓝 (rbmPsiInt X0 t (n.val + 1) (((n.val + 1 : ℕ) : ℤ) - (j.val + 1 : ℕ)) z)) := by
  set k : ℤ := (n.val : ℤ) - j.val
  have hk : ((n.val + 1 : ℕ) : ℤ) - (j.val + 1 : ℕ) = k := by simp only [k]; push_cast; ring
  have hd : Tendsto (fun κ => (((ubSite (r κ) t z + k - (y κ).val j : ℤ) : ℝ) - r κ ^ 2 * t) / r κ)
      atTop (𝓝 (z - X0 (j + 1))) := by
    have h0 := ((tendsto_ubSite hr t z).add (hr.const_div_atTop (k : ℝ))).sub (hy j)
    rw [add_zero] at h0
    refine h0.congr fun κ => ?_
    push_cast
    ring
  have h := tendsto_ubMode ht zero_lt_one k hr hd
  have hid := ubLimitMode_eq_rbmPsiInt ht zero_lt_one X0 (n.val + 1) (j.val + 1) z
  rw [hk] at hid ⊢
  rw [hid] at h
  have hre := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  exact hre

end KPZIdentification.RBM.UniformBound

end
