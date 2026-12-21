/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.LifeCycle
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# The inverse lower bound `h_z`, the threshold `Mbar(z)`, and the constant `L(z)`

For one type, with `G = R^T`, `Y`, `K`, `θ` as in `BBL.LifeCycle`:

* `h a` is the unique solution of `h + K h^θ = G a + Y` (equation (4)). We define it as
  `φ⁻¹(G a + Y)` for the strictly increasing homeomorphism `φ(b) = b + K max(b,0)^θ` of `ℝ`,
  so `h` is continuous and monotone.
* `Mbar = sup {a > 0 : (G - 1) a + Y ≤ K a^θ}` (equation (5)), with `sup ∅ = 0`.
* `Lc = (1 - θ) K (θ K / (G - 1))^{θ/(1-θ)}` (equation (6)).

## Main results

* `le_bequest`: `g(a) ≥ h(a)` for `a > 0`.
* `lt_h_of_Mbar_lt`: `h(a) > a` for `a > Mbar`.
* `lt_h_of_Lc_lt_Y`: if `Y > L` then `h(a) > a` for every `a ≥ 0` (proof of Theorem 1).
  The paper minimizes a convex function; here we use the weighted AM–GM inequality
  (`young_bound`).
* `tendsto_iterate_atTop`: if `f` is continuous and `f x > x` for `x ≥ x₀`, then `f^[n] x₀`
  increases strictly to infinity.
-/

@[expose] public section

open Real Filter Topology Finset

namespace BBL

/-- Weighted AM–GM in the form used for (6): `K a^θ ≤ c a + (1-θ) K (θK/c)^{θ/(1-θ)}`. -/
noncomputable def youngConst (K c θ : ℝ) : ℝ := (1 - θ) * K * (θ * K / c) ^ (θ / (1 - θ))

lemma youngConst_nonneg {K c θ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 ≤ youngConst K c θ := by
  unfold youngConst
  have : 0 ≤ 1 - θ := by linarith
  positivity

lemma young_bound {K c θ a : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 ≤ a) : K * a ^ θ ≤ c * a + youngConst K c θ := by
  rcases hK.eq_or_lt with rfl | hK
  · rw [zero_mul]
    exact add_nonneg (mul_nonneg hc.le ha) (youngConst_nonneg le_rfl hc hθ0 hθ1)
  have hθ' : 0 < 1 - θ := by linarith
  set x := θ * K / c with hx_def
  have hx : 0 < x := by positivity
  set m := x ^ (1 / (1 - θ)) with hm_def
  have hm : 0 < m := rpow_pos_of_pos hx _
  have hmθ : m ^ θ = x ^ (θ / (1 - θ)) := by
    rw [hm_def, ← rpow_mul hx.le]; congr 1; field_simp
  have hm1 : m ^ θ / m = c / (θ * K) := by
    rw [← rpow_sub_one hm.ne', hm_def, ← rpow_mul hx.le,
      show 1 / (1 - θ) * (θ - 1) = -1 by field_simp; ring, rpow_neg_one, hx_def, inv_div]
  have amgm := geom_mean_le_arith_mean2_weighted hθ0.le hθ'.le (div_nonneg ha hm.le)
    zero_le_one (by ring : θ + (1 - θ) = 1)
  rw [one_rpow, mul_one, div_rpow ha hm.le] at amgm
  have hKm : 0 ≤ K * m ^ θ := by positivity
  calc K * a ^ θ = K * m ^ θ * (a ^ θ / m ^ θ) := by
        field_simp
    _ ≤ K * m ^ θ * (θ * (a / m) + (1 - θ) * 1) := mul_le_mul_of_nonneg_left amgm hKm
    _ = θ * K * (m ^ θ / m) * a + (1 - θ) * K * m ^ θ := by ring
    _ = c * a + youngConst K c θ := by
        rw [hm1, hmθ, youngConst, hx_def]; field_simp

/-- If `f` is continuous and `f x > x` for all `x ≥ x₀`, then `f^[n] x₀` increases strictly to
infinity. -/
lemma tendsto_iterate_atTop {f : ℝ → ℝ} (hf : Continuous f) {x₀ : ℝ}
    (h : ∀ x, x₀ ≤ x → x < f x) :
    StrictMono (fun n => f^[n] x₀) ∧ Tendsto (fun n => f^[n] x₀) atTop atTop := by
  have hge : ∀ n, x₀ ≤ f^[n] x₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact le_trans ih (h _ ih).le
  have hsucc : ∀ n, f^[n] x₀ < f^[n + 1] x₀ := fun n => by
    rw [Function.iterate_succ_apply']; exact h _ (hge n)
  have hmono : StrictMono (fun n => f^[n] x₀) := strictMono_nat_of_lt_succ hsucc
  refine ⟨hmono, ?_⟩
  by_contra hcon
  have hbdd : BddAbove (Set.range fun n => f^[n] x₀) := by
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    exact hcon (tendsto_atTop_atTop_of_monotone hmono.monotone fun b => by
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hnb b; exact ⟨n, hn.le⟩)
  have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
  set ℓ := ⨆ n, f^[n] x₀
  have h1 : Tendsto (fun n => f^[n + 1] x₀) atTop (𝓝 ℓ) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => f^[n + 1] x₀) atTop (𝓝 (f ℓ)) := by
    simp_rw [Function.iterate_succ_apply']
    exact (hf.tendsto ℓ).comp hlim
  have heq := tendsto_nhds_unique h2 h1
  have hℓ : x₀ ≤ ℓ := le_ciSup_of_le hbdd 0 (hge 0)
  exact absurd heq (h ℓ hℓ).ne'

namespace LifeCycle

variable {P : LifeCycle}

/-- `φ(b) = b + K max(b, 0)^θ`. -/
noncomputable def phi (P : LifeCycle) (b : ℝ) : ℝ := b + P.K * max b 0 ^ P.θ

/-- The constant `L(z)` of (6). -/
noncomputable def Lc (P : LifeCycle) : ℝ := youngConst P.K (P.G - 1) P.θ

namespace Assumptions

variable (hP : P.Assumptions)
include hP

lemma phi_strictMono : StrictMono P.phi := by
  intro x y hxy
  have : P.K * max x 0 ^ P.θ ≤ P.K * max y 0 ^ P.θ :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hxy.le)
      hP.θ_pos.le) hP.K_pos.le
  simp only [phi]; linarith

lemma phi_continuous : Continuous P.phi :=
  continuous_id.add (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr hP.θ_pos.le))

lemma phi_surjective : Function.Surjective P.phi := by
  refine hP.phi_continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun b => ?_) tendsto_id
    have : 0 ≤ P.K * max b 0 ^ P.θ :=
      mul_nonneg hP.K_pos.le (rpow_nonneg (le_max_right _ _) _)
    simp only [phi, id]; linarith
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with b hb
    simp [phi, max_eq_right hb, zero_rpow hP.θ_pos.ne']

/-- `φ` as an order isomorphism of `ℝ`. -/
noncomputable def phiIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective P.phi hP.phi_strictMono hP.phi_surjective

/-- The function `h_z` of (4): the solution of `h + K h^θ = G a + Y`. -/
noncomputable def h (a : ℝ) : ℝ := hP.phiIso.symm (P.G * a + P.Y)

lemma phiIso_apply (b : ℝ) : hP.phiIso b = P.phi b := rfl

lemma h_continuous : Continuous hP.h :=
  hP.phiIso.symm.continuous.comp (continuous_const.mul continuous_id |>.add continuous_const)

lemma h_monotone : Monotone hP.h := fun a b hab =>
  hP.phiIso.symm.monotone (by have := hP.G_pos; nlinarith)

lemma h_pos {a : ℝ} (ha : 0 ≤ a) : 0 < hP.h a := by
  rw [h, ← hP.phiIso.symm_apply_apply 0, hP.phiIso.symm.lt_iff_lt, phiIso_apply]
  have := hP.G_pos; have := hP.Y_pos
  simp [phi, zero_rpow hP.θ_pos.ne']; nlinarith

/-- `h` solves (4). -/
lemma h_spec {a : ℝ} (ha : 0 ≤ a) : hP.h a + P.K * hP.h a ^ P.θ = P.G * a + P.Y := by
  have hpos := hP.h_pos ha
  have := hP.phiIso.apply_symm_apply (P.G * a + P.Y)
  rw [phiIso_apply, phi] at this
  rw [h] at hpos ⊢
  rwa [max_eq_left hpos.le] at this

/-- If `b ≥ 0` satisfies the lower bound in (3), then `b ≥ h(a)`. -/
lemma h_le_of_bound {a b : ℝ} (hb : 0 ≤ b) (hlow : P.G * a + P.Y - P.K * b ^ P.θ ≤ b) :
    hP.h a ≤ b := by
  rw [h, OrderIso.symm_apply_le, phiIso_apply, phi, max_eq_left hb]
  linarith

/-- `g(a) ≥ h(a)` for a bequest function `g`. -/
theorem le_bequest {g : ℝ → ℝ} (hg : P.IsBequestFunction g) {a : ℝ} (ha : 0 < a) :
    hP.h a ≤ g a := by
  obtain ⟨hpos, hlow, -⟩ := bequest_bounds' hP hg ha
  exact hP.h_le_of_bound hpos.le hlow

/-- `h(a) > a` iff `(G - 1) a + Y - K a^θ > 0`, for `a ≥ 0`. -/
lemma lt_h_iff {a : ℝ} (ha : 0 ≤ a) : a < hP.h a ↔ P.K * a ^ P.θ < (P.G - 1) * a + P.Y := by
  rw [h, OrderIso.lt_symm_apply, phiIso_apply, phi, max_eq_left ha]
  constructor <;> intro h <;> linarith


/-- `K a^θ ≤ (G - 1) a + L` for `a ≥ 0`: the minimum of `(G-1)a + Y - K a^θ` is at least
`Y - L`. -/
lemma K_rpow_le {a : ℝ} (ha : 0 ≤ a) : P.K * a ^ P.θ ≤ (P.G - 1) * a + P.Lc :=
  young_bound hP.K_pos.le (by linarith [hP.one_lt_G]) hP.θ_pos hP.θ_lt_one ha

/-- Proof of Theorem 1, first step: if `Y > L`, then `h(a) > a` for every `a ≥ 0`. -/
theorem lt_h_of_Lc_lt_Y (hL : P.Lc < P.Y) {a : ℝ} (ha : 0 ≤ a) : a < hP.h a := by
  rw [hP.lt_h_iff ha]
  linarith [hP.K_rpow_le ha]

end Assumptions

/-- The set in (5). -/
def lowSet (P : LifeCycle) : Set ℝ := {a | 0 < a ∧ (P.G - 1) * a + P.Y ≤ P.K * a ^ P.θ}

/-- The threshold `Mbar(z)` of (5). -/
noncomputable def Mbar (P : LifeCycle) : ℝ := sSup P.lowSet

lemma Mbar_nonneg (P : LifeCycle) : 0 ≤ P.Mbar := Real.sSup_nonneg fun _ ha => ha.1.le

namespace Assumptions

variable (hP : P.Assumptions)
include hP

lemma lowSet_bddAbove : BddAbove P.lowSet := by
  have hc : 0 < (P.G - 1) / 2 := by linarith [hP.one_lt_G]
  refine ⟨2 * youngConst P.K ((P.G - 1) / 2) P.θ / (P.G - 1), fun a ⟨ha, hle⟩ => ?_⟩
  have hy := young_bound hP.K_pos.le hc hP.θ_pos hP.θ_lt_one ha.le
  have hG : 0 < P.G - 1 := by linarith [hP.one_lt_G]
  rw [le_div_iff₀ hG]
  nlinarith [hP.Y_pos]

/-- `h(a) > a` for `a > Mbar(z)`. -/
theorem lt_h_of_Mbar_lt {a : ℝ} (ha : P.Mbar < a) : a < hP.h a := by
  have ha0 : 0 < a := lt_of_le_of_lt P.Mbar_nonneg ha
  rw [hP.lt_h_iff ha0.le]
  by_contra hcon
  exact absurd (le_csSup hP.lowSet_bddAbove ⟨ha0, not_lt.mp hcon⟩) (not_le.mpr ha)

end Assumptions

end LifeCycle

end BBL
