/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.NearOptimal
import Mathlib.Tactic.Linarith

/-! # Costs of near-minimizing strip curves and their subarcs -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open IsotropicVariance.Paper.Proofs.Classical
open scoped ENNReal

namespace FPPFluctuations.Shift

open Strip

/-- The nonnegative integrand of the strip metric. -/
@[expose] noncomputable def transportDensity (M n : ℝ) (σ : Pt 1 → ℝ) (x : Pt 1) : ℝ≥0∞ :=
  ENNReal.ofReal ((e1Slab (m := 1) 0 n).density M σ x)

variable {m M n : ℝ} {σ : Pt 1 → ℝ}

theorem transport_density_measurable (hσ : Measurable σ) :
    Measurable (transportDensity M n σ) := by
  apply Measurable.ennreal_ofReal
  unfold Slab.density
  exact Measurable.ite (measurableSet_le (continuous_infDist_pt _).measurable measurable_const)
    measurable_const hσ

private theorem transport_density_real_le (hσ : DensityBounds m M σ) (x : Pt 1) :
    (e1Slab (m := 1) 0 n).density M σ x ≤ M := by
  unfold Slab.density
  split_ifs
  · exact le_rfl
  · exact hσ.upper x

theorem transport_density_le (hσ : DensityBounds m M σ) (x : Pt 1) :
    transportDensity M n σ x ≤ ENNReal.ofReal M := by
  exact ENNReal.ofReal_le_ofReal (transport_density_real_le hσ x)

private theorem transport_le_density (hσ : DensityBounds m M σ) (x : Pt 1) :
    ENNReal.ofReal m ≤ transportDensity M n σ x := by
  unfold transportDensity Slab.density
  split_ifs
  · exact ENNReal.ofReal_le_ofReal ((hσ.lower x).trans (hσ.upper x))
  · exact ENNReal.ofReal_le_ofReal (hσ.lower x)

theorem transport_cost_finite (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1)) :
    γ.cost (transportDensity M n σ) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top γ.length_ne_top)
    (γ.cost_le_mul_length (transport_density_le hσ))

theorem transport_dist_le_cost (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n) :
    stripDist M σ n (γ.toFun 0) (γ.toFun 1) ≤ (γ.cost (transportDensity M n σ)).toReal := by
  simp_rw [strip_eq_set] at hS
  exact ENNReal.toReal_mono (transport_cost_finite hσ γ) (restrictedInf_le_cost γ rfl rfl hS)

theorem transport_terminal_mem_strip {y : Pt 1} (hn : 0 ≤ n) (hy : y ∈ terminal n) :
    y ∈ strip n := by
  change Pt.lon y = n at hy
  exact ⟨hy ▸ hn, hy.le⟩

private theorem transport_terminal_bddBelow (hσ : DensityBounds m M σ) {x : Pt 1}
    (hx : x ∈ strip n) :
    BddBelow (range fun y : terminal n => stripDist M σ n x y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (mul_nonneg hσ.pos.le dist_nonneg).trans
    (mul_dist_le_stripDist hσ hx (transport_terminal_mem_strip (hx.1.trans hx.2) y.property))

theorem transport_terminal_le_dist (hσ : DensityBounds m M σ) {x y : Pt 1}
    (hx : x ∈ strip n) (hy : y ∈ terminal n) :
    toTerminal M σ n x ≤ stripDist M σ n x y :=
  ciInf_le (transport_terminal_bddBelow hσ hx) ⟨y, hy⟩

/-- The infimum to the terminal line has arbitrarily accurate competitors. -/
theorem transport_exists_terminal_curve (hσ : DensityBounds m M σ) {x : Pt 1}
    (hx : x ∈ strip n) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : RectifiableCurve (Pt 1), γ.toFun 0 = x ∧ γ.toFun 1 ∈ terminal n ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n) ∧
      (γ.cost (transportDensity M n σ)).toReal ≤ toTerminal M σ n x + ε := by
  let : Nonempty (terminal n) := ⟨⟨pt n 0, rfl⟩⟩
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt
    (show toTerminal M σ n x < toTerminal M σ n x + ε by linarith only [hε])
  have hyS := transport_terminal_mem_strip (hx.1.trans hx.2) y.property
  let sl := e1Slab (m := 1) 0 n
  let T := restrictedInf (sl.density M σ) sl.set x y
  have hT : T ≠ ⊤ := restrictedInf_ne_top (transport_density_real_le hσ)
    (Infra.Slab.convex_slab_set sl) ((strip_eq_set n) ▸ hx) ((strip_eq_set n) ▸ hyS)
  have hε' : 0 ≤ toTerminal M σ n x + ε :=
    ENNReal.toReal_nonneg.trans hy.le
  have hGap : T < ENNReal.ofReal (toTerminal M σ n x + ε) := by
    calc
      T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hT).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hy
  change (⨅ γ : RectifiableCurve (Pt 1), ⨅ (_ : γ.toFun 0 = x),
    ⨅ (_ : γ.toFun 1 = y), ⨅ (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ sl.set),
      γ.cost (transportDensity M n σ)) < _ at hGap
  simp only [iInf_lt_iff] at hGap
  obtain ⟨γ, h0, h1, hS, hγ⟩ := hGap
  refine ⟨γ, h0, h1 ▸ y.property, fun t ht => (strip_eq_set n).symm ▸ hS t ht, ?_⟩
  simpa only [ENNReal.toReal_ofReal hε'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.le

private theorem transport_subcurve_mem {γ : RectifiableCurve (Pt 1)}
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, (γ.subcurve a b ha hab hb).toFun t ∈ strip n :=
  fun _ ht => hS _ (Icc_subset_Icc ha hb (Infra.Curves.subParam_mapsTo hab ht))

theorem transport_dist_le_subcurve_cost (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    stripDist M σ n (γ.toFun a) (γ.toFun b) ≤
      ((γ.subcurve a b ha hab hb).cost (transportDensity M n σ)).toReal := by
  simpa only [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end] using
    transport_dist_le_cost hσ _ (transport_subcurve_mem hS ha hab hb)

theorem transport_cost_split (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1))
    {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ 1) :
    ((γ.subcurve a t ha hat (htb.trans hb)).cost (transportDensity M n σ)).toReal +
      ((γ.subcurve t b (ha.trans hat) htb hb).cost (transportDensity M n σ)).toReal =
      ((γ.subcurve a b ha (hat.trans htb) hb).cost (transportDensity M n σ)).toReal := by
  rw [← ENNReal.toReal_add (transport_cost_finite hσ _) (transport_cost_finite hσ _),
    γ.cost_subcurve_add (transport_density_measurable hσ.measurable)]

/-- A near-minimizing path spends a uniformly bounded length between visits to points a bounded
distance apart. -/
theorem transport_subcurve_length_le (hσ : DensityBounds m M σ) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip n)
    {ε L : ℝ} (hNear : (γ.cost (transportDensity M n σ)).toReal ≤
      stripDist M σ n (γ.toFun 0) (γ.toFun 1) + ε)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hL : dist (γ.toFun a) (γ.toFun b) ≤ L) :
    m * (γ.subcurve a b ha hab hb).length.toReal ≤ M * L + ε := by
  have hSplit₁ := transport_cost_split (n := n) hσ γ le_rfl ha hab hb
  have hSplit₂ := transport_cost_split (n := n) hσ γ le_rfl (ha.trans hab) hb le_rfl
  rw [cost_full_subcurve] at hSplit₂
  have hLeft := transport_dist_le_subcurve_cost hσ γ hS le_rfl ha (hab.trans hb)
  have hRight := transport_dist_le_subcurve_cost hσ γ hS (ha.trans hab) hb le_rfl
  have h₀ := hS 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := hS 1 ⟨zero_le_one, le_rfl⟩
  have h_a := hS a ⟨ha, hab.trans hb⟩
  have h_b := hS b ⟨ha.trans hab, hb⟩
  have hTriangle₁ := stripDist_triangle hσ h₀ h_a h₁
  have hTriangle₂ := stripDist_triangle hσ h_a h_b h₁
  have hUpper := (stripDist_le_mul_dist hσ h_a h_b).trans
    (mul_le_mul_of_nonneg_left hL hσ.upper_pos.le)
  have hLower := ENNReal.toReal_mono (transport_cost_finite (n := n) hσ (γ.subcurve a b ha hab hb))
    ((γ.subcurve a b ha hab hb).mul_length_le_cost (transport_le_density hσ))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.pos.le] at hLower
  linarith only [hSplit₁, hSplit₂, hLeft, hRight, hTriangle₁, hTriangle₂, hUpper, hLower, hNear]

end FPPFluctuations.Shift
