/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore.Huber
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Terminal pinning, attainment and uniform localization for the strip in power.tex. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- The adjusted cost with an absolute terminal penalty centered at the prescribed height. -/
@[expose] noncomputable def powPinCost (μ : PtNorm 1) (n : ℕ) (t p lam : ℝ)
    (k a : ℤ) (ω : Config 1) : EReal :=
  termCost n ω (fun y => -(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) +
    lam * |(y : ℝ) - a|) (vtx 0 k)

/-- The reversed-strip infimum with a linear cost in the source height. -/
@[expose] noncomputable def powLinearCost (n : ℕ) (q : ℝ) (y : ℤ) (ω : Config 1) : EReal :=
  ⨅ k : ℤ, (stripTime 0 n ω (vtx 0 k) (vtx n y) : EReal) + (q * ((k : ℝ) - y) : ℝ)

/-- A strip walk whose price with the terminal penalty is within the given allowance. -/
@[expose] def PowNearTerminal (n : ℕ) (ω : Config 1) (f : ℤ → ℝ)
    (k y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)) (h : ℝ) : Prop :=
  IsStripWalk 0 n γ ∧
    ((walkCost ω γ : ℝ) + f y : ℝ) ≤ termCost n ω f (vtx 0 k) + (h : EReal)

private theorem pow_start_inStrip {n : ℕ} (k : ℤ) : InStrip 0 n (vtx 0 k) :=
  ⟨le_rfl, Int.natCast_nonneg n⟩

private theorem pow_end_inStrip {n : ℕ} (y : ℤ) : InStrip 0 n (vtx n y) :=
  ⟨Int.natCast_nonneg n, le_rfl⟩

private theorem pow_strip_finite {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (k y : ℤ) :
    stripTime 0 n ω (vtx 0 k) (vtx n y) < ⊤ :=
  stripTime_lt_top (by exact_mod_cast hn) ω (pow_start_inStrip k) (pow_end_inStrip y)

private theorem pow_measurable_termCost (n : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    Measurable (fun ω => termCost n ω f (vtx 0 k)) := by
  unfold termCost
  exact Measurable.iInf fun y =>
    (measurable_stripTime 0 n (vtx 0 k) (vtx n y)).coe_ereal_ennreal.add_const _

private theorem pow_exists_terminal_min {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (f : ℤ → ℝ) (k : ℤ) {ε S : ℝ} (hε : 0 < ε)
    (hlo : ∀ y : ℤ, f k + ε * |(y : ℝ) - k| - S ≤
      (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y)
    (hhi : (stripTime 0 n ω (vtx 0 k) (vtx n k)).toReal ≤ S) :
    ∃ y : ℤ, termCost n ω f (vtx 0 k) =
      ((stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y : ℝ) := by
  classical
  let cost := fun y : ℤ => (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y
  let R : ℤ := ⌈2 * S / ε⌉
  let I := Finset.Icc (k - R) (k + R)
  have hmem {y : ℤ} (hy : cost y ≤ cost k) : y ∈ I := by
    have habs : |(y : ℝ) - k| ≤ (R : ℝ) := by
      refine ((le_div_iff₀ hε).2 ?_).trans (Int.le_ceil _)
      change (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y ≤
        (stripTime 0 n ω (vtx 0 k) (vtx n k)).toReal + f k at hy
      linarith only [hlo y, hhi, hy]
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    have h₁ : (k : ℝ) - R ≤ y := by linarith only [hl]
    have h₂ : (y : ℝ) ≤ k + R := by linarith only [hu]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hk : k ∈ I := hmem le_rfl
  obtain ⟨y, _, hy⟩ := I.exists_min_image cost ⟨k, hk⟩
  have hmin (z : ℤ) : cost y ≤ cost z := by
    by_cases hz : cost z ≤ cost k
    · exact hy z (hmem hz)
    · exact (hy k hk).trans (le_of_not_ge hz)
  have he (z : ℤ) :
      (stripTime 0 n ω (vtx 0 k) (vtx n z) : EReal) + (f z : EReal) = (cost z : EReal) := by
    rw [EReal.coe_add, EReal.coe_ennreal_toReal (pow_strip_finite hn ω k z).ne]
  refine ⟨y, ?_⟩
  unfold termCost
  simp_rw [he]
  exact le_antisymm (iInf_le _ y) (le_iInf fun z => EReal.coe_le_coe_iff.mpr (hmin z))

private theorem pow_mem_support_inStrip {n : ℕ} {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (hx : InStrip 0 n x) (hγ : IsStripWalk 0 n γ)
    {z : Vertex 1} (hz : z ∈ γ.support) : InStrip 0 n z := by
  induction γ with
  | nil => simpa only [Walk.support_nil, List.mem_singleton.mp hz] using hx
  | @cons a b c hab tail ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · have hfirst := hγ ⟨(a, b), hab⟩ (by simp)
      have hb : InStrip 0 n b := hfirst.1 b (by simp [Dart.edge])
      exact ih hb (fun d hd => hγ d (by simp [hd])) hz

private theorem pow_prefix_cost {x y z : Vertex 1} (ω : Config 1)
    (γ : (latticeGraph 1).Walk x y) (hz : z ∈ γ.support) :
    (passageTime ω x z : ℝ) ≤ walkCost ω γ := by
  classical
  have he : walkCost ω (γ.takeUntil z hz) + walkCost ω (γ.dropUntil z hz) = walkCost ω γ := by
    rw [← walkCost_append, γ.take_spec hz]
  have hle := (CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (γ.takeUntil z hz)).trans
    (he ▸ le_add_of_nonneg_right (show 0 ≤ walkCost ω (γ.dropUntil z hz) from bot_le))
  exact_mod_cast hle

private theorem pow_vtx_coordinates (x : Vertex 1) (k : ℤ) :
    x = vtx x.1 (k + (x.2 0 - k)) := by
  apply Prod.ext
  · rfl
  · funext j
    rw [Subsingleton.elim j 0]
    change x.2 0 = k + (x.2 0 - k)
    omega

private theorem pow_terminal_bounds {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (f : ℤ → ℝ) (k : ℤ) {M ε Q u : ℝ} (hε : 0 < ε) (hQ : 0 < Q) (hu : 0 ≤ u)
    (hLip : ∀ y : ℤ, |f y - f k| ≤ (M - 2 * ε) * |(y : ℝ) - k|)
    (hlo : ∀ x : Vertex 1, InStrip 0 n x →
      (M - ε) * |(x.2 0 : ℝ) - k| - Q * (n + u) ≤ (passageTime ω (vtx 0 k) x : ℝ))
    (hhi : (stripTime 0 n ω (vtx 0 k) (vtx n k)).toReal ≤ Q * (n + u)) :
    (∃ y : ℤ, termCost n ω f (vtx 0 k) =
      ((stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y : ℝ)) ∧
    |(termCost n ω f (vtx 0 k)).toReal - f k| ≤ Q * (n + u) ∧
    ∀ (y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)) (h : ℝ), 0 ≤ h →
      PowNearTerminal n ω f k y γ h → ∀ x ∈ γ.support,
        ‖point x - point (vtx 0 k)‖ ≤
          (1 + (2 * Q + 1 + M * ((2 * Q + 1) / ε)) / ε) * (n + h + u) := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlo' (y : ℤ) : f k + ε * |(y : ℝ) - k| - Q * (n + u) ≤
      (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y := by
    have hfree := ENNReal.toReal_mono (pow_strip_finite hn ω k y).ne
      (passageTime_le_stripTime 0 n ω (vtx 0 k) (vtx n y))
    rw [ENNReal.coe_toReal] at hfree
    have ht := hlo (vtx n y) (pow_end_inStrip y)
    change (M - ε) * |(y : ℝ) - k| - Q * (n + u) ≤ _ at ht
    linarith only [(abs_le.mp (hLip y)).1, ht, hfree]
  obtain ⟨y₀, hy₀⟩ := pow_exists_terminal_min hn ω f k hε hlo' hhi
  have hupper : (termCost n ω f (vtx 0 k)).toReal ≤ f k + Q * (n + u) := by
    have hle : termCost n ω f (vtx 0 k) ≤
        (stripTime 0 n ω (vtx 0 k) (vtx n k) : EReal) + (f k : EReal) := iInf_le _ k
    rw [← EReal.coe_ennreal_toReal (pow_strip_finite hn ω k k).ne, ← EReal.coe_add, hy₀,
      EReal.coe_le_coe_iff] at hle
    rw [hy₀, EReal.toReal_coe]
    linarith only [hle, hhi]
  refine ⟨⟨y₀, hy₀⟩, abs_le.mpr ⟨?_, by linarith only [hupper]⟩, ?_⟩
  · rw [hy₀, EReal.toReal_coe]
    linarith only [hlo' y₀, mul_nonneg hε.le (abs_nonneg ((y₀ : ℝ) - k))]
  intro y γ h hh hnear x hx
  have hM : 2 * ε ≤ M := by
    have hl := hLip (k + 1)
    have he : |(((k + 1 : ℤ) : ℝ) - k)| = 1 := by push_cast; ring_nf; norm_num
    rw [he, mul_one] at hl
    linarith only [hl, abs_nonneg (f (k + 1) - f k)]
  have hγ : (walkCost ω γ : ℝ) + f y ≤ f k + Q * (n + u) + h := by
    have hh' := hnear.2
    rw [hy₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh'
    rw [hy₀, EReal.toReal_coe] at hupper
    linarith only [hh', hupper]
  have hbudget : 2 * Q * (n + u) + h ≤ (2 * Q + 1) * (n + h + u) := by
    nlinarith only [hQ, hh, hN, hu]
  have hycost := hlo (vtx n y) (pow_end_inStrip y)
  change (M - ε) * |(y : ℝ) - k| - Q * (n + u) ≤ _ at hycost
  have hyle : |(y : ℝ) - k| ≤ ((2 * Q + 1) / ε) * (n + h + u) := by
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ hε).mpr ?_
    have hp : (passageTime ω (vtx 0 k) (vtx n y) : ℝ) ≤ walkCost ω γ := by
      exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω γ
    linarith only [hycost, hp, (abs_le.mp (hLip y)).1, hγ, hbudget]
  have hxs := pow_mem_support_inStrip γ (pow_start_inStrip k) hnear.1 hx
  have hxlow := hlo x hxs
  have hprefix := pow_prefix_cost ω γ hx
  have hxle : |(x.2 0 : ℝ) - k| ≤
      ((2 * Q + 1 + M * ((2 * Q + 1) / ε)) / ε) * (n + h + u) := by
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ hε).mpr ?_
    have hpen := mul_le_mul_of_nonneg_left hyle (show 0 ≤ M by linarith only [hM, hε])
    nlinarith only [hxlow, hprefix, hγ, hbudget, (abs_le.mp (hLip y)).1, hpen,
      mul_nonneg (show 0 ≤ M - 2 * ε by linarith only [hM]) (abs_nonneg ((x.2 0 : ℝ) - k)),
      mul_nonneg hε.le (abs_nonneg ((y : ℝ) - k))]
  have he := pow_vtx_coordinates x k
  have hnrm : ‖point x - point (vtx 0 k)‖ ≤ |(x.1 : ℝ)| + |(x.2 0 : ℝ) - k| := by
    conv_lhs => rw [he, pow_point_vtx_sub]
    simpa only [Int.cast_sub] using pow_norm_pt2_le (x.1 : ℝ) ((x.2 0 - k : ℤ) : ℝ)
  have hfst₀ : (0 : ℝ) ≤ x.1 := by exact_mod_cast hxs.1
  have hfst₁ : (x.1 : ℝ) ≤ n := by exact_mod_cast hxs.2
  rw [abs_of_nonneg hfst₀] at hnrm
  nlinarith only [hnrm, hxle, hfst₁, hh, hu]

-- For a fixed walk, the radius test is strongest at its least nonnegative allowance.
private theorem pow_radius_bad_iff {n : ℕ} {ω : Config 1} {f : ℤ → ℝ} {k y : ℤ}
    (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)) {m C u : ℝ} (hC : 0 ≤ C)
    (hm : termCost n ω f (vtx 0 k) = (m : EReal)) :
    (∃ h : ℝ, 0 ≤ h ∧ PowNearTerminal n ω f k y γ h ∧
        ∃ x ∈ γ.support, C * (n + h + u) < ‖point x - point (vtx 0 k)‖) ↔
      IsStripWalk 0 n γ ∧ ∃ x ∈ γ.support,
        C * (n + max 0 ((walkCost ω γ : ℝ) + f y - m) + u) < ‖point x - point (vtx 0 k)‖ := by
  let a := max 0 ((walkCost ω γ : ℝ) + f y - m)
  have hc (h : ℝ) : PowNearTerminal n ω f k y γ h ↔
      IsStripWalk 0 n γ ∧ (walkCost ω γ : ℝ) + f y - m ≤ h := by
    unfold PowNearTerminal
    rw [hm, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_le_iff_le_add, add_comm m h]
  constructor
  · rintro ⟨h, hh, hnear, x, hx, hout⟩
    obtain ⟨hs, hle⟩ := (hc h).mp hnear
    have ha : a ≤ h := max_le hh hle
    exact ⟨hs, x, hx, lt_of_le_of_lt (by gcongr) hout⟩
  · rintro ⟨hs, x, hx, hout⟩
    exact ⟨a, le_max_left _ _, (hc a).mpr ⟨hs, le_max_right _ _⟩, x, hx, hout⟩

/-- The strict vertical gap gives attainment and a single tail bound for every allowance. -/
theorem pow_ae_terminalMin_attained_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ≥0) (hκ : 0 < κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ n : ℕ, 2 ≤ n → ∀ f : ℤ → ℝ,
      (∀ y y' : ℤ, |f y - f y'| ≤ (μ.val (pt2 0 1) - κ) * |(y : ℝ) - y'|) →
      ∀ k : ℤ,
        Measurable (fun ω => termCost n ω f (vtx 0 k)) ∧
        (∀ᵐ ω ∂P, ∃ y : ℤ, termCost n ω f (vtx 0 k) =
          ((stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f y : ℝ)) ∧
        (∀ u : ℝ, 0 ≤ u →
          P {ω | |(termCost n ω f (vtx 0 k)).toReal - f k| > C * (n + u) ∨
            ∃ (y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)) (h : ℝ), 0 ≤ h ∧
              PowNearTerminal n ω f k y γ h ∧
              ∃ x ∈ γ.support, C * (n + h + u) < ‖point x - point (vtx 0 k)‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * u)))) := by
  let ε : ℝ := κ / 2
  have hε : 0 < ε := div_pos (by exact_mod_cast hκ) (by norm_num)
  let M := μ.val (pt2 0 1)
  let A₁ := μ.val (pt2 1 0)
  have hA₁ : 0 ≤ A₁ := apply_nonneg _ _
  have hM : 0 ≤ M := apply_nonneg _ _
  obtain ⟨B, K, δ, hB, hK, hδ, htail⟩ :=
    pow_measure_exists_lower_failure F ⟨hexp, hzero⟩
      P hP μ hμ ε hε
  obtain ⟨A, b, hA, hb, hpath⟩ := measure_walkCost_gt_le F hexp
  let Q := A₁ + ε + B + (2 * A + 1)
  let D := 1 + (2 * Q + 1 + M * ((2 * Q + 1) / ε)) / ε
  let C := Q + D + (K + A)
  let c := min δ b
  have hQ : 0 < Q := by dsimp [Q]; linarith only [hA₁, hε, hB, hA]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; linarith only [hQ, hD, hK, hA]
  have hc : 0 < c := lt_min hδ hb
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn f hf k
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨γ₀, hg₀, hp₀, hlen⟩ := exists_isStripWalk_isPath_length_le
    (by exact_mod_cast hn : (0 : ℤ) + 2 ≤ (n : ℤ))
    (pow_start_inStrip (n := n) k) (pow_end_inStrip (n := n) k)
  have hlen' : (γ₀.length : ℝ) ≤ n + 2 := by
    have hl : l1Norm (vtx n k - vtx 0 k) = n := by
      simp [l1Norm, vtx]
    rw [hl] at hlen
    exact_mod_cast hlen
  let L := fun u : ℝ => {ω : Config 1 | ∃ z : ℤ × ℤ,
    (passageTime ω (vtx 0 k) (vtx z.1 (k + z.2)) : ℝ) <
      μ.val (pt2 (z.1 : ℝ) (z.2 : ℝ)) - ε * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) - B * (1 + u)}
  let U := fun u : ℝ => {ω : Config 1 | A * γ₀.length + u < (walkCost ω γ₀ : ℝ)}
  have hprob (u : ℝ) (hu : 0 ≤ u) :
      P (L u ∪ U u) ≤ ENNReal.ofReal (C * Real.exp (-(c * u))) := by
    refine (measure_union_le _ _).trans ((add_le_add (htail k u hu) (hpath P hP γ₀ hp₀.isTrail u
      hu)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hl : Real.exp (-(δ * u)) ≤ Real.exp (-(c * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu))
    have hr : Real.exp (-(b * (γ₀.length + u))) ≤ Real.exp (-(c * u)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hb.le))
    calc
      _ ≤ K * Real.exp (-(c * u)) + A * Real.exp (-(c * u)) :=
        add_le_add (mul_le_mul_of_nonneg_left hl hK.le) (mul_le_mul_of_nonneg_left hr hA.le)
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hQ, hD]) (Real.exp_nonneg _)
  have hgood (u : ℝ) (hu : 0 ≤ u) (ω : Config 1) (hω : ω ∉ L u ∪ U u) :=
    pow_terminal_bounds hn ω f k (M := M) (ε := ε) (Q := Q) hε hQ hu
      (fun y => by
        have hεeq : 2 * ε = (κ : ℝ) := by dsimp [ε]; ring
        rw [hεeq]
        exact hf y k)
      (by
        intro x hx
        have he := pow_vtx_coordinates x k
        have hlo := le_of_not_gt (fun h => hω (Or.inl ⟨(x.1, x.2 0 - k), h⟩))
        change μ.val (pt2 (x.1 : ℝ) ((x.2 0 - k : ℤ) : ℝ)) -
          ε * (|(x.1 : ℝ)| + |((x.2 0 - k : ℤ) : ℝ)|) - B * (1 + u) ≤
          (passageTime ω (vtx 0 k) (vtx x.1 (k + (x.2 0 - k))) : ℝ) at hlo
        rw [← he, Int.cast_sub] at hlo
        have hf₀ : (0 : ℝ) ≤ x.1 := by exact_mod_cast hx.1
        have hf₁ : (x.1 : ℝ) ≤ n := by exact_mod_cast hx.2
        rw [abs_of_nonneg hf₀] at hlo
        have htc := pow_timeConstant_pt2_lower μ (x.1 : ℝ) ((x.2 0 : ℝ) - k)
        change M * |(x.2 0 : ℝ) - k| - A₁ * |(x.1 : ℝ)| ≤ _ at htc
        rw [abs_of_nonneg hf₀] at htc
        dsimp [Q]
        nlinarith only [hlo, htc, hN, hu, hA,
          mul_le_mul_of_nonneg_left hf₁ (add_nonneg hA₁ hε.le),
          mul_le_mul_of_nonneg_left (show 1 + u ≤ (n : ℝ) + u by linarith only [hN]) hB.le,
          mul_nonneg (add_nonneg hA₁ hε.le) hu,
          mul_nonneg (show 0 ≤ 2 * A + 1 by positivity) (show 0 ≤ (n : ℝ) + u by linarith)])
      (by
        have ht := ENNReal.toReal_mono ENNReal.coe_ne_top
          (stripTime_le_walkCost 0 n ω γ₀ hg₀)
        rw [ENNReal.coe_toReal] at ht
        have hupper : (walkCost ω γ₀ : ℝ) ≤ A * γ₀.length + u :=
          le_of_not_gt (fun hf => hω (Or.inr hf))
        dsimp [Q]
        nlinarith only [ht, hupper, mul_le_mul_of_nonneg_left hlen' hA.le,
          mul_nonneg hA.le (show 0 ≤ (n : ℝ) - 2 by linarith only [hN]),
          mul_nonneg hA.le hu, hN, hu,
          mul_nonneg (show 0 ≤ A₁ + ε + B by positivity)
            (show 0 ≤ (n : ℝ) + u by linarith)])
  refine ⟨pow_measurable_termCost n f k, ?_, ?_⟩
  · rw [ae_iff]
    apply le_antisymm ?_ bot_le
    have hlim : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-(c * u)))) atTop (𝓝 0) := by
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hc).2
        tendsto_id)
      have hr := tendsto_const_nhds (x := C) |>.mul ht
      change Tendsto (ENNReal.ofReal ∘ fun u : ℝ => C * Real.exp (-(c * u))) atTop (𝓝 0)
      simpa only [Function.comp_apply, id_eq, mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp hr
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (measure_mono (fun ω hω => by
      by_contra hb
      exact hω (hgood u hu ω hb).1)).trans (hprob u hu)
  · intro u hu
    refine (measure_mono ?_).trans (hprob u hu)
    intro ω hω
    by_contra hgoodω
    obtain ⟨⟨y₀, hy₀⟩, hval, hrad⟩ := hgood u hu ω hgoodω
    rcases hω with hcost | ⟨y, γ, hw⟩
    · exact hcost.not_ge (hval.trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith only [hD, hK, hA]) (by positivity)))
    · let m := (stripTime 0 n ω (vtx 0 k) (vtx n y₀)).toReal + f y₀
      let a := max 0 ((walkCost ω γ : ℝ) + f y - m)
      obtain ⟨hs, x, hx, hout⟩ := (pow_radius_bad_iff γ hC.le hy₀).mp hw
      have ha : 0 ≤ a := le_max_left _ _
      have hnear : PowNearTerminal n ω f k y γ a := by
        refine ⟨hs, ?_⟩
        rw [hy₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
        change (walkCost ω γ : ℝ) + f y ≤ m + a
        linarith only [show (walkCost ω γ : ℝ) + f y - m ≤ a from le_max_right _ _]
      exact hout.not_ge ((hrad y γ a ha hnear x hx).trans (mul_le_mul_of_nonneg_right
        (show D ≤ C by dsimp [C]; linarith only [hQ, hK, hA]) (by positivity)))

end FPPLattice
