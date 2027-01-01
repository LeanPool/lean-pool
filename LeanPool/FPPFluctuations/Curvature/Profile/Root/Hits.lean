/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Root.AngularTail
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Central
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Columns
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Near
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Size
import LeanPool.FPPFluctuations.Curvature.Profile.Root.AngularBounds
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Tails
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Algebra.Order.Round

/-! Localization of all visits of rooted profile minimizers (pl:2510–2518 and pl:2528–2558). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

open CurvatureVariance.Infra.FPP

private theorem profile_root_rescale_tail (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {S B₀ d θ Ctot : ℝ} (hS : 0 < S) (hd : 0 < d) (hθ : 0 < θ)
    (A : ℝ → Set (Config 1))
    (H : ∀ B : ℝ, B₀ ≤ B → P (A (S * B)) ≤ ENNReal.ofReal (Ctot * Real.exp (-(d * B ^ θ)))) :
    let c := d / S ^ θ
    let C := max Ctot (Real.exp (d * B₀ ^ θ))
    ∀ B : ℝ, 1 ≤ B →
      P (A B) ≤ ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))) := by
  intro c C B hB
  by_cases hB' : B₀ ≤ B / S
  · have hh := H (B / S) hB'
    have hmul : S * (B / S) = B := by
      rw [mul_comm, div_mul_cancel₀ _ hS.ne']
    rw [hmul] at hh
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have heq : d * (B / S) ^ θ = c * B ^ θ := by
      rw [Real.div_rpow (by linarith : 0 ≤ B) hS.le]
      dsimp [c]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · refine (prob_le_one (μ := P)).trans ?_
    have hb := Real.rpow_le_rpow (div_nonneg (by linarith : 0 ≤ B) hS.le) (le_of_not_ge hB') hθ.le
    have hh := mul_le_mul_of_nonneg_left hb hd.le
    rw [Real.div_rpow (by linarith : 0 ≤ B) hS.le] at hh
    have heq : d * (B ^ θ / S ^ θ) = c * B ^ θ := by dsimp [c]; ring
    rw [heq] at hh
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.exp (d * B₀ ^ θ) * Real.exp (-(d * B₀ ^ θ)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ C * Real.exp (-(c * B ^ θ)) :=
        mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg hh))
          (Real.exp_nonneg _) ((Real.exp_pos _).le.trans (le_max_right _ _))

private theorem profile_root_union_bound (P : Measure (Config 1)) {E F : Set (Config 1)}
    {A B C e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) (hC : A + B ≤ C)
    (hE : P E ≤ ENNReal.ofReal (A * e)) (hF : P F ≤ ENNReal.ofReal (B * e)) :
    P (E ∪ F) ≤ ENNReal.ofReal (C * e) := by
  refine (measure_union_le E F).trans ((add_le_add hE hF).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hA he) (mul_nonneg hB he), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC he)

private theorem profile_root_close_subset (μ : PtNorm 1) (t : ℝ) {N : ℕ}
    {s M B : ℝ} (hs : 1 ≤ s) (hclose : (N : ℝ) ≤ 4 * s) (hM : 1 ≤ M) (hb : 1 ≤ B)
    (hwgrowth : scaleW μ N t ≤ (N : ℝ) / s * scaleW μ s t)
    (E₁ E₂ : Set (Config 1))
    (hexclude : ∀ ω ∉ E₁, ω ∉ E₂ → ∀ {j : ℤ}
      (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)), IsProfileRootMinimizer μ t N ω π →
      ∀ z ∈ π.support, 0 ≤ z.1 → z.1 ≤ N → |lineOffset t 0 z| ≤ M * B * scaleW μ N t) :
    {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
      IsProfileRootMinimizer μ t N ω π ∧ ∃ z ∈ π.support,
        s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
        4 * M * B * scaleW μ s t < |lineOffset t 0 z|} ⊆ E₁ ∪ E₂ := by
  rintro ω ⟨j, π, hπ, z, hz, hz₀, hzN, hbad⟩
  by_contra hout
  have h₀ : 0 ≤ z.1 := by exact_mod_cast (show (0 : ℝ) ≤ z.1 by linarith)
  have hN' : z.1 ≤ N := by exact_mod_cast (hzN.trans (min_le_right _ _))
  have h := hexclude ω (fun h => hout (Or.inl h)) (fun h => hout (Or.inr h)) π hπ z hz h₀ hN'
  have hh := hwgrowth
  have hh' : (N : ℝ) / s ≤ 4 := (div_le_iff₀ (by linarith)).2 hclose
  have hQ := (scaleW_pos μ (zero_lt_one.trans_le hs) t).le
  have heq : M * B * (4 * scaleW μ s t) = 4 * M * B * scaleW μ s t := by ring
  exact (not_lt_of_ge (h.trans ((mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hh' hQ)) (by positivity)).trans_eq heq))) hbad

private theorem profile_root_shift_tail {d θ c θ' K x y : ℝ}
    (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hcc : d ≤ c) (hθ' : θ ≤ θ')
    (hbl : 1 ≤ x) (hbb : x ≤ y) :
    ENNReal.ofReal (K * Real.exp (-(c * y ^ θ'))) ≤
      ENNReal.ofReal (K * Real.exp (-(d * x ^ θ))) := by
  have hp := Real.rpow_le_rpow (zero_le_one.trans hbl) hbb (hθ.trans hθ')
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hp (hd.trans hcc)))) hK)).trans ?_
  exact profileRoot_tail_weaken hd hcc le_rfl hK hθ' hbl

private theorem profile_root_cells_control (μ : PtNorm 1) (t : ℝ) {N : ℕ}
    {a A B D M : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hb : 1 ≤ B)
    (hM : 2 * (D + 2 * A) / a ≤ M) {ω : Config 1}
    (hgood : ProfileRootCellsGood μ t N a A B ω)
    (hbudget : ∀ {j : ℤ} (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
      IsProfileRootMinimizer μ t N ω π →
      ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ D * B * scaleR μ N t)
    {j : ℤ} (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (hπ : IsProfileRootMinimizer μ t N ω π) :
    (⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω) ∧
      ∀ z ∈ π.support, 0 ≤ z.1 → z.1 ≤ N → |lineOffset t 0 z| ≤ M * B * scaleW μ N t := by
  have hbot := profileRoot_cells_bot_lt μ t N hN ha.le ω hgood
  refine ⟨hbot, fun z hz hz₀ hzN => (profileRoot_abs_offset_le_of_cells μ t N hN ha ω
    hgood π (hbudget π hπ hbot) hz hz₀ hzN).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (zero_le_one.trans hb))
    (scaleW_pos μ (by exact_mod_cast (show 0 < N by omega)) t).le

private theorem profile_root_no_dyadic_exit_part1 (μ : PtNorm (1 : ℕ)) (t : ℝ) {N : ℕ} {j : ℤ}
    {ω : Config (1 : ℕ)} (π : (latticeGraph (1 : ℕ)).Walk (vtx (0 : ℤ) (0 : ℤ)) (vtx (↑N : ℤ) j))
    (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) (0 : ℤ) (↑N : ℤ) (0 : ℤ) ω)
    {s B M lam q ρ s₀ cJ uJ u C₄ p u₄ u₀ ε CW R₀ c₀ p₀ δ : ℝ} (ht : |t| ≤ (5 / 4 : ℝ))
    (_hs : (1 : ℝ) ≤ s) (hb : (1 : ℝ) ≤ B) (hM : (1 : ℝ) ≤ M) (hlam : (1 : ℝ) < lam)
    (hq : (0 : ℝ) < q) (hu : (0 : ℝ) < u) (hε : (0 : ℝ) < ε) (hCW : (0 : ℝ) < CW)
    (hC₄ : (0 : ℝ) < C₄) (hc₀ : (0 : ℝ) < c₀) (hcJ : (0 : ℝ) < cJ) (hδ : (0 : ℝ) < δ)
    (hlo : ∀ (l : ℝ), (1 : ℝ) ≤ l → q ≤ scaleR μ l t)
    (hg : ∀ (l L : ℝ), (1 : ℝ) ≤ l → l ≤ L → scaleR μ L t ≤ √(L / l) * scaleR μ l t)
    (hshrink : ∀ (l L : ℝ), s₀ ≤ l → (2 : ℝ) * l ≤ L → scaleU μ L t ≤ ρ * scaleU μ l t)
    (htangent : ∀ (u' : ℝ), (0 : ℝ) < u' → u' ≤ u₄ → regTangent μ t (deriv (slopeCost μ) t) u' ≤
        C₄ * secondDiff μ t u' ∧ regTangent μ t (deriv (slopeCost μ) t) (-u') ≤ C₄ * secondDiff μ
        t u')
    (hpowers : ∀ (u' v' : ℝ), (0 : ℝ) < u' → u' ≤ v' → v' ≤ u₄ → secondDiff μ t v' ≤ C₄ * (v' /
        u') ^ p * secondDiff μ t u')
    (hprofile : ∀ (l : ℝ), (1 : ℝ) ≤ l → ∀ (v : ℝ), (1 : ℝ) ≤ v → v * scaleU μ l t ≤ u₀ → c₀ * v ^
        p₀ * scaleR μ l t ≤ profileE μ t l v)
    (herr : ∀ (v : ℝ), R₀ ≤ v → (2 : ℝ) * CW * (v ^ δ + Real.log ((2 : ℝ) + (20 : ℝ) * v)) ^ CW ≤
        cJ / (10 : ℝ) * c₀ * v ^ p₀) (Z₁ Z₂ : ℕ → Config (1 : ℕ) → ℝ)
    (hZ₁₀ : ∀ (n : ℕ), (1 : ℝ) ≤ Z₁ n ω) (hZ₂₀ : ∀ (n : ℕ), (1 : ℝ) ≤ Z₂ n ω) :
    let α : ℝ := lam * ρ
    let J : ℝ := (4 : ℝ) * C₄ ^ (2 : ℕ) * (6 : ℝ) ^ p
    let umin : ℝ := min u (min uJ (min (u₄ / (6 : ℝ)) u₀))
    let e : ℝ := min (1 / 4 : ℝ) (umin / (8 : ℝ))
    let k : ℝ := q ^ (2 : ℕ) / (4 : ℝ)
    let r : ℕ → ℝ := fun (n : ℕ) ↦ (2 : ℝ) ^ n * s
    let b : ℕ → ℝ := fun (n : ℕ) ↦ M * B * lam ^ n
    ∀ (_hα : (0 : ℝ) < α) (_hα' : α < (1 : ℝ)) (_humin : (0 : ℝ) < umin) (_he : (0 : ℝ) < e)
      (_hBR : R₀ ≤ B) (_hBmin : max s₀ (4 : ℝ) * umin / q ^ (2 : ℕ) ≤ B)
      (_hcoef : ε * ((3 : ℝ) * J) + (3 : ℝ) * (cJ / (10 : ℝ)) < cJ)
      (_hjensen : ∀ (l L v a₁ a₂ : ℝ), (1 : ℝ) ≤ l → (2 : ℝ) * l ≤ L → L ≤ (4 : ℝ) * l → (1 : ℝ) ≤
          v → v * scaleU μ l t ≤ uJ → ((1 : ℝ) - α) * v * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ (6
          : ℝ) * v * scaleU μ l t → |a₂ - t| ≤ (6 : ℝ) * v * scaleU μ l t → cJ * profileE μ t l v
          ≤ l * slopeCost μ a₁ + (L - l) * slopeCost μ a₂ - L * slopeCost μ ((l * a₁ + (L - l) *
          a₂) / L))
      (_hwindow : ∀ (n : ℕ), ProfileRootWindowGood μ t (max (2 : ℝ) (r n)) u ε CW (Z₁ n) ω ∧ Z₁ n
          ω ≤ b n ^ δ ∧ ProfileRootWindowGood μ t ((2 : ℝ) * max (2 : ℝ) (r n)) u ε CW (Z₂ n) ω ∧
          Z₂ n ω ≤ b n ^ δ) (_hangle : ∀ (n : ℕ), ω ∉ ProfileRootAngleFailure μ t N e (k * b n))
      (_hb' : ∀ (n : ℕ), B ≤ b n) (_hbj : ∀ (n : ℕ), (1 : ℝ) ≤ b n) (i : ℕ)
      (_hz₀ : s ≤ (↑(π.getVert i).1 : ℝ))
      (_hzN : (↑(π.getVert i).1 : ℝ) ≤ min ((2 : ℝ) * s) (↑N : ℝ))
      (_hz₀' : (0 : ℤ) < (π.getVert i).1) (J₀ : ℕ) (f : ℕ → ℕ) (_hfN : f (J₀ + (1 : ℕ)) = π.length)
      (_hfcol : ∀ j_1 ≤ J₀, (π.getVert (f j_1)).1 = (2 : ℤ) ^ j_1 * (π.getVert i).1)
      (_hfst : ∀ j_1 ≤ J₀, f j_1 ≤ f (j_1 + (1 : ℕ)) ∧ f (j_1 + (1 : ℕ)) ≤ π.length ∧ (2 : ℤ) *
          (π.getVert (f j_1)).1 ≤ (π.getVert (f (j_1 + (1 : ℕ)))).1 ∧ (π.getVert (f (j_1 + (1 :
          ℕ)))).1 ≤ (4 : ℤ) * (π.getVert (f j_1)).1),
    let bad : ℕ → Prop := fun (n : ℕ) ↦ b n * scaleW μ (↑(π.getVert (f n)).1 : ℝ) t < |lineOffset
        t (0 : ℝ) (π.getVert (f n))|
    ∀ (n : ℕ) (_hn : n ≤ J₀) (_hnBad : bad n) (_hnGood : ¬bad (n + (1 : ℕ))),
    let x : Vertex (1 : ℕ) := π.getVert (f n)
    let y : Vertex (1 : ℕ) := π.getVert (f (n + (1 : ℕ)))
    let l : ℝ := (↑x.1 : ℝ)
    let L : ℝ := (↑y.1 : ℝ)
    let _w : ℝ := lineOffset t (0 : ℝ) x
    let _W : ℝ := lineOffset t (0 : ℝ) y
    ∀ (_hrl : r n ≤ l) (_hrl' : l ≤ (2 : ℝ) * r n) (_hr : (1 : ℝ) ≤ r n) (_hl : (1 : ℝ) ≤ l)
      (_hLL : (2 : ℝ) * l ≤ L) (_hLL' : L ≤ (4 : ℝ) * l) (_hxN : y.1 ≤ (↑N : ℤ)),
    False := by
  intro α J umin e k r b hα hα' humin he hBR hBmin hcoef hjensen hwindow hangle hb' hbj i hz₀ hzN
    hz₀' J₀ f hfN hfcol hfst bad n hn hnBad hnGood x y l L w W hrl hrl' hr hl hLL hLL' hxN
  let v := max (b n) (|w| / (2 * scaleW μ l t))
  have hWpos : 0 < scaleW μ l t := scaleW_pos μ (by linarith) t
  have hv : b n ≤ v := le_max_left _ _
  have hv₁ := (hbj n).trans hv
  have hvw : v * scaleW μ l t < |w| := by
    change b n * scaleW μ l t < |w| at hnBad
    dsimp [v]
    rw [max_mul_of_nonneg _ _ hWpos.le]
    apply max_lt hnBad
    have hh : |w| / (2 * scaleW μ l t) * scaleW μ l t = |w| / 2 := by
      field_simp [hWpos.ne']
    rw [hh]
    linarith only [hnBad, mul_pos (zero_lt_one.trans_le (hbj n)) hWpos]
  have hvw' : |w| ≤ 2 * v * scaleW μ l t := by
    have hh := (div_le_iff₀ (show 0 < 2 * scaleW μ l t by positivity)).mp
      (le_max_right (b n) (|w| / (2 * scaleW μ l t)))
    exact hh.trans_eq (by ring)
  by_cases hnear : v * scaleU μ l t ≤ umin
  · have hbMin : max s₀ 4 ≤ l := by
      have hwl : q ^ 2 ≤ scaleW μ l t := pow_le_pow_left₀ hq.le (hlo l hl) 2
      have hB' := hBmin.trans ((hb' n).trans hv)
      have hvq := (div_le_iff₀ (sq_pos_of_pos hq)).mp hB'
      have hh := mul_le_mul_of_nonneg_left hwl (zero_lt_one.trans_le hv₁).le
      have hrat := (div_le_iff₀ (show 0 < l by linarith)).mp (show
        (v * scaleW μ l t) / l ≤ umin by
          simpa [scaleU, scaleW, mul_div_assoc] using hnear)
      exact le_of_mul_le_mul_right (by linarith only [hvq, hh, hrat]) humin
    have hr₂ : 2 ≤ r n := by linarith only [hrl', le_max_right s₀ 4 |>.trans hbMin]
    have hl' : s₀ ≤ l := (le_max_left _ _).trans hbMin
    have hsh := hshrink l L hl' hLL
    have hdrop : |W| ≤ α * (v * scaleU μ l t) * L := by
      have hnext : |W| ≤ b (n + 1) * scaleW μ L t := le_of_not_gt hnGood
      have hU : 0 < scaleU μ l t := scaleU_pos μ (by linarith) t
      have hU' : scaleW μ L t = scaleU μ L t * L := by
        dsimp [scaleW, scaleU]
        rw [div_mul_cancel₀ _ (by linarith : L ≠ 0)]
      have hid : b (n + 1) = lam * b n := by simp [b, pow_succ']; ring
      rw [hid, hU'] at hnext
      calc
        _ ≤ lam * b n * (scaleU μ L t * L) := hnext
        _ ≤ lam * b n * ((ρ * scaleU μ l t) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsh (by linarith)) (by
            positivity)
        _ = α * (b n * scaleU μ l t) * L := by
          dsimp [α]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hU.le) hα.le) (by linarith)
    have hgood' : ProfileRootWindowGood μ t (max 2 (r n)) u ε CW (Z₁ n) ω ∧
        Z₁ n ω ≤ b n ^ δ ∧ ProfileRootWindowGood μ t (2 * max 2 (r n)) u ε CW (Z₂ n) ω ∧
          Z₂ n ω ≤ b n ^ δ := hwindow n
    rw [max_eq_right hr₂] at hgood'
    have hu₄' : 6 * (v * scaleU μ l t) ≤ u₄ := by
      have h := hnear.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _
        _)))
      linarith only [h]
    have hu₀' := hnear.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right
      _ _)))
    have hpower := hprofile l hl v hv₁ hu₀'
    have hK (l' y' : ℝ) (hl' : l ≤ l') (hll : l' ≤ 4 * l)
        (hy' : |y' / l'| ≤ 6 * (v * scaleU μ l t)) :
        profileK μ t l' y' ≤ J * profileE μ t l v :=
      profileRoot_profileK_le_profileE μ t hC₄
        htangent hpowers
        (by linarith) hl' hll (zero_lt_one.trans_le hv₁) hu₄' hy'
    have hpos : 0 < profileE μ t l v :=
      (mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hv₁) _))
        (hq.trans_le (hlo l hl))).trans_le hpower
    have hR : R₀ ≤ v := hBR.trans ((hb' n).trans hv)
    have hZ := Real.rpow_le_rpow (show 0 ≤ b n by linarith only [hbj n]) hv hδ.le
    exact profileRoot_near_contradiction μ t N ω π hπ hbot (hfst n hn).1 hxN
      (r n) l L w W rfl rfl rfl rfl hr₂ hrl hrl' hLL hLL' hv₁ hα.le hα'.le hu hε.le hCW
      hvw hvw' hdrop (hnear.trans (min_le_left _ _)) hg hK hpower hpos hcoef hcJ.le
      (fun a₁ a₂ hsep ha₁ ha₂ =>
        hjensen l L v a₁ a₂ hl hLL hLL' hv₁
          (hnear.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (by simpa only [mul_assoc] using hsep) (by simpa only [mul_assoc] using ha₁)
          (by simpa only [mul_assoc] using ha₂)) (herr v hR)
      (Z₁ n) (Z₂ n) hgood'.1 (hZ₁₀ n) (hgood'.2.1.trans hZ)
      hgood'.2.2.1 (hZ₂₀ n) (hgood'.2.2.2.trans hZ)
  · apply hangle n
    have hcoord : (0 : ℤ) ≤ x.1 := by
      have hlz : (0 : ℝ) ≤ (x.1 : ℝ) := zero_le_one.trans hl
      exact_mod_cast hlz
    have hnorm := profileRoot_norm_le_of_offset t ht x hcoord
    have hwide : umin * l < |w| := by
      have h := mul_lt_mul_of_pos_right (lt_of_not_ge hnear) (show 0 < l by linarith)
      have hh : v * scaleU μ l t * l = v * scaleW μ l t := by
        simp only [scaleU, scaleW, mul_assoc, div_mul_cancel₀ _ (show l ≠ 0 by linarith)]
      exact h.trans (hh ▸ hvw)
    have habs : |w| ≤ 3 * ‖point x‖ := by
      have h₁ := stripCompare_abs_fst_le_norm (point x)
      have h₂ := stripCompare_abs_snd_le_norm (point x)
      have h := abs_sub (x.2 0 : ℝ) (t * (x.1 : ℝ))
      rw [abs_mul] at h
      change |(x.1 : ℝ)| ≤ ‖point x‖ at h₁
      change |(x.2 0 : ℝ)| ≤ ‖point x‖ at h₂
      simp only [w, lineOffset, sub_zero]
      linarith only [h, h₂, norm_nonneg (point x),
        mul_le_mul ht h₁ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    refine ⟨j, π, hπ, x, π.getVert_mem_support _, ?_, ?_⟩
    · have hwl : q ^ 2 ≤ scaleW μ l t := pow_le_pow_left₀ hq.le (hlo l hl) 2
      have hh := mul_le_mul_of_nonneg_left hwl (zero_lt_one.trans_le hv₁).le
      have hh' := mul_le_mul_of_nonneg_right hv (sq_nonneg q)
      dsimp [k]
      nlinarith only [hh, hh', hvw, habs, norm_nonneg (point x)]
    · change ‖point x‖ ≤ 9 / 4 * l + |w| at hnorm
      have h₁ := mul_le_mul_of_nonneg_left hnorm he.le
      have h₂ : e * |w| ≤ (1 / 4) * |w| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg w)
      have h₃ : e * l ≤ (umin / 8) * l :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (show 0 ≤ l by linarith)
      change e * ‖point x‖ < |w|
      nlinarith only [h₁, h₂, h₃, hwide, mul_pos humin (show 0 < l by linarith)]

private theorem profile_root_no_dyadic_exit (μ : PtNorm 1) (t : ℝ) {N : ℕ} {j : ℤ}
    {ω : Config 1} (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω)
    {s B M lam q ρ s₀ cJ uJ u C₄ p u₄ u₀ ε CW R₀ c₀ p₀ δ : ℝ}
    (ht : |t| ≤ 5 / 4) (hs : 1 ≤ s)
    (hclose : ¬ (N : ℝ) ≤ 4 * s) (hb : 1 ≤ B) (hM : 1 ≤ M)
    (hlam : 1 < lam) (hq : 0 < q) (hu : 0 < u) (hε : 0 < ε)
    (hCW : 0 < CW) (hC₄ : 0 < C₄) (hc₀ : 0 < c₀) (hcJ : 0 < cJ) (hδ : 0 < δ)
    (hlo : ∀ l : ℝ, 1 ≤ l → q ≤ scaleR μ l t)
    (hg : ∀ l L : ℝ, 1 ≤ l → l ≤ L → scaleR μ L t ≤ Real.sqrt (L / l) * scaleR μ l t)
    (hwgrowth : ∀ l L : ℝ, 1 ≤ l → l ≤ L → scaleW μ L t ≤ L / l * scaleW μ l t)
    (hshrink : ∀ l L : ℝ, s₀ ≤ l → 2 * l ≤ L → scaleU μ L t ≤ ρ * scaleU μ l t)
    (htangent : ∀ u' : ℝ, 0 < u' → u' ≤ u₄ →
      regTangent μ t (deriv (slopeCost μ) t) u' ≤ C₄ * secondDiff μ t u' ∧
      regTangent μ t (deriv (slopeCost μ) t) (-u') ≤ C₄ * secondDiff μ t u')
    (hpowers : ∀ u' v' : ℝ, 0 < u' → u' ≤ v' → v' ≤ u₄ →
      secondDiff μ t v' ≤ C₄ * (v' / u') ^ p * secondDiff μ t u')
    (hprofile : ∀ l : ℝ, 1 ≤ l → ∀ v : ℝ, 1 ≤ v → v * scaleU μ l t ≤ u₀ →
      c₀ * v ^ p₀ * scaleR μ l t ≤ profileE μ t l v)
    (herr : ∀ v : ℝ, R₀ ≤ v →
      2 * CW * (v ^ δ + Real.log (2 + 20 * v)) ^ CW ≤ cJ / 10 * c₀ * v ^ p₀)
    (hcoarse : ∀ z ∈ π.support, 0 ≤ z.1 → z.1 ≤ N →
      |lineOffset t 0 z| ≤ M * B * scaleW μ N t)
    {z : Vertex 1} (hz : z ∈ π.support) (hz₀ : s ≤ z.1) (hzN : (z.1 : ℝ) ≤ min (2 * s) N)
    (hbad : 4 * M * B * scaleW μ s t < |lineOffset t 0 z|)
    (Z₁ Z₂ : ℕ → Config 1 → ℝ) (hZ₁₀ : ∀ n, 1 ≤ Z₁ n ω) (hZ₂₀ : ∀ n, 1 ≤ Z₂ n ω) :
    let α := lam * ρ
    let J := 4 * C₄ ^ 2 * (6 : ℝ) ^ p
    let umin := min u (min uJ (min (u₄ / 6) u₀))
    let e := min (1 / 4) (umin / 8)
    let k := q ^ 2 / 4
    let r (n : ℕ) := (2 : ℝ) ^ n * s
    let b (n : ℕ) := M * B * lam ^ n
    0 < α → α < 1 → 0 < umin → 0 < e → R₀ ≤ B →
    max s₀ 4 * umin / q ^ 2 ≤ B → ε * (3 * J) + 3 * (cJ / 10) < cJ →
    (∀ l L v a₁ a₂ : ℝ, 1 ≤ l → 2 * l ≤ L → L ≤ 4 * l → 1 ≤ v →
      v * scaleU μ l t ≤ uJ → (1 - α) * v * scaleU μ l t ≤ |a₁ - a₂| →
      |a₁ - t| ≤ 6 * v * scaleU μ l t → |a₂ - t| ≤ 6 * v * scaleU μ l t →
      cJ * profileE μ t l v ≤ l * slopeCost μ a₁ + (L - l) * slopeCost μ a₂ -
        L * slopeCost μ ((l * a₁ + (L - l) * a₂) / L)) →
    (∀ n, ProfileRootWindowGood μ t (max 2 (r n)) u ε CW (Z₁ n) ω ∧
      Z₁ n ω ≤ b n ^ δ ∧ ProfileRootWindowGood μ t (2 * max 2 (r n)) u ε CW (Z₂ n) ω ∧
      Z₂ n ω ≤ b n ^ δ) →
    (∀ n, ω ∉ ProfileRootAngleFailure μ t N e (k * b n)) → False := by
  intro α J umin e k r b hα hα' humin he hBR hBmin hcoef hjensen hwindow hangle
  have hb' (n : ℕ) : B ≤ b n := by
    have hh := one_le_pow₀ hlam.le (n := n)
    dsimp [b]
    exact (le_mul_of_one_le_left (by linarith) hM).trans
      (le_mul_of_one_le_right (by positivity) hh)
  have hbj (n : ℕ) : 1 ≤ b n := hb.trans (hb' n)
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hz₀' : 0 < (π.getVert i).1 := by exact_mod_cast (show (0 : ℝ) < (π.getVert i).1 by
    linarith)
  have hzN' : 2 * (π.getVert i).1 ≤ N := by
    have h := hzN.trans (min_le_left _ _)
    have hwidth := lt_of_not_ge hclose
    exact_mod_cast (show (2 : ℝ) * (π.getVert i).1 ≤ N by linarith)
  obtain ⟨J₀, f, hf₀, hfN, hfcol, hfst⟩ := profileRoot_exists_column_sequence π hi hz₀' hzN'
  let bad (n : ℕ) := b n * scaleW μ (π.getVert (f n)).1 t < |lineOffset t 0 (π.getVert (f n))|
  have hbad₀ : bad 0 := by
    change b 0 * scaleW μ (π.getVert (f 0)).1 t < _
    rw [hf₀]
    have h := hwgrowth s (π.getVert i).1 hs hz₀
    have h' : (π.getVert i).1 / s ≤ (2 : ℝ) := (div_le_iff₀ (by linarith)).2
      (hzN.trans (min_le_left _ _))
    have hQ := (scaleW_pos μ (zero_lt_one.trans_le hs) t).le
    have hh := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right h' hQ)) (show 0 ≤ M * B by positivity)
    dsimp [b]
    rw [pow_zero, mul_one]
    have hMB : 0 ≤ M * B := by positivity
    exact (hh.trans (by nlinarith only [mul_nonneg hMB hQ])).trans_lt hbad
  have hbadN : ¬ bad (J₀ + 1) := by
    change ¬ b (J₀ + 1) * scaleW μ (π.getVert (f (J₀ + 1))).1 t <
      |lineOffset t 0 (π.getVert (f (J₀ + 1)))|
    rw [hfN, Walk.getVert_length]
    have h := hcoarse _ π.end_mem_support (by exact Int.natCast_nonneg N) le_rfl
    apply not_lt_of_ge (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (scaleW_pos μ (by linarith) t).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlam.le)
  obtain ⟨n, hn, hnBad, hnGood⟩ := profileRoot_exists_last_bad bad hbad₀ hbadN
  let x := π.getVert (f n)
  let y := π.getVert (f (n + 1))
  let l : ℝ := x.1
  let L : ℝ := y.1
  let w := lineOffset t 0 x
  let W := lineOffset t 0 y
  have hrl : r n ≤ l := by
    dsimp [l, x, r]
    rw [hfcol n hn, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hz₀ (by positivity)
  have hrl' : l ≤ 2 * r n := by
    dsimp [l, x, r]
    rw [hfcol n hn, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left (hzN.trans (min_le_left _ _))
      (show (0 : ℝ) ≤ 2 ^ n by positivity)
    linarith only [hh, show (2 : ℝ) ^ n * (2 * s) = 2 * (2 ^ n * s) by ring]
  have hr : 1 ≤ r n := hs.trans
    (le_mul_of_one_le_left (show (0 : ℝ) ≤ s by linarith)
      (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  have hl := hr.trans hrl
  have hLL : 2 * l ≤ L := by
    change (2 : ℝ) * ((π.getVert (f n)).1 : ℝ) ≤ ((π.getVert (f (n + 1))).1 : ℝ)
    exact_mod_cast (hfst n hn).2.2.1
  have hLL' : L ≤ 4 * l := by
    change ((π.getVert (f (n + 1))).1 : ℝ) ≤ (4 : ℝ) * ((π.getVert (f n)).1 : ℝ)
    exact_mod_cast (hfst n hn).2.2.2
  have hxN : y.1 ≤ N := by
    by_cases h : n + 1 ≤ J₀
    · rw [show y.1 = _ from hfcol (n + 1) h]
      have hlast := (hfst J₀ le_rfl).2.2.1
      rw [hfN, Walk.getVert_length, hfcol J₀ le_rfl] at hlast
      have hh := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) h
      exact (mul_le_mul_of_nonneg_right hh hz₀'.le).trans
        ((le_mul_of_one_le_left (mul_nonneg (by positivity) hz₀'.le)
          (show (1 : ℤ) ≤ 2 by norm_num)).trans hlast)
    · have hh : n = J₀ := by omega
      change (π.getVert (f (n + 1))).1 ≤ N
      rw [hh, hfN, Walk.getVert_length]
      exact le_rfl
  exact profile_root_no_dyadic_exit_part1 μ t π hπ hbot ht hs hb hM hlam hq hu hε hCW hC₄ hc₀ hcJ
    hδ hlo hg hshrink htangent hpowers hprofile herr Z₁ Z₂ hZ₁₀ hZ₂₀ hα hα' humin he hBR hBmin
    hcoef hjensen hwindow hangle hb' hbj i hz₀ hzN hz₀' J₀ f hfN hfcol hfst n hn hnBad hnGood hrl
    hrl' hr hl hLL hLL' hxN

/-- The statement assumed as `h_allwalk_reducedCost_lower_of_useful` in
`profile_hits_of_useful_of_inputs`. -/
private abbrev AllwalkReducedCostLowerOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v)))

/-- The statement assumed as `h_profile_compact_of_useful` in `profile_hits_of_useful_of_inputs`.
-/
private abbrev ProfileCompactOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_scaleR_growth` in `profile_hits_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_strictConvex_timeConstant_of_useful` in
`profile_hits_of_useful_of_inputs`. -/
private abbrev StrictConvexTimeConstantOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_scaleU_shrink_of_useful` in `profile_hits_of_useful_of_inputs`. -/
private abbrev ScaleUShrinkOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ s₀ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s s' : ℝ, s₀ ≤ s →
      2 * s ≤ s' → scaleU μ s' t ≤ ρ₁ * scaleU μ s t

/-- The statement assumed as `h_slopeCost_jensen_gap_of_useful` in
`profile_hits_of_useful_of_inputs`. -/
private abbrev SlopeCostJensenGapOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (δ C₀ : ℝ) (_hδ : 0 < δ) (_hC₀ : 1 ≤ C₀),
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l l' b a₁ a₂ : ℝ, 1 ≤ l →
      2 * l ≤ l' → l' ≤ 4 * l → 1 ≤ b → b * scaleU μ l t ≤ c₀ →
      δ * b * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ C₀ * b * scaleU μ l t →
      |a₂ - t| ≤ C₀ * b * scaleU μ l t →
      c₁ * profileE μ t l b ≤
        l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l')

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`profile_hits_of_useful_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`profile_hits_of_useful_of_inputs`. -/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The statement assumed as `h_profile_cost_window_of_useful` in
`profile_hits_of_useful_of_inputs`. -/
private abbrev ProfileCostWindowOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
      ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
          s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t)

/-- The conclusion of `profile_hits_of_useful_of_inputs`. -/
private abbrev ProfileHitsOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
      P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
          ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx N
            j) =
              (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
            (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
              ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
            (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
          ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
            B * scaleW μ s t < |lineOffset t 0 z|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * B ^ θ)))

private theorem profile_hits_of_useful_of_inputs_core_H (P : Measure (Config (1 : ℕ)))
    (μ : PtNorm (1 : ℕ)) (a A C₁ : ℝ) (ha : (0 : ℝ) < a) (hC₁ : (0 : ℝ) < C₁)
    (hcells : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (N : ℝ), (1 : ℝ) ≤ N → ∀ (b : ℝ), (1 : ℝ) ≤ b → (P
        : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ¬ProfileRootCellsGood μ t N a A b ω}
        ≤ ENNReal.ofReal (C₁ * Real.exp (-(a * b)))) (D c₂ C₂ θ₂ : ℝ) (_hc₂ : (0 : ℝ) < c₂)
    (hC₂ : (0 : ℝ) < C₂) (_hθ₂ : (0 : ℝ) < θ₂)
    (hcost : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (N : ℕ), (1 : ℕ) ≤ N → ∀ (b : ℝ), (1 : ℝ) ≤ b → (P :
        Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ⊥ < regFlat μ t (deriv (slopeCost μ) t)
        (0 : ℤ) (↑N : ℤ) (0 : ℤ) ω ∧ ∃ (j : ℤ) (π : (latticeGraph (1 : ℕ)).Walk (vtx (0 : ℤ) (0 :
        ℤ)) (vtx (↑N : ℤ) j)), IsProfileRootMinimizer μ t N ω π ∧ D * b * scaleR μ (↑N : ℝ) t <
        reducedCost μ t (deriv (slopeCost μ) t) ω π} ≤ ENNReal.ofReal (C₂ * Real.exp (-(c₂ * b ^
        θ₂)))) (q : ℝ) (hq : (0 : ℝ) < q)
    (_hgrowth : ∀ (t : ℝ), |t| ≤ (2 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → q * (s / r) ^ (1 / 10
        : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ q * s ^ (1 /
        4 : ℝ) ≤ scaleR μ s t)
    (hlo : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s : ℝ), (1 : ℝ) ≤ s → q ≤ scaleR μ s t)
    (hg : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → scaleR μ s t ≤ √(s /
        r) * scaleR μ r t)
    (hwgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → scaleW μ s t ≤ s
        / r * scaleW μ r t) (ρ s₀ : ℝ) (hρ : (0 : ℝ) < ρ) (hρ' : ρ < (1 : ℝ))
    (hshrink : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s s' : ℝ), s₀ ≤ s → (2 : ℝ) * s ≤ s' → scaleU μ
        s' t ≤ ρ * scaleU μ s t) :
    let lam : ℝ := ((1 : ℝ) + (1 : ℝ) / ρ) / (2 : ℝ)
    ∀ (_hlam : (1 : ℝ) < lam),
    let α : ℝ := lam * ρ
    ∀ (_hα : (0 : ℝ) < α) (_hα' : α < (1 : ℝ)) (cJ : ℝ) (uJ : ℝ) (_hcJ : (0 : ℝ) < cJ)
      (_huJ : (0 : ℝ) < uJ)
      (_hjensen : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (l l' b a₁ a₂ : ℝ), (1 : ℝ) ≤ l → (2 : ℝ) * l ≤
          l' → l' ≤ (4 : ℝ) * l → (1 : ℝ) ≤ b → b * scaleU μ l t ≤ uJ → ((1 : ℝ) - α) * b * scaleU
          μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ (6 : ℝ) * b * scaleU μ l t → |a₂ - t| ≤ (6 : ℝ) * b *
          scaleU μ l t → cJ * profileE μ t l b ≤ l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l')) (aux1 : ℝ) (p : ℝ) (β₀ : ℝ) (β₁ : ℝ)
      (aux2 : ℝ) (C₄ : ℝ) (u₄ : ℝ) (_hC₄ : (0 : ℝ) < C₄) (_hu₄ : (0 : ℝ) < u₄)
      (_hpowers : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → (∀ (u : ℝ), (0 : ℝ) < u → u ≤ u₄ → (0 : ℝ) <
          secondDiff μ t u ∧ aux2 * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C₄ * secondDiff μ t u ∧ aux2 * secondDiff μ t
          u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧ regTangent μ t (deriv (slopeCost μ) t)
          (-u) ≤ C₄ * secondDiff μ t u ∧ aux2 * (u * (deriv (slopeCost μ) (t + u) - deriv
          (slopeCost μ) (t - u))) ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ C₄ * (u * (deriv
          (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧ (∀ (u v : ℝ), (0 : ℝ) < u → u ≤
          v → v ≤ u₄ → aux2 * (v / u) ^ aux1 * secondDiff μ t u ≤ secondDiff μ t v ∧ secondDiff μ
          t v ≤ C₄ * (v / u) ^ p * secondDiff μ t u) ∧ ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → aux2 *
          (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ C₄ * (s / r) ^ β₁ * scaleR μ
          r t) (p₀ : ℝ) (aux3 : ℝ) (c₀ : ℝ) (aux4 : ℝ) (u₀ : ℝ) (_hc₀ : (0 : ℝ) < c₀)
      (_hu₀ : (0 : ℝ) < u₀)
      (_hprofile : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s : ℝ), (1 : ℝ) ≤ s → (∀ (B : ℝ), (1 : ℝ) ≤ B
          → B * scaleU μ s t ≤ u₀ → c₀ * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧ profileE μ t s
          B ≤ aux4 * B ^ aux3 * scaleR μ s t) ∧ ∀ (y : ℝ), (0 : ℝ) ≤ profileK μ t s y ∧ profileK μ
          t s y ≤ aux4 * ((1 : ℝ) + |y| / scaleW μ s t) ^ aux3 * scaleR μ s t) (u : ℝ)
      (_hu : (0 : ℝ) < u),
    let J : ℝ := (4 : ℝ) * C₄ ^ (2 : ℕ) * (6 : ℝ) ^ p
    ∀ (_hJ : (0 : ℝ) < J),
    let ε : ℝ := cJ / ((12 : ℝ) * J)
    ∀ (_hε : (0 : ℝ) < ε) (_hcoef : ε * ((3 : ℝ) * J) + (3 : ℝ) * (cJ / (10 : ℝ)) < cJ) (cW : ℝ)
      (CW : ℝ) (θW : ℝ) (_hcW : (0 : ℝ) < cW) (_hCW : (0 : ℝ) < CW) (_hθW : (0 : ℝ) < θW)
      (_hwin : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r : ℝ), (2 : ℝ) ≤ r → ∀ (v : ℝ), (1 : ℝ) ≤ v → ∃
          (Z₁ : Config (1 : ℕ) → ℝ) (Z₂ : Config (1 : ℕ) → ℝ), (∀ (ω : Config (1 : ℕ)), (1 : ℝ) ≤
          Z₁ ω) ∧ (∀ (ω : Config (1 : ℕ)), (1 : ℝ) ≤ Z₂ ω) ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω
          : Config (1 : ℕ) | ¬(ProfileRootWindowGood μ t r u ε CW Z₁ ω ∧ Z₁ ω ≤ v ∧
          ProfileRootWindowGood μ t ((2 : ℝ) * r) u ε CW Z₂ ω ∧ Z₂ ω ≤ v)} ≤ ENNReal.ofReal ((2 :
          ℝ) * CW * Real.exp (-(cW * v ^ θW)))) (δ : ℝ) (R₀ : ℝ) (_hδ : (0 : ℝ) < δ)
      (_herr : ∀ (b : ℝ), R₀ ≤ b → (2 : ℝ) * CW * (b ^ δ + Real.log ((2 : ℝ) + (20 : ℝ) * b)) ^ CW
          ≤ cJ / (10 : ℝ) * c₀ * b ^ p₀),
    let umin : ℝ := min u (min uJ (min (u₄ / (6 : ℝ)) u₀))
    ∀ (_humin : (0 : ℝ) < umin),
    let e : ℝ := min (1 / 4 : ℝ) (umin / (8 : ℝ))
    ∀ (_he : (0 : ℝ) < e),
    let k : ℝ := q ^ (2 : ℕ) / (4 : ℝ)
    ∀ (Bα : ℝ) (cα : ℝ) (Cα : ℝ) (θα : ℝ) (_hcα : (0 : ℝ) < cα) (_hCα : (0 : ℝ) < Cα)
      (_hθα : (0 : ℝ) < θα)
      (_hang : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (N : ℕ), (2 : ℕ) ≤ N → ∀ (b : ℝ), Bα ≤ b → (P :
          Set (Config (1 : ℕ)) → ℝ≥0∞) (ProfileRootAngleFailure μ t N e (k * b)) ≤ ENNReal.ofReal
          (Cα * Real.exp (-(cα * b ^ θα)))),
    let M : ℝ := max (1 : ℝ) ((2 : ℝ) * (D + (2 : ℝ) * A) / a)
    ∀ (_hM : (1 : ℝ) ≤ M),
    let B₀ : ℝ := max (max Bα R₀) (max (1 : ℝ) (max s₀ (4 : ℝ) * umin / q ^ (2 : ℕ)))
    ∀ (_hB₀ : (1 : ℝ) ≤ B₀),
    let d : ℝ := min (min a c₂) (min cα cW)
    let θ : ℝ := min (min (1 : ℝ) θ₂) (min θα (δ * θW))
    ∀ (_hd : (0 : ℝ) < d) (_hθ : (0 : ℝ) < θ) (Csum : ℝ) (_hCsum : (0 : ℝ) < Csum)
      (_hsum : ∀ (b : ℝ), (1 : ℝ) ≤ b → ∀ (E : ℕ → Set (Config (1 : ℕ))), (∀ (j : ℕ), (P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) (E j) ≤ ENNReal.ofReal (((2 : ℝ) * CW + Cα) * Real.exp (-(d *
          (b * lam ^ j) ^ θ)))) → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (⋃ (j : ℕ), E j) ≤
          ENNReal.ofReal (Csum * Real.exp (-(d * b ^ θ)))),
    let Ctot : ℝ := C₁ + C₂ + Csum
    ∀ (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (N : ℕ) (_hN : (1 : ℕ) ≤ N) (s : ℝ) (_hs : (1 : ℝ) ≤ s)
      (_hs' : s ≤ (↑N : ℝ)) (B : ℝ) (_hB : B₀ ≤ B),
    (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (j : ℤ) (π : (latticeGraph (1 :
        ℕ)).Walk (vtx (0 : ℤ) (0 : ℤ)) (vtx (↑N : ℤ) j)), IsProfileRootMinimizer μ t N ω π ∧ ∃ z ∈
        π.support, s ≤ (↑z.1 : ℝ) ∧ (↑z.1 : ℝ) ≤ min ((2 : ℝ) * s) (↑N : ℝ) ∧ (4 : ℝ) * M * B *
        scaleW μ s t < |lineOffset t (0 : ℝ) z|} ≤ ENNReal.ofReal (Ctot * Real.exp (-(d * B ^ θ)))
          := by
  intro lam hlam α hα hα' cJ uJ hcJ huJ hjensen _ p β₀ β₁ _ C₄ u₄ hC₄ hu₄ hpowers p₀ _ c₀ _ u₀ hc₀
    hu₀ hprofile u hu J hJ ε hε hcoef cW CW θW hcW hCW hθW hwin δ R₀ hδ herr umin humin e he k Bα
      cα Cα θα hcα hCα hθα hang M hM B₀ hB₀ d θ hd hθ Csum hCsum hsum Ctot t ht N hN s hs hs' B hB
  have hb : 1 ≤ B := hB₀.trans hB
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let E₁ := {ω | ¬ ProfileRootCellsGood μ t N a A B ω}
  let E₂ := {ω | ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω ∧
    ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
      IsProfileRootMinimizer μ t N ω π ∧
      D * B * scaleR μ N t < reducedCost μ t (deriv (slopeCost μ) t) ω π}
  have htail₁ : P E₁ ≤ ENNReal.ofReal (C₁ * Real.exp (-(d * B ^ θ))) := by
    refine (hcells t ht N hN' B hb).trans ?_
    simpa only [Real.rpow_one] using
      (profileRoot_tail_weaken (d := a) (D := C₁) (θ := θ) (ψ := 1) hd.le
        ((min_le_left _ _).trans (min_le_left _ _)) le_rfl hC₁.le
        ((min_le_left _ _).trans (min_le_left _ _)) hb)
  have htail₂ := (hcost t ht N hN B hb).trans (profileRoot_tail_weaken (θ := θ) hd.le
    ((min_le_left _ _).trans (min_le_right _ _)) le_rfl hC₂.le
    ((min_le_left _ _).trans (min_le_right _ _)) hb)
  let r (j : ℕ) := (2 : ℝ) ^ j * s
  let b (j : ℕ) := M * B * lam ^ j
  have hb' (j : ℕ) : B ≤ b j := by
    have hh := one_le_pow₀ hlam.le (n := j)
    dsimp [b]
    exact (le_mul_of_one_le_left (by linarith) hM).trans
      (le_mul_of_one_le_right (by positivity) hh)
  have hbj (j : ℕ) : 1 ≤ b j := hb.trans (hb' j)
  have hwin' (j : ℕ) := hwin t ht (max 2 (r j)) (le_max_left _ _) ((b j) ^ δ)
    (Real.one_le_rpow (hbj j) hδ.le)
  choose Z₁ Z₂ hZ₁₀ hZ₂₀ hwt using hwin'
  let U (j : ℕ) := {ω | ¬ (ProfileRootWindowGood μ t (max 2 (r j)) u ε CW (Z₁ j) ω ∧
    Z₁ j ω ≤ (b j) ^ δ ∧ ProfileRootWindowGood μ t (2 * max 2 (r j)) u ε CW (Z₂ j) ω ∧
    Z₂ j ω ≤ (b j) ^ δ)}
  let E₃ (j : ℕ) := U j ∪ ProfileRootAngleFailure μ t N e (k * b j)
  have hTP (i : ℕ) (K cc θ' : ℝ) (hK : 0 ≤ K) (hcc : d ≤ cc) (hθ' : θ ≤ θ') :
      ENNReal.ofReal (K * Real.exp (-(cc * (b i) ^ θ'))) ≤
        ENNReal.ofReal (K * Real.exp (-(d * (B * lam ^ i) ^ θ))) :=
    profile_root_shift_tail hd.le hθ.le hK hcc hθ'
      (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hlam.le))
      (by dsimp [b]; rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hM)
  have htail₃ (hN₂ : 2 ≤ N) : P (⋃ j, E₃ j) ≤ ENNReal.ofReal (Csum * Real.exp (-(d * B ^ θ))) :=
    by
    apply hsum B hb
    intro j
    have hw := (hwt j : P (U j) ≤ _)
    rw [← Real.rpow_mul (by positivity : 0 ≤ b j)] at hw
    have hW := hw.trans (hTP j _ _ _ (by positivity)
      ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
    have hA := (hang t ht N hN₂ (b j)
      ((le_max_left Bα R₀).trans ((le_max_left _ _).trans (hB.trans (hb' j))))).trans
      (hTP j _ _ _ hCα.le ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _)))
    refine (measure_union_le _ _).trans ((add_le_add hW hA).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hexclude (ω : Config 1) (hω₁ : ω ∉ E₁) (hω₂ : ω ∉ E₂) {j : ℤ}
      (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) (hπ : IsProfileRootMinimizer μ t N ω π) :
      (⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω) ∧
      ∀ z ∈ π.support, 0 ≤ z.1 → z.1 ≤ N →
        |lineOffset t 0 z| ≤ M * B * scaleW μ N t := by
    exact profile_root_cells_control μ t hN ha hb (le_max_right _ _) (not_not.mp hω₁)
      (fun {j} ψ hψ hbot => le_of_not_gt fun h => hω₂ ⟨hbot, j, ψ, hψ, h⟩) π hπ
  by_cases hclose : (N : ℝ) ≤ 4 * s
  · refine (measure_mono (profile_root_close_subset μ t hs hclose hM hb
      (hwgrowth t ht s N hs hs') E₁ E₂
      (fun ω h₁ h₂ {j} π hπ => (hexclude ω h₁ h₂ (j := j) π hπ).2))).trans ?_
    exact profile_root_union_bound P (by positivity) (by positivity) (Real.exp_nonneg _)
      (by dsimp [Ctot]; linarith) htail₁ htail₂
  have hN₂ : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith [lt_of_not_ge hclose])
  refine (measure_mono (t := (E₁ ∪ E₂) ∪ ⋃ j, E₃ j) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add htail₁ htail₂)) (htail₃ hN₂)).trans ?_))
  · rintro ω ⟨j, π, hπ, z, hz, hz₀, hzN, hbad⟩
    by_contra hout
    obtain ⟨hbot, hcoarse⟩ :=
      hexclude ω (fun h => hout (Or.inl (Or.inl h))) (fun h => hout (Or.inl (Or.inr h))) π hπ
    apply profile_root_no_dyadic_exit μ t π hπ hbot ht hs hclose hb hM hlam hq hu hε
      hCW hC₄ hc₀ hcJ hδ (hlo t ht) (hg t ht) (hwgrowth t ht) (hshrink t ht)
      (fun u' hu' hu'' => ⟨((hpowers t ht).1 u' hu' hu'').2.2.1,
        ((hpowers t ht).1 u' hu' hu'').2.2.2.2.1⟩)
      (fun u' v' h₀ h₁ h₂ => ((hpowers t ht).2.1 u' v' h₀ h₁ h₂).2)
      (fun l hl v hv hsmall => ((hprofile t ht l hl).1 v hv hsmall).1)
      herr hcoarse hz hz₀ hzN hbad Z₁ Z₂ (fun n => hZ₁₀ n ω) (fun n => hZ₂₀ n ω)
      hα hα' humin he
      ((le_max_right Bα R₀).trans ((le_max_left _ _).trans hB))
      ((le_max_right 1 _).trans ((le_max_right _ _).trans hB)) hcoef (hjensen t ht)
    · intro n
      exact not_not.mp (fun h => hout (Or.inr (mem_iUnion.mpr ⟨n, Or.inl h⟩)))
    · intro n h
      exact hout (Or.inr (mem_iUnion.mpr ⟨n, Or.inr h⟩))
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← add_mul]

/-- The proof of `profile_hits_of_useful_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem profile_hits_of_useful_of_inputs_core
    (h_allwalk_reducedCost_lower_of_useful : AllwalkReducedCostLowerOfUsefulInput)
    (h_profile_compact_of_useful : ProfileCompactOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_strictConvex_timeConstant_of_useful : StrictConvexTimeConstantOfUsefulInput)
    (h_scaleU_shrink_of_useful : ScaleUShrinkOfUsefulInput)
    (h_slopeCost_jensen_gap_of_useful : SlopeCostJensenGapOfUsefulInput)
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_profile_cost_window_of_useful : ProfileCostWindowOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ProfileHitsOfUsefulOfInputsConclusion P μ := by
  unfold ProfileHitsOfUsefulOfInputsConclusion
  classical
  obtain ⟨a, A, C₁, ha, hA, hC₁, hcells⟩ :=
    exists_measure_profileRoot_cells_fail h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨D, c₂, C₂, θ₂, hD, hc₂, hC₂, hθ₂, hcost⟩ :=
    exists_measure_profileRoot_total_fail h_profile_compact_of_useful h_scaleR_growth F hU P hP μ hμ
  obtain ⟨q, hq, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 2 (by norm_num)
  have hlo (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℝ) (hs : 1 ≤ s) : q ≤ scaleR μ s t :=
    (le_mul_of_one_le_right hq.le (Real.one_le_rpow hs (by norm_num))).trans
      (hgrowth t (ht.trans (by norm_num)) 1 s le_rfl hs).2.2
  have hg (t : ℝ) (ht : |t| ≤ 5 / 4) (r s : ℝ) (hr : 1 ≤ r) (hs : r ≤ s) :=
    (hgrowth t (ht.trans (by norm_num)) r s hr hs).2.1
  have hwgrowth (t : ℝ) (ht : |t| ≤ 5 / 4) (r s : ℝ) (hr : 1 ≤ r) (hs : r ≤ s) :
      scaleW μ s t ≤ s / r * scaleW μ r t := by
    have hQ : 0 ≤ scaleR μ s t := (hq.trans_le (hlo t ht s (hr.trans hs))).le
    have hh' := pow_le_pow_left₀ hQ (hg t ht r s hr hs) 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ r))] at hh'
    exact hh'
  have hC1 : IsC1HolderOnCircle μ (1 / 2) :=
    regDouble_circle_of_quarter_power μ (timeConstant_swap F P hP μ hμ)
      (timeConstant_refl F P hP μ hμ) hq
      (fun N hN t ht => (hgrowth t ht 1 N le_rfl (by exact_mod_cast hN)).2.2)
  obtain ⟨ρ, s₀, hρ, hρ', hs₀, hshrink⟩ := h_scaleU_shrink_of_useful F hU P hP μ hμ
  let lam := (1 + 1 / ρ) / 2
  have hlam : 1 < lam := by
    dsimp [lam]
    have h := (lt_div_iff₀ hρ).2 (show (1 : ℝ) * ρ < 1 by simpa only [one_mul] using hρ')
    linarith only [h]
  let α := lam * ρ
  have hα : 0 < α := mul_pos (zero_lt_one.trans hlam) hρ
  have hα' : α < 1 := by
    have h : α = (ρ + 1) / 2 := by dsimp [α, lam]; field_simp
    rw [h]
    linarith only [hρ']
  obtain ⟨cJ, uJ, hcJ, huJ, hjensen⟩ :=
    h_slopeCost_jensen_gap_of_useful F hU P hP μ hμ (1 - α) 6 (by linarith) (by norm_num)
  obtain ⟨_, p, β₀, β₁, _, C₄, u₄, _, _, hβ₀, hβ₁, hβ₁', _, hC₄, hu₄, hpowers⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨p₀, _, c₀, _, u₀, hp₀, _, hc₀, _, hu₀, hprofile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  obtain ⟨u, hu, hwindow⟩ :=
    exists_measure_profileRoot_windows h_profile_cost_window_of_useful F hU P hP μ hμ
  let J := 4 * C₄ ^ 2 * (6 : ℝ) ^ p
  have hJ : 0 < J := by dsimp [J]; positivity
  let ε := cJ / (12 * J)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcoef : ε * (3 * J) + 3 * (cJ / 10) < cJ := by
    have h : ε * (3 * J) = cJ / 4 := by dsimp [ε]; field_simp; ring
    linarith only [h, hcJ]
  obtain ⟨cW, CW, θW, hcW, hCW, hθW, hwin⟩ := hwindow ε hε
  obtain ⟨δ, R₀, hδ, hR₀, herr⟩ :=
    profileRoot_eventually_window_error hCW (show 0 < cJ / 10 * c₀ by positivity)
      (show 0 < p₀ by linarith)
  let umin := min u (min uJ (min (u₄ / 6) u₀))
  have humin : 0 < umin := lt_min hu (lt_min huJ (lt_min (by positivity) hu₀))
  let e := min (1 / 4) (umin / 8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  let k := q ^ 2 / 4
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨_, CQ, _, hCQ, hrough⟩ := scaleRA_rough μ
  have hQ1 (t : ℝ) (ht : |t| ≤ 5 / 4) : scaleR μ 1 t ≤ 2 * CQ := by
    have H := (hrough t (ht.trans (by norm_num)) 1 1 le_rfl zero_lt_one).2
    rw [scaleRA_one] at H
    simpa only [one_pow, Real.sqrt_one, one_mul, ← two_mul, mul_one, mul_comm CQ] using H
  let G := max (C₄ * (2 * CQ)) ((C₄ * (2 * CQ)) ^ 2)
  have hG : 0 < G := (show 0 < C₄ * (2 * CQ) by positivity).trans_le (le_max_left _ _)
  have hβ : 0 ≤ β₁ := by linarith
  have hscales (t : ℝ) (ht : |t| ≤ 5 / 4) (N : ℕ) (hN : 1 ≤ N) :
      scaleR μ N t ≤ G * (N : ℝ) ^ (2 * β₁) ∧ scaleW μ N t ≤ G * (N : ℝ) ^ (2 * β₁) := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hQ := ((hpowers t ht).2.2 1 N le_rfl hn).2
    rw [div_one] at hQ
    have hQ' : scaleR μ N t ≤ (C₄ * (2 * CQ)) * (N : ℝ) ^ β₁ := by
      exact (hQ.trans (mul_le_mul_of_nonneg_left (hQ1 t ht) (by positivity))).trans_eq (by ring)
    constructor
    · exact hQ'.trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity) hG.le)
    · have h := pow_le_pow_left₀ (hq.trans_le (hlo t ht N hn)).le hQ' 2
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), mul_comm β₁] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Bα, cα, Cα, θα, hBα, hcα, hCα, hθα, hang⟩ :=
    exists_measure_profileRoot_angle_fail F hU P hP μ hμ
      (h_strictConvex_timeConstant_of_useful F hU P hP μ hμ) hC1 ha hA hC₁ hD hc₂ hC₂ hθ₂
      hG (by positivity) (by linarith) he hk hscales hcells hcost
  let M := max 1 (2 * (D + 2 * A) / a)
  have hM : 1 ≤ M := le_max_left _ _
  let B₀ := max (max Bα R₀) (max 1 ((max s₀ 4) * umin / q ^ 2))
  have hB₀ : 1 ≤ B₀ := (le_max_left 1 _).trans (le_max_right _ _)
  let d := min (min a c₂) (min cα cW)
  let θ := min (min 1 θ₂) (min θα (δ * θW))
  have hd : 0 < d := lt_min (lt_min ha hc₂) (lt_min hcα hcW)
  have hθ : 0 < θ := lt_min (lt_min zero_lt_one hθ₂) (lt_min hθα (mul_pos hδ hθW))
  obtain ⟨Csum, hCsum, hsum⟩ :=
    profileRoot_measure_geometric_union P (show 0 < 2 * CW + Cα by positivity) hd hθ hlam
  let Ctot := C₁ + C₂ + Csum
  have hCtot : 0 < Ctot := by dsimp [Ctot]; positivity
  have H (t : ℝ) (ht : |t| ≤ 5 / 4) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : 1 ≤ s)
      (hs' : s ≤ N) (B : ℝ) (hB : B₀ ≤ B) :
      P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
        IsProfileRootMinimizer μ t N ω π ∧ ∃ z ∈ π.support,
          s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
          4 * M * B * scaleW μ s t < |lineOffset t 0 z|} ≤
        ENNReal.ofReal (Ctot * Real.exp (-(d * B ^ θ))) := by
    exact profile_hits_of_useful_of_inputs_core_H P μ a A C₁ ha hC₁ hcells D c₂ C₂ θ₂ hc₂ hC₂ hθ₂
      hcost q hq hgrowth hlo hg hwgrowth ρ s₀ hρ hρ' hshrink hlam hα hα' cJ uJ hcJ huJ hjensen _ p
      β₀ β₁ _ C₄ u₄ hC₄ hu₄ hpowers p₀ _ c₀ _ u₀ hc₀ hu₀ hprofile u hu hJ hε hcoef cW CW θW hcW
      hCW hθW hwin δ R₀ hδ herr humin he Bα cα Cα θα hcα hCα hθα hang hM hB₀ hd hθ Csum hCsum hsum
      t ht N hN s hs hs' B hB
  let S := 4 * M
  have hS : 0 < S := by positivity
  refine ⟨d / S ^ θ, max Ctot (Real.exp (d * B₀ ^ θ)), θ, by positivity,
    hCtot.trans_le (le_max_left _ _), hθ, fun t ht N hN s hs hs' => ?_⟩
  exact profile_root_rescale_tail P hS hd hθ
    (fun B => {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
      IsProfileRootMinimizer μ t N ω π ∧ ∃ z ∈ π.support,
        s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧ B * scaleW μ s t < |lineOffset t 0 z|})
    (H t ht N hN s hs hs')

/-- g:hits, conditional on the published estimates for the input packets. -/
theorem profile_hits_of_useful_of_inputs
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_profile_compact_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_strictConvex_timeConstant_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_scaleU_shrink_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ s₀ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s s' : ℝ, s₀ ≤ s →
      2 * s ≤ s' → scaleU μ s' t ≤ ρ₁ * scaleU μ s t)
    (h_slopeCost_jensen_gap_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (δ C₀ : ℝ) (_hδ : 0 < δ) (_hC₀ : 1 ≤ C₀),
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l l' b a₁ a₂ : ℝ, 1 ≤ l →
      2 * l ≤ l' → l' ≤ 4 * l → 1 ≤ b → b * scaleU μ l t ≤ c₀ →
      δ * b * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ C₀ * b * scaleU μ l t →
      |a₂ - t| ≤ C₀ * b * scaleU μ l t →
      c₁ * profileE μ t l b ≤
        l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l'))
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_profile_cost_window_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
      ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
          s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
      P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
          ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx N
            j) =
              (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
            (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
              ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
            (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
          ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
            B * scaleW μ s t < |lineOffset t 0 z|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))) :=
  profile_hits_of_useful_of_inputs_core h_allwalk_reducedCost_lower_of_useful
    h_profile_compact_of_useful h_scaleR_growth h_strictConvex_timeConstant_of_useful
    h_scaleU_shrink_of_useful h_slopeCost_jensen_gap_of_useful
    h_tangent_secondDiff_scaleR_powers_of_useful h_profileE_profileK_bounds_of_useful
    h_profile_cost_window_of_useful F hU P hP μ hμ

end FPPCurvature
