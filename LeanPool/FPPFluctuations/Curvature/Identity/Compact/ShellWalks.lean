/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Coefficients
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition l:compact (2) and the short-walk lower bounds from the shell hypothesis. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The walk and short-cost parts of l:compact, from the published joined tests and growth bounds.
-/
theorem compact_walk_and_short_of_shellZ_le_of_inputs
    (h_joinedTests_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
          (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ π.length →
            |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
              |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
      -- (l:short) lower bounds on walks between sites of the square
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y →
          -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
          ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
            -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
              reducedCost μ t (deriv (slopeCost μ) t) ω π) := by
  intro c₁ uStar hc₁ huStar huStar'
  let γ : ℝ := 1 / 100
  let ε' : ℝ := 1 / 20
  obtain ⟨ε₀, hε₀, hJ⟩ :=
    h_joinedTests_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
      γ ε' (by norm_num [γ]) (by norm_num [γ]) (by norm_num [ε']) (by norm_num [ε'])
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hJ⟩ := hJ ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' B hB
  obtain ⟨a, C, ha, hC, k₀, hJ⟩ := hJ lam hlam hlam'
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let D := B + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨K, hK, hscale⟩ := compact_scaleR_upper (D := 2 * D) hc
  let H₀ := 2 + 2 / c ^ 2
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith only [show 0 ≤ 2 / c ^ 2 by positivity]
  obtain ⟨E₀, hE₀, hErr⟩ := compact_joined_error hC hD
    (show 0 < γ by norm_num [γ]) (by norm_num [γ]) hK hH₀
  have hHD : 0 < 2 * D := by linarith
  have hBa : 0 ≤ B := by linarith
  obtain ⟨J, hJpos, hcoeff⟩ := compact_walk_coefficients (B₀ := B) hHD ha hK hBa
  let CB := max (J * (1 + E₀) ^ 2) (2 * C)
  have hCB : 0 < CB := (mul_pos hJpos (by positivity)).trans_le (le_max_left ..)
  refine ⟨CB, hCB, max 2 k₀, ?_⟩
  intro k hk t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  dsimp only
  let L : ℕ := k ^ 19
  let o := cutSite L i₀ y₀
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let s := D * r
  let i : ℤ := i₀ - ⌊s / (L : ℝ)⌋₊
  let j : ℤ := i₀ + ⌊s / (L : ℝ)⌋₊
  let h := (y₀ : ℝ) - t * ((i₀ : ℝ) * L)
  let E := fun l x y => C * (Z + Real.log (profileH μ t h s x y)) ^ C *
    chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t
  let Q := scaleR μ r t
  let Y := scaledY μ t o r
  let X := scaledU o r
  let Cst := CB * (1 + Z) ^ CB
  have hk2 : 2 ≤ k := (le_max_left ..).trans hk
  have hL : 1 ≤ L := one_le_pow₀ (by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLr : (L : ℝ) ≤ r := by simpa only [L, Nat.cast_pow] using hrL
  have hr₁ := hL₁.trans hLr
  have hrpos := zero_lt_one.trans_le hr₁
  have hrN' : r ≤ N / (2 * B) := hrN
  have hsN : s ≤ N := by
    have hh := (le_div_iff₀ (show 0 < 2 * B by linarith)).mp hrN'
    dsimp [s, D]
    nlinarith only [hh, mul_nonneg (show 0 ≤ B - 2 by linarith) hrpos.le]
  have hrs : r ≤ s := le_mul_of_one_le_left hrpos.le hD
  have htest : TestsWithError μ t L i j (2 * D * r) a (uStar / 2) ε' E ω := by
    rw [mul_assoc]
    simpa only [L, Nat.cast_pow, i, j, s, E, h] using hJ k ((le_max_right ..).trans hk) t ht i₀ y₀
      ω r Z
      hrL (hrs.trans hsN) hZ hshell s (hrL.trans hrs) hsN
  have hqpos (l : ℝ) (hl : 1 ≤ l) : 0 < scaleR μ l t :=
    (mul_pos hc (by positivity : 0 < l ^ (1 / 4 : ℝ))).trans_le ((hg t ht l l hl le_rfl).2.2)
  have hQ : 0 < Q := hqpos r hr₁
  have hgrowth : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t :=
    fun l s hl hls => ⟨(hg t ht l s hl hls).1, (hg t ht l s hl hls).2.1⟩
  have hqup := hscale (fun l => scaleR μ l t) r hr₁ hQ hgrowth
  have hcQ : c * Q ≤ scaleR μ s t := by
    have hh := hgrowth r s hr₁ hrs
    exact (show c * Q ≤ c * (s / r) ^ (1 / 10 : ℝ) * Q by
      have hp := Real.one_le_rpow ((one_le_div hrpos).mpr hrs) (by norm_num : 0 ≤ (1 / 10 : ℝ))
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le) hQ.le]).trans
        hh.1
  let T := 1 + E₀ * (1 + Z) ^ C
  have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (by positivity)
  have hE (M l : ℝ) (hM : 0 ≤ M) (hl : (L : ℝ) ≤ l) (hl' : l ≤ 2 * D * r)
      (x y : Vertex 1) (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
      E l x y ≤ T * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * Q := by
    refine (hErr μ t h Z r o hrpos hZ hQ hqup
      (fun m hm x y hx hy => compact_profileH_bound μ t r s L i₀ y₀ hc hQ hcQ hm hx hy)
      M l hM (hL₁.trans hl) hl' x y hx hy).trans ?_
    have hlpos : 0 < l := zero_lt_one.trans_le (hL₁.trans hl)
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨hspan, hwin⟩ := compact_square_window hL hLr hB i₀ y₀
  change ((j : ℝ) - i) * L ≤ 2 * s at hspan
  rw [← mul_assoc] at hspan
  obtain ⟨hwalk, hshort⟩ := compact_walk_bounds_of_tests
    (o := o) hL hrpos hLr (by linarith : 1 ≤ 2 * D) ha (zero_le_one.trans hT) hK
    (mul_nonneg hBa (zero_le_one.trans hT)) hspan htest hqpos hqup hE
  have hCst : J * T ^ 2 ≤ Cst := by
    have hZ₁ : 1 ≤ 1 + Z := by linarith
    have hp : 1 ≤ (1 + Z) ^ C := Real.one_le_rpow hZ₁ hC.le
    have htbound : T ≤ (1 + E₀) * (1 + Z) ^ C := by dsimp [T]; linarith only [hp]
    calc
      _ ≤ J * ((1 + E₀) * (1 + Z) ^ C) ^ 2 := by gcongr
      _ = (J * (1 + E₀) ^ 2) * (1 + Z) ^ (2 * C) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + Z),
          show C * (↑(2 : ℕ) : ℝ) = 2 * C by norm_num; ring, mul_assoc]
      _ ≤ _ := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le hZ₁ (le_max_right ..))
        (by positivity) hCB.le
  obtain ⟨hM, hA, hV, hS, hS'⟩ := hcoeff T hT
  have hwindow {a b : ℤ} {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
      (hπ : IsLayeredWalk L a b π) (hx : |X x| ≤ B) (hy : |X y| ≤ B) :
      IsLayeredWalk L i j π := compact_layered_in_window hL π hπ (hwin x hx).1 (hwin y hy).2
  have hBT : B ≤ B * T := le_mul_of_one_le_right hBa hT
  constructor
  · intro a b x y π hπ hx hy hcost
    obtain ⟨hh, hs, hv⟩ := hwalk π (hwindow π hπ hx.1 hy.1) (hx.2.trans hBT) (hy.2.trans hBT)
      (hcost.trans (mul_le_mul_of_nonneg_right hBT hQ.le))
    refine ⟨fun z hz => (hh z hz).trans (hM.trans hCst), ?_, ?_⟩
    · intro i j hij _
      exact (hs i j hij).trans (mul_le_mul_of_nonneg_right (hA.trans hCst) hQ.le)
    · intro i j _ _ v hv' hgap
      have hp : 0 ≤ (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) :=
        Real.rpow_nonneg (add_nonneg ((abs_nonneg _).trans hgap) (by positivity)) _
      simpa only [L, Nat.cast_pow] using
        (hv i j v hv' hgap).trans (mul_le_mul_of_nonneg_right (hV.trans hCst) hp)
  · intro a b x y π hπ hx hy
    obtain ⟨hh, hs⟩ := hshort π (hwindow π hπ hx.1 hy.1) (hx.2.trans hBT) (hy.2.trans hBT)
    refine ⟨(neg_le_neg (mul_le_mul_of_nonneg_right (hS.trans hCst) hQ.le)).trans hh, ?_⟩
    intro v _ hgap
    have hp : 0 ≤ (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) :=
      Real.rpow_nonneg (add_nonneg ((abs_nonneg _).trans hgap) (by positivity)) _
    simpa only [L, Nat.cast_pow] using
      (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hS'.trans hCst) hp) hQ.le)).trans (hs v hgap)

end FPPCurvature
