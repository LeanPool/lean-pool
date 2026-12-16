/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Bootstrap
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Offsets
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Portion
import LeanPool.FPPFluctuations.Curvature.Identity.Center.StepBudget
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Dyadic
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Enclosing
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Halves
import LeanPool.FPPFluctuations.Curvature.Identity.Center.LocalTests
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Radii
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Regime
import LeanPool.FPPFluctuations.Curvature.Identity.Center.SideGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Center.TestErrors
import LeanPool.FPPFluctuations.Curvature.Identity.Center.WholeVisits
public import LeanPool.FPPFluctuations.Curvature.Identity.Center.Recursion
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The deterministic dyadic comparison and clipping at a fixed visit. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem center_window_radii {n r υ Box enlarged : ℝ} (hn : 1 ≤ n) (hr : 0 < r)
    (hScale : 1 ≤ n ^ υ) (hBox : 2 ≤ Box) (hEnlarge : Box ≤ enlarged)
    (hCap : max 6 (2 * enlarged) * (r * n ^ υ) ≤ n) :
    let N := 4 * n ^ (101 / 100 : ℝ)
    r ≤ r * n ^ υ ∧ r ≤ N / (2 * Box) ∧ r ≤ N / (2 * enlarged) ∧
      6 * (r * n ^ υ) ≤ N ∧ r ≤ N := by
  let N := 4 * n ^ (101 / 100 : ℝ)
  let s := r * n ^ υ
  let large := max 6 (2 * enlarged)
  have hrs : r ≤ s := le_mul_of_one_le_right hr.le hScale
  have hs : 0 < s := hr.trans_le hrs
  have hN : n ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) ≤ 101 / 100)
    rw [Real.rpow_one] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hLarge : 0 ≤ large := (by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left ..)
  have hFit (B : ℝ) (hB : 0 < B) (hle : B ≤ enlarged) : r ≤ N / (2 * B) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * B)).mpr
    calc
      r * (2 * B) = 2 * B * r := mul_comm _ _
      _ ≤ large * s := mul_le_mul
        ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans (le_max_right ..)) hrs hr.le hLarge
      _ ≤ N := hCap.trans hN
  have h6 : 6 * s ≤ N :=
    (mul_le_mul_of_nonneg_right (le_max_left 6 _) hs.le).trans (hCap.trans hN)
  exact ⟨hrs, hFit Box (by linarith) hEnlarge, hFit enlarged (by linarith) le_rfl, h6,
    by linarith only [hrs, hs, h6]⟩

private theorem center_dyadic_lengths {L j jBase : ℕ} {γ : ℝ}
    (hL : 0 < L) :
    let r := (2 : ℝ) ^ j * (L : ℝ)
    let bs := (2 : ℝ) ^ jBase
    let d := fun v : ℕ => (2 : ℕ) ^ (j + jBase + v)
    let l := fun v : ℕ => (d v : ℝ) * L
    (∀ v, 0 < d v) ∧ (∀ v, d (v + 1) = 2 * d v) ∧
      (∀ v, l v = (bs * r) * (2 : ℝ) ^ v) ∧ (∀ v, l (v + 1) = 2 * l v) ∧
      (∀ v, r ≤ l v) ∧ Monotone l ∧
      ∀ v, (l v / r) ^ γ = bs ^ γ * ((2 : ℝ) ^ γ) ^ v := by
  let r := (2 : ℝ) ^ j * (L : ℝ)
  let bs := (2 : ℝ) ^ jBase
  let d := fun v : ℕ => (2 : ℕ) ^ (j + jBase + v)
  let l := fun v : ℕ => (d v : ℝ) * L
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hr : 0 < r := by dsimp only [r]; positivity
  have hbs : 1 ≤ bs := one_le_pow₀ (by norm_num)
  have hdpos (v : ℕ) : 0 < d v := by dsimp [d]; positivity
  have hdNext (v : ℕ) : d (v + 1) = 2 * d v := by
    dsimp [d]
    rw [← Nat.add_assoc, pow_succ, mul_comm]
  have hlEq (v : ℕ) : l v = (bs * r) * (2 : ℝ) ^ v := by
    dsimp [l, d, bs, r]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_add]
    ring
  have hlNext (v : ℕ) : l (v + 1) = 2 * l v := by
    simp only [l, hdNext, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have hlr (v : ℕ) : r ≤ l v := by
    rw [hlEq]
    exact (le_mul_of_one_le_left hr.le hbs).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hlmon : Monotone l := by
    intro x y hxy
    rw [hlEq, hlEq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hxy) (by positivity)
  refine ⟨hdpos, hdNext, hlEq, hlNext, hlr, hlmon, fun v => ?_⟩
  change (l v / r) ^ γ = bs ^ γ * ((2 : ℝ) ^ γ) ^ v
  rw [hlEq, show bs * r * (2 : ℝ) ^ v / r = bs * (2 : ℝ) ^ v by field_simp,
    Real.mul_rpow (by positivity) (by positivity)]
  have hpow : ((2 : ℝ) ^ v) ^ γ = ((2 : ℝ) ^ γ) ^ v := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (v : ℝ) γ]
  rw [hpow]

private theorem center_directional_cut {L d : ℕ} {a b i σ : ℤ} {s : ℝ}
    (hL : 0 < (L : ℝ)) (ha : a ≤ i) (hb : i ≤ b) (hσ : σ = 1 ∨ σ = -1)
    (hd : (d : ℝ) * L ≤ s)
    (hReach : s ≤ (σ : ℝ) * (((if σ = 1 then b else a) : ℤ) - i : ℝ) * L) :
    a ≤ i + σ * (d : ℤ) ∧ i + σ * (d : ℤ) ≤ b := by
  have h := le_of_mul_le_mul_right (hd.trans hReach) hL
  rcases hσ with rfl | rfl
  · have hcast : (d : ℝ) ≤ (b : ℝ) - i := by norm_num at h ⊢; exact h
    have hbound : (d : ℤ) ≤ b - i := by exact_mod_cast hcast
    constructor <;> omega
  · have hcast : (d : ℝ) ≤ (i : ℝ) - a := by norm_num [neg_sub] at h ⊢; exact h
    have hbound : (d : ℤ) ≤ i - a := by exact_mod_cast hcast
    constructor <;> omega

private theorem center_coarse_slope_budget (μ : PtNorm 1) {t l lmax r p γ D' X J T G u n ξ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r) (hl : 0 < l) (hlmax : l ≤ lmax)
    (hD' : 0 < D') (hp : 1 ≤ p) (hX : 0 ≤ X) (hu : 0 < u)
    (hParent : X ≤ T + J * ((lmax / r) ^ γ) ^ 2)
    (hrough : scaleU μ l t ≤ G ^ 2 * n ^ (-ξ))
    (hSmall : D' * ((1 + T + J * ((lmax / r) ^ γ) ^ 2) ^ p +
      ((lmax / r) ^ γ) ^ 2) * (G ^ 2 / u) * n ^ (-ξ) ≤ 1) :
    D' * ((1 + X) ^ p + ((l / r) ^ γ) ^ 2) * scaleU μ l t ≤ u := by
  have hOrder :=
    Real.rpow_le_rpow (div_nonneg hl.le hr.le) (div_le_div_of_nonneg_right hlmax hr.le) hγ.le
  refine center_small_step_budget hD'.le hp hX (Real.rpow_nonneg (by positivity) _)
    hOrder hParent (scaleU_pos μ hl t).le hrough ?_
  let A := D' * ((1 + (T + J * ((lmax / r) ^ γ) ^ 2)) ^ p + ((lmax / r) ^ γ) ^ 2)
  change A * (G ^ 2 * n ^ (-ξ)) ≤ u
  have h := mul_le_mul_of_nonneg_right hSmall hu.le
  rw [one_mul] at h
  refine le_trans ?_ (show A * (G ^ 2 / u) * n ^ (-ξ) * u ≤ u by
    simpa only [A, add_assoc] using h)
  exact le_of_eq (by field_simp)

/-- The rough envelopes at all lags before the dyadic comparison. -/
abbrev CenterRoughResponseInput (μ : PtNorm 1) (roughLower G ξ : ℝ) : Prop :=
  ∀ (s : ℝ),
    1 ≤ s →
      ∀ (t : ℝ),
        |t| ≤ 5 / 4 →
          roughLower * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t ∧
            scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧ envelopeB μ (1 / 10) 1 s t ≤ G * s ^ (1 / 2
              - ξ)

/-- Lower and upper response growth bounds in the slope chart. -/
abbrev CenterResponseGrowthInput (μ : PtNorm 1) (c : ℝ) : Prop :=
  ∀ (t : ℝ),
    |t| ≤ 5 / 4 →
      ∀ (r s : ℝ),
        1 ≤ r →
          r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- Joined tests at every sufficiently large scale. -/
abbrev CenterWindowJoinedInput (kJoin : ℕ) (μ : PtNorm 1) (c₁ uStar ε Cε lam c₂ e q γ : ℝ) : Prop :=
  ∀ (k : ℕ),
    kJoin ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 5 / 4 →
          ∀ (i₀ y₀ : ℤ) (ω : CurvatureVariance.Config 1) (r Z : ℝ),
            ↑k ^ 19 ≤ r →
              r ≤ 4 * (↑k ^ 20) ^ (101 / 100 : ℝ) →
                0 ≤ Z →
                  shellZ μ t (↑y₀ - t * (↑i₀ * ↑k ^ 19)) (k ^ 19)
                    (4 * (↑k ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam i₀ r ω ≤
                      ENNReal.ofReal Z →
                    ∀ (s : ℝ),
                      ↑k ^ 19 ≤ s →
                        s ≤ 4 * (↑k ^ 20) ^ (101 / 100 : ℝ) →
                          TestsWithError μ t (k ^ 19) (i₀ - ↑⌊s / ↑k ^ 19⌋₊) (i₀ + ↑⌊s / ↑k ^ 19⌋₊)
                            (2 * s) c₂ (uStar / 2)
                            e
                            (fun l x y ↦
                              q * (Z + Real.log (profileH μ t (↑y₀ - t * (↑i₀ * ↑k ^ 19)) s x y)) ^
                                q * chiRatio s r ^ γ *
                                  (1 + s / l) ^ γ *
                                scaleR μ l t)
                            ω

/-- The iteration bound for logarithmic error at the dyadic scales. -/
abbrev CenterDyadicIterationInput (J bγ ρ₂ H q ρ₃ : ℝ) : Prop :=
  ∀ (X : ℕ → ℝ) (M : ℕ) (a T : ℝ),
    1 ≤ a →
      0 ≤ T →
        (∀ j ≤ M, 0 ≤ X j) →
          X M ≤ T →
            (∀ j < M,
                X (j + 1) ≤ T + J * (a * bγ ^ M) ^ 2 →
                  X j ≤ ρ₂ * X (j + 1) + H * (a * bγ ^ j) * (1 + Real.log (2 + X j + X (j + 1))) ^
                    q) →
              ∀ j ≤ M, X j ≤ ρ₃ ^ (M - j) * X M + J * (a * bγ ^ j) ^ 2

/-- The geometric chopping and compactness tests. -/
abbrev CenterCompactInput (kBox : ℕ) (Box : ℝ) (μ : PtNorm 1) (c₁ uStar ε Cε lam Cbox : ℝ) : Prop :=
    ∀ k : ℕ, kBox ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * Box) →
      ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ), 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := Cbox * (1 + Z) ^ Cbox
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ Box ∧ |scaledY μ t o r x| ≤ Box
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / Box ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `Box`: heights, subwalk costs, motion
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
      →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ Box * scaleR μ r t →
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
              reducedCost μ t (deriv (slopeCost μ) t) ω π)

/-- The eventual radius bounds used for the initial and final windows. -/
abbrev CenterRadiusInput (kRadius : ℕ) (bs υ lam₁ big : ℝ) : Prop :=
  ∀ k ≥ kRadius,
    have n : ℝ := (k : ℝ) ^ 20;
    have L : ℝ := (k : ℝ) ^ 19;
    2 ≤ k ∧ 1 ≤ n ∧ bs ≤ n ^ υ ∧ 1 ≤ Real.log n ∧ (∀ (r : ℝ), 0 ≤ r → r ≤ n ^ (1 - lam₁) →
      big * (r * n ^ υ) ≤ n) ∧ 1 ≤ L

/-- The eventual small-slope estimate needed at the parent scale. -/
abbrev CenterSmallSlopeInput (kSmall : ℕ) (υ D' A₀ J γ p G us ξ : ℝ) : Prop :=
  ∀ (b : ℕ),
    kSmall ≤ b →
      ∀ (θ : ℝ),
        1 ≤ θ →
          θ ≤ 2 * (↑b ^ 20) ^ υ →
            D' * ((1 + Real.log (↑b ^ 20) ^ A₀ + J * (θ ^ γ) ^ 2) ^ p + (θ ^ γ) ^ 2) * (G ^ 2 / us)
              * (↑b ^ 20) ^ (-ξ) ≤ 1

/-- The decaying terminal error at the end of the dyadic iteration. -/
abbrev CenterTerminalInput (kTerminal : ℕ) (υ bs ρ₃ A₀ : ℝ) : Prop :=
  ∀ (b : ℕ), kTerminal ≤ b → ∀ (M : ℕ), (↑b ^ 20) ^ υ ≤ bs * 2 ^ M → ρ₃ ^ M * Real.log (↑b ^ 20) ^
    A₀ ≤ 1

/-- Height, subwalk cost, and modulus bounds for the walk at a fixed visit. -/
abbrev CenterVisitConclusion (μ : PtNorm 1) (c₁ uStar ε Cε lam lam₁ lam₂ υ B Z R A₀ Cfinal : ℝ)
    (k₀ : ℕ) : Prop :=
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂,
    ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀
          ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
      ∀ (a b : ℤ) (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) a y)
          (cutSite ((k ^ 19)) b w)), IsLayeredWalk ((k ^ 19)) a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        cutReduced μ t ((k ^ 19)) ω a b y w + ((B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t : ℝ) :
        EReal) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let o := cutSite ((k ^ 19)) i₀ y₀
      let sStar : ℝ := r * ((k : ℝ) ^ 20) ^ υ
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * sStar ≤ (σ * ((if σ = 1 then b else a) - i') * (k ^ 19) : ℝ) →
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤ 2 * sStar
        →
          |lineOffset t 0 (cutSite ((k ^ 19)) c (walkCutHeight ((k ^ 19)) c π) - π.getVert m₀)| ≤
            Real.log ((k : ℝ) ^ 20) ^ A₀ * scaleW μ (σ * (c - i') * (k ^ 19) : ℝ) t) →
        let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ Cfinal * (1 + Z) ^ Cfinal) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ Cfinal * (1 + Z) ^ Cfinal * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              Cfinal * (1 + Z) ^ Cfinal * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))

/-- The deterministic hypotheses and center bounds at a visit of a layered walk. -/
abbrev CenterEstimateAtVisit : Prop :=
    ∀ (μ : PtNorm 1)
     (ρ₁ : ℝ),
    let ρ₂ : ℝ := (ρ₁ + 1) / 2
    let ρ₃ : ℝ := (ρ₂ + 1) / 2
    ∀ (_ : 0 < ρ₃)
     (u₀ : ℝ)
     (ε₂ : ℝ)
     (p₀ : ℝ)
     (p : ℝ)
     (profileLower : ℝ)
     (K : ℝ)
     (profileRange : ℝ)
     (_ : p₀ ≤ p)
     (_ : CenterProfileBounds μ profileRange profileLower p₀ K p)
     (_ : 1 ≤ p)
     (ξ : ℝ)
     (roughLower : ℝ)
     (G : ℝ)
     (_ : 0 < ξ)
     (_ : CenterRoughResponseInput μ roughLower G ξ)
     (c : ℝ)
     (_ : CenterResponseGrowthInput μ c)
     (γ : ℝ)
     (_ : 0 < γ),
    let bγ : ℝ := 2 ^ γ
    let e : ℝ := min (ε₂ / 4) (1 / 20)
    ∀ (_ : 0 < e)
     (_ : e < 1 / 10)
     (Ci : ℝ)
     (l₀ : ℝ)
     (_ : CenterContractionInput μ l₀ u₀ e ρ₂ Ci)
     (c₁ : ℝ)
     (uStar : ℝ),
    let u : ℝ := uStar / 2
    let us : ℝ := min u₀ (u / 2)
    ∀ (_ : 0 < u)
     (_ : 0 < us)
     (ε : ℝ)
     (Cε : ℝ)
     (lam : ℝ)
     (lam₁ : ℝ)
     (lam₂ : ℝ)
     (υ : ℝ)
     (B : ℝ)
     (Z : ℝ)
     (R : ℝ)
     (A₀ : ℝ)
     (_ : 2 ≤ B)
     (_ : 0 ≤ Z)
     (_ : 0 < R)
     (c₂ : ℝ)
     (q : ℝ)
     (_ : 0 < c₂)
     (kJoin : ℕ)
     (_ : CenterWindowJoinedInput kJoin μ c₁ uStar ε Cε lam c₂ e q γ),
    let H₀ : ℝ := 2 + 2 * (R + 3)
    ∀ (E : ℝ)
     (_ : CenterErrorInput c H₀ q Z γ E)
     (D : ℝ)
     (H : ℝ)
     (_ : CenterStepInput μ q E c₂ K p e B D us ρ₂ Ci H)
     (J : ℝ)
     (_ : CenterDyadicIterationInput J bγ ρ₂ H q ρ₃),
    let D' : ℝ := max D 1
    ∀ (_ : 0 < D')
     (_ : 1 ≤ D')
     (jBase : ℕ)
     (_ : B < 2 ^ jBase),
    let bs : ℝ := 2 ^ jBase
    ∀ (_ : 1 ≤ bs),
    let aa : ℝ := bs ^ γ
    ∀ (_ : 1 ≤ aa),
    let V : ℝ := 1 + J * aa ^ 2
    ∀ (_ : 0 < V),
    let Box : ℝ := max (1 + bs) (R + bs * V)
    ∀ (_ : 2 ≤ Box)
     (Cbox : ℝ)
     (kBox : ℕ)
     (_ : CenterCompactInput kBox Box μ c₁ uStar ε Cε lam Cbox),
    let Box' : ℝ := max Box (Cbox * (1 + Z) ^ Cbox + B)
    ∀ (Cfinal : ℝ)
     (kFinal : ℕ)
     (_ : CenterCompactInput kFinal Box' μ c₁ uStar ε Cε lam Cfinal)
     (kLayer : ℕ)
     (_ : ∀ k ≥ kLayer,
        have L : ℝ := (k : ℝ) ^ 19;
        2 ≤ k ∧ l₀ ≤ L ∧ 1 ≤ c * L ^ (1 / 4 : ℝ) ∧ 1 / 2 ≤ u / 2 * L),
    let big : ℝ := max 6 (2 * Box')
    ∀ (kRadius : ℕ)
     (_ : CenterRadiusInput kRadius bs υ lam₁ big)
     (kTerminal : ℕ)
     (_ : CenterTerminalInput kTerminal υ bs ρ₃ A₀)
     (kSmall : ℕ)
     (_ : CenterSmallSlopeInput kSmall υ D' A₀ J γ p G us ξ),
    let k₀ : ℕ := max kJoin (max kBox (max kFinal (max kLayer (max kRadius (max kTerminal
      kSmall)))))
    CenterVisitConclusion μ c₁ uStar ε Cε lam lam₁ lam₂ υ B Z R A₀ Cfinal k₀

/-- Apply the dyadic recursion and clip the walk at the prescribed visit. -/
theorem center_estimate_at_visit : CenterEstimateAtVisit := by
  intro μ ρ₁ ρ₂ ρ₃ hρ₃ u₀ ε₂ p₀ p profileLower K profileRange hp hProfile hp₁ ξ
    roughLower G hξ hRough c hGrowth γ hγ bγ e he he' Ci l₀ hContract c₁ uStar u us hu hus ε
      Cε lam
    lam₁ lam₂ υ B Z R A₀ hB hZ hR c₂ q hc₂ kJoin hJoin H₀ E hErrors D H hStep J hDyadic D' hD' hD'₁
    jBase hjBase bs hbs aa haa V hV Box hBox Cbox kBox hBoxTest Box' Cfinal kFinal hFinal kLayer
    hLayer big kRadius hRadius kTerminal hTerminal kSmall hSmall k₀ k hk t ht j hj i₀ y₀ ω
    hshell a b y w π hπ hslack m₀ i' hm₀ hcol₀
  dsimp only
  intro hTime hHeight σ hσ hReach hOffset
  let L : ℕ := k ^ 19
  let n := (k : ℝ) ^ 20
  let r := (2 : ℝ) ^ j * (L : ℝ)
  let sStar := r * n ^ υ
  let N := 4 * n ^ (101 / 100 : ℝ)
  let o := cutSite L i₀ y₀
  let h := (y₀ : ℝ) - t * ((i₀ : ℝ) * L)
  let hgt := fun z : Vertex 1 => lineOffset t h z
  let Q := fun l => scaleR μ l t
  let W := fun l => scaleW μ l t
  have hKbounds : kJoin ≤ k ∧ kBox ≤ k ∧ kFinal ≤ k ∧ kLayer ≤ k ∧ kRadius ≤ k ∧
      kTerminal ≤ k ∧ kSmall ≤ k := by dsimp only [k₀] at hk; simpa only [max_le_iff] using hk
  obtain ⟨hk₂, hl₀L, hQL₁, hRound⟩ := hLayer k hKbounds.2.2.2.1
  obtain ⟨_, hn, hbsn, hlogn, hrCap, _⟩ := hRadius k hKbounds.2.2.2.2.1
  obtain ⟨hL₁, hLr, _, hrn⟩ := center_radii_bounds (show 1 ≤ k by omega) hj
  have hL : 1 ≤ L := by
    exact_mod_cast (show (1 : ℝ) ≤ (L : ℝ) by simpa only [L, Nat.cast_pow] using hL₁)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLr' : (L : ℝ) ≤ r := by simpa only [r, L, Nat.cast_pow] using hLr
  have hr₁ : 1 ≤ r := (by exact_mod_cast hL : (1 : ℝ) ≤ L).trans hLr'
  have hr := zero_lt_one.trans_le hr₁
  have hCap : big * sStar ≤ n := hrCap r hr.le (by simpa only [r, L, Nat.cast_pow] using hrn)
  obtain ⟨hrs, hBoxRadius, hFinalRadius, h6s, hrN⟩ :=
    center_window_radii hn hr (hbs.trans hbsn) hBox (le_max_left ..) hCap
  have hGrowth' (d l : ℝ) (hd : 1 ≤ d) (hdl : d ≤ l) :
      c * (l / d) ^ (1 / 10 : ℝ) * Q d ≤ Q l ∧ Q l ≤ Real.sqrt (l / d) * Q d :=
    ⟨(hGrowth t ht d l hd hdl).1, (hGrowth t ht d l hd hdl).2.1⟩
  have hQpos (l : ℝ) (hl : 1 ≤ l) : 0 < Q l := (Provider.scaleR_spec μ (zero_lt_one.trans_le hl)
    t).1
  have hQL : 1 ≤ Q L := by
    exact hQL₁.trans (by simpa only [L, Nat.cast_pow] using
      (hGrowth t ht ((k : ℝ) ^ 19) ((k : ℝ) ^ 19) hL₁ le_rfl).2.2)
  have hQl (l : ℝ) (hl : (L : ℝ) ≤ l) : 1 ≤ Q l := hQL.trans (scaleR_mono μ hLpos hl t)
  have hWl (l : ℝ) (hl : (L : ℝ) ≤ l) : 1 ≤ W l := one_le_pow₀ (hQl l hl)
  have hSlopeRough (l : ℝ) (hl : (L : ℝ) ≤ l) : scaleU μ l t ≤ G ^ 2 * n ^ (-ξ) :=
    center_rough_slope μ t hξ (show 1 ≤ k by omega) (by simpa only [L, Nat.cast_pow] using hl)
      ((hRough l ((by exact_mod_cast hL : (1 : ℝ) ≤ L).trans hl) t ht).2.1.trans
        (hRough l ((by exact_mod_cast hL : (1 : ℝ) ≤ L).trans hl) t ht).2.2)
  have hshell' : shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) (k ^ 19)
      (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam i₀ r ω ≤ ENNReal.ofReal Z := by
    simpa only [r, L, Nat.cast_pow] using hshell
  have hTests (s : ℝ) (hs : (L : ℝ) ≤ s) (hs' : s ≤ N) :
      TestsWithError μ t L (i₀ - ⌊s / (L : ℝ)⌋₊) (i₀ + ⌊s / (L : ℝ)⌋₊) (2 * s) c₂ u e
        (fun l x y => q * (Z + Real.log (profileH μ t h s x y)) ^ q *
          chiRatio s r ^ γ * (1 + s / l) ^ γ * Q l) ω := by
    simpa only [L, r, N, n, h, Q, u, Nat.cast_pow] using hJoin k hKbounds.1 t ht i₀ y₀ ω r Z
      (by simpa only [L, Nat.cast_pow] using hLr') hrN hZ hshell' s
      (by simpa only [L, Nat.cast_pow] using hs) hs'
  have hTime' : |scaledU o r (π.getVert m₀)| ≤ 1 := by
    simpa only [r, o, L, Nat.cast_pow] using hTime
  have hHeight' : |scaledY μ t o r (π.getVert m₀)| ≤ R := by
    simpa only [r, o, L, Nat.cast_pow] using hHeight
  have hVisitHeight : |hgt (π.getVert m₀)| ≤ R * W r := by
    rw [center_offset_eq_scaled μ t L i₀ y₀ hr]
    exact mul_le_mul_of_nonneg_right hHeight' (scaleW_pos μ hr t).le
  have hcol : (π.getVert m₀).1 = i' * (L : ℤ) := by simpa only [L, Nat.cast_pow] using hcol₀
  have hv₀ : π.getVert m₀ = cutSite L i' ((π.getVert m₀).2 0) := by
    exact Prod.ext hcol (funext fun q => by rw [Subsingleton.elim q 0]; rfl)
  obtain ⟨ha', hb'⟩ := center_visit_cut_bounds hL π hπ hcol
  let reverse := decide (σ = -1)
  have hsign : σ = if reverse then (-1 : ℤ) else 1 := by rcases hσ with rfl | rfl <;> decide
  let d := fun v : ℕ => (2 : ℕ) ^ (j + jBase + v)
  let l := fun v : ℕ => (d v : ℝ) * L
  have hLengths := center_dyadic_lengths (j := j) (jBase := jBase) (γ := γ)
    (L := L) (by omega)
  have hdpos (v : ℕ) : 0 < d v := hLengths.1 v
  have hdNext (v : ℕ) : d (v + 1) = 2 * d v := hLengths.2.1 v
  have hlEq (v : ℕ) : l v = bs * r * (2 : ℝ) ^ v := hLengths.2.2.1 v
  have hlNext (v : ℕ) : l (v + 1) = 2 * l v := hLengths.2.2.2.1 v
  have hlr (v : ℕ) : r ≤ l v := hLengths.2.2.2.2.1 v
  have hlmon : Monotone l := hLengths.2.2.2.2.2.1
  have hfac (v : ℕ) : (l v / r) ^ γ = aa * bγ ^ v := hLengths.2.2.2.2.2.2 v
  obtain ⟨M, hTermLo, hTermHi⟩ := center_exists_dyadic_terminal (show 0 < bs * r by positivity)
    (mul_le_mul_of_nonneg_right hbsn hr.le |>.trans_eq (mul_comm ..))
  rw [← hlEq] at hTermLo hTermHi
  let cut := fun v : ℕ => i' + σ * (d v : ℤ)
  let site := fun v : ℕ => cutSite L (cut v) (walkCutHeight L (cut v) π)
  let X := fun v : ℕ => |lineOffset t 0 (site v - π.getVert m₀)| / W (l v)
  have hLag (v : ℕ) : (σ * ((cut v : ℝ) - i') * (L : ℝ) : ℝ) = l v := by
    rcases hσ with rfl | rfl <;> simp only [cut, l, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_one, Int.cast_neg] <;> ring
  have hX (v : ℕ) (_hv : v ≤ M) : 0 ≤ X v :=
    div_nonneg (abs_nonneg _) (scaleW_pos μ (hr.trans_le (hlr v)) t).le
  have hXM : X M ≤ Real.log n ^ A₀ := by
    have hLag' : (σ * ((cut M : ℝ) - i') * (k : ℝ) ^ 19 : ℝ) = l M := by
      simpa only [L, Nat.cast_pow] using hLag M
    have hh := hOffset (cut M) (by rw [hLag']; simpa only [r, L, Nat.cast_pow] using hTermLo)
      (by rw [hLag']; simpa only [r, L, Nat.cast_pow] using hTermHi)
    rw [hLag'] at hh
    exact (div_le_iff₀ (scaleW_pos μ (hr.trans_le (hlr M)) t)).mpr hh
  have hReach' :
      2 * sStar ≤ (σ : ℝ) * (((if σ = 1 then b else a) : ℤ) - i' : ℝ) * L := by
    rcases hσ with rfl | rfl <;> simpa only [sStar, r, n, L, Nat.cast_pow] using hReach
  have hCuts (v : ℕ) (hv : v ≤ M) : a ≤ cut v ∧ cut v ≤ b :=
    center_directional_cut hLpos ha' hb' hσ ((hlmon hv).trans hTermHi) hReach'
  have hex (v : ℕ) (hv : v ≤ M) :=
    center_walkCutHeight_spec_closed (by omega : 0 < L) π hπ (hCuts v hv).1 (hCuts v hv).2
  choose ix hIxLen hIxSite hIxBefore hIxAfter using hex
  have hSlack' : (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) ≤
      cutReduced μ t L ω a b y w + ((B * Q r : ℝ) : EReal) := by
    simpa only [Q, r, L, Nat.cast_pow] using hslack
  have hθ (v : ℕ) : 1 ≤ l v / r := (one_le_div hr).mpr (hlr v)
  have hθM : l M / r ≤ 2 * n ^ υ := by
    apply (div_le_iff₀ hr).mpr
    linarith only [hTermHi]
  have hTerminal' : ρ₃ ^ M * Real.log n ^ A₀ ≤ 1 := hTerminal k hKbounds.2.2.2.2.2.1 M
    (by
      have hh := hTermLo
      rw [hlEq] at hh
      exact le_of_mul_le_mul_left (show r * n ^ υ ≤ r * (bs * 2 ^ M) by linarith only [hh]) hr)
  have hSmallStep (v : ℕ) (hv : v < M)
      (hParent : X (v + 1) ≤ Real.log n ^ A₀ + J * (aa * bγ ^ M) ^ 2) :
      D' * ((1 + X (v + 1)) ^ p + ((l v / r) ^ γ) ^ 2) * scaleU μ (l v) t ≤ us := by
    rw [← hfac M] at hParent
    exact center_coarse_slope_budget μ hγ hr (hr.trans_le (hlr v)) (hlmon hv.le) hD' hp₁
      (hX (v + 1) hv) hus hParent (hSlopeRough _ (hLr'.trans (hlr v)))
      (hSmall k hKbounds.2.2.2.2.2.2 (l M / r) (hθ M) hθM)
  have hTotalSlope (v : ℕ) (hv : v < M) (hSmall :
      D' * ((1 + X (v + 1)) ^ p + ((l v / r) ^ γ) ^ 2) * scaleU μ (l v) t ≤ us) :
      X (v + 1) * W (l (v + 1)) ≤ u * (2 * l v) := by
    rw [hlNext]
    exact center_parent_slope_bound μ t (hr.trans_le (hlr v)) hD'₁ hp₁ (hX (v + 1) hv)
      ((min_le_right u₀ (u / 2)).trans (by linarith only [hu])) hSmall
  have hRec (v : ℕ) (hv : v < M)
      (hParent : X (v + 1) ≤ Real.log n ^ A₀ + J * (aa * bγ ^ M) ^ 2) :
      X v ≤ ρ₂ * X (v + 1) + H * (aa * bγ ^ v) *
        (1 + Real.log (2 + X v + X (v + 1))) ^ q := by
    exact center_dyadic_recursion μ ρ₁ u₀ ε₂ p₀ p profileLower K profileRange hProfile
      hp₁ c γ hγ he he' Ci l₀ hContract uStar υ B Z R A₀ hB hR c₂ q hc₂ E hErrors D H hStep J jBase
        k t ht
      j i₀ y₀ ω a b y w π hπ m₀ i' ha' hb' hm₀ σ hσ hl₀L hRound hL hLr' hr₁ hr h6s
      hGrowth' hQpos hQl hWl
      hTests hTime' hVisitHeight hcol hv₀ hdpos hdNext hlNext hlr hlmon hfac M hTermHi hX hCuts
      ix hIxLen hIxSite hIxBefore hIxAfter hSlack' hθ hSmallStep hTotalSlope v hv hParent
  have hDX := hDyadic X M aa (Real.log n ^ A₀) haa
    (Real.rpow_nonneg (Real.log_nonneg hn) _) hX hXM hRec 0 (Nat.zero_le _)
  have hX0 : X 0 ≤ V := by
    rw [Nat.sub_zero, pow_zero, mul_one] at hDX
    have hh := (mul_le_mul_of_nonneg_left hXM (pow_nonneg hρ₃.le M)).trans hTerminal'
    dsimp [V]
    linarith only [hDX, hh]
  have hBoxT := hBoxTest k hKbounds.2.1 t ht r
    (by simpa only [L, Nat.cast_pow] using hLr') hBoxRadius i₀ y₀ ω Z hZ hshell'
  have hFinalT := hFinal k hKbounds.2.2.1 t ht r
    (by simpa only [L, Nat.cast_pow] using hLr') hFinalRadius i₀ y₀ ω Z hZ hshell'
  have hResult := center_clip_at_base_visit μ t ω hL π hπ hm₀ hcol hv₀ σ hσ (hdpos 0) hr hbs hV.le
    hjBase
    (by change l 0 = bs * r; rw [hlEq, pow_zero, mul_one]) (hlr 0) hTime' hHeight' hX0 (hCuts 0
      (Nat.zero_le M))
    (hIxLen 0 (Nat.zero_le M)) (hIxSite 0 (Nat.zero_le M))
    (hIxBefore 0 (Nat.zero_le M)) (hIxAfter 0 (Nat.zero_le M)) hSlack'
    (fun i j y w hi hj hs => by
      exact (hBoxT.1 i j y w hi hj (by simpa only [L, Nat.cast_pow] using hs)).1)
    (fun a b x y p hp hx hy hcost => by
      simpa only [L, Nat.cast_pow, o] using hFinalT.2.1 a b x y p hp hx hy hcost)
  simpa only [o, r, L, Nat.cast_pow] using hResult

end FPPCurvature
