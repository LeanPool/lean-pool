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
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Offsets
import LeanPool.FPPFluctuations.Curvature.Identity.Center.StepBudget
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Halves
import LeanPool.FPPFluctuations.Curvature.Identity.Center.LocalTests
import LeanPool.FPPFluctuations.Curvature.Identity.Center.SideGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale


/-! The local cost comparison for a step of the center iteration. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem center_oriented_window {L d dNext : ℕ} {i₀ i' σ : ℤ}
    (hL : 0 < L) (hd : 0 < d) (hNext : dNext = 2 * d) (hσ : σ = 1 ∨ σ = -1)
    (hnear : i₀ - d ≤ i' ∧ i' ≤ i₀ + d) :
    let reverse := decide (σ = -1)
    let l := (d : ℝ) * L
    let A := i₀ - (⌊3 * l / (L : ℝ)⌋₊ : ℤ)
    let B := i₀ + (⌊3 * l / (L : ℝ)⌋₊ : ℤ)
    let cut := i' + σ * (dNext : ℤ)
    let i := if reverse then cut else i'
    let m := i' + σ * (d : ℤ)
    let j := if reverse then i' else cut
    (A ≤ if reverse then i else i - 1) ∧ (if reverse then j + 1 else j) ≤ B ∧
      i < m ∧ m < j ∧ ((m : ℝ) - i) * L = l ∧ ((j : ℝ) - m) * L = l := by
  subst dNext
  rcases hσ with rfl | rfl
  · simpa only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
      show decide ((1 : ℤ) = -1) = false by decide, Bool.false_eq_true, ite_false, one_mul]
      using center_dyadic_window hL hd hnear false
  · simpa only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
      show decide ((-1 : ℤ) = -1) = true by decide, decide_true, ite_true, neg_one_mul,
        sub_eq_add_neg]
      using center_dyadic_window hL hd hnear true

private theorem center_joined_error_bound (μ : PtNorm 1) {t h r l d X Y R q Z E γ : ℝ}
    (hr : 1 ≤ r) (hrl : r ≤ l) (_hd : 1 ≤ d) (_hdl : d ≤ 2 * l)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : 0 ≤ R)
    (hErrors : ∀ U : ℝ, 1 ≤ U → U ≤ (2 + 2 * (R + 3)) * (2 + X + Y) →
      q * (Z + Real.log U) ^ q * chiRatio (3 * l) r ^ γ * (1 + 3 * l / d) ^ γ *
          scaleR μ d t ≤
        E * (l / r) ^ γ * (1 + Real.log (2 + X + Y)) ^ q * scaleR μ l t)
    (x y : Vertex 1)
    (hx : |lineOffset t h x| ≤ (R + 3) * (2 + X + Y) * scaleW μ l t)
    (hy : |lineOffset t h y| ≤ (R + 3) * (2 + X + Y) * scaleW μ l t) :
    q * (Z + Real.log (profileH μ t h (3 * l) x y)) ^ q * chiRatio (3 * l) r ^ γ *
        (1 + 3 * l / d) ^ γ * scaleR μ d t ≤
      E * ((l / r) ^ γ * (1 + Real.log (2 + X + Y)) ^ q) * scaleR μ l t := by
  have hl : 0 < l := zero_lt_one.trans_le (hr.trans hrl)
  obtain ⟨hLo, hHi⟩ := center_step_profileH μ t h hl (by positivity) hx hy
  have hHi' := hHi.trans (show
    2 + 2 * ((R + 3) * (2 + X + Y)) ≤ (2 + 2 * (R + 3)) * (2 + X + Y) by
      linarith only [hX, hY])
  exact (hErrors _ hLo hHi').trans_eq (by ring)

/-- Profile bounds for the center calculation. -/
abbrev CenterProfileBounds (μ : PtNorm 1) (profileRange profileLower p₀ K p : ℝ) : Prop :=
  ∀ (t : ℝ),
    |t| ≤ 5 / 4 →
      ∀ (s : ℝ),
        1 ≤ s →
          (∀ (B : ℝ),
              1 ≤ B →
                B * scaleU μ s t ≤ profileRange →
                  profileLower * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧ profileE μ t s B ≤
                    K * B ^ p * scaleR μ s t) ∧
            ∀ (y : ℝ), 0 ≤ profileK μ t s y ∧ profileK μ t s y ≤ K * (1 + |y| / scaleW μ s t) ^ p *
              scaleR μ s t

/-- The displacement contraction at each sufficiently large lag. -/
abbrev CenterContractionInput (μ : PtNorm 1) (l₀ u₀ e ρ₂ Ci : ℝ) : Prop :=
  ∀ (t : ℝ),
    |t| ≤ 5 / 4 →
      ∀ (l : ℝ),
        l₀ ≤ l →
          ∀ (w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ),
            0 ≤ E₁ →
              0 ≤ E₂ →
                0 ≤ E₃ →
                  0 ≤ b →
                    |w₁| ≤ u₀ * l →
                      |w₂| ≤ u₀ * l →
                        (1 - 3 * e) * profileK μ t l w₁ - E₁ ≤ A₁ →
                          (1 - 3 * e) * profileK μ t l w₂ - E₂ ≤ A₂ →
                            A₁ + A₂ ≤ (1 + 3 * e) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
                              |w₁| / scaleW μ l t ≤
                                ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) + Ci * (1 + (b + E₁ + E₂ +
                                  E₃) / scaleR μ l t)

/-- The error bound for the joined tests at one dyadic step. -/
abbrev CenterErrorInput (c H₀ q Z γ E : ℝ) : Prop :=
  ∀ (Q : ℝ → ℝ),
    (∀ (l : ℝ), 1 ≤ l → 0 < Q l) →
      (∀ (d l : ℝ), 1 ≤ d → d ≤ l → c * (l / d) ^ (1 / 10 : ℝ) * Q d ≤ Q l ∧ Q l ≤ √(l / d) * Q d) →
        ∀ (r l d X Y U : ℝ),
          1 ≤ r →
            r ≤ l →
              1 ≤ d →
                d ≤ 2 * l →
                  0 ≤ X →
                    0 ≤ Y →
                      1 ≤ U →
                        U ≤ H₀ * (2 + X + Y) →
                          q * (Z + Real.log U) ^ q * chiRatio (3 * l) r ^ γ * (1 + 3 * l / d) ^ γ *
                            Q d ≤
                            E * (l / r) ^ γ * (1 + Real.log (2 + X + Y)) ^ q * Q l

/-- The displacement recursion provided by the local cost estimates. -/
abbrev CenterStepInput (μ : PtNorm 1) (q E c₂ K p e B D us ρ₂ Ci H : ℝ) : Prop :=
  ∀ (t l a w₁ w₂ A₁ A₂ : ℝ),
    0 < l →
      1 ≤ scaleR μ l t →
        1 ≤ a →
          have X := |w₁| / scaleW μ l t;
          have Y := |w₁ + w₂| / scaleW μ (2 * l) t;
          have f := a * (1 + Real.log (2 + X + Y)) ^ q;
          have Err := E * f * scaleR μ l t;
          c₂ / 2 * X * scaleR μ l t - Err ≤ A₁ →
            -Err ≤ A₂ →
              0 ≤ profileK μ t (2 * l) (w₁ + w₂) →
                profileK μ t (2 * l) (w₁ + w₂) ≤ K * (1 + Y) ^ p * scaleR μ (2 * l) t →
                  A₁ + A₂ ≤ (1 + e) * profileK μ t (2 * l) (w₁ + w₂) + Err + B * scaleR μ l t →
                    D * ((1 + Y) ^ p + a ^ 2) * scaleU μ l t ≤ us →
                      (|w₁| ≤ us * l →
                          |w₂| ≤ us * l →
                            (1 - 3 * e) * profileK μ t l w₁ - (2 * Err + 2 * μ.val (pt2 0 1)) ≤ A₁ ∧
                              (1 - 3 * e) * profileK μ t l w₂ - Err ≤ A₂) →
                        (∀ (E₁ E₂ E₃ b : ℝ),
                            0 ≤ E₁ →
                              0 ≤ E₂ →
                                0 ≤ E₃ →
                                  0 ≤ b →
                                    |w₁| ≤ us * l →
                                      |w₂| ≤ us * l →
                                        (1 - 3 * e) * profileK μ t l w₁ - E₁ ≤ A₁ →
                                          (1 - 3 * e) * profileK μ t l w₂ - E₂ ≤ A₂ →
                                            A₁ + A₂ ≤ (1 + 3 * e) * profileK μ t (2 * l) (w₁ + w₂)
                                              + E₃ + b →
                                              X ≤ ρ₂ * Y + Ci * (1 + (b + E₁ + E₂ + E₃) / scaleR μ
                                                l t)) →
                          X ≤ ρ₂ * Y + H * f

/-- The family of joined tests inside the large window. -/
abbrev CenterJoinedTestInput (L : ℕ) (N : ℝ) (μ : PtNorm 1) (t : ℝ) (i₀ : ℤ) (c₂ u e q Z h r γ : ℝ)
    (Q : ℝ → ℝ) (ω : CurvatureVariance.Config 1) : Prop :=
  ∀ (s : ℝ),
    ↑L ≤ s →
      s ≤ N →
        TestsWithError μ t L (i₀ - ↑⌊s / ↑L⌋₊) (i₀ + ↑⌊s / ↑L⌋₊) (2 * s) c₂ u e
          (fun l x y ↦ q * (Z + Real.log (profileH μ t h s x y)) ^ q * chiRatio s r ^ γ * (1 + s /
            l) ^ γ * Q l) ω

/-- The local hypotheses and conclusion of a single dyadic comparison step. -/
abbrev CenterDyadicRecursion : Prop :=
    ∀ (μ : PtNorm 1)
     (ρ₁ : ℝ),
    let ρ₂ : ℝ := (ρ₁ + 1) / 2
    ∀ (u₀ : ℝ)
     (ε₂ : ℝ)
     (p₀ : ℝ)
     (p : ℝ)
     (profileLower : ℝ)
     (K : ℝ)
     (profileRange : ℝ)
     (_ : CenterProfileBounds μ profileRange profileLower p₀ K p)
     (_ : 1 ≤ p)
     (c : ℝ)
     (γ : ℝ)
     (_ : 0 < γ),
    let bγ : ℝ := 2 ^ γ
    let e : ℝ := min (ε₂ / 4) (1 / 20)
    ∀ (_ : 0 < e)
     (_ : e < 1 / 10)
     (Ci : ℝ)
     (l₀ : ℝ)
     (_ : CenterContractionInput μ l₀ u₀ e ρ₂ Ci)
     (uStar : ℝ),
    let u : ℝ := uStar / 2
    let us : ℝ := min u₀ (u / 2)
    ∀ (υ : ℝ)
     (B : ℝ)
     (Z : ℝ)
     (R : ℝ)
     (A₀ : ℝ)
     (_ : 2 ≤ B)
     (_ : 0 < R)
     (c₂ : ℝ)
     (q : ℝ)
     (_ : 0 < c₂),
    let H₀ : ℝ := 2 + 2 * (R + 3)
    ∀ (E : ℝ)
     (_ : CenterErrorInput c H₀ q Z γ E)
     (D : ℝ)
     (H : ℝ)
     (_ : CenterStepInput μ q E c₂ K p e B D us ρ₂ Ci H)
     (J : ℝ),
    let D' : ℝ := max D 1
    ∀ (jBase : ℕ),
    let bs : ℝ := 2 ^ jBase
    let aa : ℝ := bs ^ γ
    ∀ (k : ℕ)
     (t : ℝ)
     (_ : |t| ≤ 5 / 4)
     (j : ℕ)
     (i₀ : ℤ)
     (y₀ : ℤ)
     (ω : CurvatureVariance.Config 1)
     (a : ℤ)
     (b : ℤ)
     (y : ℤ)
     (w : ℤ)
     (π : (latticeGraph 1).Walk (cutSite (k ^ 19) a y) (cutSite (k ^ 19) b w))
     (_ : IsLayeredWalk (k ^ 19) a b π)
     (m₀ : ℕ)
     (i' : ℤ)
     (_ : a ≤ i')
     (_ : i' ≤ b)
     (_ : m₀ ≤ π.length)
     (σ : ℤ)
     (_ : σ = 1 ∨ σ = -1),
    let L : ℕ := k ^ 19
    let n : ℝ := ↑k ^ 20
    let r : ℝ := 2 ^ j * ↑L
    let N : ℝ := 4 * n ^ (101 / 100 : ℝ)
    let o : Vertex 1 := cutSite L i₀ y₀
    let h : ℝ := ↑y₀ - t * (↑i₀ * ↑L)
    let hgt : Vertex 1 → ℝ := fun z ↦ lineOffset t h z
    let Q : ℝ → ℝ := fun l ↦ scaleR μ l t
    let W : ℝ → ℝ := fun l ↦ scaleW μ l t
    ∀ (_ : l₀ ≤ ↑k ^ 19)
     (_ : 1 / 2 ≤ u / 2 * ↑k ^ 19)
     (_ : 1 ≤ L)
     (_ : ↑L ≤ r)
     (_ : 1 ≤ r)
     (_ : 0 < r)
     (_ : 6 * (r * (↑k ^ 20) ^ υ) ≤ 4 * (↑k ^ 20) ^ (101 / 100 : ℝ))
     (_ : ∀ (d l : ℝ), 1 ≤ d → d ≤ l → c * (l / d) ^ (1 / 10 : ℝ) * Q d ≤ Q l ∧ Q l ≤
      √(l / d) * Q d)
     (_ : ∀ (l : ℝ), 1 ≤ l → 0 < Q l)
     (_ : ∀ (l : ℝ), ↑L ≤ l → 1 ≤ Q l)
     (_ : ∀ (l : ℝ), ↑L ≤ l → 1 ≤ W l)
     (_ : CenterJoinedTestInput L N μ t i₀ c₂ u e q Z h r γ Q ω)
     (_ : |scaledU o r (π.getVert m₀)| ≤ 1)
     (_ : |hgt (π.getVert m₀)| ≤ R * W r)
     (_ : (π.getVert m₀).1 = i' * ↑L)
     (_ : π.getVert m₀ = cutSite L i' ((π.getVert m₀).2 0)),
    let d : ℕ → ℕ := fun v ↦ 2 ^ (j + jBase + v)
    let l : ℕ → ℝ := fun v ↦ ↑(d v) * ↑L
    ∀ (_ : ∀ (v : ℕ), 0 < d v)
     (_ : ∀ (v : ℕ), d (v + 1) = 2 * d v)
     (_ : ∀ (v : ℕ), l (v + 1) = 2 * l v)
     (_ : ∀ (v : ℕ), r ≤ l v)
     (_ : Monotone l)
     (_ : ∀ (v : ℕ), (l v / r) ^ γ = aa * bγ ^ v)
     (M : ℕ)
     (_ : l M ≤ 2 * (r * (↑k ^ 20) ^ υ)),
    let cut : ℕ → ℤ := fun v ↦ i' + σ * ↑(d v)
    let site : ℕ → Vertex 1 := fun v ↦ cutSite L (cut v) (walkCutHeight L (cut v) π)
    let X : ℕ → ℝ := fun v ↦ |lineOffset t 0 (site v - π.getVert m₀)| / W (l v)
    ∀ (_ : ∀ v ≤ M, 0 ≤ X v)
     (_ : ∀ v ≤ M, a ≤ cut v ∧ cut v ≤ b)
     (ix : (v : ℕ) → v ≤ M → ℕ)
     (_ : ∀ (v : ℕ) (hv : v ≤ M), ix v hv ≤ π.length)
     (_ : ∀ (v : ℕ) (hv : v ≤ M), π.getVert (ix v hv) = cutSite L (cut v) (walkCutHeight L
      (cut v) π))
     (_ : ∀ (v : ℕ) (hv : v ≤ M), ∀ j < ix v hv, (π.getVert j).1 ≤ cut v * ↑L)
     (_ : ∀ (v : ℕ) (hv : v ≤ M) (j : ℕ), ix v hv ≤ j → j ≤ π.length → cut v * ↑L ≤
      (π.getVert j).1)
     (_ : ↑(reducedCost μ t (deriv (slopeCost μ) t) ω π) ≤ cutReduced μ t L ω a b y w + ↑(B
      * Q r))
     (_ : ∀ (v : ℕ), 1 ≤ l v / r)
     (_ : ∀ v < M,
        X (v + 1) ≤ Real.log n ^ A₀ + J * (aa * bγ ^ M) ^ 2 →
          D' * ((1 + X (v + 1)) ^ p + ((l v / r) ^ γ) ^ 2) * scaleU μ (l v) t ≤ us)
     (_ : ∀ v < M,
        D' * ((1 + X (v + 1)) ^ p + ((l v / r) ^ γ) ^ 2) * scaleU μ (l v) t ≤ us → X (v + 1) * W (l
          (v + 1)) ≤ u * (2 * l v))
     (v : ℕ)
     (_ : v < M)
     (_ : X (v + 1) ≤ Real.log n ^ A₀ + J * (aa * bγ ^ M) ^ 2),
    X v ≤ ρ₂ * X (v + 1) + H * (aa * bγ ^ v) * (1 + Real.log (2 + X v + X (v + 1))) ^ q

/-- Compare the two halves at a single doubling step of the dyadic recursion. -/
theorem center_dyadic_recursion : CenterDyadicRecursion := by
  intro μ ρ₁ ρ₂ u₀ ε₂ p₀ p profileLower K profileRange hProfile hp₁ c γ hγ bγ e he he'
    Ci l₀ hContract uStar u us υ B Z R A₀ hB hR c₂ q hc₂ H₀ E hErrors D H hStep J D' jBase bs aa k
      t ht j
    i₀ y₀ ω a b y w π hπ m₀ i' ha' hb' hm₀ σ hσ L n r N o h hgt Q W hl₀L hRound hL hLr' hr₁ hr h6s
    hGrowth' hQpos hQl hWl hTests hTime' hVisitHeight hcol hv₀ d l hdpos hdNext hlNext
    hlr hlmon hfac M hTermHi cut site X hX hCuts ix hIxLen hIxSite hIxBefore hIxAfter hSlack' hθ
    hSmallStep hTotalSlope v hv hParent
  let reverse := decide (σ = -1)
  let l' := l v
  let s := 3 * l'
  let A := i₀ - (⌊s / (L : ℝ)⌋₊ : ℤ)
  let B' := i₀ + (⌊s / (L : ℝ)⌋₊ : ℤ)
  let i := if reverse then cut (v + 1) else i'
  let m := cut v
  let j' := if reverse then i' else cut (v + 1)
  let z := if reverse then walkCutHeight L (cut (v + 1)) π else (π.getVert m₀).2 0
  let z' := if reverse then (π.getVert m₀).2 0 else walkCutHeight L (cut (v + 1)) π
  let x₀ := cutSite L i z
  let x₁ := site v
  let x₂ := cutSite L j' z'
  have hl' : 0 < l' := hr.trans_le (hlr v)
  have hL' : (L : ℝ) ≤ l' := hLr'.trans (hlr v)
  have hsf : (L : ℝ) ≤ s := hL'.trans (by dsimp [s]; linarith only [hl'])
  have hsN : s ≤ N := by
    have hh := (hlmon hv.le).trans hTermHi
    change l v ≤ 2 * (r * n ^ υ) at hh
    change 6 * (r * n ^ υ) ≤ N at h6s
    change 3 * l v ≤ N
    linarith only [hh, h6s]
  have hnear := center_visit_cut_near (by omega : 0 < L) hr (hlr v) hcol hTime'
  obtain ⟨hwi, hwj, him, hmj, hLag₁, hLag₂⟩ :=
    center_oriented_window (by omega : 0 < L) (hdpos v) (hdNext v) hσ hnear
  have hia : a ≤ i := by
    have hh := (hCuts (v + 1) hv).1
    change a ≤ (if reverse then cut (v + 1) else i')
    split <;> assumption
  have hjb : j' ≤ b := by
    have hh := (hCuts (v + 1) hv).2
    change (if reverse then i' else cut (v + 1)) ≤ b
    split <;> assumption
  obtain ⟨p₁, p₂, hp₁, hp₂, hCosts⟩ := center_dyadic_halves hL μ t ω π hπ
    hm₀ (hIxLen v hv.le) (hIxLen (v + 1) hv) hv₀ (hIxSite v hv.le) (hIxSite (v + 1) hv)
    (hIxBefore v hv.le) (hIxAfter v hv.le) (hIxBefore (v + 1) hv) (hIxAfter (v + 1) hv)
    (B * Q r) hSlack' reverse hia him hmj hjb
  let wL := lineOffset t 0 (x₁ - x₀)
  let wR := lineOffset t 0 (x₂ - x₁)
  let w₁ := if reverse then wR else wL
  let w₂ := if reverse then wL else wR
  let AL := reducedCost μ t (deriv (slopeCost μ) t) ω p₁
  let AR := reducedCost μ t (deriv (slopeCost μ) t) ω p₂
  let A₁ := if reverse then AR else AL
  let A₂ := if reverse then AL else AR
  have hbase : (if reverse then x₂ else x₀) = π.getVert m₀ := by
    rw [hv₀]
    cases he : reverse <;> simp [x₀, x₂, i, j', z, z', he]
  have hnext : (if reverse then x₀ else x₂) = site (v + 1) := by
    cases he : reverse <;> simp [x₀, x₂, i, j', z, z', site, he]
  obtain ⟨hxEq, hyEq⟩ :=
    center_normalized_offsets μ t reverse l' x₀ x₁ x₂ (π.getVert m₀) (site (v + 1)) hbase hnext
  change |w₁| / W l' = X v at hxEq
  change |w₁ + w₂| / W (2 * l') =
    |lineOffset t 0 (site (v + 1) - π.getVert m₀)| / W (2 * l') at hyEq
  have hyNormalized : |w₁ + w₂| / W (2 * l') = X (v + 1) := by
    rw [hyEq]
    change _ = |lineOffset t 0 (site (v + 1) - π.getVert m₀)| / W (l (v + 1))
    rw [hlNext]
  clear hyEq
  have hsmall' := hSmallStep v hv hParent
  have hUSlope : D * ((1 + |w₁ + w₂| / W (2 * l')) ^ p + ((l' / r) ^ γ) ^ 2) *
      scaleU μ l' t ≤ us := by
    rw [hyNormalized]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D 1)
      (add_nonneg (Real.rpow_nonneg (by linarith only [hX (v + 1) hv]) _) (sq_nonneg _)))
      (scaleU_pos μ hl' t).le).trans hsmall'
  have hTot : |w₁ + w₂| ≤ u * (2 * l') := by
    have hh := hTotalSlope v hv hsmall'
    have hWidth := (scaleW_pos μ (by positivity : 0 < 2 * l') t).ne'
    rw [← hyNormalized, hlNext, div_mul_cancel₀ _ hWidth] at hh
    exact hh
  have hoHeight : |lineOffset t h (if reverse then x₂ else x₀)| ≤ R * W r :=
    by rw [hbase]; exact hVisitHeight
  let Err := E * ((l' / r) ^ γ * (1 + Real.log (2 + X v + X (v + 1))) ^ q) * Q l'
  have hEtest (d' : ℝ) (hd₁ : (L : ℝ) ≤ d') (hd₂ : d' ≤ 2 * l')
      (x y : Vertex 1)
      (hx : |lineOffset t h x| ≤ ((R + 3) * (2 + X v + X (v + 1))) * W l')
      (hy : |lineOffset t h y| ≤ ((R + 3) * (2 + X v + X (v + 1))) * W l') :
      q * (Z + Real.log (profileH μ t h s x y)) ^ q * chiRatio s r ^ γ * (1 + s / d') ^ γ * Q d' ≤
      Err := by
    exact center_joined_error_bound μ hr₁ (hlr v)
      ((by exact_mod_cast hL : (1 : ℝ) ≤ L).trans hd₁) hd₂ (hX v hv.le) (hX (v + 1) hv)
      hR.le (fun U hLo hHi =>
        hErrors Q hQpos hGrowth' r l' d' (X v) (X (v + 1)) U hr₁ (hlr v)
          ((by exact_mod_cast hL : (1 : ℝ) ≤ L).trans hd₁) hd₂ (hX v hv.le) (hX (v + 1) hv)
          hLo hHi)
      x y hx hy
  have hK_lag := hProfile t ht l' (hr₁.trans (hlr v))
  have hK_2lag := (hProfile t ht (2 * l') (by linarith only [hr₁.trans (hlr v), hl'])).2 (w₁ + w₂)
  have htest :=
    center_local_joined_tests hL (hTests s hsf hsN) reverse hwi hwj him hmj hR.le hc₂.le
    he.le (he'.le.trans (by norm_num)) (show 0 ≤ B by linarith only [hB])
    hr (hlr v) hL' (by dsimp [s]; linarith only [hl']) hLag₁ hLag₂ (hWl _ hL')
    (by simpa only [u, L, Nat.cast_pow] using hRound) p₁ p₂ hp₁ hp₂
    (fun d => ((hK_lag.2 d).1)) hCosts hoHeight hTot Err
    (by
      intro d hd hd' x y hx hy
      apply hEtest d hd hd' x y
      · change |lineOffset t h x| ≤
          (R + 3) * (2 + |w₁| / W l' + |w₁ + w₂| / W (2 * l')) * W l' at hx
        rwa [hxEq, hyNormalized] at hx
      · change |lineOffset t h y| ≤
          (R + 3) * (2 + |w₁| / W l' + |w₁ + w₂| / W (2 * l')) * W l' at hy
        rwa [hxEq, hyNormalized] at hy)
  obtain ⟨hlin₁, hlin₂, hupp, hShape⟩ := htest
  have hstep := hStep t l' ((l' / r) ^ γ) w₁ w₂ A₁ A₂ hl' (hQl _ hL')
    (Real.one_le_rpow (hθ v) hγ.le)
  dsimp only at hstep
  have hrec := hstep (by simpa only [Err, ← hxEq, ← hyNormalized] using hlin₁)
    (by simpa only [Err, ← hxEq, ← hyNormalized] using hlin₂) hK_2lag.1 hK_2lag.2
    (by simpa only [Err, ← hxEq, ← hyNormalized] using hupp) hUSlope
    (fun h₁ h₂ => by
      have hUle := min_le_right u₀ (u / 2)
      simpa only [Err, ← hxEq, ← hyNormalized] using hShape
        (h₁.trans (mul_le_mul_of_nonneg_right hUle hl'.le))
        (h₂.trans (mul_le_mul_of_nonneg_right hUle hl'.le)))
    (fun E₁ E₂ E₃ slack hE₁ hE₂ hE₃ hSlack h₁ h₂ =>
      hContract t ht l' ((by simpa only [L, Nat.cast_pow] using hl₀L : l₀ ≤ (L : ℝ)).trans hL')
        w₁ w₂ A₁ A₂ E₁ E₂ E₃ slack hE₁ hE₂ hE₃ hSlack
        (h₁.trans (mul_le_mul_of_nonneg_right (min_le_left u₀ (u / 2)) hl'.le))
        (h₂.trans (mul_le_mul_of_nonneg_right (min_le_left u₀ (u / 2)) hl'.le)))
  change |w₁| / W l' ≤ ρ₂ * (|w₁ + w₂| / W (2 * l')) +
    H * ((l v / r) ^ γ * (1 + Real.log (2 + |w₁| / W l' + |w₁ + w₂| / W (2 * l'))) ^ q) at hrec
  simpa only [hxEq, hyNormalized, hfac, mul_assoc] using hrec

end FPPCurvature
