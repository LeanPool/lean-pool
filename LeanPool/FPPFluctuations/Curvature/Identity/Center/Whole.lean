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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Priced
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Radii
import LeanPool.FPPFluctuations.Curvature.Identity.Center.WholeVisits
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Deduction of the overwhelming-probability estimate at a center (pl:3805). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The radius at the center fits inside the walk and its terminal offset window. -/
private theorem center_terminal_scales {k j m : ℕ} {i₀ : ℤ} {lam₁ lam₂ υ : ℝ}
    (hk₂ : 2 ≤ k) (hnυ : (1 : ℝ) ≤ ((k : ℝ) ^ 20) ^ υ)
    (hsCap : ∀ r : ℝ, 0 ≤ r → r ≤ ((k : ℝ) ^ 20) ^ (1 - lam₁) →
      2 * (r * ((k : ℝ) ^ 20) ^ υ) ≤ (k : ℝ) ^ 20)
    (hL : (1 : ℝ) ≤ (k : ℝ) ^ 19)
    (hj : j ∈ radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂)
    (hi₀a : 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ))
    (hi₀b : (i₀ * (k ^ 19) : ℝ) ≤
      m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ) :
    let L : ℕ := k ^ 19
    let n := (k : ℝ) ^ 20
    let r := (2 : ℝ) ^ j * (L : ℝ)
    let s := r * n ^ υ
    (1 : ℝ) ≤ L ∧ (L : ℝ) ≤ r ∧ 1 ≤ r ∧ 0 < r ∧ r ≤ s ∧ 0 < s ∧ 2 * s ≤ n ∧ r ≤ n ∧
      3 * s ≤ (i₀ : ℝ) * L ∧ (i₀ : ℝ) * L ≤ (m : ℝ) * L - 3 * s ∧
      r ≤ (m : ℝ) * L ∧ (0 : ℤ) < m := by
  let L : ℕ := k ^ 19
  let n := (k : ℝ) ^ 20
  let r := (2 : ℝ) ^ j * (L : ℝ)
  let s := r * n ^ υ
  obtain ⟨_, hLr, _, hrn⟩ := center_radii_bounds (show 1 ≤ k by omega) hj
  have hL₁ : (1 : ℝ) ≤ L := by simpa only [L, Nat.cast_pow] using hL
  have hLr' : (L : ℝ) ≤ r := by simpa only [r, L, Nat.cast_pow] using hLr
  have hr₁ := hL₁.trans hLr'
  have hr := zero_lt_one.trans_le hr₁
  have hrs : r ≤ s := le_mul_of_one_le_right hr.le hnυ
  have hs : 0 < s := hr.trans_le hrs
  have hsCap' : 2 * s ≤ n := hsCap r hr.le (by simpa only [r, L, Nat.cast_pow] using hrn)
  have hrn' : r ≤ n := by linarith only [hrs, hs, hsCap']
  have hi₀a' : 3 * s ≤ (i₀ : ℝ) * L := by
    simpa only [s, r, L, n, Nat.cast_pow, mul_assoc] using hi₀a
  have hi₀b' : (i₀ : ℝ) * L ≤ (m : ℝ) * L - 3 * s := by
    simpa only [s, r, L, n, Nat.cast_pow, mul_assoc] using hi₀b
  have hmr : r ≤ (m : ℝ) * L := by linarith only [hi₀a', hi₀b', hrs, hs]
  have hmpos : (0 : ℤ) < m := by
    exact_mod_cast (pos_of_mul_pos_left (hr.trans_le hmr) (by positivity : 0 ≤ (L : ℝ)))
  exact ⟨hL₁, hLr', hr₁, hr, hrs, hs, hsCap', hrn', hi₀a', hi₀b', hmr, hmpos⟩

/-- The same logarithmic budget absorbs both the cost and the prefactor of the offset bound. -/
private theorem center_log_slack {c Cp B Bp n Q Qt : ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hCp : 0 < Cp) (hlog : max Cp (B / c) ≤ Real.log n)
    (hQ : 0 ≤ Q) (hQcomp : c * Q ≤ Qt) :
    B * Q ≤ Real.log n ^ (1 : ℝ) * Qt ∧ Cp * Real.log n ^ Bp ≤ Real.log n ^ (Bp + 1) := by
  have hSlog : B * Q ≤ Real.log n ^ (1 : ℝ) * Qt := by
    rw [Real.rpow_one]
    have hlogB := (div_le_iff₀ hc).mp ((le_max_right Cp (B / c)).trans hlog)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn
    calc
      _ ≤ (Real.log n * c) * Q := mul_le_mul_of_nonneg_right hlogB hQ
      _ = Real.log n * (c * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQcomp hlog0
  have hlogAbsorb : Cp * Real.log n ^ Bp ≤ Real.log n ^ (Bp + 1) := by
    have hl : Cp ≤ Real.log n := (le_max_left Cp (B / c)).trans hlog
    rw [Real.rpow_add (hCp.trans_le hl), Real.rpow_one, mul_comm Cp]
    exact mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg (Real.log_nonneg hn) _)
  exact ⟨hSlog, hlogAbsorb⟩

/-- At a visited center the walk reaches the terminal cut and satisfies the whole-walk offset
bound on each cut in the signed terminal window. -/
private theorem center_signed_visit_offsets {L m : ℕ} {i₀ i' y w : ℤ}
    {r s n H H' t : ℝ} (μ : PtNorm 1)
    (hL₁ : (1 : ℝ) ≤ L) (hr : 0 < r) (hrs : r ≤ s) (hs : 0 < s) (hsCap' : 2 * s ≤ n)
    (hi₀a' : 3 * s ≤ (i₀ : ℝ) * L) (hi₀b' : (i₀ : ℝ) * L ≤ (m : ℝ) * L - 3 * s)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (π : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w))
    (hπ : IsLayeredWalk L 0 m π) {m₀ : ℕ} (hm₀ : m₀ ≤ π.length)
    (hcol : (π.getVert m₀).1 = i' * (L : ℤ)) (y₀ : ℤ)
    (hu : |scaledU (cutSite L i₀ y₀) r (π.getVert m₀)| ≤ 1)
    (hwhole : ∀ i j : ℕ, i ≤ j → j ≤ π.length →
      (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * (L : ℤ)) →
      (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * (L : ℤ)) →
      r ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
      (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) ≤ n →
      |lineOffset t 0 (π.getVert j - π.getVert i)| ≤
        H * scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) t)
    (hH : H ≤ H') :
    2 * s ≤ (σ * ((if σ = 1 then (m : ℤ) else 0) - i') * (L : ℝ) : ℝ) ∧
      ∀ (c' : ℤ), s ≤ (σ * (c' - i') * (L : ℝ) : ℝ) →
        (σ * (c' - i') * (L : ℝ) : ℝ) ≤ 2 * s →
        |lineOffset t 0 (cutSite L c' (walkCutHeight L c' π) - π.getVert m₀)| ≤
          H' * scaleW μ (σ * (c' - i') * (L : ℝ) : ℝ) t := by
  obtain ⟨hleft, hright⟩ := center_visit_margin (a := 0) (b := m) hr hrs y₀ (π.getVert m₀)
    hcol hu (by simpa only [Int.cast_zero, zero_mul,
    zero_add] using hi₀a')
    (by simpa only [Int.cast_natCast] using hi₀b')
  simp only [Int.cast_natCast] at hright
  have hreach : 2 * s ≤ (σ * ((if σ = 1 then (m : ℤ) else 0) - i') * (L : ℝ) : ℝ) := by
    rcases hσ with rfl | rfl
    · norm_num
      exact hright
    · norm_num at hleft ⊢
      linarith only [hleft]
  refine ⟨hreach, ?_⟩
  intro c' hs₁ hs₂
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hL₁
  have hab : (0 : ℝ) ≤ c' ∧ (c' : ℝ) ≤ m := by
    rcases hσ with rfl | rfl
    · simp only [Int.cast_one, one_mul, sub_mul] at hs₁ hs₂ hright
      simp only [Int.cast_zero, sub_zero] at hleft
      constructor
      · apply nonneg_of_mul_nonneg_left _ hLpos
        linarith only [hleft, hs₁, hs]
      · apply le_of_mul_le_mul_right _ hLpos
        linarith only [hright, hs₂, hs]
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_sub, sub_mul] at hs₁ hs₂
      simp only [Int.cast_zero, sub_zero] at hleft
      rw [sub_mul] at hright
      constructor
      · apply nonneg_of_mul_nonneg_left _ hLpos
        linarith only [hleft, hs₂, hs]
      · apply le_of_mul_le_mul_right _ hLpos
        linarith only [hright, hs₁, hs]
  have hbound :=
    center_whole_visit_offsets (show 0 < L by exact_mod_cast hLpos) π hπ hm₀ hcol μ t hr
      (S := n) (H := H) hwhole
      (by exact_mod_cast hab.1) (by exact_mod_cast hab.2) σ hσ
      (hrs.trans hs₁) (hs₂.trans hsCap')
  exact hbound.trans (mul_le_mul_of_nonneg_right hH (by unfold scaleW; positivity))

/-- Paragraph pl:3805 follows from the deterministic center theorem, the unprimed form of
l:whole (CG-WHOLE), and the scale comparison for the inverse tilt (CJ-TILTS). -/
theorem center_holdsWOP_of_deterministic
    (h_center_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R A₀ : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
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
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ C * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ)))
    (h_whole_unprimed_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ C₀ : ℝ) (_hA₀ : 0 < A₀) (_hC₀ : 0 < C₀) (ζ : ℝ)
    (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ × ℝ // 2 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧
          |q.2.2 - q.2.1| ≤ C₀ * scaleU μ ((q.1 : ℝ) ^ 20) q.2.1} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2.2 (deriv (slopeCost μ) q.val.2.2) ω π ≤
                reducedCost μ q.val.2.2 (deriv (slopeCost μ) q.val.2.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2.2) →
            ∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
              (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) ≤ q.val.1 ^ 20 →
                |lineOffset q.val.2.1 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1 ∧
                |segmentReduced μ q.val.2.1 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1})
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂, ∀ i₀ y₀ : ℤ,
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ) →
      (i₀ * (k ^ 19) : ℝ) ≤ m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ →
      |(y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      P {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))) c₁ uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
          w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' - y)
                  +
                    B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ B * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))} ≤
        ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D)) := by
  obtain ⟨c, K, hc, hK, kTilt, hTilt⟩ :=
    h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨Cp, Bp, hCp, hBp, hWhole⟩ :=
    h_whole_unprimed_holdsWOP F hU P hP μ hμ 1 K one_pos hK ζ hζ hζ'
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨ε₀, hε₀, hDet⟩ := h_center_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hDet⟩ := hDet ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' lam₁ lam₂ υ hlam₁ hlam₁₂ hlam₂ hυ hυ' B Z R hB hZ hR
  obtain ⟨C, hC, kCenter, hDet⟩ := hDet lam hlam hlam' lam₁ lam₂ υ
    hlam₁ hlam₁₂ hlam₂ hυ hυ' B Z R (Bp + 1) hB hZ hR (by positivity)
  have hυlam : υ < lam₁ := by linarith only [hυ', hlam₁]
  obtain ⟨kRadius, hRadius⟩ := center_eventually_radius hυ hυlam 2 1 (max Cp (B / c)) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro D hD
  obtain ⟨CD, hCD, hProb⟩ := hWhole D hD
  refine ⟨CD, hCD, max kCenter (max kTilt kRadius), ?_⟩
  intro k hk t ht x hx m _hm₁ hm₂ j hj i₀ y₀ hi₀a hi₀b _hy₀
  let L : ℕ := k ^ 19
  let n := (k : ℝ) ^ 20
  let r := (2 : ℝ) ^ j * (L : ℝ)
  let s := r * n ^ υ
  let o := cutSite L i₀ y₀
  obtain ⟨hk₂, hn, hnυ, hlog, hsCap, hL⟩ := hRadius k (by omega)
  obtain ⟨hL₁, hLr', hr₁, hr, hrs, hs, hsCap', hrn', hi₀a', hi₀b', hmr, hmpos⟩ :=
    center_terminal_scales hk₂ hnυ hsCap hL hj hi₀a hi₀b
  obtain ⟨tq, htq, _, htqdist, _, hQcomp, _⟩ := hTilt k (by omega) t ht x hx
  let v : {q : ℕ × ℝ × ℝ // 2 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧
      |q.2.2 - q.2.1| ≤ K * scaleU μ ((q.1 : ℝ) ^ 20) q.2.1} := ⟨(k,t,tq), hk₂, ht, htqdist⟩
  have hQ : 0 ≤ scaleR μ r t := Real.sSup_nonneg fun _ h => h.1.le
  obtain ⟨hSlog, hlogAbsorb⟩ :=
    center_log_slack (Bp := Bp) hn hc hCp hlog hQ (hQcomp r hr₁ hrn').1
  have hProb' := hProb v
  simp only [v, Nat.cast_pow] at hProb'
  refine (measure_mono ?_).trans hProb'
  intro ω hbad hgood
  obtain ⟨hshell, hbad⟩ := hbad
  apply hbad
  intro y w π hy hπ hpriced m₀ i' hm₀ hi'
  dsimp only
  intro hu hyvisit σ hσ
  have hfixed := center_priced_le_cutReduced μ t (respTilt μ k t x) (B * scaleR μ r t) ω π
    (fun p hp => by simpa only [respTilt, r, L, Nat.cast_pow] using hpriced w p hp)
  have htilted (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m w'))
      (hπ' : IsLayeredWalk L 0 m π') :
      reducedCost μ tq (deriv (slopeCost μ) tq) ω π ≤
        reducedCost μ tq (deriv (slopeCost μ) tq) ω π' +
          Real.log n ^ (1 : ℝ) * scaleR μ r tq :=
    (center_priced_le_reduced μ tq (respTilt μ k t x) (B * scaleR μ r t) ω π π' htq
      (by simpa only [respTilt, r, L, Nat.cast_pow] using hpriced w' π' hπ')).trans (add_le_add
      le_rfl hSlog)
  have hg := hgood 0 (m : ℤ) le_rfl hmpos
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm₂.le : (m : ℝ) ≤ 2 * respLayers ζ k)
      (by positivity : 0 ≤ (k : ℝ) ^ 19)) y hy r (by simpa only [L, r, Nat.cast_pow] using hLr')
    (by simpa only [L, r, Int.cast_natCast, Int.cast_zero, Nat.cast_pow, sub_zero] using hmr)
      w π hπ htilted
  have hcol : (π.getVert m₀).1 = i' * (L : ℤ) := by simpa only [L, Nat.cast_pow] using hi'
  obtain ⟨hreach, hoffset⟩ := center_signed_visit_offsets (t := t) (H := Cp * Real.log n ^ Bp)
    μ hL₁ hr hrs hs hsCap' hi₀a'
    hi₀b' hσ π hπ hm₀ hcol y₀ (by simpa only [r, L, Nat.cast_pow] using hu)
    (fun a b ha hb hca hcb hlag hlen => by
      exact (hg a b ha hb (by simpa only [L, Nat.cast_pow] using hca)
        (by simpa only [L, Nat.cast_pow] using hcb) hlag
        (by simpa only [n, Nat.cast_pow] using hlen)).1) hlogAbsorb
  have h := hDet k (by omega) t (ht.trans (by norm_num)) j hj i₀ y₀ ω hshell
    0 (m : ℤ) y w π hπ (by simpa only [L, r, Nat.cast_pow] using hfixed)
    m₀ i' hm₀ hi' hu hyvisit σ hσ
  exact h (by simpa only [s, r, n, L, Nat.cast_pow] using hreach)
    (by simpa only [s, r, n, L, Nat.cast_pow] using hoffset)

end FPPCurvature
