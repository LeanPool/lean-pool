/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Total.CenterWindow
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Local
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API

/-! At a fine radius whose shell tests pass, an encounter yields the shifted approach event. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

section

variable (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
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
              reducedCost μ t (deriv (slopeCost μ) t) ω π))

variable (h_center_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤
          2 * sStar →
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

include h_compact_and_short_of_shellZ_le h_center_of_shellZ_le in
theorem encounter_shifted_approach_of_inputs (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (c₁ uStar : ℝ)
    (hc : 0 < c₁) (hu : 0 < uStar) (hu' : uStar ≤ 1 / 4) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε →
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ Z A : ℝ, 0 ≤ Z → 0 < A → ∃ C₀ Bmax : ℝ, 10 ≤ C₀ ∧ 2 ≤ Bmax ∧
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 →
    ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂, ∀ (a b i h : ℤ)
    (ω : Config 1) (f g : Fin 2 → ℤ → EReal) (Pstar Rstar B : ℝ),
      let L := k ^ 19
      let ρ := 2 ^ j
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let s := r * ((k : ℝ) ^ 20) ^ υ
      let D := ⌊scaleW μ r t⌋₊
      let z := encounterGridPoint t L ρ D i h
      0 < k → a ≤ i → i ≤ b →
      a + 20 * (ρ : ℤ) ≤ z.1 → z.1 + 20 * (ρ : ℤ) ≤ b →
      Rstar ≤ (((i - a) * L : ℤ) : ℝ) → Rstar ≤ (((b - i) * L : ℤ) : ℝ) →
      2 * s ≤ Rstar → (L : ℝ) ≤ s →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * Bmax) →
      0 ≤ Pstar → (1 + B) * Pstar ≤ Real.log ((k : ℝ) ^ 20) ^ A →
      (∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t) →
      0 < scaleR μ r t → 1 ≤ scaleW μ r t →
      Pstar * scaleR μ L t ≤ scaleR μ r t → Pstar * scaleW μ L t ≤ scaleW μ r t →
      shellZ μ t (h - t * (i * (k ^ 19))) L (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
        c₁ uStar ε Cε lam i r ω ≤ ENNReal.ofReal Z →
      (∀ (v : Vertex 1) (l : ℤ), v ∈ approachBox μ t L ρ z.1 z.2 → z.1 ≤ l → l < z.1 + ρ →
        l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
        let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
        let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
        (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v,
          IsLayeredWalk L l (l + 1) p ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ r t ∧
          ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) ∧
        (∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hi),
          IsLayeredWalk L l (l + 1) q ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ r t ∧
          ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t)) →
      IsEncounter μ t L a b f g Pstar Rstar i h ω →
      ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2 := by
  obtain ⟨ε₁, hε₁, H₁⟩ := h_compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc hu hu'
  obtain ⟨ε₂, hε₂, H₂⟩ := h_center_of_shellZ_le F hU P hP μ hμ c₁ uStar hc hu hu'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε he he' Cε hCe => ?_⟩
  obtain ⟨lam₁, hlam₁, H₁⟩ := H₁ ε he (he'.trans_le (min_le_left _ _)) Cε hCe
  obtain ⟨lam₂, hlam₂, H₂⟩ := H₂ ε he (he'.trans_le (min_le_right _ _)) Cε hCe
  refine ⟨min lam₁ lam₂, lt_min hlam₁ hlam₂, fun lam hlam hlam' l₁ l₂ υ h₁ h₁₂ h₂ hυ hυ' Z A hZ hA
    => ?_⟩
  obtain ⟨C, hC, k₁, Hcen⟩ := H₂ lam hlam (hlam'.trans (min_le_right _ _)) l₁ l₂ υ
    h₁ h₁₂ h₂ hυ hυ' 24 Z 1 A (by norm_num) hZ zero_lt_one hA
  let Bf : ℝ := max (C + 1) 5 + 1
  have hBf : 5 ≤ Bf := by
    have := le_max_right (C + 1) (5 : ℝ)
    dsimp [Bf]
    linarith
  obtain ⟨Ccut, hCcut, k₂, Hcut⟩ := H₁ lam hlam (hlam'.trans (min_le_left _ _)) Bf (by linarith)
  let Bc := Ccut * (1 + Z) ^ Ccut
  let Bmax := max Bf (Bc + 1)
  have hBm : 2 ≤ Bmax := (by linarith : 2 ≤ Bf).trans (le_max_left _ _)
  obtain ⟨Cwalk, hCwalk, k₃, Hwalk⟩ := H₁ lam hlam (hlam'.trans (min_le_left _ _)) Bmax hBm
  let Bw := Cwalk * (1 + Z) ^ Cwalk
  let C₀ := max 10 (max (C + 1) (max (Bc + 2) (max (Bw + 1) 5)))
  have hC₀ : 10 ≤ C₀ := le_max_left _ _
  refine ⟨C₀, Bmax, hC₀, hBm, max k₁ (max k₂ k₃), ?_⟩
  intro k hk t ht j hj a b i h ω f g Pstar Rstar B
  dsimp only
  intro hk₀ hai hib hza hzb hleft hright hs hsL hr hPs hAmp hcomp hQ hW hsmallQ hsmallW
    hShell hends henc
  let L : ℕ := k ^ 19
  let ρ : ℕ := 2 ^ j
  let r : ℝ := (ρ : ℝ) * L
  let D := ⌊scaleW μ r t⌋₊
  let z := encounterGridPoint t L ρ D i h
  have heq : (ρ : ℝ) * (L : ℝ) = (2 : ℝ) ^ j * (k : ℝ) ^ 19 := by
    dsimp only [ρ, L]
    push_cast
    rfl
  have hL : 0 < L := pow_pos hk₀ _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hQ' : 0 < scaleR μ r t := by simpa only [r, heq] using hQ
  have hW' : 1 ≤ scaleW μ r t := by simpa only [r, heq] using hW
  have hD₁ : 0 < D := Nat.floor_pos.mpr hW'
  have hD₂ : (D : ℝ) ≤ scaleW μ r t := Nat.floor_le (zero_le_one.trans hW')
  have hLr : ((k : ℝ) ^ 19) ≤ (2 : ℝ) ^ j * (k ^ 19) := by
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hr' : (2 : ℝ) ^ j * (k ^ 19) ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * Bf) :=
    hr.trans (div_le_div_of_nonneg_left (by positivity) (by linarith)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  obtain ⟨hcut, _, hshort⟩ := Hcut k ((le_max_left k₂ k₃).trans ((le_max_right k₁ _).trans hk))
    t ht _ hLr hr' i h ω Z hZ hShell
  obtain ⟨_, hwalk, _⟩ := Hwalk k ((le_max_right k₂ k₃).trans ((le_max_right k₁ _).trans hk))
    t ht _ hLr hr i h ω Z hZ hShell
  obtain ⟨y, w, y₀, p, q, hJ, hd⟩ := henc
  have hC₁ : C + 1 ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : Bc + 2 ≤ C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₃ : max (Bw + 1) 5 ≤ C₀ := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hswap : D = ⌊scaleW μ ((2 : ℝ) ^ j * (k ^ 19)) t⌋₊ := by simp only [D, r, heq]
  rw [← hswap] at hza hzb hends ⊢
  apply encounter_moved_event_of_connections μ t hL hρ hD₁ a b i h hai hib ω f g
    hC₁ hC₂ hC₃ (by linarith) hBf le_rfl hQ' hW' hD₂ (by simpa only [heq, L] using hsmallQ)
    y y₀ w p q (fun J => (hJ J).1) (fun J => (hJ J).2.1) hd (fun J => (hJ J).2.2.2.2.1)
  · change a ≤ z.1 - 2 * (ρ : ℤ)
    change a + 20 * (ρ : ℤ) ≤ z.1 at hza
    omega
  · exact (show z.1 + 2 * (ρ : ℤ) ≤ z.1 + 20 * (ρ : ℤ) by omega).trans hzb
  · intro J
    obtain ⟨hl, hr', htop, hbot, hprice, hoff, hfar⟩ := hJ J
    have hpos : 0 < (2 : ℝ) ^ j * (k ^ 19) * ((k : ℝ) ^ 20) ^ υ := by positivity
    apply encounter_shifted_window μ t hL hρ hD₁ a b i h hai hib ω (f J) (g J)
      hpos hsL hs hPs hAmp hcomp hleft hright hD₂ hQ' (by simpa only [heq, L] using hsmallQ) (by
        simpa only [heq, L] using hsmallW)
      (p J) (q J) hl hr' ⟨htop, hbot⟩ hprice hoff hfar
    dsimp only
    intro hlayer hclose hm hcut hU₀ hY₀ σ hσ hB hdis m hm' hmσ htime
    rw [heq] at hclose hU₀ hY₀ htime ⊢
    exact (Hcen k ((le_max_left _ _).trans hk) t ht j hj i h ω hShell
      a b (y J) (w J) ((p J).append (q J)) hlayer hclose (p J).length i hm hcut hU₀ hY₀
      σ hσ (by simpa only [L, Nat.cast_pow] using hB)
      (by simpa only [L, Nat.cast_pow] using hdis)).1 m ⟨hm', hmσ, htime⟩
  · intro u v y w hya hyb hsep
    have hr₀ : 0 < r := by dsimp [r]; positivity
    have hsep' : (ρ : ℝ) ≤ (v : ℝ) - u := by exact_mod_cast hsep
    have hratio : 1 ≤ ((v - u) * (k ^ 19) : ℝ) / r :=
      (le_div_iff₀ hr₀).mpr (by
        dsimp [r, L]
        push_cast
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsep' (show 0 ≤ (k : ℝ) ^ 19 by
          positivity))
    dsimp only [r] at hratio
    rw [heq] at hya hyb hratio ⊢
    have hsmall : 1 / Bf ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact (hcut u v y w hya hyb (hsmall.trans hratio)).1
  · intro u v x y π hπ hx hy hcost
    rw [heq] at hx hy hcost ⊢
    have hx' : |scaledU (cutSite L i h) ((2 : ℝ) ^ j * (k ^ 19)) x| ≤ Bmax ∧
        |scaledY μ t (cutSite L i h) ((2 : ℝ) ^ j * (k ^ 19)) x| ≤ Bmax :=
      ⟨hx.1.trans (le_max_left _ _), hx.2.trans (le_max_left _ _)⟩
    have hy' : |scaledU (cutSite L i h) ((2 : ℝ) ^ j * (k ^ 19)) y| ≤ Bmax ∧
        |scaledY μ t (cutSite L i h) ((2 : ℝ) ^ j * (k ^ 19)) y| ≤ Bmax :=
      ⟨hy.1.trans (le_max_left _ _), hy.2.trans (le_max_left _ _)⟩
    exact (hwalk u v x y π hπ hx' hy'
      (hcost.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le))).1
  · intro u v x y π hπ hx hy
    rw [heq] at hx hy ⊢
    exact (hshort u v x y π hπ hx hy).1
  · simpa only [heq] using hends

end

end FPPCurvature
