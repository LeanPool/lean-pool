/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Cylinder
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Ends
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Pass
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Frequency
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Schedule
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Bounds
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Probability
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Ends
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Scales
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Regular radii for the resampling construction (pl:4147–4170). -/


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP


private theorem resample_shellZ_cast_pow (μ : PtNorm 1) (k j : ℕ) (t h c₁ uStar ε Cε lam : ℝ)
    (i : ℤ) (ω : Config 1) (Z : ℝ≥0∞)
    (hs : shellZ μ t h (k ^ 19) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      c₁ uStar ε Cε lam i ((2 : ℝ) ^ j * (k : ℝ) ^ 19) ω ≤ Z) :
    shellZ μ t h (k ^ 19) (4 * ((k ^ 20 : ℕ) : ℝ) ^ (101 / 100 : ℝ))
      c₁ uStar ε Cε lam i ((2 : ℝ) ^ j * ((k ^ 19 : ℕ) : ℝ)) ω ≤ Z := by
  simpa only [Nat.cast_pow] using hs

private def ResampleCompactControls (μ : PtNorm 1) (k : ℕ)
    (t c₁ uStar ε Cε lam B CB : ℝ) : Prop :=
  ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
  r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z :
    ℝ), 0 ≤ Z →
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
          reducedCost μ t (deriv (slopeCost μ) t) ω π)

section Assemble

variable
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (lam₁ lam₂ υ A₀ : ℝ) (T₀ : ℕ) (D₀ : ℝ)
    (δ c Cp Bp c₁ uStar ε Cε a Z Cf Ce Cm vp wp vc wc K : ℝ)
    (hδ : 0 < δ) (hZ : 1 ≤ Z) (hCf : 0 < Cf) (hCe : 0 < Ce) (hCm : 0 < Cm)
    (hK : 0 < K) (k : ℕ) (t : ℝ) (ht : |t| ≤ 5 / 4)
      (T : ℕ) (hT_def : T = T₀ + 2)
      (Bm Bp0 Bp1 Creg D Bc0 Bc1 B : ℝ)
      (hBm : 2 ≤ Bm) (hBm' : c⁻¹ ^ 2 ≤ Bm) (hBmT : 30 * (T : ℝ) + 1 ≤ Bm)
      (hBpT : (T₀ : ℝ) + 4 ≤ Bp0) (hBpD : D₀ ≤ Bp0) (hBp0 : 2 ≤ Bp0)
      (hBp1 : Bp0 ≤ Bp1) (hBpCost : vp * (1 + Z) ^ vp + 1 ≤ Bp1)
      (hCrM : 2 * Cm + 1 ≤ Creg) (hCrW : wp * (1 + Z) ^ wp ≤ Creg) (hDpos : 0 < D)
      (hBcT : 2 * (T : ℝ) + 1 ≤ Bc0) (hBcD : D + 2 ≤ Bc0) (hBcR : Creg + 1 ≤ Bc0)
      (hBc0 : 2 ≤ Bc0) (hBc1 : Bc0 ≤ Bc1) (hBcCost : vc * (1 + Z) ^ vc + 1 ≤ Bc1)
      (hBBp : Bp1 ≤ B) (hBBc : Bc1 ≤ B)

variable (hPassCut : ResampleCompactControls μ k t c₁ uStar ε Cε (a + a) Bp0 vp)
variable (hPassWalk : ResampleCompactControls μ k t c₁ uStar ε Cε (a + a) Bp1 wp)
variable (hCylCut : ResampleCompactControls μ k t c₁ uStar ε Cε (a + a) Bc0 vc)
variable (hCylWalk : ResampleCompactControls μ k t c₁ uStar ε Cε (a + a) Bc1 wc)

variable (hCenter : ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂,
    ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε (a + a) i₀
          ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
      ∀ (a b : ℤ) (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) a y)
          (cutSite ((k ^ 19)) b w)), IsLayeredWalk ((k ^ 19)) a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        cutReduced μ t ((k ^ 19)) ω a b y w + ((Bm * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t : ℝ) :
          EReal) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let o := cutSite ((k ^ 19)) i₀ y₀
      let sStar : ℝ := r * ((k : ℝ) ^ 20) ^ υ
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ 1 →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * sStar ≤ (σ * ((if σ = 1 then b else a) - i') * (k ^ 19) : ℝ) →
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤
          2 * sStar →
          |lineOffset t 0 (cutSite ((k ^ 19)) c (walkCutHeight ((k ^ 19)) c π) - π.getVert m₀)| ≤
            Real.log ((k : ℝ) ^ 20) ^ (A₀ + 1) * scaleW μ (σ * (c - i') * (k ^ 19) : ℝ) t) →
        let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ Bm * r
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ Cm) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ Cm * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              Cm * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ)))

variable (hSchedule :
      let n : ℝ := ((k ^ 20 : ℕ) : ℝ)
      let L : ℝ := ((k ^ 19 : ℕ) : ℝ)
      let Rstar := 2 * n ^ (1 - lam₁ + υ)
      let Ps := Real.log n ^ A₀
      let Pe := Cp * Real.log n ^ Bp
      let Q := fun s => scaleR μ s t
      let W := fun s => scaleW μ s t
      2 ≤ k ∧ ((T₀ : ℝ) + 4) ≤ n ^ υ ∧ 1 + c⁻¹ ^ 2 ≤ Real.log n ∧
        (∀ l : ℝ, L ≤ l → W L ≤ c⁻¹ ^ 2 * W l) ∧
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂,
        let r := (2 : ℝ) ^ j * L
        let s := r * n ^ υ
        L ≤ r ∧ r ≤ n ∧ r ≤ 4 * n ^ (101 / 100 : ℝ) / (2 * B) ∧ L ≤ s ∧ 2 * s ≤ Rstar ∧
        0 < Q r ∧ 1 ≤ W r ∧ W r ≤ K * n ∧
        Ps * Q L ≤ Q r ∧ Ps * W L ≤ W r ∧ Pe * Q L ≤ Q r ∧ Pe * W L ≤ W r)

variable (hFreq :
      ∀ (i : ℤ) (h : ℝ) (H : ℕ → Set (Edge 1)),
        let P := Measure.infinitePi fun _ : Edge 1 => F
        let R := radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂
        P.prod P {q : Config 1 × Config 1 |
          (δ / 40) * (R.card : ℝ) < ((R.filter fun j =>
            ENNReal.ofReal Z < shellZ μ t h (k ^ 19) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
              c₁ uStar ε Cε (a + a) i ((2 : ℝ) ^ j * (k ^ 19))
              (refill (H j) q.1 q.2)).card : ℝ)} ≤
          ENNReal.ofReal (Cf * ((k ^ 20 : ℕ) : ℝ) ^ (-35 : ℝ)))

variable (he :
      P (encounterLayerEnds μ k t Cp Bp)ᶜ ≤ ENNReal.ofReal (Ce * ((k ^ 20 : ℕ) : ℝ) ^ (-36 : ℝ)))

variable (hkbig : 3 + ((T : ℝ) + 1) + (5 / 4 * ((T : ℝ) + 1) + (D + 1) * K) ≤ ((k ^ 20 : ℕ) : ℝ) ∧
      1 + Bm ≤ Real.log ((k ^ 20 : ℕ) : ℝ))

include hZ hCm hK ht hT_def hBm hBm' hBmT hBpT hBpD hBp0 hBp1 hBpCost
  hCrM hCrW hDpos hBcT hBcD hBcR hBc0 hBc1 hBcCost hBBp hBBc
  hPassCut hPassWalk hCylCut hCylWalk hCenter hSchedule hkbig in
open Classical in
private theorem resample_geometry_assemble
    (i h i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal) (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁)
    (hh : |(h : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ (3 : ℕ))
    (hLeft : 2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ))
    (hRight : 2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ))
    (j : ℕ) (hj : j ∈ radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂) (ω : Config 1) :
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let N := 4 * (n : ℝ) ^ (101 / 100 : ℝ)
  let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
  let Pstar := Real.log (n : ℝ) ^ A₀
  let ρ (j : ℕ) := (2 : ℕ) ^ j
  let r (j : ℕ) : ℝ := (2 : ℝ) ^ j * L
  let compBound (v : ℝ) := v * (1 + Z) ^ v
  let CD := max (compBound vc + 2) (max (compBound wc + 1) (D + 1))
  let End := translate (vtx (i * L) 0) ⁻¹' encounterLayerEnds μ k t Cp Bp
  let Test (j : ℕ) (ω : Config 1) :=
    shellZ μ t ((h : ℝ) - t * (i * (L : ℝ))) L N c₁ uStar ε Cε (a + a) i (r j) ω ≤ ENNReal.ofReal Z
  let G (j : ℕ) : Set (Config 1) := {ω |
    CylinderConnections μ t L (ρ j) T D Creg CD (gridCut (ρ j) i) (gridHeight μ t L (ρ j) i h) ω ∧
    CylinderLowerBounds μ t L (ρ j) T D Creg CD (gridCut (ρ j) i) (gridHeight μ t L (ρ j) i h) ω}
  let Old (j : ℕ) (ω : Config 1) :=
    (∀ (J : Fin 2) y w (π : (latticeGraph 1).Walk (cutSite L i₀ y) (cutSite L i₁ w)),
      IsEncounterWalk μ t L i₀ i₁ (f J) (g J) Pstar Rstar i h ω π →
      WalkControlled μ t ω ((gridCut (ρ j) i - 30 * T * ρ j) * L)
        ((gridCut (ρ j) i + 30 * T * ρ j) * L) (cutSite L (gridCut (ρ j) i) (gridHeight μ t L (ρ j)
          i h))
        (Creg * scaleW μ (ρ j * L) t) (Creg * scaleR μ (ρ j * L) t) π) ∧
    ∀ (J : Fin 2) y w (π : (latticeGraph 1).Walk (cutSite L i₀ y) (cutSite L i₁ w)),
      IsPassTestWalk μ t L i₀ i₁ (f J) (g J) 1 D₀ T₀ (ρ j) (cutSite L i h) ω π →
      WalkControlled μ t ω ((gridCut (ρ j) i - T * ρ j) * L) ((gridCut (ρ j) i + T * ρ j) * L)
        (cutSite L (gridCut (ρ j) i) (gridHeight μ t L (ρ j) i h))
        ((D₀ + 2) * scaleW μ (ρ j * L) t) (Creg * scaleR μ (ρ j * L) t) π ∧
      ∀ v w : ℤ, gridCut (ρ j) i - T * ρ j ≤ v → v ≤ gridCut (ρ j) i + T * ρ j →
        gridCut (ρ j) i - T * ρ j ≤ w → w ≤ gridCut (ρ j) i + T * ρ j → |v - w| ≤ ρ j →
        |lineOffset t 0 (cutSite L v (walkCutHeight L v π) - cutSite L w (walkCutHeight L w π))| ≤
          Creg * ((|((v - w : ℤ) : ℝ)| + 1) / ρ j) ^ (1 / 20 : ℝ) * scaleW μ (ρ j * L) t
  ω ∈ End → Test j ω → Old j ω ∧ ω ∈ G j := by
  intro n L N Rstar Pstar ρ r compBound CD End Test G Old hEndω hTest
  subst T
  let T := T₀ + 2
  have hpow (j : ℕ) : ((ρ j : ℕ) : ℝ) * L = r j := by simp only [ρ, r, Nat.cast_pow, Nat.cast_ofNat]
  have hLcast : ((k : ℝ) ^ 19) = (L : ℝ) := by simp only [L, Nat.cast_pow]
  have hNcast : 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) = N := by simp only [N, n, Nat.cast_pow]
  obtain ⟨hk₂, hυn, hlog, hcompare, hscale⟩ := hSchedule
  have hn : 2 ≤ n := hk₂.trans (le_self_pow₀ (by omega) (by decide))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL₂ : 2 ≤ L := hk₂.trans (le_self_pow₀ (by omega) (by decide))
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hPstar : 0 ≤ Pstar := Real.rpow_nonneg (Real.log_nonneg hn₁) _
  have hρ (j : ℕ) : 1 ≤ ρ j := one_le_pow₀ (by decide)
  have hT : 1 ≤ T := by dsimp [T]; omega
  obtain ⟨hbigN, hlogBm⟩ := hkbig
  obtain ⟨hrL, hrn, hrB, hsL, hsR, hQ, hW, hWup, hSQ, hSW, hEQ, hEW⟩ := hscale j hj
  have hBsmall {b : ℝ} (hb : 0 < b) (hb' : b ≤ B) :
      r j ≤ N / (2 * b) := hrB.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by linarith only [hb']))
  have hBpass := hBsmall (zero_lt_two.trans_le hBp0) (hBp1.trans hBBp)
  have hBpass' := hBsmall (zero_lt_two.trans_le (hBp0.trans hBp1)) hBBp
  have hBcyl := hBsmall (zero_lt_two.trans_le hBc0) (hBc1.trans hBBc)
  have hBcyl' := hBsmall (zero_lt_two.trans_le (hBc0.trans hBc1)) hBBc
  have hTL : ((T₀ : ℝ) + 4) * r j ≤ Rstar := by
    have hsz := mul_le_mul_of_nonneg_right hυn (by dsimp only [r]; positivity : 0 ≤ r j)
    have hs : (0 : ℝ) ≤ r j * (n : ℝ) ^ υ := by dsimp only [r]; positivity
    exact (by nlinarith only [hsz, hs] : ((T₀ : ℝ) + 4) * r j ≤ 2 * (r j * (n : ℝ) ^ υ)).trans hsR
  obtain ⟨hpa, hpb⟩ := resample_end_room (show 0 < L by omega) (hρ j) i₀ i₁ i
    (by rw [hpow]; exact hTL.trans hLeft) (by rw [hpow]; exact hTL.trans hRight)
  have hTest' : shellZ μ t (h - t * (i * (k ^ 19))) (k ^ 19)
      (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε (a + a) i
      ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z := by
    simpa only [Test, ← hLcast, ← hNcast, r, Nat.cast_pow] using hTest
  have hp0 := hPassCut (r j) (hLcast.symm ▸ hrL) (hNcast.symm ▸ hBpass)
    i h ω Z (zero_le_one.trans hZ) (by simpa only [r, ← hLcast] using hTest')
  have hp1 := hPassWalk (r j) (hLcast.symm ▸ hrL) (hNcast.symm ▸ hBpass')
    i h ω Z (zero_le_one.trans hZ) (by simpa only [r, ← hLcast] using hTest')
  have hc0 := hCylCut (r j) (hLcast.symm ▸ hrL) (hNcast.symm ▸ hBcyl)
    i h ω Z (zero_le_one.trans hZ) (by simpa only [r, ← hLcast] using hTest')
  have hc1 := hCylWalk (r j) (hLcast.symm ▸ hrL) (hNcast.symm ▸ hBcyl')
    i h ω Z (zero_le_one.trans hZ) (by simpa only [r, ← hLcast] using hTest')
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro J y w π hπ
    have hamp : (1 + Bm) * Pstar ≤ Real.log (n : ℝ) ^ (A₀ + 1) := by
      rw [Real.rpow_add (by linarith only [hlog, sq_nonneg c⁻¹]), Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left hlogBm hPstar
    refine resample_encounter_controlled μ t (by omega : 1 ≤ L) (hρ j) i h i₀ i₁ hi₀ hi₁
      (f J) (g J) ω (s := r j * (n : ℝ) ^ υ) (B := Bm) (C := Cm)
      ((by positivity : (0 : ℝ) < (L : ℝ)).trans_le hsL) hsL hsR
      hBmT (one_le_two.trans hBm) hCm hCrM hPstar hamp
      (fun l hl => (hcompare l hl).trans (mul_le_mul_of_nonneg_right hBm' (sq_nonneg _)))
      hLeft hRight (by rwa [hpow]) (by rwa [hpow]) (by rwa [hpow]) (by rwa [hpow]) π hπ ?_
    dsimp only
    intro hπcost m₀ hm₀ hm hu hy σ hσ hr' hfar
    have hh := hCenter j hj i h ω hTest' i₀ i₁ y w π hπ.1
      (by simpa only [ρ, L, Nat.cast_pow, Nat.cast_ofNat] using hπcost) m₀ i hm₀ hm
      (by simpa only [ρ, L, Nat.cast_pow, Nat.cast_ofNat] using hu) (by simpa only [ρ, L,
        Nat.cast_pow, Nat.cast_ofNat] using hy)
      σ hσ (by simpa only [r, ← hLcast, n, Nat.cast_pow] using hr')
      (by simpa only [r, ← hLcast, n, Nat.cast_pow] using hfar)
    exact ⟨by simpa only [ρ, L, Nat.cast_pow, Nat.cast_ofNat] using hh.1,
      by simpa only [ρ, L, Nat.cast_pow, Nat.cast_ofNat] using hh.2.1⟩
  · intro J y w π hπ
    refine resample_pass_controlled μ t hL₂ (hρ j) i h i₀ i₁ (f J) (g J) ω
      (B := Bp0) (Cc := compBound vp) (Cw := compBound wp)
      hBpT hBpD hCrW hpa hpb
      (by rwa [hpow]) (by rwa [hpow]) π hπ ?_ ?_
    · dsimp only
      intro l u v w hl hu hsep
      rw [hpow] at hl hu hsep ⊢
      exact (hp0.1 l u v w hl hu (by simpa only [hLcast] using hsep)).1
    · dsimp only
      intro l u x y p hp hx hy hcost
      rw [hpow] at hx hy hcost ⊢
      have hh := hp1.2.1 l u x y p hp ⟨hx.1.trans hBp1, hx.2.trans hBp1⟩
        ⟨hy.1.trans hBp1, hy.2.trans hBp1⟩
        (hcost.trans (mul_le_mul_of_nonneg_right hBpCost hQ.le))
      exact ⟨hh.2.1, by simpa only [hLcast] using hh.2.2⟩
  · refine resample_cylinder_estimates μ t (by omega : 0 < L) (hρ j) hT D Creg i h ω (Cc :=
    compBound vc) (Cw := compBound wc)
      (by rwa [hpow]) (by rwa [hpow]) hBc0 hBcT hBcD hBcR
      ?_ ?_ ?_ ?_
    · dsimp only
      intro l u v w hl hu hsep
      rw [hpow] at hl hu hsep ⊢
      exact (hc0.1 l u v w hl hu (by simpa only [hLcast] using hsep)).1
    · dsimp only
      intro l u x y p hp hx hy hcost
      rw [hpow] at hx hy hcost ⊢
      exact (hc1.2.1 l u x y p hp ⟨hx.1.trans hBc1, hx.2.trans hBc1⟩
        ⟨hy.1.trans hBc1, hy.2.trans hBc1⟩
        (hcost.trans (mul_le_mul_of_nonneg_right hBcCost hQ.le))).1
    · dsimp only
      intro l u x y p hp hx hy
      rw [hpow] at hx hy ⊢
      exact (hc0.2.2 l u x y p hp hx hy).1
    · dsimp only
      intro v l hv _ _ hvl hvr
      have hpos := resample_cylinder_position μ t (hρ j) D i h (by rwa [hpow]) v hv
      rw [hpow] at hpos
      have hy : |(v.2 0 : ℝ)| ≤ (n : ℝ) ^ 3 + |t| * (((T : ℝ) + 1 / 2) * r j) +
          (D + 1) * scaleW μ (r j) t :=
        hpos.2.trans (add_le_add_left (add_le_add_left hh _) _)
      obtain ⟨hhoriz, hvert⟩ := resample_cylinder_end_box
        (by exact_mod_cast hn) (Nat.cast_nonneg T) hDpos.le hK
        (by positivity) hrn hWup hbigN ht hpos.1 hy
      exact resample_layer_ends_translated μ k t Cp Bp (ρ j) ω i (by omega) hEndω
        v l hhoriz hvert hvl hvr (by rwa [hpow]) (by rwa [hpow])

include hP hδ hZ hCf hCe hCm hK ht hT_def hBm hBm' hBmT hBpT hBpD hBp0 hBp1
  hBpCost hCrM hCrW hDpos hBcT hBcD hBcR hBc0 hBc1 hBcCost hBBp hBBc
  hPassCut hPassWalk hCylCut hCylWalk hCenter hSchedule hFreq he hkbig in
open Classical in
private theorem resample_site_assemble (i h i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁)
    (hh : |(h : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ (3 : ℕ))
    (hLeft : 2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ))
    (hRight : 2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ)) :
    let compBound (v : ℝ) := v * (1 + Z) ^ v
    let CD := max (compBound vc + 2) (max (compBound wc + 1) (D + 1))
    let Cs := (Ce + Cf) + (δ / 40)⁻¹ * (Cf + 2 * Ce)
    let L := k ^ 19
    let n := k ^ 20
    let R := radiiExps n L lam₁ lam₂
    P {ω | δ * (R.card : ℝ) <
      ((R.filter fun j => ¬ IsRegularRadius F μ t L i₀ i₁ f g (Real.log (n : ℝ) ^ A₀)
        (2 * (n : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ (1 / 20) Creg D CD (2 ^ j) i h ω).card : ℝ)} ≤
      ENNReal.ofReal (Cs * (n : ℝ) ^ (-35 : ℝ)) := by
  refine resample_site_probability F P hP μ lam₁ lam₂ υ A₀ T₀ D₀ δ Cp Bp c₁ uStar ε Cε a Z Cf Ce vc
    wc
    hδ hCf hCe k t T hT_def Creg D hFreq ?_ i h i₀ i₁ f g hSchedule.1 ?_
  · exact he
  · intro j hj ω hEndω hTest
    exact resample_geometry_assemble μ lam₁ lam₂ υ A₀ T₀ D₀ c Cp Bp c₁ uStar ε Cε a Z Cm vp wp vc
      wc K
      hZ hCm hK k t ht T hT_def Bm Bp0 Bp1 Creg D Bc0 Bc1 B hBm hBm' hBmT hBpT hBpD hBp0 hBp1
      hBpCost hCrM hCrW hDpos hBcT hBcD hBcR hBc0 hBc1 hBcCost hBBp hBBc hPassCut hPassWalk
      hCylCut hCylWalk hCenter hSchedule hkbig i h i₀ i₁ f g hi₀ hi₁ hh hLeft hRight j hj ω hEndω
      (resample_shellZ_cast_pow μ k j t ((h : ℝ) - t * (i * ((k ^ 19 : ℕ) : ℝ)))
        c₁ uStar ε Cε (a + a) i ω (ENNReal.ofReal Z) hTest)


include hP hδ hZ hCf hCe hCm hK ht hT_def hBm hBm' hBmT hBpT hBpD hBp0 hBp1
  hBpCost hCrM hCrW hDpos hBcT hBcD hBcR hBc0 hBc1 hBcCost hBBp hBBc
  hPassCut hPassWalk hCylCut hCylWalk hCenter hSchedule hFreq he hkbig in
open Classical in
private theorem resample_regular_assemble :
    let compBound (v : ℝ) := v * (1 + Z) ^ v
    let CD := max (compBound vc + 2) (max (compBound wc + 1) (D + 1))
    let d := δ / 40
    let Cs := (Ce + Cf) + d⁻¹ * (Cf + 2 * Ce)
    ∀ i₀ i₁ : ℤ, i₀ < i₁ →
    ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
    ∀ f g : Fin 2 → ℤ → EReal,
      P {ω | ∃ ij ∈ (Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ)
        ^ 3)),
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((ij.1 - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - ij.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ (k ^ 19 : ℕ) t⌋₊ : ℤ)| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 3 ∧
        δ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
          (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
            ¬ IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
              (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ (1 / 20) Creg D CD (2 ^ j) ij.1
              (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊) ω).card : ℝ)} ≤
        ENNReal.ofReal (12 * Cs * ((k ^ 20 : ℕ) : ℝ) ^ (-20 : ℝ)) := by
  intro compBound CD d Cs i₀ i₁ hi₀₁ hlen f g
  have hCs : 0 < Cs := by
    change 0 < Ce + Cf + (δ / 40)⁻¹ * (Cf + 2 * Ce)
    positivity
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let R := radiiExps n L lam₁ lam₂
  let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
  let Pstar := Real.log (n : ℝ) ^ A₀
  let ρ (j : ℕ) := (2 : ℕ) ^ j
  have hk₂ := hSchedule.1
  have hn : 2 ≤ n := hk₂.trans (le_self_pow₀ (by omega) (by decide))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL₂ : 2 ≤ L := hk₂.trans (le_self_pow₀ (by omega) (by decide))
  let GoodSite (ij : ℤ × ℤ) := Rstar ≤ (((ij.1 - i₀) * L : ℤ) : ℝ) ∧
    Rstar ≤ (((i₁ - ij.1) * L : ℤ) : ℝ) ∧
    |ij.2 * (⌊scaleW μ L t⌋₊ : ℤ)| ≤ (n : ℤ) ^ 3
  let Zs := (Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-(n : ℤ) ^ 3) ((n : ℤ) ^ 3)).filter GoodSite
  let Bad (ij : ℤ × ℤ) : Set (Config 1) := {ω | δ * (R.card : ℝ) <
    ((R.filter fun j => ¬ IsRegularRadius F μ t L i₀ i₁ f g Pstar Rstar T₀ D₀ (1 / 20)
      Creg D CD (ρ j) ij.1 (ij.2 * ⌊scaleW μ L t⌋₊) ω).card : ℝ)}
  have hsites : (Zs.card : ℝ) ≤ 12 * (n : ℝ) ^ (5 : ℕ) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (resample_fine_sites_card (n := n) (L := L) (by omega) (by omega) i₀ i₁ hi₀₁ (by
        simpa only [n, L, show (1.01 : ℝ) = 101 / 100 by norm_num] using hlen))
  have hsite (ij : ℤ × ℤ) (hij : ij ∈ Zs) :
      P (Bad ij) ≤ ENNReal.ofReal (Cs * (n : ℝ) ^ (-35 : ℝ)) := by
    have hij' := Finset.mem_filter.mp hij
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hij'.1).1
    let i := ij.1
    let h : ℤ := ij.2 * (⌊scaleW μ L t⌋₊ : ℤ)
    have hLeft : Rstar ≤ (((i - i₀) * L : ℤ) : ℝ) := hij'.2.1
    have hRight : Rstar ≤ (((i₁ - i) * L : ℤ) : ℝ) := hij'.2.2.1
    have hh : |(h : ℝ)| ≤ (n : ℝ) ^ (3 : ℕ) := by exact_mod_cast hij'.2.2.2
    exact resample_site_assemble F P hP μ lam₁ lam₂ υ A₀ T₀ D₀
      δ c Cp Bp c₁ uStar ε Cε a Z Cf Ce Cm vp wp vc wc K hδ hZ hCf hCe hCm hK k t ht
      T hT_def Bm Bp0 Bp1 Creg D Bc0 Bc1 B hBm hBm' hBmT hBpT hBpD hBp0 hBp1 hBpCost hCrM hCrW
      hDpos hBcT hBcD hBcR hBc0 hBc1 hBcCost hBBp hBBc
      hPassCut hPassWalk hCylCut hCylWalk hCenter hSchedule hFreq he hkbig i h i₀ i₁ f g hi₀ hi₁ hh
        hLeft hRight
  have hcover : {ω | ∃ ij ∈ (Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-(n : ℤ) ^ 3) ((n : ℤ) ^ 3)),
      Rstar ≤ (((ij.1 - i₀) * L : ℤ) : ℝ) ∧ Rstar ≤ (((i₁ - ij.1) * L : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ L t⌋₊ : ℤ)| ≤ (n : ℤ) ^ 3 ∧ ω ∈ Bad ij} ⊆ ⋃ ij ∈ Zs, Bad ij := by
    rintro ω ⟨ij, hij, ha, hb, hh, hbad⟩
    exact mem_iUnion₂.mpr ⟨ij, Finset.mem_filter.mpr ⟨hij, ha, hb, hh⟩, hbad⟩
  exact (measure_mono hcover).trans (resample_union_sites_le P Zs Bad n Cs hn₁ hCs hsites hsite)


end Assemble

public section

open Classical in
/-- The statement assumed as `h_intervalZ_tail_and_freq` in `regular_radii_of_useful_of_inputs`.
-/
private abbrev IntervalZTailAndFreqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω}
          ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ)
                  ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D))

open Classical in
/-- The statement assumed as `h_compact_and_short_of_shellZ_le` in
`regular_radii_of_useful_of_inputs`. -/
private abbrev CompactAndShortOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ), 0
      ≤ Z →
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
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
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
              reducedCost μ t (deriv (slopeCost μ) t) ω π)

open Classical in
/-- The statement assumed as `h_layerEnds_holdsWOP` in `regular_radii_of_useful_of_inputs`. -/
private abbrev LayerEndsHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
          (∃ π : (latticeGraph 1).Walk
              (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i *
                  (q.val.1 ^ 19))))) v,
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
          (∃ π : (latticeGraph 1).Walk v
              (cutSite ((q.val.1 ^ 19)) (i + 1)
                (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)}

open Classical in
/-- The statement assumed as `h_center_of_shellZ_le` in `regular_radii_of_useful_of_inputs`. -/
private abbrev CenterOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))

open Classical in
/-- The statement assumed as `h_scaleR_growth` in `regular_radii_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

open Classical in
/-- The proof of `regular_radii_of_useful_of_inputs`, stated with names for its long hypotheses.
-/
private theorem regular_radii_of_useful_of_inputs_core
    (h_intervalZ_tail_and_freq : IntervalZTailAndFreqInput)
    (h_compact_and_short_of_shellZ_le : CompactAndShortOfShellZLeInput)
    (h_layerEnds_holdsWOP : LayerEndsHoldsWOPInput)
    (h_center_of_shellZ_le : CenterOfShellZLeInput) (h_scaleR_growth : ScaleRGrowthInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20)
    (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ : ℝ)
    (hD₀ : 1 ≤ D₀) :
    ∀ δ₁ : ℝ, 0 < δ₁ →
    ∃ α Creg D CD : ℝ, 0 < α ∧ 0 < Creg ∧ 10 * ((T₀ : ℝ) + 2) < D ∧ 10 * Creg < D ∧
      10 * (D₀ + 2) < D ∧ 0 < CD ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      P {ω | ∃ ij ∈ (Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ)
      ^ 3)),
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((ij.1 - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - ij.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ (k ^ 19 : ℕ) t⌋₊ : ℤ)| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 3 ∧
        δ₁ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
          (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
            ¬ IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
              (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) ij.1
              (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊) ω).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-20 : ℝ)) := by
  intro δ hδ
  let T := T₀ + 2
  obtain ⟨c, hc, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨Cp, Bp, hCp, _hBp, hEnds⟩ := h_layerEnds_holdsWOP F hU P hP μ hμ
  obtain ⟨Ce, hCe, he⟩ := hEnds 36 (by norm_num)
  obtain ⟨c₁, uStar, hc₁, hu, hu', hinterval⟩ := h_intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨εc, hεc, hcompact⟩ := h_compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ hu hu'
  obtain ⟨εm, hεm, hcenter⟩ := h_center_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ hu hu'
  let ε := min 1 (min εc εm) / 2
  have hε : 0 < ε := div_pos (lt_min zero_lt_one (lt_min hεc hεm)) (by norm_num)
  have hε1 : ε < 1 := by
    have := min_le_left (1 : ℝ) (min εc εm)
    dsimp only [ε]
    linarith
  have hεc' : ε < εc := by
    have hh := (min_le_right (1 : ℝ) (min εc εm)).trans (min_le_left εc εm)
    dsimp only [ε]
    linarith only [hh, hεc]
  have hεm' : ε < εm := by
    have hh := (min_le_right (1 : ℝ) (min εc εm)).trans (min_le_right εc εm)
    dsimp only [ε]
    linarith only [hh, hεm]
  obtain ⟨Cε, hCε, hist⟩ := hinterval ε hε hε1
  obtain ⟨⟨Ct, ct, κ, hCt, hct, hκ, kt, hint⟩, _⟩ := hist Cε le_rfl
  obtain ⟨lc, hlc, hcompact⟩ := hcompact ε hε hεc' Cε hCε
  obtain ⟨lm, hlm, hcenter⟩ := hcenter ε hε hεm' Cε hCε
  let a := min lc lm / 2
  have ha : 0 < a := div_pos (lt_min hlc hlm) (by norm_num)
  have ha2 : 0 < a + a := add_pos ha ha
  have halc : a + a ≤ lc := by
    dsimp only [a]
    linarith only [min_le_left lc lm]
  have halm : a + a ≤ lm := by
    dsimp only [a]
    linarith only [min_le_right lc lm]
  have hLaw := IsIIDWeights.eq_infinitePi hP
  obtain ⟨Z, Cf, hZ, hCf, kf, hFreq⟩ := resample_shell_frequency F μ c₁ uStar ε Cε a Ct ct κ
    lam₁ lam₂ (δ / 40) 35 ha hCt hct hκ hlam₁ hlam₁₂ hlam₂ (by positivity) (by norm_num) kt
    (fun k hk t ht u v huv hv h => by
      obtain ⟨_, hlocal, htail⟩ := hint k hk t ht u v huv hv h
      exact ⟨hlocal, hLaw ▸ htail⟩)
  let Bm := max (30 * (T : ℝ) + 1) (max 2 (c⁻¹ ^ 2))
  have hBm : 2 ≤ Bm := (le_max_left _ _).trans (le_max_right _ _)
  have hBm' : c⁻¹ ^ 2 ≤ Bm := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cm, hCm, km, hCenter⟩ := hcenter (a + a) ha2 halm lam₁ lam₂ υ
    hlam₁ hlam₁₂ hlam₂ hυ hυ' Bm Z 1 (A₀ + 1) hBm (zero_le_one.trans hZ) one_pos (by linarith)
  let Bp0 := max ((T₀ : ℝ) + 4) D₀
  have hBp0 : 2 ≤ Bp0 := (by positivity : (0 : ℝ) ≤ T₀) |> fun hh =>
    (by linarith only [hh] : (2 : ℝ) ≤ (T₀ : ℝ) + 4).trans (le_max_left _ _)
  let compBound (v : ℝ) := v * (1 + Z) ^ v
  have hcompBound (v : ℝ) (hv : 0 < v) : 0 < compBound v := by
    exact mul_pos hv (Real.rpow_pos_of_pos (by linarith only [hZ]) _)
  obtain ⟨vp, hvp, kp, hPassCut⟩ := hcompact (a + a) ha2 halc Bp0 hBp0
  let Bp1 := max Bp0 (compBound vp + 1)
  have hBp1 : Bp0 ≤ Bp1 := le_max_left _ _
  obtain ⟨wp, hwp, kw, hPassWalk⟩ := hcompact (a + a) ha2 halc Bp1 (hBp0.trans hBp1)
  let Creg := max (2 * Cm + 1) (compBound wp)
  have hCreg : 0 < Creg := (by linarith only [hCm] : (0 : ℝ) < 2 * Cm + 1).trans_le (le_max_left _
  _)
  let D := 10 * max ((T : ℝ)) (max Creg (D₀ + 2)) + 1
  have hDt : 10 * (T : ℝ) < D := by
    dsimp only [D]
    linarith only [le_max_left (T : ℝ) (max Creg (D₀ + 2))]
  have hDr : 10 * Creg < D := by
    dsimp only [D]
    linarith only [(le_max_left Creg (D₀ + 2)).trans (le_max_right (T : ℝ) (max Creg (D₀ + 2)))]
  have hDd : 10 * (D₀ + 2) < D := by
    dsimp only [D]
    linarith only [(le_max_right Creg (D₀ + 2)).trans (le_max_right (T : ℝ) (max Creg (D₀ + 2)))]
  have hDpos : 0 < D := by linarith only [hDd, hD₀]
  let Bc0 := max (2 * (T : ℝ) + 1) (max (D + 2) (Creg + 1))
  have hBc0 : 2 ≤ Bc0 := (by linarith only [hDpos] : (2 : ℝ) ≤ D + 2).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨vc, hvc, kc, hCylCut⟩ := hcompact (a + a) ha2 halc Bc0 hBc0
  let Bc1 := max Bc0 (compBound vc + 1)
  have hBc1 : Bc0 ≤ Bc1 := le_max_left _ _
  obtain ⟨wc, hwc, kcw, hCylWalk⟩ := hcompact (a + a) ha2 halc Bc1 (hBc0.trans hBc1)
  let CD := max (compBound vc + 2) (max (compBound wc + 1) (D + 1))
  have hCD : 0 < CD := (by linarith only [hcompBound vc hvc] : (0 : ℝ) < compBound vc + 2).trans_le
    (le_max_left _ _)
  let B := max Bp1 Bc1
  have hB : 0 < B := (zero_lt_two.trans_le (hBp0.trans hBp1)).trans_le (le_max_left _ _)
  obtain ⟨K, hK, ks, hSchedule⟩ := resample_scale_schedule μ hc hgrowth hlam₁ hlam₂ hυ hCp
    A₀ Bp B ((T₀ : ℝ) + 4) hB (by linarith only [(Nat.cast_nonneg T₀ : (0 : ℝ) ≤ T₀)])
  have hbig := encounter_tendsto_size.eventually_ge_atTop
    (3 + ((T : ℝ) + 1) + (5 / 4 * ((T : ℝ) + 1) + (D + 1) * K))
  obtain ⟨kb, hkbig⟩ := eventually_atTop.mp (hbig.and
    ((Real.tendsto_log_atTop.comp encounter_tendsto_size).eventually_ge_atTop (1 + Bm)))
  let d := δ / 40
  let Cs := (Ce + Cf) + d⁻¹ * (Cf + 2 * Ce)
  have hd : 0 < d := by dsimp [d]; positivity
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  refine ⟨1 / 20, Creg, D, CD, by norm_num, hCreg, ?_, hDr, hDd, hCD,
    12 * Cs, by positivity, max kf (max km (max kp (max kw (max kc (max kcw (max ks kb)))))), ?_⟩
  · simpa only [T, Nat.cast_add, Nat.cast_ofNat] using hDt
  intro k hk t ht i₀ i₁ hi₀₁ hlen f g _hfinite
  obtain ⟨hkf, hkm, hkp, hkw, hkc, hkcw, hks, hkb⟩ :
      kf ≤ k ∧ km ≤ k ∧ kp ≤ k ∧ kw ≤ k ∧ kc ≤ k ∧ kcw ≤ k ∧ ks ≤ k ∧ kb ≤ k := by
    simpa only [max_le_iff] using hk
  have hs := hSchedule k hks t ht
  exact resample_regular_assemble F P hP μ lam₁ lam₂ υ A₀ T₀ D₀
    δ c Cp Bp c₁ uStar ε Cε a Z Cf Ce Cm vp wp vc wc K hδ hZ hCf hCe hCm hK k t ht
    T rfl Bm Bp0 Bp1 Creg D Bc0 Bc1 B hBm hBm' (le_max_left _ _)
    (le_max_left _ _) (le_max_right _ _) hBp0 hBp1 (le_max_right _ _) (le_max_left _ _)
    (le_max_right _ _)
    hDpos (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hBc0 hBc1 (le_max_right _ _) (le_max_left _ _)
    (le_max_right _ _)
    (hPassCut k hkp t ht) (hPassWalk k hkw t ht) (hCylCut k hkc t ht) (hCylWalk k hkcw t ht)
    (hCenter k hkm t ht) hs (hFreq k hkf t ht) (he ⟨(k, t), hs.1, ht⟩) (hkbig k hkb) i₀ i₁ hi₀₁ hlen
    f g

open Classical in
/-- Uniformly over fine locations, the old-weight and conditional replacement tests hold
at all but a prescribed fraction of the radii, conditional on the estimates from §25. -/
theorem regular_radii_of_useful_of_inputs
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω}
          ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ)
                  ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ), 0
      ≤ Z →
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
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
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
    (h_layerEnds_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
          (∃ π : (latticeGraph 1).Walk
              (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i *
                  (q.val.1 ^ 19))))) v,
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
          (∃ π : (latticeGraph 1).Walk v
              (cutSite ((q.val.1 ^ 19)) (i + 1)
                (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)})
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
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ : ℝ) (hD₀ : 1 ≤ D₀) :
    ∀ δ₁ : ℝ, 0 < δ₁ →
    ∃ α Creg D CD : ℝ, 0 < α ∧ 0 < Creg ∧ 10 * ((T₀ : ℝ) + 2) < D ∧ 10 * Creg < D ∧
      10 * (D₀ + 2) < D ∧ 0 < CD ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      P {ω | ∃ ij ∈ (Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ)
      ^ 3)),
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((ij.1 - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - ij.1) * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
        |ij.2 * (⌊scaleW μ (k ^ 19 : ℕ) t⌋₊ : ℤ)| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 3 ∧
        δ₁ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
          (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
            ¬ IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
              (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) ij.1
              (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊) ω).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-20 : ℝ)) :=
  regular_radii_of_useful_of_inputs_core h_intervalZ_tail_and_freq
    h_compact_and_short_of_shellZ_le h_layerEnds_holdsWOP h_center_of_shellZ_le h_scaleR_growth F
    hU P hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ hD₀

end

end FPPCurvature
