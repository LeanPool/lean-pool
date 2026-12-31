/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Select
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Ends
import LeanPool.FPPFluctuations.Curvature.Approach.Total.BoxBounds
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Candidates
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Integration
import LeanPool.FPPFluctuations.Curvature.Approach.Total.LawShift
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Multiplicity
import LeanPool.FPPFluctuations.Curvature.Approach.Total.GridNumber
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Radii
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The encounter moment estimate at a fixed size, after the constants and tests are chosen. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice


private theorem encounter_shifted_test_moment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 0 < L) (ρ : ℕ) (hρ : 0 < ρ)
    (hW : 2 ≤ scaleW μ ((ρ : ℝ) * L) t) (m : ℤ) (f g : Fin 2 → ℤ → EReal)
    (C₀ CM : ℝ) (j : ℕ) (A : Finset (ℤ × ℤ)) (d : ℕ) (G : ℤ × ℤ → Set (Config 1))
    (hG : ∀ w, MeasurableSet (G w)) :
    let D := ⌊scaleW μ ((ρ : ℝ) * L) t⌋₊
    let z := fun o : ℤ × ℤ => encounterGridPoint t L ρ D o.1 (o.2 * d)
    let Z := A.image z
    let S := fun w => approachEvent μ t L 0 m f g ρ C₀ w.1 w.2 ∩ G w
    let B := ⋃ w ∈ Z, approachBoxEdges μ t L ρ w.1 w.2
    let ν := fun _ : Edge 1 => F
    (∀ o ∈ A, 0 + 20 * (ρ : ℤ) ≤ (z o).1 ∧ (z o).1 + 20 * (ρ : ℤ) ≤ m) →
    (∀ J, ∀ᵐ ω ∂P, layeredValue μ t L 0 m (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t L 0 m (f J) (g J) ω ≠ ⊥) →
    ((∀ w ∈ Z, 0 + 20 * (ρ : ℤ) ≤ w.1 ∧ w.1 + 20 * (ρ : ℤ) ≤ m) →
      (∀ a c : ℝ, (Z.filter fun w => a ≤ ((w.1 * L : ℤ) : ℝ) ∧
        ((w.1 * L : ℤ) : ℝ) < a + ((ρ * L : ℕ) : ℝ) ∧
        c ≤ lineOffset t 0 (cutSite L w.1 w.2) ∧
        lineOffset t 0 (cutSite L w.1 w.2) < c + scaleW μ (ρ * L : ℕ) t).card ≤ 5) →
      ∀ (x : Config 1) (f' g' : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi ν,
          layeredValue μ t L 0 m (f' J) (g' J) (refill B x ξ) ≠ ⊤ ∧
          layeredValue μ t L 0 m (f' J) (g' J) (refill B x ξ) ≠ ⊥) →
        (∫⁻ ξ, (∑ w ∈ Z, (approachEvent μ t L 0 m f' g' ρ C₀ w.1 w.2 ∩ G w).indicator
          (fun _ => (1 : ℝ≥0∞)) (refill B x ξ)) ^ j ∂Measure.infinitePi ν) ≤ ENNReal.ofReal CM) →
    (∫⁻ ω, (∑ w ∈ Z, (S w).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ j ∂P) ≤ ENNReal.ofReal CM := by
  dsimp only
  intro hEnd hfin h
  let D := ⌊scaleW μ ((ρ : ℝ) * L) t⌋₊
  let z := fun o : ℤ × ℤ => encounterGridPoint t L ρ D o.1 (o.2 * d)
  let Z := A.image z
  let S := fun w => approachEvent μ t L 0 m f g ρ C₀ w.1 w.2 ∩ G w
  let B := ⋃ w ∈ Z, approachBoxEdges μ t L ρ w.1 w.2
  let ν := fun _ : Edge 1 => F
  have hPpi : P = Measure.infinitePi ν := CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP
  have hEnd' (w : ℤ × ℤ) (hw : w ∈ Z) : 0 + 20 * (ρ : ℤ) ≤ w.1 ∧ w.1 + 20 * (ρ : ℤ) ≤ m := by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hw
    exact hEnd o ho
  have hgrid (w : ℤ × ℤ) (hw : w ∈ Z) : (ρ : ℤ) ∣ w.1 ∧ (D : ℤ) ∣ w.2 := by
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩
  have hD : 0 < D := Nat.floor_pos.mpr (by linarith only [hW])
  have hD' : scaleW μ ((ρ : ℝ) * L) t ≤ 2 * (D : ℝ) := by
    have hh := Nat.lt_floor_add_one (scaleW μ ((ρ : ℝ) * L) t)
    change scaleW μ ((ρ : ℝ) * L) t < (D : ℝ) + 1 at hh
    linarith only [hh, hW]
  have hpack := encounterGrid_packing t hL hρ hD hD' Z hgrid
  let V := fun ω => (∑ w ∈ Z, (S w).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ j
  have hv : Measurable V := (Finset.measurable_sum _ fun w _ =>
    Measurable.indicator measurable_const ((measurableSet_approachEvent ..).inter (hG
      w))).pow_const _
  change (∫⁻ ω, V ω ∂P) ≤ ENNReal.ofReal CM
  rw [hPpi]
  apply encounter_lintegral_le_of_refill ν B V hv
    (fun J ω => layeredValue μ t L 0 m (f J) (g J) ω ≠ ⊤ ∧
      layeredValue μ t L 0 m (f J) (g J) ω ≠ ⊥) (by rwa [← hPpi]) _
  intro x hfx
  exact h hEnd' (by simpa only [Nat.cast_mul] using hpack) x f g hfx

private theorem encounter_shifted_event_at_scale (μ : PtNorm 1) (k : ℕ) (hk₂ : 2 ≤ k)
    (t : ℝ) (ht : |t| ≤ 5 / 4) (A₀ υ lam₁ l₁ l₂ c₁ uStar ε' Cε₀ lam Z Cp Bp c K C₀ Bmax : ℝ)
    (m : ℤ) (f g : Fin 2 → ℤ → EReal) (o : ℤ × ℤ) (ω : Config 1)
    (b : ℕ) (hb : b ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂)
    (hK : 0 < K) (hbigN : max 3 (10 + 5 * K) ≤ ((k ^ 20 : ℕ) : ℝ))
    (hbigυ' : 12 ≤ ((k ^ 20 : ℕ) : ℝ) ^ υ)
    (hlogBig' : 1 + c⁻¹ ^ 2 ≤ Real.log ((k ^ 20 : ℕ) : ℝ))
    (HW : ∀ s : ℝ, ((k ^ 19 : ℕ) : ℝ) ≤ s →
      scaleW μ (k ^ 19 : ℕ) t ≤ c⁻¹ ^ 2 * scaleW μ s t)
    (hEndω : ω ∈ encounterLayerEnds μ k t Cp Bp)
    (Hsc : let n := ((k ^ 20 : ℕ) : ℝ)
      let L := ((k ^ 19 : ℕ) : ℝ)
      let r := (2 : ℝ) ^ b * L
      let Pstar := Real.log n ^ A₀
      let Pends := Cp * Real.log n ^ Bp
      0 < scaleR μ r t ∧ 2 ≤ scaleW μ r t ∧ scaleW μ r t ≤ K * n ∧
        scaleW μ r t ≤ (2 : ℝ) ^ b * scaleW μ L t ∧
        Pstar * scaleR μ L t ≤ scaleR μ r t ∧ Pstar * scaleW μ L t ≤ scaleW μ r t ∧
        Pends * scaleR μ L t ≤ scaleR μ r t ∧ Pends * scaleW μ L t ≤ scaleW μ r t)
    (hField :
    ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂, ∀ (a b i h : ℤ)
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
      0 ≤ Pstar → (1 + B) * Pstar ≤ Real.log ((k : ℝ) ^ 20) ^ (A₀ + 1) →
      (∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t) →
      0 < scaleR μ r t → 1 ≤ scaleW μ r t →
      Pstar * scaleR μ L t ≤ scaleR μ r t → Pstar * scaleW μ L t ≤ scaleW μ r t →
      shellZ μ t (h - t * (i * (k ^ 19))) L (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
        c₁ uStar ε' Cε₀ lam i r ω ≤ ENNReal.ofReal Z →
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
      ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2)
    :
    let n : ℕ := k ^ 20
    let L : ℕ := k ^ 19
    let ρ (b : ℕ) := (2 : ℕ) ^ b
    let r (b : ℕ) : ℝ := (ρ b : ℝ) * L
    let d := ⌊scaleW μ L t⌋₊
    let Dr (b : ℕ) := ⌊scaleW μ (r b) t⌋₊
    let z (b : ℕ) (o : ℤ × ℤ) := encounterGridPoint t L (ρ b) (Dr b) o.1 (o.2 * d)
    let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
    let Pstar := Real.log (n : ℝ) ^ A₀
    (2 * (r b * (n : ℝ) ^ υ) ≤ Rstar ∧
      r b ≤ 4 * (n : ℝ) ^ (101 / 100 : ℝ) / (2 * Bmax) ∧ r b ≤ n) →
    ((0 ≤ o.1 ∧ o.1 ≤ m) ∧ Rstar ≤ ((o.1 * L : ℤ) : ℝ) ∧
      Rstar ≤ (((m - o.1) * L : ℤ) : ℝ) ∧ |o.2 * (d : ℤ)| ≤ (n : ℤ) ^ 3) →
    (0 + 20 * (ρ b : ℤ) ≤ (z b o).1 ∧ (z b o).1 + 20 * (ρ b : ℤ) ≤ m) →
    |o.1 * (L : ℤ)| ≤ (n : ℤ) ^ 3 →
    shellZ μ t ((o.2 * (d : ℤ) : ℤ) - t * (o.1 * (k ^ 19))) L
      (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε' Cε₀ lam o.1
      ((2 : ℝ) ^ b * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
    IsEncounter μ t L 0 m f g Pstar Rstar o.1 (o.2 * d) ω →
    ω ∈ approachEvent μ t L 0 m f g (ρ b) C₀ (z b o).1 (z b o).2 := by
  dsimp only
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let ρ (b : ℕ) := (2 : ℕ) ^ b
  let r (b : ℕ) : ℝ := (ρ b : ℝ) * L
  let d := ⌊scaleW μ L t⌋₊
  let Dr (b : ℕ) := ⌊scaleW μ (r b) t⌋₊
  let z (b : ℕ) (o : ℤ × ℤ) := encounterGridPoint t L (ρ b) (Dr b) o.1 (o.2 * d)
  let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
  let Pstar := Real.log (n : ℝ) ^ A₀
  intro hroom hGeo hGo hobound hbq hEnc
  change ω ∈ approachEvent μ t L 0 m f g (ρ b) C₀ (z b o).1 (z b o).2
  have hrwl (b : ℕ) : r b = (2 : ℝ) ^ b * (L : ℝ) := natCast_two_pow_mul b L
  have hrw (b : ℕ) : r b = (2 : ℝ) ^ b * (k : ℝ) ^ 19 := by
    simpa only [L, Nat.cast_pow] using hrwl b
  have hnr : ((k : ℝ) ^ 20) = n := by simp only [n, Nat.cast_pow]
  have HH := Hsc
  dsimp only at HH
  rw [← hrwl b] at HH
  obtain ⟨hQb, hWb, hWub, _, hPq, hPw, hEq, hEw⟩ := HH
  have hb₀ : 0 < ρ b := by dsimp [ρ]; positivity
  have hb₁ : 0 < Dr b := Nat.floor_pos.mpr (by linarith only [hWb])
  have hbL : (L : ℝ) ≤ r b * (n : ℝ) ^ υ := by
    have hrL : (L : ℝ) ≤ r b := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hb₀)
    exact hrL.trans (le_mul_of_one_le_right (by dsimp [r]; positivity) (by linarith only [hbigυ']))
  have hPamp : (1 + c⁻¹ ^ 2) * Pstar ≤ Real.log (n : ℝ) ^ (A₀ + 1) := by
    rw [Real.rpow_add (by linarith only [hlogBig', sq_nonneg c⁻¹]), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hlogBig' (by dsimp [Pstar]; positivity)
  dsimp only [z, Dr]
  rw [hrw b]
  refine hField b hb 0 m o.1 (o.2 * d) ω f g Pstar Rstar (c⁻¹ ^ 2)
    (by omega) hGeo.1.1 hGeo.1.2
    (by simpa only [← hrw] using hGo.1) (by simpa only [← hrw] using hGo.2)
    (by simpa only [sub_zero] using hGeo.2.1) hGeo.2.2.1
    (by simpa only [← hrw, hnr] using hroom.1)
    (by simpa only [← hrw, hnr] using hbL)
    (by simpa only [← hrw, hnr] using hroom.2.1)
    (by dsimp [Pstar]; positivity) (by simpa only [hnr] using hPamp) HW
    (by simpa only [← hrw] using hQb) (by rw [← hrw]; linarith only [hWb])
    (by simpa only [← hrw] using hPq) (by simpa only [← hrw] using hPw) hbq ?_ hEnc
  intro v l hv _hl _hl' hvl hvr
  rw [← hrw] at hv ⊢
  have hbox := encounter_shifted_box_bounds μ t ht hb₀ hb₁ o.1 (o.2 * d)
    ((n : ℝ) ^ 3) ((n : ℝ) ^ 3)
    (by exact_mod_cast hobound) (by exact_mod_cast hGeo.2.2.2)
    (Nat.floor_le (sq_nonneg _)) v hv
  have H := encounter_box_inside_large n (r b) K (scaleW μ (r b) t)
    (|(v.1 : ℝ)|) (|(v.2 0 : ℝ)|) hK ((le_max_right _ _).trans hbigN)
    hroom.2.2 hWub hbox.1 hbox.2
  exact encounter_layer_ends_at_vertex μ k t Cp Bp (ρ b) ω hEndω v l H.1 H.2 hvl hvr hEq hEw

/-- The statement assumed as `hFbad` in `encounter_moment_on_fine_grid`. -/
private abbrev EncounterMomentOnFineGridHFbad (P : Measure (Config 1)) (μ : PtNorm 1)
    (k : ℕ) (t : ℝ) (j : ℕ) (l₁ l₂ c₁ uStar ε' Cε₀ lam Z CF :
      ℝ) : Prop :=
    P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3
      ∧
              (1 / 4 : ℝ) * (radiiExps (k ^ 20) ((k ^ 19)) l₁ l₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) l₁ l₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε' Cε₀ lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (CF * ((k : ℝ) ^ 20) ^ (-(6 * (j : ℝ))))

/-- The statement assumed as `hSc` in `encounter_moment_on_fine_grid`. -/
private abbrev EncounterMomentOnFineGridHSc (μ : PtNorm 1) (k : ℕ) (t : ℝ) (_j : ℕ)
    (c A₀ l₁ l₂ Cp Bp K :
      ℝ) : Prop :=
    let n : ℝ := (k ^ 20 : ℕ)
      let L : ℝ := (k ^ 19 : ℕ)
      2 ≤ scaleW μ L t ∧
      (∀ s : ℝ, L ≤ s → scaleW μ L t ≤ c⁻¹ ^ 2 * scaleW μ s t) ∧
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂,
        let r := (2 : ℝ) ^ j * L
        let Pstar := Real.log n ^ A₀
        let Pends := Cp * Real.log n ^ Bp
        0 < scaleR μ r t ∧ 2 ≤ scaleW μ r t ∧ scaleW μ r t ≤ K * n ∧
        scaleW μ r t ≤ (2 : ℝ) ^ j * scaleW μ L t ∧
        Pstar * scaleR μ L t ≤ scaleR μ r t ∧ Pstar * scaleW μ L t ≤ scaleW μ r t ∧
        Pends * scaleR μ L t ≤ scaleR μ r t ∧ Pends * scaleW μ L t ≤ scaleW μ r t

/-- The statement assumed as `hMoment` in `encounter_moment_on_fine_grid`. -/
private abbrev EncounterMomentOnFineGridHMoment (F : Measure ℝ≥0)
    (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℕ) (t : ℝ) (j : ℕ)
    (a _c _Z CM C₀ :
      ℝ) (ρM : ℕ) (G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1)) : Prop :=
    ∀ ρ : ℕ, ρM ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - Real.exp (-2 * (Real.log 2 + (6 * (j : ℝ) + 6) / a))) ≤
        P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          5) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal CM

/-- The statement assumed as `hField` in `encounter_moment_on_fine_grid`. -/
private abbrev EncounterMomentOnFineGridHField (μ : PtNorm 1) (k : ℕ) (t : ℝ) (_j : ℕ)
    (_a υ A₀ l₁ l₂ c₁ uStar ε' Cε₀ lam Z C₀ Bmax :
      ℝ) : Prop :=
    ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂, ∀ (a b i h : ℤ)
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
      0 ≤ Pstar → (1 + B) * Pstar ≤ Real.log ((k : ℝ) ^ 20) ^ (A₀ + 1) →
      (∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t) →
      0 < scaleR μ r t → 1 ≤ scaleW μ r t →
      Pstar * scaleR μ L t ≤ scaleR μ r t → Pstar * scaleW μ L t ≤ scaleW μ r t →
      shellZ μ t (h - t * (i * (k ^ 19))) L (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
        c₁ uStar ε' Cε₀ lam i r ω ≤ ENNReal.ofReal Z →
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
      ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2

/-- The conclusion of `encounter_moment_on_fine_grid`. -/
private abbrev EncounterMomentOnFineGridConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (k : ℕ) (t : ℝ) (j : ℕ) (ε lam₁ υ A₀ l₁ l₂ CE CF CM Bmax :
      ℝ) (m : ℤ) (f g : Fin 2 → ℤ → EReal) : Prop :=
    let n : ℕ := k ^ 20
    let L : ℕ := k ^ 19
    let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
    let Pstar := Real.log (n : ℝ) ^ A₀
    let d := ⌊scaleW μ L t⌋₊
    let A := encounterCandidates n L d 0 m Rstar
    let R := radiiExps n L l₁ l₂
    let ρ (b : ℕ) := (2 : ℕ) ^ b
    let r (b : ℕ) : ℝ := (ρ b : ℝ) * L
    let Dr (b : ℕ) := ⌊scaleW μ (r b) t⌋₊
    let z (b : ℕ) (o : ℤ × ℤ) := encounterGridPoint t L (ρ b) (Dr b) o.1 (o.2 * d)
    A.card ≤ 12 * n ^ 5 →
    (∀ b ∈ R, 24 * r b ≤ Rstar ∧ 2 * (r b * (n : ℝ) ^ υ) ≤ Rstar ∧
      r b ≤ 4 * (n : ℝ) ^ (101 / 100 : ℝ) / (2 * Bmax) ∧ r b ≤ n) →
    (∀ o ∈ A, (0 ≤ o.1 ∧ o.1 ≤ m) ∧ Rstar ≤ ((o.1 * L : ℤ) : ℝ) ∧
      Rstar ≤ (((m - o.1) * L : ℤ) : ℝ) ∧ |o.2 * (d : ℤ)| ≤ (n : ℤ) ^ 3) →
    (∀ o ∈ A, |o.1 * (L : ℤ)| ≤ (n : ℤ) ^ 3) →
    (∀ b ∈ R, ∀ o ∈ A, 0 + 20 * (ρ b : ℤ) ≤ (z b o).1 ∧ (z b o).1 + 20 * (ρ b : ℤ) ≤ m) →
    let Csum := 12 * (CE + CF + 12) ^ (1 / (j : ℝ)) +
      (12 / Real.log 2) * CM ^ (1 / (j : ℝ))
    (∫⁻ ω, ((encounterSet μ t n L 0 m f g Pstar Rstar ω).card : ℝ≥0∞) ^ j ∂P) ≤
      ENNReal.ofReal (Csum ^ j * (n : ℝ) ^ ε)

/-- The proof of `encounter_moment_on_fine_grid`, stated with names for its long hypotheses and
its conclusion. -/
private theorem encounter_moment_on_fine_grid_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (k : ℕ) (hk₂ : 2 ≤ k) (t : ℝ) (ht : |t| ≤ 5 / 4) (j : ℕ) (hj : 1 ≤ j)
    (ε β a c lam₁ υ A₀ l₁ l₂ c₁ uStar ε' Cε₀ lam Z Cp Bp K CE CF CM C₀ Bmax :
      ℝ) (hε : 0 < ε) (ha : 0 < a) (hK : 0 < K) (hCE : 0 < CE) (hCF : 0 < CF) (hCM : 0 < CM)
    (hlβ₁ : l₁ = 1 / 20 - 2 * β) (hlβ₂ : l₂ = 1 / 20 - β) (hpower : 4 * β + ε / (2 * j) ≤ ε / j)
    (hLog : Real.log ((k ^ 20 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (ε / (2 * j)))
    (hlogBig : 1 + c⁻¹ ^ 2 ≤ Real.log ((k ^ 20 : ℕ) : ℝ)) (hbigυ : 12 ≤ ((k ^ 20 : ℕ) : ℝ) ^ υ)
    (ρM : ℕ) (hbigβ : (ρM : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ β)
    (hbigN : max 3 (10 + 5 * K) ≤ ((k ^ 20 : ℕ) : ℝ))
    (hRlow : a * Real.log ((k ^ 20 : ℕ) : ℝ) ≤ (radiiExps (k ^ 20) (k ^ 19) l₁ l₂).card)
    (hRhigh : ((radiiExps (k ^ 20) (k ^ 19) l₁ l₂).card : ℝ) ≤
      (3 / Real.log 2) * Real.log ((k ^ 20 : ℕ) : ℝ))
    (hEbad : P (encounterLayerEnds μ k t Cp Bp)ᶜ ≤ ENNReal.ofReal (CE * ((k ^ 20 : ℕ) : ℝ) ^ (-(6 *
      (j : ℝ)))))
    (hFbad : EncounterMomentOnFineGridHFbad P μ k t j l₁ l₂ c₁ uStar ε' Cε₀ lam Z CF)
    (hSc : EncounterMomentOnFineGridHSc μ k t j c A₀ l₁ l₂ Cp Bp K)
    (G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
    (hG : ∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y))
    (hMoment : EncounterMomentOnFineGridHMoment F P μ k t j a c Z CM C₀ ρM G)
    (hField : EncounterMomentOnFineGridHField μ k t j a υ A₀ l₁ l₂ c₁ uStar ε' Cε₀ lam Z C₀ Bmax)
    (m : ℤ) (f g : Fin 2 → ℤ → EReal)
    (hfin : ∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) 0 m (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) 0 m (f J) (g J) ω ≠ ⊥) :
    EncounterMomentOnFineGridConclusion P μ k t j ε lam₁ υ A₀ l₁ l₂ CE CF CM Bmax m f g := by
  unfold EncounterMomentOnFineGridConclusion
  classical
  dsimp only
  intro hAcard hroom hAgeom hobound hendroom
  let D := 6 * (j : ℝ)
  let ξ := Real.exp (-2 * (Real.log 2 + (D + 6) / a))
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let Pstar := Real.log (n : ℝ) ^ A₀
  let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
  have hL : 0 < L := pow_pos (zero_lt_two.trans_le hk₂) _
  let d := ⌊scaleW μ L t⌋₊
  let A := encounterCandidates n L d 0 m Rstar
  let E := encounterSet μ t n L 0 m f g Pstar Rstar
  let R := radiiExps n L l₁ l₂
  let ρ (b : ℕ) := (2 : ℕ) ^ b
  let r (b : ℕ) : ℝ := (ρ b : ℝ) * L
  let Dr (b : ℕ) := ⌊scaleW μ (r b) t⌋₊
  let z (b : ℕ) (o : ℤ × ℤ) := encounterGridPoint t L (ρ b) (Dr b) o.1 (o.2 * d)
  let G' (b : ℕ) (w : ℤ × ℤ) := G k t (ρ b) w.1 w.2
  let S (b : ℕ) (w : ℤ × ℤ) := approachEvent μ t L 0 m f g (ρ b) C₀ w.1 w.2 ∩ G' b w
  have hn : (1 : ℝ) ≤ n := (show (1 : ℝ) ≤ 3 by norm_num) |>.trans ((le_max_left _ _).trans hbigN)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hEA (ω) : E ω ⊆ A := encounterSet_subset_candidates μ t n L 0 m f g Pstar Rstar ω
  have hnr : ((k : ℝ) ^ 20) = n := by simp only [n, Nat.cast_pow]
  obtain ⟨hWL, HW, Hsc⟩ := hSc
  have hd : 0 < d := Nat.floor_pos.mpr (by linarith only [hWL])
  have hrmin (b : ℕ) (hb : b ∈ R) : ρM ≤ ρ b := by
    exact_mod_cast hbigβ.trans ((encounter_fine_ratio (zero_lt_two.trans_le hk₂)
      (by simpa only [R, n, L, hlβ₁, hlβ₂] using hb)).1)
  have hMomReady (b : ℕ) (hb : b ∈ R) := hMoment (ρ b) (hrmin b hb)
    (by simpa only [n, r, L, Nat.cast_mul, show (1.01 : ℝ) = 101 / 100 by norm_num] using
      (hroom b hb).2.2.2.trans (by
        have h : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (101 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
        rw [Real.rpow_one] at h
        linarith only [h, show 0 ≤ (n : ℝ) ^ (101 / 100 : ℝ) by positivity]))
  have hGprob (b : ℕ) (hb : b ∈ R) (o : ℤ × ℤ) :
      ENNReal.ofReal (1 - ξ) ≤ P (G' b (z b o)) := (hMomReady b hb).1 _ _
  have hSmeas (b w) : MeasurableSet (S b w) :=
    (measurableSet_approachEvent ..).inter (hG ..).1
  let M (b : ℕ) := ρ b * (⌈(Dr b : ℝ) / d⌉₊ + 2)
  have hMult (b : ℕ) (hb : b ∈ R) (w : ℤ × ℤ) : (A.filter fun o => z b o = w).card ≤ M b := by
    have hWb : 2 ≤ scaleW μ (r b) t := by
      simpa only [r, ρ, L, Nat.cast_pow, Nat.cast_ofNat] using (Hsc b hb).2.1
    exact encounterGrid_fiber_card_le t L (by dsimp [ρ]; positivity) hd
      (Nat.floor_pos.mpr (by linarith only [hWb])) A w
  have hMle (b : ℕ) (hb : b ∈ R) : (M b : ℝ) ≤ 4 * (n : ℝ) ^ (4 * β) := by
    have hWU : scaleW μ (r b) t ≤ (ρ b : ℝ) * scaleW μ L t := by
      simpa only [r, ρ, L, Nat.cast_pow, Nat.cast_ofNat] using (Hsc b hb).2.2.2.1
    have hratio := (encounter_fine_ratio (zero_lt_two.trans_le hk₂)
      (by simpa only [R, n, L, hlβ₁, hlβ₂] using hb)).2
    have hratio' : (ρ b : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
      simpa only [n, ρ, Nat.cast_pow, Nat.cast_ofNat] using hratio
    exact encounter_grid_multiplicity_bound hn₀ (Nat.one_le_pow _ _ (by decide)) hratio'
      hWL (sq_nonneg _) hWU
  have hMIntegral (b : ℕ) (hb : b ∈ R) : (∫⁻ ω,
      (∑ w ∈ A.image (z b), (S b w).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ j ∂P) ≤
      ENNReal.ofReal CM := by
    refine encounter_shifted_test_moment F P hP μ t L hL (ρ b) (by dsimp [ρ]; positivity)
      (by simpa only [r, ρ, L, Nat.cast_pow, Nat.cast_ofNat] using (Hsc b hb).2.1)
      m f g C₀ CM j A d (G' b) (fun w => (hG ..).1) (hendroom b hb) hfin ?_
    exact (hMomReady b hb).2 0 m (A.image (z b))
  let End := encounterLayerEnds μ k t Cp Bp
  let Q (b : ℕ) (o : ℤ × ℤ) (ω : Config 1) :=
    shellZ μ t ((o.2 * (d : ℤ) : ℤ) - t * (o.1 * (k ^ 19))) L
      (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε' Cε₀ lam o.1
      ((2 : ℝ) ^ b * (k ^ 19)) ω ≤ ENNReal.ofReal Z
  let FailFreq : Set (Config 1) := {ω | ∃ i y : ℤ, |i * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧
    |y| ≤ (k ^ 20 : ℤ) ^ 3 ∧
      (1 / 4 : ℝ) * R.card < ((R.filter fun b =>
        ENNReal.ofReal Z < shellZ μ t (y - t * (i * (k ^ 19))) L
          (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε' Cε₀ lam i
          ((2 : ℝ) ^ b * (k ^ 19)) ω).card : ℝ)}
  have heP : P Endᶜ ≤ ENNReal.ofReal (CE * (n : ℝ) ^ (-D)) :=
    hEbad
  have hfP : P FailFreq ≤ ENNReal.ofReal (CF * (n : ℝ) ^ (-D)) := by
    simpa only [← hnr] using hFbad
  have hdisjoint (o : ℤ × ℤ) : Pairwise fun u v : R => Disjoint
      (approachBoxEdges μ t L (ρ u.val) (z u.val o).1 (z u.val o).2)
      (approachBoxEdges μ t L (ρ v.val) (z v.val o).1 (z v.val o).2) := by
    as_aux_lemma =>
      intro u v huv
      have hab : u.val ≠ v.val := fun hh => huv (Subtype.ext hh)
      have hdis (x y : R) (hxy : x.val < y.val) : Disjoint
          (approachBoxEdges μ t L (ρ x.val) (z x.val o).1 (z x.val o).2)
          (approachBoxEdges μ t L (ρ y.val) (z y.val o).1 (z y.val o).2) := by
        exact encounterGridBox_disjoint_of_double_le μ t L (show 0 <
            ρ x.val by dsimp [ρ]; positivity)
          (show 2 * ρ x.val ≤ ρ y.val by
            unfold ρ
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by decide) hxy)
          o.1 _ _
      exact (lt_or_gt_of_ne hab).elim (hdis u v) (fun h => (hdis v u h).symm)
  have hQpass (ω : Config 1) (hω : ω ∉ FailFreq) (o : ℤ × ℤ) (ho : o ∈ A) :
      ((R.filter fun b => ¬Q b o ω).card : ℝ) ≤ (1 / 4 : ℝ) * R.card := by
    apply le_of_not_gt
    intro h
    apply hω
    refine ⟨o.1, o.2 * d, ?_, ?_, ?_⟩
    · simpa only [L, n, Nat.cast_pow] using hobound o ho
    · have hheight : |o.2 * (d : ℤ)| ≤ (n : ℤ) ^ 3 := (hAgeom o ho).2.2.2
      simpa only [n, Nat.cast_pow] using hheight
    · simpa only [Q, not_le, Int.cast_mul, Int.cast_natCast] using h
  have hMove (ω : Config 1) (hEndω : ω ∈ End) (o : ℤ × ℤ) (ho : o ∈ E ω)
      (b : ℕ) (hb : b ∈ R) (hbq : Q b o ω) (hbg : ω ∈ G' b (z b o)) :
      ω ∈ S b (z b o) := by
    have hoA := hEA ω ho
    exact ⟨encounter_shifted_event_at_scale μ k hk₂ t ht A₀ υ lam₁ l₁ l₂ c₁ uStar ε' Cε₀ lam Z
      Cp Bp c K C₀ Bmax m f g o ω b hb hK hbigN hbigυ hlogBig HW hEndω (Hsc b hb)
      hField (hroom b hb).2 (hAgeom o hoA) (hendroom b hb o hoA) (hobound o hoA) hbq
      (Finset.mem_filter.mp ho).2.2.2.2, hbg⟩
  refine encounter_moment_of_test_cover F P hP n j hj hn ε β a CE CF CM hε ha hCE hCF hCM
    hpower hLog R hRlow hRhigh A hAcard E hEA
    z M (fun b hb w => by
      convert hMult b hb w using 2
      ext o
      simp only [Finset.mem_filter]) hMle End FailFreq heP hfP Q (fun ω hω o ho => by
      convert hQpass ω hω o ho using 3
      ext b
      simp only [Finset.mem_filter]) S G' hSmeas hMove
    (fun b w => approachBoxEdges μ t L (ρ b) w.1 w.2) hdisjoint
    (fun b w => (hG ..).1) (fun b w => (hG ..).2) hGprob ?_
  intro b hb
  have he : A.image (z b) = @Finset.image _ _ (Classical.decEq _) (z b) A := by
    ext w
    simp only [Finset.mem_image]
  rw [← he]
  exact hMIntegral b hb

private theorem encounter_moment_on_fine_grid
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℕ) (hk₂ : 2 ≤ k) (t : ℝ) (ht : |t| ≤ 5 / 4)
    (j : ℕ) (hj : 1 ≤ j) (ε β a c lam₁ υ A₀ l₁ l₂ c₁ uStar ε' Cε₀ lam Z Cp Bp K CE CF CM C₀ Bmax :
      ℝ)
    (hε : 0 < ε) (ha : 0 < a) (hK : 0 < K) (hCE : 0 < CE) (hCF : 0 < CF) (hCM : 0 < CM)
    (hlβ₁ : l₁ = 1 / 20 - 2 * β)
    (hlβ₂ : l₂ = 1 / 20 - β) (hpower : 4 * β + ε / (2 * j) ≤ ε / j)
    (hLog : Real.log ((k ^ 20 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (ε / (2 * j)))
    (hlogBig : 1 + c⁻¹ ^ 2 ≤ Real.log ((k ^ 20 : ℕ) : ℝ))
    (hbigυ : 12 ≤ ((k ^ 20 : ℕ) : ℝ) ^ υ)
    (ρM : ℕ) (hbigβ : (ρM : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ β)
    (hbigN : max 3 (10 + 5 * K) ≤ ((k ^ 20 : ℕ) : ℝ))
    (hRlow : a * Real.log ((k ^ 20 : ℕ) : ℝ) ≤ (radiiExps (k ^ 20) (k ^ 19) l₁ l₂).card)
    (hRhigh : ((radiiExps (k ^ 20) (k ^ 19) l₁ l₂).card : ℝ) ≤
      (3 / Real.log 2) * Real.log ((k ^ 20 : ℕ) : ℝ))
    (hEbad : P (encounterLayerEnds μ k t Cp Bp)ᶜ ≤ ENNReal.ofReal (CE * ((k ^ 20 : ℕ) : ℝ) ^ (-(6 *
      (j : ℝ)))))
    (hFbad : P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3
      ∧
              (1 / 4 : ℝ) * (radiiExps (k ^ 20) ((k ^ 19)) l₁ l₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) l₁ l₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε' Cε₀ lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (CF * ((k : ℝ) ^ 20) ^ (-(6 * (j : ℝ)))))
    (hSc :
      let n : ℝ := (k ^ 20 : ℕ)
      let L : ℝ := (k ^ 19 : ℕ)
      2 ≤ scaleW μ L t ∧
      (∀ s : ℝ, L ≤ s → scaleW μ L t ≤ c⁻¹ ^ 2 * scaleW μ s t) ∧
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂,
        let r := (2 : ℝ) ^ j * L
        let Pstar := Real.log n ^ A₀
        let Pends := Cp * Real.log n ^ Bp
        0 < scaleR μ r t ∧ 2 ≤ scaleW μ r t ∧ scaleW μ r t ≤ K * n ∧
        scaleW μ r t ≤ (2 : ℝ) ^ j * scaleW μ L t ∧
        Pstar * scaleR μ L t ≤ scaleR μ r t ∧ Pstar * scaleW μ L t ≤ scaleW μ r t ∧
        Pends * scaleR μ L t ≤ scaleR μ r t ∧ Pends * scaleW μ L t ≤ scaleW μ r t)
    (G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
    (hG : ∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y))
    (hMoment : ∀ ρ : ℕ, ρM ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - Real.exp (-2 * (Real.log 2 + (6 * (j : ℝ) + 6) / a))) ≤
        P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          5) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal CM)
    (hField :
    ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂, ∀ (a b i h : ℤ)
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
      0 ≤ Pstar → (1 + B) * Pstar ≤ Real.log ((k : ℝ) ^ 20) ^ (A₀ + 1) →
      (∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t) →
      0 < scaleR μ r t → 1 ≤ scaleW μ r t →
      Pstar * scaleR μ L t ≤ scaleR μ r t → Pstar * scaleW μ L t ≤ scaleW μ r t →
      shellZ μ t (h - t * (i * (k ^ 19))) L (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
        c₁ uStar ε' Cε₀ lam i r ω ≤ ENNReal.ofReal Z →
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
      ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2)
    (m : ℤ) (f g : Fin 2 → ℤ → EReal)
    (hfin : ∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) 0 m (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) 0 m (f J) (g J) ω ≠ ⊥) :
    let n : ℕ := k ^ 20
    let L : ℕ := k ^ 19
    let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
    let Pstar := Real.log (n : ℝ) ^ A₀
    let d := ⌊scaleW μ L t⌋₊
    let A := encounterCandidates n L d 0 m Rstar
    let R := radiiExps n L l₁ l₂
    let ρ (b : ℕ) := (2 : ℕ) ^ b
    let r (b : ℕ) : ℝ := (ρ b : ℝ) * L
    let Dr (b : ℕ) := ⌊scaleW μ (r b) t⌋₊
    let z (b : ℕ) (o : ℤ × ℤ) := encounterGridPoint t L (ρ b) (Dr b) o.1 (o.2 * d)
    A.card ≤ 12 * n ^ 5 →
    (∀ b ∈ R, 24 * r b ≤ Rstar ∧ 2 * (r b * (n : ℝ) ^ υ) ≤ Rstar ∧
      r b ≤ 4 * (n : ℝ) ^ (101 / 100 : ℝ) / (2 * Bmax) ∧ r b ≤ n) →
    (∀ o ∈ A, (0 ≤ o.1 ∧ o.1 ≤ m) ∧ Rstar ≤ ((o.1 * L : ℤ) : ℝ) ∧
      Rstar ≤ (((m - o.1) * L : ℤ) : ℝ) ∧ |o.2 * (d : ℤ)| ≤ (n : ℤ) ^ 3) →
    (∀ o ∈ A, |o.1 * (L : ℤ)| ≤ (n : ℤ) ^ 3) →
    (∀ b ∈ R, ∀ o ∈ A, 0 + 20 * (ρ b : ℤ) ≤ (z b o).1 ∧ (z b o).1 + 20 * (ρ b : ℤ) ≤ m) →
    let Csum := 12 * (CE + CF + 12) ^ (1 / (j : ℝ)) +
      (12 / Real.log 2) * CM ^ (1 / (j : ℝ))
    (∫⁻ ω, ((encounterSet μ t n L 0 m f g Pstar Rstar ω).card : ℝ≥0∞) ^ j ∂P) ≤
      ENNReal.ofReal (Csum ^ j * (n : ℝ) ^ ε) :=
  encounter_moment_on_fine_grid_core F P hP μ k hk₂ t ht j hj ε β a c lam₁ υ A₀ l₁ l₂ c₁ uStar ε'
    Cε₀ lam Z Cp Bp K CE CF CM C₀ Bmax hε ha hK hCE hCF hCM hlβ₁ hlβ₂ hpower hLog hlogBig hbigυ ρM
    hbigβ hbigN hRlow hRhigh hEbad hFbad hSc G hG hMoment hField m f g hfin

theorem encounter_moment_at_scale (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℕ) (hk₂ : 2 ≤ k) (t : ℝ) (ht : |t| ≤ 5 / 4)
    (j : ℕ) (hj : 1 ≤ j) (ε β a c lam₁ υ A₀ l₁ l₂ c₁ uStar ε' Cε₀ lam Z Cp Bp K CE CF CM C₀ Bmax :
      ℝ)
    (hε : 0 < ε) (ha : 0 < a) (hK : 0 < K) (hCE : 0 < CE) (hCF : 0 < CF) (hCM : 0 < CM)
    (hlam₁ : 0 < lam₁) (hll : lam₁ < l₁) (hlβ₁ : l₁ = 1 / 20 - 2 * β)
    (hlβ₂ : l₂ = 1 / 20 - β) (hBmax : 2 ≤ Bmax)
    (hpower : 4 * β + ε / (2 * j) ≤ ε / j)
    (hLog : Real.log ((k ^ 20 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (ε / (2 * j)))
    (hlogBig : 1 + c⁻¹ ^ 2 ≤ Real.log ((k ^ 20 : ℕ) : ℝ))
    (hbigυ : 12 ≤ ((k ^ 20 : ℕ) : ℝ) ^ υ)
    (ρM : ℕ) (hbigβ : (ρM : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ β)
    (hbigB : 2 * Bmax ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 / 100 : ℝ))
    (hbigN : max 3 (10 + 5 * K) ≤ ((k ^ 20 : ℕ) : ℝ))
    (hRlow : a * Real.log ((k ^ 20 : ℕ) : ℝ) ≤ (radiiExps (k ^ 20) (k ^ 19) l₁ l₂).card)
    (hRhigh : ((radiiExps (k ^ 20) (k ^ 19) l₁ l₂).card : ℝ) ≤
      (3 / Real.log 2) * Real.log ((k ^ 20 : ℕ) : ℝ))
    (hEbad : P (encounterLayerEnds μ k t Cp Bp)ᶜ ≤ ENNReal.ofReal (CE * ((k ^ 20 : ℕ) : ℝ) ^ (-(6 *
      (j : ℝ)))))
    (hFbad : P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3
      ∧ (1 / 4 : ℝ) * (radiiExps (k ^ 20) ((k ^ 19)) l₁ l₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) l₁ l₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε' Cε₀ lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (CF * ((k : ℝ) ^ 20) ^ (-(6 * (j : ℝ)))))
    (hSc :
      let n : ℝ := (k ^ 20 : ℕ)
      let L : ℝ := (k ^ 19 : ℕ)
      2 ≤ scaleW μ L t ∧
      (∀ s : ℝ, L ≤ s → scaleW μ L t ≤ c⁻¹ ^ 2 * scaleW μ s t) ∧
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂,
        let r := (2 : ℝ) ^ j * L
        let Pstar := Real.log n ^ A₀
        let Pends := Cp * Real.log n ^ Bp
        0 < scaleR μ r t ∧ 2 ≤ scaleW μ r t ∧ scaleW μ r t ≤ K * n ∧
        scaleW μ r t ≤ (2 : ℝ) ^ j * scaleW μ L t ∧
        Pstar * scaleR μ L t ≤ scaleR μ r t ∧ Pstar * scaleW μ L t ≤ scaleW μ r t ∧
        Pends * scaleR μ L t ≤ scaleR μ r t ∧ Pends * scaleW μ L t ≤ scaleW μ r t)
    (G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
    (hG : ∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y))
    (hMoment : ∀ ρ : ℕ, ρM ≤ ρ → ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - Real.exp (-2 * (Real.log 2 + (6 * (j : ℝ) + 6) / a))) ≤
        P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)), (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          5) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal CM)
    (hField :
    ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) l₁ l₂, ∀ (a b i h : ℤ)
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
      0 ≤ Pstar → (1 + B) * Pstar ≤ Real.log ((k : ℝ) ^ 20) ^ (A₀ + 1) →
      (∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t) →
      0 < scaleR μ r t → 1 ≤ scaleW μ r t →
      Pstar * scaleR μ L t ≤ scaleR μ r t → Pstar * scaleW μ L t ≤ scaleW μ r t →
      shellZ μ t (h - t * (i * (k ^ 19))) L (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
        c₁ uStar ε' Cε₀ lam i r ω ≤ ENNReal.ofReal Z →
      (∀ (v : Vertex 1) (l : ℤ), v ∈ approachBox μ t L ρ z.1 z.2 → z.1 ≤ l → l < z.1 + ρ →
        l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
        let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
        let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
        (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v, IsLayeredWalk L l (l + 1) p ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ r t ∧
          ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) ∧
        (∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hi), IsLayeredWalk L l (l + 1) q ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ r t ∧
          ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t)) →
      IsEncounter μ t L a b f g Pstar Rstar i h ω →
      ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2)
    (i₀ i₁ : ℤ) (hi : i₀ < i₁)
    (hN : (((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ))
    (f g : Fin 2 → ℤ → EReal)
    (hf : ∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) :
    let n : ℕ := k ^ 20
    let L : ℕ := k ^ 19
    let Csum := 12 * (CE + CF + 12) ^ (1 / (j : ℝ)) + (12 / Real.log 2) * CM ^ (1 / (j : ℝ))
    (∫⁻ ω, ((encounterSet μ t n L i₀ i₁ f g (Real.log (n : ℝ) ^ A₀)
      (2 * (n : ℝ) ^ (1 - lam₁ + υ)) ω).card : ℝ≥0∞) ^ j ∂P) ≤
      ENNReal.ofReal (Csum ^ j * (n : ℝ) ^ ε) := by
  classical
  dsimp only
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let m := i₁ - i₀
  let Pstar := Real.log (n : ℝ) ^ A₀
  let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
  have hL : 0 < L := pow_pos (by omega) _
  refine (encounter_moment_translate_le F P hP μ t n hL i₀ i₁ f g Pstar Rstar j).trans ?_
  have hfin (J : Fin 2) := encounter_finite_translate F P hP μ t hL i₀ i₁ (f J) (g J) (hf J)
  let d := ⌊scaleW μ L t⌋₊
  let A := encounterCandidates n L d 0 m Rstar
  let R := radiiExps n L l₁ l₂
  let ρ (b : ℕ) := (2 : ℕ) ^ b
  let r (b : ℕ) : ℝ := (ρ b : ℝ) * L
  let Dr (b : ℕ) := ⌊scaleW μ (r b) t⌋₊
  let z (b : ℕ) (o : ℤ × ℤ) := encounterGridPoint t L (ρ b) (Dr b) o.1 (o.2 * d)
  have hn₃ : (3 : ℝ) ≤ n := (le_max_left _ _).trans hbigN
  have hn : (1 : ℝ) ≤ n := by linarith only [hn₃]
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hrwl (b : ℕ) : r b = (2 : ℝ) ^ b * (L : ℝ) := by
    exact natCast_two_pow_mul b L
  have hbigυ' : (12 : ℝ) ≤ (n : ℝ) ^ υ := hbigυ
  have hrw (b : ℕ) : r b = (2 : ℝ) ^ b * (k : ℝ) ^ 19 := by
    dsimp only [r, ρ, L]
    push_cast
    rfl
  have hnr : ((k : ℝ) ^ 20) = n := by simp only [n, Nat.cast_pow]
  have hN' : ((m * L : ℤ) : ℝ) ≤ 3 * (n : ℝ) ^ (1.01 : ℝ) := hN
  have hN'' : ((m * L : ℤ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hp : (n : ℝ) ^ (1.01 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    exact hN'.trans ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by nlinarith only [hn₃]))
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hm₀ : (0 : ℝ) ≤ m := by exact_mod_cast (show 0 ≤ m by dsimp [m]; omega)
  have hm : m ≤ 3 * (n : ℤ) ^ 2 := by
    have hh : (m : ℝ) ≤ ((m * L : ℤ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right hm₀ hL₁
    have hp : (n : ℝ) ^ (1.01 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    exact_mod_cast hh.trans (hN'.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
  have hAcard : A.card ≤ 12 * n ^ 5 := encounterCandidates_card_le (by exact_mod_cast hn) hm _
  have hroom (b : ℕ) (hb : b ∈ R) : 24 * r b ≤ Rstar ∧ 2 * (r b * (n : ℝ) ^ υ) ≤ Rstar ∧
        r b ≤ 4 * (n : ℝ) ^ (101 / 100 : ℝ) / (2 * Bmax) ∧ r b ≤ n := by
    as_aux_lemma =>
      have hb' := (Finset.mem_filter.mp hb).2.2
      have hrb : r b ≤ (n : ℝ) ^ (1 - lam₁) := by
        exact (show r b ≤ (n : ℝ) ^ (1 - l₁) by simpa only [r, ρ, Nat.cast_pow, Nat.cast_ofNat]
          using hb').trans
          (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hll]))
      have h₁ : r b ≤ n := hrb.trans
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (show 1 - lam₁ ≤
          1 by linarith only [hlam₁]))
      have hs : 2 * (r b * (n : ℝ) ^ υ) ≤ Rstar := by
        dsimp only [Rstar]
        rw [Real.rpow_add hn₀]
        gcongr
      have hs' : 24 * r b ≤ 2 * (r b * (n : ℝ) ^ υ) := by
        have hh : (12 : ℝ) ≤ (n : ℝ) ^ υ := hbigυ
        linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ r b by dsimp [r]; positivity)]
      have hRmax : r b ≤ 4 * (n : ℝ) ^ (101 / 100 : ℝ) / (2 * Bmax) := by
        refine h₁.trans ((le_div_iff₀ (by linarith only [hBmax])).mpr ?_)
        rw [show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num, Real.rpow_add hn₀, Real.rpow_one]
        have hh : 2 * Bmax ≤ (n : ℝ) ^ (1 / 100 : ℝ) := hbigB
        linarith only [mul_le_mul_of_nonneg_left hh hn₀.le,
          show 0 ≤ (n : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) by positivity]
      exact ⟨hs'.trans hs, hs, hRmax, h₁⟩
  have hAgeom (o : ℤ × ℤ) (ho : o ∈ A) : (0 ≤ o.1 ∧ o.1 ≤ m) ∧ Rstar ≤ ((o.1 * L : ℤ) : ℝ) ∧
      Rstar ≤ (((m - o.1) * L : ℤ) : ℝ) ∧ |o.2 * (d : ℤ)| ≤ (n : ℤ) ^ 3 := by
    simp only [A, encounterCandidates, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ho
    simp only [sub_zero] at ho
    exact ⟨ho.1.1, ho.2⟩
  have hobound (o : ℤ × ℤ) (ho : o ∈ A) : |o.1 * (L : ℤ)| ≤ (n : ℤ) ^ 3 := by
    have hi := (hAgeom o ho).1
    have hprod : 0 ≤ o.1 * (L : ℤ) := mul_nonneg hi.1 (Int.natCast_nonneg L)
    rw [abs_of_nonneg hprod]
    have hn' : m * (L : ℤ) ≤ (n : ℤ) ^ 3 := by exact_mod_cast hN''
    exact (mul_le_mul_of_nonneg_right hi.2 (Int.natCast_nonneg L)).trans hn'
  have hendroom (b : ℕ) (hb : b ∈ R) (o : ℤ × ℤ) (ho : o ∈ A) :
      (0 : ℤ) + 20 * (ρ b : ℤ) ≤ (z b o).1 ∧ (z b o).1 + 20 * (ρ b : ℤ) ≤ m := by
    have hh := (hroom b hb).1
    have hg := hAgeom o ho
    exact encounter_fine_end_room hL (by dsimp [ρ]; positivity) 0 m o.1
      (by simpa only [sub_zero] using hh.trans hg.2.1) (hh.trans hg.2.2.1)
  exact encounter_moment_on_fine_grid F P hP μ k hk₂ t ht j hj ε β a c lam₁ υ A₀ l₁ l₂ c₁ uStar ε'
    Cε₀ lam Z Cp Bp K CE CF CM C₀ Bmax hε ha hK hCE hCF hCM hlβ₁ hlβ₂ hpower
    hLog hlogBig hbigυ ρM hbigβ hbigN hRlow hRhigh hEbad hFbad hSc G hG hMoment hField
    m f g hfin hAcard hroom hAgeom hobound hendroom

end FPPCurvature
