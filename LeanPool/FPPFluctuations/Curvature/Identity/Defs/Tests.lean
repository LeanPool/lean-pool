/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Interval tests, shell weights, and scaled coordinates (pl:3553–3603, 3645, 3690–3694). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The minimum reduced cost `S(x, y)` between the cut sites `(iL, y)` and `(jL, w)` in the
layers between them (h:cuts, pl:3056), tangent at `t`. -/
noncomputable def cutReduced (μ : PtNorm 1) (t : ℝ) (L : ℕ) (ω : Config 1) (i j y w : ℤ) : EReal :=
  (layeredTime L i j ω y w : EReal) -
    ((tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w - cutSite L i y) : ℝ) : EReal)

/-- The error `E = C_ε (z + log(2 + h_I/l) + log H_l(x, y))^{C_ε} Q_l` (l:sub, pl:3573–3575),
with the reference line of slope `t` through `(0, h)`. -/
noncomputable def testError (μ : PtNorm 1) (t h : ℝ) (Cε z hI l : ℝ) (x y : Vertex 1) : ℝ :=
  Cε * (z + Real.log (2 + hI / l) + Real.log (profileH μ t h l x y)) ^ Cε * scaleR μ l t

/-- The three tests (l:lin, l:shape, l:up; pl:3553–3569) on the interval of whole layers
`a ≤ ι < b`, with constants `c₁, u_*, ε, C_ε`, parameter `z` and reference line through `(0, h)`. -/
def IntervalTests (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ) (c₁ uStar ε Cε z : ℝ)
    (ω : Config 1) : Prop :=
  (∀ (l α : ℝ), (L : ℝ) ≤ l → (a * L : ℝ) ≤ α → α + l ≤ (b * L : ℝ) →
    ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
      (∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) →
        c₁ * |lineOffset t 0 (y - x)| / scaleR μ l t -
            testError μ t h Cε z ((b - a) * L) l x y ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω π) ∧
  (∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
    ((((1 - ε) * profileK μ t ((j - i) * L) (lineOffset t 0 (cutSite L j w - cutSite L i y)) -
        testError μ t h Cε z ((b - a) * L) ((j - i) * L) (cutSite L i y) (cutSite L j w) : ℝ)) :
          EReal) ≤ cutReduced μ t L ω i j y w) ∧
  (∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ∀ y w : ℤ,
    |lineOffset t 0 (cutSite L j w - cutSite L i y)| ≤ uStar * ((j - i) * L) →
      cutReduced μ t L ω i j y w ≤
        ((((1 + ε) * profileK μ t ((j - i) * L) (lineOffset t 0 (cutSite L j w - cutSite L i y)) +
          testError μ t h Cε z ((b - a) * L) ((j - i) * L) (cutSite L i y) (cutSite L j w) : ℝ)) :
            EReal))

/-- `Z_I` (l:one, pl:3589): the first positive integer for which the tests hold (`⊤` if none). -/
noncomputable def intervalZ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ) (c₁ uStar ε Cε : ℝ)
    (ω : Config 1) : ℝ≥0∞ :=
  ⨅ (z : ℕ) (_ : 1 ≤ z ∧ IntervalTests μ t h L a b c₁ uStar ε Cε z ω), (z : ℝ≥0∞)

/-- `χ(s, r) = max(s/r, r/s)` (l:weight). -/
noncomputable def chiRatio (s r : ℝ) : ℝ := max (s / r) (r / s)

/-- The shells of l:shell as layer-index offsets from the cut: `[0,1), [1,2), [2,4), …,
[2^{K−1}, 2^K)` forward and their reflections backward. -/
def shellIntervals (K : ℕ) : Finset (ℤ × ℤ) :=
  {(0, 1), (-1, 0)} ∪ (Finset.range K).image (fun j => ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1))) ∪
    (Finset.range K).image (fun j => (-(2 : ℤ) ^ (j + 1), -(2 : ℤ) ^ j))

/-- The number of doublings needed to cover time distance `N_*` from layers of length `L`. -/
noncomputable def shellCount (L : ℕ) (Nstar : ℝ) : ℕ := Nat.clog 2 ⌈Nstar / L⌉₊

/-- `Z_r = max_I Z_I χ(h_I, r)^{−λ}` (l:weight, pl:3601) at the cut `i₀`, reference line through
`(0, h)`, over the shells covering `N_*`. -/
noncomputable def shellZ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (Nstar : ℝ) (c₁ uStar ε Cε lam : ℝ)
    (i₀ : ℤ) (r : ℝ) (ω : Config 1) : ℝ≥0∞ :=
  (shellIntervals (shellCount L Nstar)).sup fun I =>
    intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε ω *
      ENNReal.ofReal (chiRatio ((I.2 - I.1) * L) r ^ (-lam))

/-- The exponents `j` of the radii `r = 2^j L` of `𝒟(λ₁, λ₂)` (l:radii, pl:3645). -/
noncomputable def radiiExps (n L : ℕ) (lam₁ lam₂ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun j =>
    (n : ℝ) ^ (1 - lam₂) ≤ (2 : ℝ) ^ j * L ∧ (2 : ℝ) ^ j * L ≤ (n : ℝ) ^ (1 - lam₁)

/-- Scaled time `u(x) = (x₁ − o₁)/r` (l:coords). -/
noncomputable def scaledU (o : Vertex 1) (r : ℝ) (x : Vertex 1) : ℝ := ((x.1 - o.1 : ℤ) : ℝ) / r

/-- Scaled height `y(x) = P(x − o)/W_r` (l:coords). -/
noncomputable def scaledY (μ : PtNorm 1) (t : ℝ) (o : Vertex 1) (r : ℝ) (x : Vertex 1) : ℝ :=
  lineOffset t 0 (x - o) / scaleW μ r t

/-- The reduced cost of the steps `i, …, j − 1` of a walk. -/
noncomputable def segmentReduced (μ : PtNorm 1) (t : ℝ) (ω : Config 1) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (i j : ℕ) : ℝ :=
  segmentCost ω π i j - tangentLine μ t (deriv (slopeCost μ) t) (π.getVert j - π.getVert i)

/-- (CG-DEFS) The three tests with an arbitrary error function and a largest length. -/
def TestsWithError (μ : PtNorm 1) (t : ℝ) (L : ℕ) (a b : ℤ) (lmax c₁ uStar ε : ℝ)
    (Err : ℝ → Vertex 1 → Vertex 1 → ℝ) (ω : Config 1) : Prop :=
  (∀ (l α : ℝ), (L : ℝ) ≤ l → l ≤ lmax → (a * L : ℝ) ≤ α → α + l ≤ (b * L : ℝ) →
    ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
      (∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) →
        c₁ * |lineOffset t 0 (y - x)| / scaleR μ l t - Err l x y ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω π) ∧
  (∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ((j - i) * L : ℝ) ≤ lmax → ∀ y w : ℤ,
    ((((1 - ε) * profileK μ t ((j - i) * L) (lineOffset t 0 (cutSite L j w - cutSite L i y)) -
        Err ((j - i) * L) (cutSite L i y) (cutSite L j w) : ℝ)) : EReal) ≤
      cutReduced μ t L ω i j y w) ∧
  (∀ i j : ℤ, a ≤ i → i < j → j ≤ b → ((j - i) * L : ℝ) ≤ lmax → ∀ y w : ℤ,
    |lineOffset t 0 (cutSite L j w - cutSite L i y)| ≤ uStar * ((j - i) * L) →
      cutReduced μ t L ω i j y w ≤
        ((((1 + ε) * profileK μ t ((j - i) * L) (lineOffset t 0 (cutSite L j w - cutSite L i y)) +
          Err ((j - i) * L) (cutSite L i y) (cutSite L j w) : ℝ)) : EReal))

/-- (CG-DEFS) The tests hold at every level `Z ≥ Z_I` (P20): `Z_I` is attained (an infimum over `ℕ`
of a nonempty set, when finite), and the error `testError` is monotone in `z`, since its base
`z + log(2 + h_I/l) + log H_l ≥ 1 + log 2 + log 2 > 0` (`h_I, l > 0`, `profileH ≥ 2`) and
`0 ≤ C_ε`, `0 ≤ Q_l` (`Real.sSup_nonneg`). -/
theorem intervalTests_of_intervalZ_le (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (hL : 1 ≤ L) (a b : ℤ)
    (hab : a < b) (c₁ uStar ε Cε : ℝ) (hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z) :
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω := by
  classical
  let good (z : ℕ) := 1 ≤ z ∧ IntervalTests μ t h L a b c₁ uStar ε Cε z ω
  have hfinite : (⨅ (z : ℕ) (_ : good z), (z : ℝ≥0∞)) < ⊤ :=
    hZ.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨z, hz⟩ := iInf_lt_iff.mp hfinite
  obtain ⟨hz, _⟩ := iInf_lt_iff.mp hz
  have hex : ∃ z, good z := ⟨z, hz⟩
  have hgood := Nat.find_spec hex
  have hmin : (Nat.find hex : ℝ≥0∞) ≤ intervalZ μ t h L a b c₁ uStar ε Cε ω :=
    le_iInf fun _ => le_iInf fun hz => by exact_mod_cast Nat.find_min' hex hz
  have hzOne : (1 : ℝ) ≤ (Nat.find hex : ℝ) := by exact_mod_cast hgood.1
  have hzLe : (Nat.find hex : ℝ) ≤ Z := by
    have hle := hmin.trans hZ
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff'] at hle
    exact hle.resolve_right (by linarith only [hzOne])
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have habReal : (a : ℝ) < b := by exact_mod_cast hab
  have hError (l : ℝ) (hl : 0 < l) (x y : Vertex 1) :
      testError μ t h Cε (Nat.find hex) ((b - a) * L) l x y ≤
        testError μ t h Cε Z ((b - a) * L) l x y := by
    have hheight : 0 ≤ ((b : ℝ) - a) * L / l :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr habReal.le) hLpos.le) hl.le
    have hlogLength : 0 ≤ Real.log (2 + (b - a) * L / l) :=
      Real.log_nonneg (by linarith only [hheight])
    have hprofile : (2 : ℝ) ≤ profileH μ t h l x y := by
      unfold profileH scaleW
      exact le_add_of_nonneg_right (by positivity)
    have hlogProfile : 0 ≤ Real.log (profileH μ t h l x y) :=
      Real.log_nonneg (by linarith only [hprofile])
    have hscale : 0 ≤ scaleR μ l t :=
      Real.sSup_nonneg fun _ hr => hr.1.le
    unfold testError
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCε) hscale
    exact Real.rpow_le_rpow (by linarith only [hzOne, hlogLength, hlogProfile])
      (add_le_add_left (add_le_add_left hzLe _) _) hCε
  have hcutPos (i j : ℤ) (hij : i < j) : (0 : ℝ) < (j - i) * L :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hij)) hLpos
  obtain ⟨hlin, hshape, hup⟩ := hgood.2
  refine ⟨?_, ?_, ?_⟩
  · intro l α hl ha hb x y π hπ hs
    exact (sub_le_sub_left (hError l (hLpos.trans_le hl) x y) _).trans
      (hlin l α hl ha hb x y π hπ hs)
  · intro i j hi hij hj y w
    exact (EReal.coe_le_coe_iff.mpr (sub_le_sub_left (hError _ (hcutPos i j hij) _ _) _)).trans
      (hshape i j hi hij hj y w)
  · intro i j hi hij hj y w hd
    exact (hup i j hi hij hj y w hd).trans
      (EReal.coe_le_coe_iff.mpr (add_le_add_right (hError _ (hcutPos i j hij) _ _) _))

/-- The cut-to-cut reduced cost is measurable in the weight field. -/
theorem measurable_cutReduced (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j y w : ℤ) :
    Measurable (fun ω : Config 1 => cutReduced μ t L ω i j y w) := by
  simp only [cutReduced, sub_eq_add_neg]
  exact (measurable_layeredTime L i j y w).coe_ereal_ennreal.add_const _

private theorem measurableSet_intervalTests_linear (μ : PtNorm 1) (t h : ℝ) (L : ℕ)
    (a b : ℤ) (c₁ Cε z : ℝ) :
    MeasurableSet {ω : Config 1 | ∀ (l α : ℝ), (L : ℝ) ≤ l → (a * L : ℝ) ≤ α →
      α + l ≤ (b * L : ℝ) → ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
        IsLayeredWalk L a b π →
        (∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) →
        c₁ * |lineOffset t 0 (y - x)| / scaleR μ l t -
          testError μ t h Cε z ((b - a) * L) l x y ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π} := by
  -- For a fixed walk, all length and placement constraints give closed rays in its cost.
  have hWalk (x y : Vertex 1) (π : (latticeGraph 1).Walk x y) :
      MeasurableSet {ω : Config 1 | ∀ (l α : ℝ), (L : ℝ) ≤ l → (a * L : ℝ) ≤ α →
        α + l ≤ (b * L : ℝ) → IsLayeredWalk L a b π →
        (∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) →
        c₁ * |lineOffset t 0 (y - x)| / scaleR μ l t -
          testError μ t h Cε z ((b - a) * L) l x y ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π} := by
    let costs : Set ℝ := {c | ∀ (l α : ℝ), (L : ℝ) ≤ l → (a * L : ℝ) ≤ α →
      α + l ≤ (b * L : ℝ) → IsLayeredWalk L a b π →
      (∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) →
      c₁ * |lineOffset t 0 (y - x)| / scaleR μ l t -
        testError μ t h Cε z ((b - a) * L) l x y ≤ c}
    have hClosed : IsClosed costs := by
      simp only [costs, Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_Ici
    exact (CurvatureVariance.Infra.FPP.measurable_walkCost_real π).sub_const _
      hClosed.measurableSet
  convert (MeasurableSet.iInter fun (x : Vertex 1) => MeasurableSet.iInter fun (y : Vertex 1) =>
    MeasurableSet.iInter (hWalk x y)) using 1
  ext ω
  simp only [Set.mem_ofPred, Set.mem_iInter]
  exact ⟨fun hw x y π l α hl ha hb hp hs => hw l α hl ha hb x y π hp hs,
    fun hw l α hl ha hb x y π hp hs => hw x y π l α hl ha hb hp hs⟩

/-- The event that the three interval tests hold at a fixed level is measurable. -/
theorem measurableSet_intervalTests (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
    (c₁ uStar ε Cε z : ℝ) :
    MeasurableSet {ω : Config 1 | IntervalTests μ t h L a b c₁ uStar ε Cε z ω} := by
  simp only [IntervalTests, Set.ofPred_and]
  refine (measurableSet_intervalTests_linear μ t h L a b c₁ Cε z).inter
    (MeasurableSet.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun y => MeasurableSet.iInter fun w =>
      measurableSet_le measurable_const (measurable_cutReduced μ t L i j y w)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun y => MeasurableSet.iInter fun w =>
      MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_cutReduced μ t L i j y w) measurable_const

/-- The minimum test level is measurable. -/
theorem measurable_intervalZ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
    (c₁ uStar ε Cε : ℝ) :
    Measurable (fun ω : Config 1 => intervalZ μ t h L a b c₁ uStar ε Cε ω) := by
  classical
  unfold intervalZ
  refine Measurable.iInf fun z => ?_
  have hEvent : MeasurableSet {ω : Config 1 | 1 ≤ z ∧ IntervalTests μ t h L a b c₁ uStar ε Cε z ω}
  :=
    (MeasurableSet.const _).inter (measurableSet_intervalTests μ t h L a b c₁ uStar ε Cε z)
  have hm : Measurable (fun ω : Config 1 =>
      if 1 ≤ z ∧ IntervalTests μ t h L a b c₁ uStar ε Cε z ω then (z : ℝ≥0∞) else ⊤) :=
    Measurable.ite hEvent measurable_const measurable_const
  convert hm using 1
  funext ω
  by_cases hz : 1 ≤ z ∧ IntervalTests μ t h L a b c₁ uStar ε Cε z ω
  · rw [ite_eq_left hz]
    exact le_antisymm (iInf_le _ hz) (le_iInf fun _ => le_rfl)
  · rw [ite_eq_right hz]
    exact top_unique (le_iInf fun hp => (hz hp).elim)

/-- The weighted maximum of the shell test levels is measurable. -/
theorem measurable_shellZ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (Nstar : ℝ)
    (c₁ uStar ε Cε lam : ℝ) (i₀ : ℤ) (r : ℝ) :
    Measurable (fun ω : Config 1 => shellZ μ t h L Nstar c₁ uStar ε Cε lam i₀ r ω) := by
  simp only [shellZ, Finset.sup_eq_iSup]
  exact Measurable.iSup fun I => Measurable.iSup fun _ =>
    (measurable_intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε).mul_const _

end FPPCurvature
