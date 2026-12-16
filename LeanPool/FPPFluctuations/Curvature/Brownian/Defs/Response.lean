/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! Layered profiles, group minima, and the response to shifting one group of starts. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The displacement `d = ⌊W_L⌋`, `L = k¹⁹` (h:sizes, pl:2983–2986). -/
@[expose] noncomputable def respShift (μ : PtNorm 1) (k : ℕ) (t : ℝ) : ℕ :=
  ⌊scaleW μ ((k : ℝ) ^ 19) t⌋₊

/-- The number of layers' lower bound `M = ⌈n^{1+ζ}/L⌉`, `n = k²⁰`, `L = k¹⁹` (h:long,
pl:2988–2990).
-/
@[expose] noncomputable def respLayers (ζ : ℝ) (k : ℕ) : ℕ :=
  ⌈((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19⌉₊

/-- The tilt `q = p + x/Q`, `p = g'(t)`, `Q = Q_n(t)`, `n = k²⁰` (h:window, pl:2992–2994). -/
@[expose] noncomputable def respTilt (μ : PtNorm 1) (k : ℕ) (t x : ℝ) : ℝ :=
  deriv (slopeCost μ) t + x / scaleR μ ((k : ℝ) ^ 20) t

/-- The layered profile `F(y) = min_w {D_L^{[0,m)}(y, w) − q (w − y)}` (h:layer, pl:3006–3008),
the source object on the whole carrier (`EReal`-valued; `< ⊤` for `L, m ≥ 1`, finite almost surely
for the tilts of the window, `layeredProfile_finite_groupValue_eq_of_useful`). -/
@[expose] noncomputable def layeredProfile (L m : ℕ) (q : ℝ) (ω : Config 1) (y : ℤ) : EReal :=
  ⨅ w : ℤ, (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal)

/-- The group minimum `min_{y ∈ I} {f(y) + G(y)}` (h:U, pl:3021–3024). Source domain: `I` nonempty
(every group of the source is nonempty, pl:3017); conventional value `0` for empty `I`. -/
@[expose] noncomputable def groupMin (I : Finset ℤ) (f G : ℤ → ℝ) : ℝ :=
  ⨅ y : I, (f y + G y)

/-- `U_J = min_{y ∈ I_J} {f_J(y) + F(y − s)}` with the profile shifted by `s` (h:U, pl:3021–3024):
`s = 0` gives `U_A, U_B`, `s = d` gives `U_A^d`. Source domain: `I` nonempty and the profile values
`F(y − s)`, `y ∈ I`, finite; there it is the source's `U_J`. The profile is finite almost surely
(`layeredProfile_finite_groupValue_eq_of_useful`, CJ-LAYER), so off a null set this is the source
object; elsewhere `EReal.toReal` gives its conventional value. -/
@[expose] noncomputable def groupValue (L m : ℕ) (q : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (s : ℤ)
    (ω : Config 1) : ℝ :=
  groupMin I f (fun y => (layeredProfile L m q ω (y - s)).toReal)

/-- The response `𝓡(φ) = d⁻¹ ∫ φ(c/Q) (V₀(c) − V_d(c)) dc` (h:resp, pl:3026–3032), with
`V₀(c) = E min(U_A, U_B + c)`, `V_d(c) = E min(U_A^d, U_B + c)` (F1's `minLagMean P U_A U_B c`, by
`rfl`). Source domain: `1 ≤ d` (a conclusion of (R)), `I_A, I_B` nonempty. -/
@[expose] noncomputable def responseFunctional (P : Measure (Config 1)) (L m d : ℕ) (q Q : ℝ)
    (IA IB : Finset ℤ) (fA fB : ℤ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ c, φ (c / Q) *
    ((∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
      ∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P)

theorem groupMin_le {I : Finset ℤ} (f G : ℤ → ℝ) {y : ℤ} (hy : y ∈ I) :
    groupMin I f G ≤ f y + G y := by
  let z : ↥I := ⟨y, hy⟩
  exact ciInf_le (Finite.bddBelow_range (fun z : I => f z + G z)) z

theorem exists_eq_groupMin {I : Finset ℤ} (hI : I.Nonempty) (f G : ℤ → ℝ) :
    ∃ y ∈ I, groupMin I f G = f y + G y := by
  obtain ⟨y, hy, hmin⟩ := I.exists_min_image (fun y => f y + G y) hI
  let : Nonempty I := ⟨⟨y, hy⟩⟩
  exact ⟨y, hy, le_antisymm (groupMin_le f G hy) (le_ciInf fun z => hmin z z.property)⟩

theorem groupMin_add_const (I : Finset ℤ) (hI : I.Nonempty) (f G : ℤ → ℝ) (a : ℝ) :
    groupMin I (fun y => f y + a) G = groupMin I f G + a := by
  obtain ⟨y, hy, heq⟩ := exists_eq_groupMin hI f G
  obtain ⟨z, hz, heq'⟩ := exists_eq_groupMin hI (fun y => f y + a) G
  refine le_antisymm ?_ ?_
  · simpa only [heq, add_right_comm] using groupMin_le (fun y => f y + a) G hy
  · rw [heq', add_right_comm (f z) a (G z)]
    exact add_le_add_left (groupMin_le f G hz) a

open SimpleGraph CurvatureVariance.Infra.FPP in
private theorem response_exists_east_walk {L : ℕ} (hL : 0 < (L : ℤ)) (y : ℤ) (n : ℕ) (x : ℤ) :
    ∃ p : (latticeGraph 1).Walk (vtx x y) (vtx (x + n) y),
      (∀ d ∈ p.darts, ¬ IsVerticalEdge ⟨d.edge, d.edge_mem⟩ ∧
        x ≤ edgeColumn ⟨d.edge, d.edge_mem⟩ ∧ edgeColumn ⟨d.edge, d.edge_mem⟩ < x + n) ∧
      (p.darts.map (fun d => layerOf L ⟨d.edge, d.edge_mem⟩)).Pairwise (· ≤ ·) := by
  induction n generalizing x with
  | zero =>
    rw [show x + ((0 : ℕ) : ℤ) = x by omega]
    exact ⟨Walk.nil, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, hsorted⟩ := ih (x + 1)
    have hadj : (latticeGraph 1).Adj (vtx x y) (vtx (x + 1) y) := by
      apply latticeGraph_adj.mpr
      left
      refine Prod.ext ?_ ?_
      · rfl
      · funext j
        change y = y + 0
        rw [add_zero]
    have hend : x + 1 + (n : ℤ) = x + (↑(n + 1) : ℤ) := by omega
    let d : (latticeGraph 1).Dart := ⟨(vtx x y, vtx (x + 1) y), hadj⟩
    have hc : edgeColumn ⟨d.edge, d.edge_mem⟩ = x := by
      change min x (x + 1) = x
      exact min_eq_left (by omega)
    have hh : ¬ IsVerticalEdge ⟨d.edge, d.edge_mem⟩ := by
      change x ≠ x + 1
      omega
    refine ⟨(Walk.cons hadj p).copy rfl (congrArg (fun z => vtx z y) hend), ?_, ?_⟩
    · simp only [Walk.darts_copy, Walk.darts_cons, List.mem_cons]
      rintro e (rfl | he)
      · change ¬ IsVerticalEdge ⟨d.edge, d.edge_mem⟩ ∧
          x ≤ edgeColumn ⟨d.edge, d.edge_mem⟩ ∧
          edgeColumn ⟨d.edge, d.edge_mem⟩ < x + (↑(n + 1) : ℤ)
        exact ⟨hh, hc.ge, hc.trans_lt (by omega)⟩
      · obtain ⟨hv, hlo, hhi⟩ := hp e he
        exact ⟨hv, (show x ≤ x + 1 by omega).trans hlo, hend ▸ hhi⟩
    · simp only [Walk.darts_copy, Walk.darts_cons, List.map_cons, List.pairwise_cons]
      refine ⟨?_, hsorted⟩
      intro c hmem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      change edgeColumn ⟨d.edge, d.edge_mem⟩ / (L : ℤ) ≤
        edgeColumn ⟨e.edge, e.edge_mem⟩ / (L : ℤ)
      rw [hc]
      exact Int.ediv_le_ediv hL ((show x ≤ x + 1 by omega).trans (hp e he).2.1)

theorem layeredProfile_lt_top {L m : ℕ} (hL : 1 ≤ L) (_hm : 1 ≤ m) (q : ℝ) (ω : Config 1)
    (y : ℤ) : layeredProfile L m q ω y < ⊤ := by
  have hL' : 0 < (L : ℤ) := by omega
  obtain ⟨p, hp, hsorted⟩ := response_exists_east_walk hL' y (m * L) 0
  have hwalk : IsLayeredWalk L 0 m p := by
    refine ⟨fun d hd => ?_, hsorted⟩
    obtain ⟨hv, hlo, hhi⟩ := hp d hd
    refine ⟨fun hj => hv hj.1, Int.ediv_nonneg hlo hL'.le, ?_⟩
    exact (Int.ediv_lt_iff_lt_mul hL').mpr (by simpa only [zero_add, Nat.cast_mul] using hhi)
  have hstart : vtx 0 y = cutSite L 0 y := by simp only [cutSite, zero_mul]
  have hend : vtx (0 + (↑(m * L) : ℤ)) y = cutSite L m y := by
    simp only [cutSite, zero_add, Nat.cast_mul]
  let p' := p.copy hstart hend
  have hwalk' : IsLayeredWalk L 0 m p' := by
    simpa only [p', IsLayeredWalk, SimpleGraph.Walk.darts_copy] using hwalk
  have ht : layeredTime L 0 m ω y y < ⊤ := by
    unfold layeredTime
    exact (iInf₂_le p' hwalk').trans_lt ENNReal.coe_lt_top
  unfold layeredProfile
  refine (iInf_le _ y).trans_lt ?_
  simpa only [sub_self, mul_zero, neg_zero, EReal.coe_zero, add_zero, EReal.coe_ennreal_top] using
    (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr ht :
      (layeredTime L 0 m ω y y : EReal) < ((⊤ : ℝ≥0∞) : EReal))

theorem measurable_layeredProfile (L m : ℕ) (q : ℝ) (y : ℤ) :
    Measurable fun ω => layeredProfile L m q ω y := by
  exact Measurable.iInf fun w => (measurable_layeredTime L 0 m y w).coe_ereal_ennreal.add_const _

theorem measurable_groupValue (L m : ℕ) (q : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (s : ℤ) :
    Measurable (groupValue L m q I f s) := by
  exact Measurable.iInf fun y => measurable_const.add (measurable_layeredProfile L m q
  _).ereal_toReal

/-- Normalization of prices (pl:3045): adding `a` to `f_A` and `b` to `f_B` translates the test. -/
theorem responseFunctional_add_prices (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (L m d : ℕ) (q Q : ℝ) (IA IB : Finset ℤ) (hA : IA.Nonempty) (hB : IB.Nonempty)
    (fA fB : ℤ → ℝ) (φ : ℝ → ℝ) (a b : ℝ)
    (hiA : Integrable (groupValue L m q IA fA 0) P) (hiAd : Integrable (groupValue L m q IA fA d) P)
    (hiB : Integrable (groupValue L m q IB fB 0) P) :
    responseFunctional P L m d q Q IA IB (fun y => fA y + a) (fun y => fB y + b) φ =
      responseFunctional P L m d q Q IA IB fA fB (fun s => φ (s - (b - a) / Q)) := by
  have shift (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) (s : ℤ) (r : ℝ) (ω : Config 1) :
      groupValue L m q I (fun y => f y + r) s ω = groupValue L m q I f s ω + r :=
    groupMin_add_const I hI f _ r
  let δ := b - a
  have hmean (U : Config 1 → ℝ) (hU : Integrable U P) (c : ℝ) :
      (∫ ω, min (U ω + a) (groupValue L m q IB fB 0 ω + b + c) ∂P) =
        (∫ ω, min (U ω) (groupValue L m q IB fB 0 ω + (c + δ)) ∂P) + a := by
    have hmin (ω : Config 1) :
        min (U ω + a) (groupValue L m q IB fB 0 ω + b + c) =
          min (U ω) (groupValue L m q IB fB 0 ω + (c + δ)) + a := by
      rw [show groupValue L m q IB fB 0 ω + b + c =
        (groupValue L m q IB fB 0 ω + (c + δ)) + a by dsimp [δ]; ring, min_add_add_right]
    simp_rw [hmin]
    have hi : Integrable (fun ω => min (U ω) (groupValue L m q IB fB 0 ω + (c + δ))) P :=
      hU.inf (hiB.fun_add (integrable_const (c + δ)))
    rw [integral_add hi (integrable_const a)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold responseFunctional
  simp_rw [shift IA hA, shift IB hB, hmean _ hiA, hmean _ hiAd, add_sub_add_right_eq_sub]
  let g (c : ℝ) := φ (c / Q - δ / Q) *
    ((∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
      ∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P)
  change (d : ℝ)⁻¹ * (∫ c, _) = (d : ℝ)⁻¹ * ∫ c, g c
  congr 1
  rw [← integral_add_right_eq_self g δ]
  apply integral_congr_ae
  filter_upwards with c
  dsimp only [g]
  rw [add_div, add_sub_cancel_right]

theorem responseFunctional_const_mul (P : Measure (Config 1)) (L m d : ℕ) (q Q : ℝ)
    (IA IB : Finset ℤ) (fA fB : ℤ → ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    responseFunctional P L m d q Q IA IB fA fB (fun s => r * φ s) =
      r * responseFunctional P L m d q Q IA IB fA fB φ := by
  unfold responseFunctional
  simp_rw [mul_assoc, integral_const_mul]
  rw [mul_left_comm]

/-- The ordinary tilted profile in the reduced form of block E (deterministic bridge, c:flat ↔
d:flat).
-/
theorem corLinearExit_eq_regFlat_add (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (hN : 1 ≤ N) (i : ℤ)
    (ω : Config 1) :
    corLinearExit 0 N b i ω =
      regFlat μ t b 0 N i ω + ((N * (slopeCost μ t - b * t) : ℝ) : EReal) := by
  have hN' : (0 : ℤ) ≤ N := by omega
  have hv (l j : ℤ) : corVtx 0 l j = vtx l j := by
    simp only [corVtx, zero_mul, sub_zero]
  let C : ℝ := N * (slopeCost μ t - b * t)
  let e : EReal ≃o EReal :=
    { toFun := fun x => x + (C : EReal)
      invFun := fun x => x - (C : EReal)
      left_inv := fun _ => EReal.add_sub_cancel_right
      right_inv := fun _ => EReal.sub_add_cancel
      map_rel_iff' := (EReal.addLECancellable_coe C).add_le_add_iff_right }
  unfold corLinearExit corExit regFlat
  simp_rw [hv, corTime_zero_chart]
  change _ = e (⨅ j : ℤ, regStripCost μ t b 0 N i j ω)
  rw [e.map_iInf]
  congr 1
  funext j
  have hlinear : regLinear μ t b (vtx 0 i) (vtx N j) = C + b * ((j : ℝ) - i) := by
    change (↑((N : ℤ) - 0) : ℝ) * slopeCost μ t +
      b * ((↑(j - i) : ℝ) - t * ↑((N : ℤ) - 0)) = _
    simp only [C, sub_zero, Int.cast_sub, Int.cast_natCast]
    ring
  change _ = regStripCost μ t b 0 N i j ω + (C : EReal)
  rw [regStripCost, ite_eq_left hN', min_eq_left hN', max_eq_right hN', hlinear,
    sub_eq_add_neg (_ : EReal), add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  rw [show -(C + b * ((j : ℝ) - i)) + C = -(b * ((j : ℝ) - i)) by ring]

end FPPCurvature
