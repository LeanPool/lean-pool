/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ComparisonFloors
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.CoreMotion
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkSize
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkedScale
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Marks
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Hole
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.FarCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RefinedBudget
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowCoordinates
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.SiteBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Finw09
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Short.Finw08
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! The row visits and the uniform central height bound for a competitive option (pl:4806–4824). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private abbrev hitCompactEstimate (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (r width bound : ℝ) (origin : Vertex 1) (field : Config 1) : Prop :=
  have InSq : Vertex 1 → Prop := fun (x : Vertex 1) ↦
    |scaledU origin r x| ≤ width ∧ |scaledY μ t origin r x| ≤ width;
  (∀ (i j y w : ℤ),
      InSq (cutSite (k ^ 19) i y) →
        InSq (cutSite (k ^ 19) j w) →
          1 / width ≤ ((↑j : ℝ) - (↑i : ℝ)) * (↑k : ℝ) ^ 19 / r →
            (∃ (S : ℝ),
                cutReduced μ t (k ^ 19) field i j y w = (↑S : EReal) ∧
                  |S| ≤ bound * scaleR μ r t) ∧
              ∀ (y' w' : ℤ),
                InSq (cutSite (k ^ 19) i y') →
                  InSq (cutSite (k ^ 19) j w') →
                    ∀ v ≤ 1,
                      |scaledY μ t origin r (cutSite (k ^ 19) i y') -
                              scaledY μ t origin r (cutSite (k ^ 19) i y)| ≤
                          v →
                        |scaledY μ t origin r (cutSite (k ^ 19) j w') -
                                scaledY μ t origin r (cutSite (k ^ 19) j w)| ≤
                            v →
                          ∀ (S S' : ℝ),
                            cutReduced μ t (k ^ 19) field i j y w = (↑S : EReal) →
                              cutReduced μ t (k ^ 19) field i j y' w' = (↑S' : EReal) →
                                |S' - S| ≤
                                  bound * (v + (↑k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) *
                                    scaleR μ r t) ∧
    (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
        IsLayeredWalk (k ^ 19) a b π →
          InSq x →
            InSq y →
              reducedCost μ t (deriv (slopeCost μ) t) field π ≤ width * scaleR μ r t →
                (∀ v ∈ π.support, |scaledY μ t origin r v| ≤ bound) ∧
                  (∀ (i j : ℕ),
                      i ≤ j →
                        j ≤ π.length →
                          |segmentReduced μ t field π i j| ≤ bound * scaleR μ r t) ∧
                    ∀ (i j : ℕ),
                      i ≤ π.length →
                        j ≤ π.length →
                          ∀ v ≤ 1,
                            |scaledU origin r (π.getVert j) -
                                    scaledU origin r (π.getVert i)| ≤
                                v →
                              |scaledY μ t origin r (π.getVert j) -
                                    scaledY μ t origin r (π.getVert i)| ≤
                                bound * (v + (↑k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ)) ∧
      ∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
        IsLayeredWalk (k ^ 19) a b π →
          InSq x →
            InSq y →
              -(bound * scaleR μ r t) ≤
                  reducedCost μ t (deriv (slopeCost μ) t) field π ∧
                ∀ v ≤ 1,
                  |scaledU origin r y - scaledU origin r x| ≤ v →
                    -(bound * (v + (↑k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) *
                          scaleR μ r t) ≤
                      reducedCost μ t (deriv (slopeCost μ) t) field π

private abbrev hitSplitEstimate (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (r width bound : ℝ) (origin : Vertex 1) (leftField rightField : Config 1) : Prop :=
  let InSq := fun (v : Vertex 1) => |scaledU origin r v| ≤ width ∧ |scaledY μ t origin r v| ≤ width
  ∀ (a c b : ℤ) (x z : Vertex 1) (y₁ e : ℤ),
    0 ≤ e →
      e ≤ (↑(respShift μ k t) : ℤ) →
        ∀ (π₁ : (latticeGraph 1).Walk x (cutSite (k ^ 19) c y₁))
          (π₂ :
            (latticeGraph 1).Walk (cutSite (k ^ 19) c (y₁ - e))
              z),
          IsLayeredWalk (k ^ 19) a c π₁ →
            IsLayeredWalk (k ^ 19) c b π₂ →
              InSq x →
                InSq z →
                  -(bound * scaleR μ r t) ≤
                      reducedCost μ t (deriv (slopeCost μ) t) leftField
                          π₁ +
                        reducedCost μ t (deriv (slopeCost μ) t)
                          rightField π₂ ∧
                    (reducedCost μ t (deriv (slopeCost μ) t) leftField
                            π₁ +
                          reducedCost μ t (deriv (slopeCost μ) t)
                            rightField π₂ ≤
                        width * scaleR μ r t →
                      (∀ v ∈ π₁.support,
                          |scaledY μ t origin r v| ≤ bound) ∧
                        (∀ v ∈ π₂.support,
                            |scaledY μ t origin r v| ≤ bound) ∧
                          |reducedCost μ t
                                  (deriv (slopeCost μ) t) leftField
                                  π₁| ≤
                              bound * scaleR μ r t ∧
                            |reducedCost μ t
                                  (deriv (slopeCost μ) t) rightField
                                  π₂| ≤
                              bound * scaleR μ r t)

private abbrev hitCompactSchedule (μ : PtNorm 1) (c₁ uStar ε Cε lam width cost : ℝ)
    (threshold : ℕ) : Prop :=
  ∀ k ≥ threshold, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, (k : ℝ) ^ 19 ≤ r →
    let radius := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
    r ≤ radius / (2 * width) → ∀ (i₀ y₀ : ℤ) (field : Config 1) (Z : ℝ), 0 ≤ Z →
    shellZ μ t ((y₀ : ℝ) - t * ((i₀ : ℝ) * (k : ℝ) ^ 19)) (k ^ 19)
        radius c₁ uStar ε Cε lam i₀ r field ≤ ENNReal.ofReal Z →
    hitCompactEstimate μ t k r width (cost * (1 + Z) ^ cost) (cutSite (k ^ 19) i₀ y₀) field

private abbrev hitSplitSchedule (μ : PtNorm 1) (c₁ uStar ε Cε lam width cost : ℝ)
    (threshold : ℕ) : Prop :=
  ∀ k ≥ threshold, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, (k : ℝ) ^ 19 ≤ r →
    let radius := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
    r ≤ radius / (2 * width) → ∀ (i₀ y₀ : ℤ) (leftField rightField : Config 1) (Z : ℝ), 0 ≤ Z →
    shellZ μ t ((y₀ : ℝ) - t * ((i₀ : ℝ) * (k : ℝ) ^ 19)) (k ^ 19)
        radius c₁ uStar ε Cε lam i₀ r leftField ≤ ENNReal.ofReal Z →
    shellZ μ t ((y₀ : ℝ) - t * ((i₀ : ℝ) * (k : ℝ) ^ 19)) (k ^ 19)
        radius c₁ uStar ε Cε lam i₀ r rightField ≤ ENNReal.ofReal Z →
    hitSplitEstimate μ t k r width (cost * (1 + Z) ^ cost) (cutSite (k ^ 19) i₀ y₀)
      leftField rightField

/-- The conclusion of `hit_confine_prescribed_segments`. -/
private abbrev HitConfinePrescribedSegmentsConclusion : Prop :=
    ∀ (μ : PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ),
    (0 < h₀) →
    (h₀ < 1 / 10000) →
    ∀ (Cpl : ℝ) (Bpl : ℝ) (Z : ℝ),
    (1 ≤ Z) →
    ∀ (D₁ : ℝ) (C₁ : ℝ),
    (0 < C₁) →
    ∀ (DW : ℝ),
    (0 < DW) →
    (∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → scaleW μ s t ≤ DW * s) →
    let A : ℝ := C₁ + 1;
    let Bs : ℝ := C₁ + 7;
    (0 ≤ A) →
    (3 ≤ Bs) →
    ∀ (Cs : ℝ),
    (0 < Cs) →
    ∀ (Ts : ℝ),
    (0 < Ts) →
    let Cst : ℝ → ℝ := fun (x : ℝ) ↦ x * (1 + Z) ^ x;
    (∀ (x : ℝ), 0 < x → 0 < Cst x) →
    let Es : ℝ := Cst Cs + Cst Ts + C₁ + 4;
    let Bc : ℝ := max Bs (1 + 4 * A + 4 * Es) + 2;
    (Bs ≤ Bc) →
    (1 + 4 * A + 4 * Es ≤ Bc) →
    ∀ (Cc : ℝ),
    (0 < Cc) →
    ∀ (Tc : ℝ) (D₀ : ℝ) (D : ℝ),
    (C₁ + 4 ≤ D) →
    let Bw : ℝ := D + 4;
    (3 ≤ Bw) →
    ∀ (Cw : ℝ),
    (0 < Cw) →
    ∀ (Tw : ℝ),
    (0 < Tw) →
    let Ew : ℝ := Cst Cw + Cst Tw + C₁ + 4;
    ∀ (Hs : ℝ),
    (max 1 (2 * Ew + 5 * Ew + 4 * A + 1) ≤ Hs) →
    ∀ (ξ : ℝ) (b : ℝ) (ξ' : ℝ),
    let v : ℝ := (Cst Cc + 1)⁻¹;
    (0 < v) →
    let η : ℝ := min (1 / (16 * (A + 2))) (v ^ 20 / 3);
    (η ≤ 1 / (16 * (A + 2))) →
    (η ≤ v ^ 20 / 3) →
    (η ≤ 1 / 16) →
    ∀ (h : ℝ) (εv : ℝ),
    (h < 1 / 16) →
    (0 < εv) →
    (εv ≤ η) →
    ∀ (Smax : ℝ) (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    ∀ (pr : LayerProblem) (o : Site) (ō : Site) (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)),
    ∀ (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k)
        g).m),
    ∀ (z : PairSample) (z' : PairSample) (ζ : PairSample) (e : Bool) (f : Bool),
    (∀ (i : Fin 4), 10 * Hs ≤ S i ∧ S i ≤ Smax) →
    (MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
        ζ e f) →
    let pe : LayerProblem := pairProblem pr (refProblem μ t (h₀ / 100) k) e;
    let oe : Site := pairSite o ō e;
    let ω : RSample :=
      assignment (scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D (siteVertex (k ^ 19) (respShift μ
        k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t (↑r : ℝ)
        (scaleW μ (↑r : ℝ) t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19)
        (respShift μ k t) o ō) z' ζ);
    ∀ (J : Cls) (κ : OptionKind),
    (OptionKind.IsAdmissible (siteCell (respShift μ k t) oe.2) κ) →
    ∀ (W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ),
    (2 ≤ k) →
    (4 + (D + 2) * DW ≤ (↑k : ℝ) ^ 20) →
    ((↑k : ℝ) ^ 19 ≤ (↑r : ℝ)) →
    ((↑k : ℝ) ^ 19 / (↑r : ℝ) ≤ η) →
    (0 < scaleR μ (↑r : ℝ) t) →
    (0 < scaleW μ (↑r : ℝ) t) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    ((↑(respShift μ k t) : ℝ) ≤ scaleW μ (↑r : ℝ) t) →
    ∀ (s : ℕ) (jh : ℕ),
    (0 < s) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑(k ^ 19) : ℝ)) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    let pp : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr (refProblem μ t (h₀ / 100) k)
      g;
    let os : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let O : Vertex 1 := siteVertex L d oe;
    let Q : ℝ := scaleR μ (↑r : ℝ) t;
    let a : Vertex 1 := siteShift L d o ō;
    let X : Vertex 1 := siteVertex L d o;
    let C : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D X;
    let ωe : RSample := sampleOf e z;
    let old : RSample := assignment C a e f z;
    let φ : Config 1 := OptionKind.field L t d (↑oe.1 : ℤ) κ (primaryField ω) (auxField ω);
    let sf : Config 1 :=
      fun (x : Edge 1) ↦ if layerOf L x = (↑oe.1 : ℤ) then φ x else if (↑oe.1 : ℤ) - 2 ^ jh ≤
        layerOf L x ∧ layerOf L x < (↑oe.1 : ℤ) + 2 ^ jh then primaryField ω x else primaryField
        old x;
    let ρ : ℝ := Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑L : ℝ) t;
    (0 < L) →
    (0 < (↑L : ℝ)) →
    ((↑L : ℝ) / (↑r : ℝ) ≤ η) →
    (0 < (↑r : ℝ)) →
    (∀ (z : Vertex 1), kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) →
    (∀ (g : Bool), os g ∈ siteSet h₀ (k ^ 20) L d (pp g).m) →
    (∀ (g : Bool), (pp g).m < 2 * respLayers (h₀ / 100) k) →
    (8 * (↑r : ℝ) ≤ (↑oe.1 : ℝ) * (↑L : ℝ)) →
    ((↑oe.1 : ℝ) * (↑L : ℝ) + 8 * (↑r : ℝ) ≤ (↑pe.m : ℝ) * (↑L : ℝ)) →
    (0 < oe.1) →
    (oe.1 + 1 < pe.m) →
    let base : ℝ := (levelMin μ t L pe J (primaryField ωe)).toReal;
    let _c₀ : ℝ := witC0 μ t L pe oe ωe (πw e);
    (optionValue μ t L d pe J (primaryField ω) (auxField ω) W ≤ (↑(base + (-∑ j : Fin 4, S j + 1)
        * Q) : EReal)) →
    (W.y₀ ∈ pe.grp J) →
    (0 ≤ ρ) →
    (ρ ≤ Q) →
    ((∃ (i : Fin 4), VisitsBox L (box i) W.pre ∨ VisitsBox L (box i) W.post) ∨ ∃ (v : Vertex 1),
        (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧ |scaledU O (↑r : ℝ) v| ≤ 1
        ∧ |scaledY μ t O (↑r : ℝ) v| ≤ D + 2) →
    (h * (↑r : ℝ) = (↑((2 : ℤ) ^ jh) : ℝ) * (↑L : ℝ)) →
    (hitCompactEstimate μ t k r Bw (Cst Cw) O (primaryField ωe)) →
    (hitCompactEstimate μ t k r Bs (Cst Cs) O (primaryField ωe)) →
    (hitCompactEstimate μ t k r Bw (Cst Cw) O sf) →
    (hitCompactEstimate μ t k r Bs (Cst Cs) O sf) →
    (hitCompactEstimate μ t k r Bc (Cst Cc) O sf) →
    (hitSplitEstimate μ t k r Bw (Cst Tw) O sf sf) →
    (hitSplitEstimate μ t k r Bs (Cst Ts) O sf sf) →
    (hitSplitEstimate μ t k r Bc (Cst Tc) O sf sf) →
    (∀ (g : Bool) (J : Cls) (c : ℤ), |(↑(c - (↑(os g).1 : ℤ)) : ℝ) * (↑L : ℝ)| ≤ 3 * (↑r : ℝ) →
        |witY μ t L d (pp g) (os g) (↑r : ℝ) (πw g) J c| ≤ C₁ ∧ |witX μ t L (pp g) (os g)
        (sampleOf g z) (πw g) J c| ≤ C₁ * Q ∧ |witZ μ t L (pp g) (os g) (sampleOf g z) (πw g) J c|
        ≤ C₁ * Q) →
    (∀ (u : ℝ), u = -3 ∨ u = 3 → |(↑(scaledCut L (↑r : ℝ) oe u - (↑oe.1 : ℤ)) : ℝ) * (↑L : ℝ)| ≤ 3
        * (↑r : ℝ)) →
    let y₁ : Cls → ℝ := fun (J : Cls) ↦ witY μ t L d pe oe (↑r : ℝ) (πw e) J (scaledCut L (↑r : ℝ)
      oe (-2));
    let x₁ : Cls → ℝ := fun (J : Cls) ↦ witX μ t L pe oe ωe (πw e) J (scaledCut L (↑r : ℝ) oe
      (-2));
    let y₂ : Cls → ℝ :=
      fun (J : Cls) ↦ witY μ t L d (pp f) (os f) (↑r : ℝ) (πw f) J (scaledCut L (↑r : ℝ) (os f)
        (-1 / 2));
    let x₂ : Cls → ℝ :=
      fun (J : Cls) ↦ witX μ t L (pp f) (os f) (sampleOf f z) (πw f) J (scaledCut L (↑r : ℝ) (os
        f) (-1 / 2));
    let y₃ : ℝ :=
      witY μ t L d (pp f) (os f) (↑r : ℝ) (πw f) Cls.A (scaledCut L (↑r : ℝ) (os f) (1 / 2));
    let z₃ : ℝ :=
      witZ μ t L (pp f) (os f) (sampleOf f z) (πw f) Cls.A (scaledCut L (↑r : ℝ) (os f) (1 / 2));
    let y₄ : ℝ := witY μ t L d pe oe (↑r : ℝ) (πw e) Cls.A (scaledCut L (↑r : ℝ) oe 2);
    let z₄ : ℝ := witZ μ t L pe oe ωe (πw e) Cls.A (scaledCut L (↑r : ℝ) oe 2);
    (∀ (J : Cls), |y₁ J| ≤ A) →
    (∀ (J : Cls), |y₂ J| ≤ A) →
    (|y₃| ≤ A) →
    (|y₄| ≤ A) →
    (∀ (j : Fin 2), -A ≤ -x₁ (clsOf j) / Q - εv) →
    (∀ (j : Fin 2), -A ≤ x₂ (clsOf j) / Q - εv) →
    (-A ≤ z₃ / Q - εv) →
    (-A ≤ -z₄ / Q - εv) →
    (∃ (l : Fin 2) (a₀ : ℕ) (b₀ : ℕ) (a₁ : ℕ) (b₁ : ℕ) (a₂ : ℕ) (b₂ : ℕ) (a₃ : ℕ) (b₃ : ℕ),
        IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l a₀ b₀ a₁
        b₁ a₂ b₂ a₃ b₃) ∧ ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k
        h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ → (∀ (m :
        ℕ), b₁ ≤ m → m ≤ W.pre.length → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe)
        (↑r : ℝ) (W.pre.getVert m)| ≤ Cst Tc) ∧ (∀ v ∈ W.mid.support, |scaledY μ t (siteVertex (k
        ^ 19) (respShift μ k t) oe) (↑r : ℝ) v| ≤ Cst Tc) ∧ ∀ m ≤ a₂, |scaledY μ t (siteVertex (k
        ^ 19) (respShift μ k t) oe) (↑r : ℝ) (W.post.getVert m)| ≤ Cst Tc

/-- The proof of `hit_confine_prescribed_segments`, stated with names for its long hypotheses and
its conclusion. -/
private theorem hit_confine_prescribed_segments_core :
    HitConfinePrescribedSegmentsConclusion := by
  unfold HitConfinePrescribedSegmentsConclusion
  intro μ c₁ uStar ε Cε lam h₀ hh₀ hh₀' Cpl Bpl Z hZ D₁ C₁ hC₁ DW hDW hwidth A Bs hA hBs Cs hCs Ts
    hTs Cst hpos Es Bc hBc hBcCost Cc hCc Tc D₀ D hD Bw hBw Cw hCw Tw hTw Ew Hs hHs ξ b ξ' v hv η
    hη₁ hη₂ hηsmall h εv hh₁₆ hεv hεvη Smax k t ht r hr pr o ō S box πw z z' ζ e f hS hF pe oe ω J
    κ hκ W hk₂ hn hLr hratio hQ hWpos hW hd s jh hs hRad L d pp os O Q a X C ωe old φ sf ρ hLp
    hLp' hratio' hrp htangent hsites hmh hleft hright hoPos hoNext base c₀ hcap hy hρ hρ' hmark
    hHole' hCompactOrigW hCompactOrigS hCompactW hCompactS hCompactC hSplitW hSplitS hSplitC hdata
    hFar y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ hy₁ hy₂ hy₃ hy₄ hX₁ hX₂ hZ₃ hZ₄
  let central := fun v : Vertex 1 => |scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2
  let InSq (B : ℝ) (v : Vertex 1) := |scaledU O r v| ≤ B ∧ |scaledY μ t O r v| ≤ B
  have hbox := fun i x hx => (hF.2.2.2.2.2.2.1 i x hx).1
  have hmarkGeom (p : HitOptionPosition) (hp : p.IsMarked W box central) :
      |scaledU O r (p.vertex W)| ≤ 2 ∧ |scaledY μ t O r (p.vertex W)| ≤ D + 2 := by
    cases p <;>
      exact hit_marked_index_bounds μ t r D oe s hLp hrp hRad ht hW box hF.2.2.2.2.2.2.1 _ _ hp
  have hphysical (v : Vertex 1) (hu : |scaledU O r v| ≤ 2) (hy : |scaledY μ t O r v| ≤ D + 2) :
      |(v.1 : ℝ)| ≤ (((k : ℝ) ^ 20) ^ 4) ∧ |(v.2 0 : ℝ)| ≤ (((k : ℝ) ^ 20) ^ 4) := by
    have hkk : 1 ≤ k := (by decide : 1 ≤ 2).trans hk₂
    have hnn : (2 : ℝ) ≤ (k : ℝ) ^ 20 := by
      exact_mod_cast (hk₂.trans (Nat.le_self_pow (by decide) k))
    have hLn : L ≤ k ^ 20 := Nat.pow_le_pow_right hkk (by decide)
    have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hLp
    have hLm : (1 : ℝ) ≤ r := hLone.trans (by simpa only [L, Nat.cast_pow] using hLr)
    have hm : pe.m ≤ 2 * k ^ 20 := (hmh e).le.trans
      (Nat.mul_le_mul_left _ (hit_respLayers_le hkk (by linarith only [hh₀'])))
    obtain ⟨hx, hy'⟩ := hit_site_absolute_bounds oe (hsites e) hm hLn
    refine hit_mark_in_layer_end_square μ t r ((k : ℝ) ^ 20) D DW O v ht hrp hWpos hnn
      (hit_mark_radius_le_size hh₀.le hkk hr) hDW.le (by linarith only [hD, hC₁]) (hwidth t ht r
      hLm) hn ?_ ?_ hu hy
    · simpa only [Nat.cast_pow] using hx
    · simpa only [Nat.cast_pow] using hy'
  have hExt (B E Told : ℝ) (hB : 3 ≤ B) (hBC : C₁ ≤ B) (hE : Told + C₁ + 3 ≤ E)
      (hcut : ∀ a b y w : ℤ, InSq B (cutSite L a y) → InSq B (cutSite L b w) →
        1 / B ≤ ((b - a) * L : ℝ) / r →
        ∃ T : ℝ, cutReduced μ t L (primaryField ωe) a b y w = (T : EReal) ∧ |T| ≤ Told * Q)
      (p q : HitOptionPosition) (hp : p.IsMarked W box central) (hq : q.IsMarked W box central)
      (hpB : |scaledY μ t O r (p.vertex W)| + 2 ≤ B) (hqB : |scaledY μ t O r (q.vertex W)| + 2 ≤ B)
      (hext : ∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) :
      -E * Q ≤ pe.price J W.y₀ + (pe.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
        p.cost μ t W (primaryField ω) (auxField ω) - base + c₀ ∧
      -E * Q ≤ HitOptionPosition.totalCost μ t W (primaryField ω) (auxField ω) -
        q.cost μ t W (primaryField ω) (auxField ω) - (pe.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) -
        c₀ := by
    obtain ⟨hup, hyp⟩ := hmarkGeom p hp
    obtain ⟨huq, hyq⟩ := hmarkGeom q hq
    obtain ⟨hxp, hyp'⟩ := hphysical _ hup hyp
    obtain ⟨hxq, hyq'⟩ := hphysical _ huq hyq
    obtain ⟨hle, hge⟩ := hit_extremal_price_floors hF hrp hLp s hs hRad (hratio.trans (hηsmall.trans
    (by norm_num)))
      ht (hh₁₆.le.trans (by norm_num)) hW hd htangent B Q (Told * Q) (C₁ * Q) hB hQ hρ hoPos hoNext
      hleft hright
      hcut J (fun c hc => (hdata e J c hc).1.trans hBC)
      ((le_abs_self _).trans (hdata e J _ (hFar (-3) (Or.inl rfl))).2.1)
      ((le_abs_self _).trans (hdata e J _ (hFar 3 (Or.inr rfl))).2.2) κ hκ W hy p q
      (HitOptionPosition.inSupport_of_marked W box central p hp)
      (HitOptionPosition.inSupport_of_marked W box central q hq)
      ⟨hxp, hyp', hup, hpB⟩ ⟨hxq, hyq', huq, hqB⟩ hext
    have hbnd := mul_le_mul_of_nonneg_right hE hQ.le
    exact ⟨by linarith only [hle, hbnd, hρ'], by linarith only [hge, hbnd, hρ']⟩
  have hH : 0 < Hs := one_pos.trans_le ((le_max_left ..).trans hHs)
  have hLarge : 2 * Ew + 5 * Ew + 4 * A + 1 ≤ Hs := (le_max_right ..).trans hHs
  have hrows : RowsPrescribed μ t r L d oe S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ (primaryField ω) :=
    hF.2.2.2.2.2.1
  have hCutW (i j y w : ℤ) (hi : InSq Bw (cutSite L i y)) (hj : InSq Bw (cutSite L j w))
      (hh : 1 / Bw ≤ ((j - i) * L : ℝ) / r) :
      ∃ T : ℝ, cutReduced μ t L (primaryField ωe) i j y w = (T : EReal) ∧ |T| ≤ Cst Cw * Q :=
    (hCompactOrigW.1 i j y w hi hj (by simpa only [L, Nat.cast_pow] using hh)).1
  have hCutS (i j y w : ℤ) (hi : InSq Bs (cutSite L i y)) (hj : InSq Bs (cutSite L j w))
      (hh : 1 / Bs ≤ ((j - i) * L : ℝ) / r) :
      ∃ T : ℝ, cutReduced μ t L (primaryField ωe) i j y w = (T : EReal) ∧ |T| ≤ Cst Cs * Q :=
    (hCompactOrigS.1 i j y w hi hj (by simpa only [L, Nat.cast_pow] using hh)).1
  have hEw : Cst Cw + C₁ + 3 ≤ Ew := by dsimp [Ew]; linarith only [hpos Tw hTw]
  have hEs : Cst Cs + C₁ + 3 ≤ Es := by dsimp [Es]; linarith only [hpos Ts hTs]
  have hgW := HitOptionPosition.gap_floor_of_pasted_field hF hLp (hh₁₆.le.trans (by norm_num))
    hHole' htangent κ (InSq Bw) (-Ew * Q) hκ (lt_of_le_of_lt (Nat.le_succ _) hoNext)
    (fun i j x y p hp hx hy => (show -Ew * Q ≤ -(Cst Cw * Q) by
      have hh := mul_le_mul_of_nonneg_right (show Cst Cw ≤ Ew by
        dsimp [Ew]
        linarith only [hpos Tw hTw, hC₁]) hQ.le
      linarith only [hh]).trans (hCompactW.2.2 i j x y p hp hx hy).1)
    (fun a c b x z y d hd₀ hd₁ p q hp hq hx hz => (show -Ew * Q ≤ -(Cst Tw * Q) by
      have hh := mul_le_mul_of_nonneg_right (show Cst Tw ≤ Ew by
        dsimp [Ew]
        linarith only [hpos Cw hCw, hC₁]) hQ.le
      linarith only [hh]).trans (hSplitW a c b x z y d hd₀ hd₁ p q hp hq hx hz).1)
  have hgS := HitOptionPosition.gap_floor_of_pasted_field hF hLp (hh₁₆.le.trans (by norm_num))
    hHole' htangent κ (InSq Bs) (-Es * Q) hκ (lt_of_le_of_lt (Nat.le_succ _) hoNext)
    (fun i j x y p hp hx hy => (show -Es * Q ≤ -(Cst Cs * Q) by
      have hh := mul_le_mul_of_nonneg_right (show Cst Cs ≤ Es by
        dsimp [Es]
        linarith only [hpos Ts hTs, hC₁]) hQ.le
      linarith only [hh]).trans (hCompactS.2.2 i j x y p hp hx hy).1)
    (fun a c b x z y d hd₀ hd₁ p q hp hq hx hz => (show -Es * Q ≤ -(Cst Ts * Q) by
      have hh := mul_le_mul_of_nonneg_right (show Cst Ts ≤ Es by
        dsimp [Es]
        linarith only [hpos Cs hCs, hC₁]) hQ.le
      linarith only [hh]).trans (hSplitS a c b x z y d hd₀ hd₁ p q hp hq hx hz).1)
  obtain ⟨p, q, l, u, hp, hq, hext, hvisit, hspan, hrowFloor, horder₀, horder₁, hcaps⟩ :=
    hit_row_caps_at_marks μ t r εv Hs pe oe s hLp'.ne' hs hRad J W (primaryField ω) (auxField ω) hy
    htangent
      S box hbox y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ hrows central (InSq Bw)
      (hmark.imp (fun ⟨j, hj⟩ => ⟨j, hj.imp_right Or.inr⟩) id)
      (fun p hp => by
        have h := hmarkGeom p hp
        exact ⟨h.1.trans (by linarith only [hBw]), h.2.trans (by dsimp [Bw]; linarith)⟩)
      A Ew Ew base c₀ hH hA hQ hLarge (fun j => (hS j).1) hX₁ hX₂ hZ₃ hZ₄
      (fun p q hp hq => hExt Bw Ew (Cst Cw) hBw (by dsimp [Bw]; linarith only [hD]) hEw hCutW
        p q hp hq
        (by dsimp [Bw]; linarith only [(hmarkGeom p hp).2]) (by dsimp [Bw]; linarith only
        [(hmarkGeom q hq).2]))
      (hgW W) hcap
  have inside (B : ℝ) (hB : Bs ≤ B) (v : Vertex 1)
      (hv : |scaledU O r v| ≤ 2 ∧ |scaledY μ t O r v| ≤ A + εv) : InSq B v := by
    refine ⟨hv.1.trans (by linarith only [hBs, hB]), hv.2.trans ?_⟩
    dsimp [A, Bs] at *
    linarith only [hB, hεvη.trans hηsmall]
  obtain ⟨hsRow, htRow⟩ := hit_row_spans_and_starts oe r s hLp'.ne' hRad
  have hErr : εv + εv * (A + 1) + (εv + 2 * εv * (A + 1)) ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 16 * (A + 2) by linarith only [hA])).mp (hεvη.trans hη₁)
    nlinarith only [hh, hεv.le, hA]
  have hmotionSmall : Cst Cc * (2 * εv + (L : ℝ) / r) ^ (1 / 20 : ℝ) < 1 := by
    have hs : (2 * εv + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤ v := calc
      _ ≤ (v ^ 20) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hεvη, hratio', hη₂]) (by norm_num)
      _ = v := by rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
    refine (mul_le_mul_of_nonneg_left hs (hpos Cc hCc).le).trans_lt ?_
    dsimp [v]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith only []
  have hBudgetC : (1 + 4 * A + 4 * Es) * Q ≤ Bc * Q := mul_le_mul_of_nonneg_right hBcCost hQ.le
  have hMotion (a b : ℕ) (hab : a ≤ b) (_hbl : b ≤ W.pre.length)
      (hNo : (HitOptionPosition.pre a).NoVisitBetween W box (.pre b))
      (ha : |scaledU O r (W.pre.getVert a)| ≤ 2 ∧ |scaledY μ t O r (W.pre.getVert a)| ≤ A + εv)
      (hb : |scaledU O r (W.pre.getVert b)| ≤ 2 ∧ |scaledY μ t O r (W.pre.getVert b)| ≤ A + εv)
      (htime : |scaledU O r (W.pre.getVert b) - scaledU O r (W.pre.getVert a)| ≤ 2 * εv)
      (hcost : segmentReduced μ t (primaryField ω) W.pre a b ≤ (1 + 4 * A + 4 * Es) * Q) :
      |scaledY μ t O r (W.pre.getVert b) - scaledY μ t O r (W.pre.getVert a)| < 1 := by
    have hEq := hit_gap_cost_eq_shell_field hF hLp (hh₁₆.le.trans (by norm_num)) hHole'
      ((W.pre.drop a).take (b - a)) hNo (fun dart hm => ?_) κ
    · rw [compact_segmentReduced_eq _ _ _ _ hab, hEq] at hcost
      exact (hit_motion_on_slice μ t r O sf W.pre W.pre_layered a b hab (2 * εv) (Cst Cc) (Bc * Q)
        (by linarith only [hεvη.trans hηsmall]) htime (InSq Bc) (inside Bc hBc _ ha) (inside Bc hBc
        _ hb)
        (hcost.trans hBudgetC)
        (fun x y p hp hx hy hc i j hi hj δ hδ htime => by
          simpa only [L, Nat.cast_pow, Cst, O, siteVertex, cutSite] using (hCompactC.2.1 _ _ x y p
          hp hx hy hc).2.2 i j hi hj δ hδ htime)).trans_lt hmotionSmall
    · rw [Walk.darts_take, Walk.darts_drop] at hm
      obtain ⟨hn, _, hi⟩ := W.pre_layered.1 dart ((List.drop_sublist _ _).subset ((List.take_sublist
      _ _).subset hm))
      exact ⟨hn, ne_of_lt hi⟩
  have hCore (b a : ℕ) (hNo : (HitOptionPosition.pre b).NoVisitBetween W box (.post a))
      (hb : |scaledU O r (W.pre.getVert b)| ≤ 2 ∧ |scaledY μ t O r (W.pre.getVert b)| ≤ A + εv)
      (ha : |scaledU O r (W.post.getVert a)| ≤ 2 ∧ |scaledY μ t O r (W.post.getVert a)| ≤ A + εv)
      (hcost : kernelCost μ t (primaryField ω) (W.pre.drop b) + kernelCost μ t φ W.mid +
        kernelCost μ t (primaryField ω) (W.post.take a) ≤ (1 + 4 * A + 4 * Es) * Q) :=
    hit_core_height_in_pasted_field hF hLp (hh₁₆.le.trans (by norm_num)) hHole' htangent κ
      (Bc * Q) (Cst Tc) hκ (lt_of_le_of_lt (Nat.le_succ _) hoNext) W b a hNo
      (fun c y e p q he₀ he₁ hp hq hc => by
        have h := (hSplitC 0 c pe.m _ _ y e he₀ he₁ p q hp hq (inside Bc hBc _ hb) (inside Bc hBc _
        ha)).2 hc
        exact ⟨h.1, h.2.1⟩) (hcost.trans hBudgetC)
  obtain ⟨⟨j, hj⟩, hall⟩ := hit_finish_prescribed_rows μ t r εv Hs A (Cst Tc) pe oe hLp hrp
    (by linarith only [hεvη.trans hηsmall, hratio'.trans hηsmall])
    (by dsimp [A]; linarith only [hC₁]) hsRow htRow J W (primaryField ω) (auxField ω) hy htangent
    S box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ hy₁ hy₂ hy₃ hy₄ hrows hErr D A Es base c₀ hQ hcap
    l u horder₀ horder₁ hcaps hvisit hrowFloor p q hp hq hext (hspan 0).1 (hspan 3).2
    (fun hpq hqq => hExt Bs Es (Cst Cs) hBs (by dsimp [Bs]; linarith only []) hEs hCutS p q hp hq
      (by dsimp [Bs, A]; linarith only [hpq.2, hεvη.trans hηsmall])
      (by dsimp [Bs, A]; linarith only [hqq.2, hεvη.trans hηsmall]) hext)
    (fun p q hp hle hno hxp hxq => hgS W p q hp hle hno (inside Bs le_rfl _ hxp) (inside Bs le_rfl _
    hxq))
    hMotion hCore
  exact ⟨⟨j, l 0, u 0, l 1, u 1, l 2, u 2, l 3, u 3, hj⟩, hall⟩

private theorem hit_confine_prescribed_segments :
    ∀ (μ : PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ),
    (0 < h₀) →
    (h₀ < 1 / 10000) →
    ∀ (Cpl : ℝ) (Bpl : ℝ) (Z : ℝ),
    (1 ≤ Z) →
    ∀ (D₁ : ℝ) (C₁ : ℝ),
    (0 < C₁) →
    ∀ (DW : ℝ),
    (0 < DW) →
    (∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → scaleW μ s t ≤ DW * s) →
    let A : ℝ := C₁ + 1;
    let Bs : ℝ := C₁ + 7;
    (0 ≤ A) →
    (3 ≤ Bs) →
    ∀ (Cs : ℝ),
    (0 < Cs) →
    ∀ (Ts : ℝ),
    (0 < Ts) →
    let Cst : ℝ → ℝ := fun (x : ℝ) ↦ x * (1 + Z) ^ x;
    (∀ (x : ℝ), 0 < x → 0 < Cst x) →
    let Es : ℝ := Cst Cs + Cst Ts + C₁ + 4;
    let Bc : ℝ := max Bs (1 + 4 * A + 4 * Es) + 2;
    (Bs ≤ Bc) →
    (1 + 4 * A + 4 * Es ≤ Bc) →
    ∀ (Cc : ℝ),
    (0 < Cc) →
    ∀ (Tc : ℝ) (D₀ : ℝ) (D : ℝ),
    (C₁ + 4 ≤ D) →
    let Bw : ℝ := D + 4;
    (3 ≤ Bw) →
    ∀ (Cw : ℝ),
    (0 < Cw) →
    ∀ (Tw : ℝ),
    (0 < Tw) →
    let Ew : ℝ := Cst Cw + Cst Tw + C₁ + 4;
    ∀ (Hs : ℝ),
    (max 1 (2 * Ew + 5 * Ew + 4 * A + 1) ≤ Hs) →
    ∀ (ξ : ℝ) (b : ℝ) (ξ' : ℝ),
    let v : ℝ := (Cst Cc + 1)⁻¹;
    (0 < v) →
    let η : ℝ := min (1 / (16 * (A + 2))) (v ^ 20 / 3);
    (η ≤ 1 / (16 * (A + 2))) →
    (η ≤ v ^ 20 / 3) →
    (η ≤ 1 / 16) →
    ∀ (h : ℝ) (εv : ℝ),
    (h < 1 / 16) →
    (0 < εv) →
    (εv ≤ η) →
    ∀ (Smax : ℝ) (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    ∀ (pr : LayerProblem) (o : Site) (ō : Site) (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)),
    ∀ (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k)
        g).m),
    ∀ (z : PairSample) (z' : PairSample) (ζ : PairSample) (e : Bool) (f : Bool),
    (∀ (i : Fin 4), 10 * Hs ≤ S i ∧ S i ≤ Smax) →
    (MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
        ζ e f) →
    let pe : LayerProblem := pairProblem pr (refProblem μ t (h₀ / 100) k) e;
    let oe : Site := pairSite o ō e;
    let ω : RSample :=
      assignment (scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D (siteVertex (k ^ 19) (respShift μ
        k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t (↑r : ℝ)
        (scaleW μ (↑r : ℝ) t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19)
        (respShift μ k t) o ō) z' ζ);
    ∀ (J : Cls) (κ : OptionKind),
    (OptionKind.IsAdmissible (siteCell (respShift μ k t) oe.2) κ) →
    ∀ (W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ),
    (2 ≤ k) →
    (4 + (D + 2) * DW ≤ (↑k : ℝ) ^ 20) →
    ((↑k : ℝ) ^ 19 ≤ (↑r : ℝ)) →
    ((↑k : ℝ) ^ 19 / (↑r : ℝ) ≤ η) →
    (0 < scaleR μ (↑r : ℝ) t) →
    (0 < scaleW μ (↑r : ℝ) t) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    ((↑(respShift μ k t) : ℝ) ≤ scaleW μ (↑r : ℝ) t) →
    ∀ (s : ℕ) (jh : ℕ),
    (0 < s) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑(k ^ 19) : ℝ)) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    let pp : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr (refProblem μ t (h₀ / 100) k)
      g;
    let os : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let O : Vertex 1 := siteVertex L d oe;
    let Q : ℝ := scaleR μ (↑r : ℝ) t;
    let a : Vertex 1 := siteShift L d o ō;
    let X : Vertex 1 := siteVertex L d o;
    let C : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D X;
    let ωe : RSample := sampleOf e z;
    let old : RSample := assignment C a e f z;
    let φ : Config 1 := OptionKind.field L t d (↑oe.1 : ℤ) κ (primaryField ω) (auxField ω);
    let sf : Config 1 :=
      fun (x : Edge 1) ↦ if layerOf L x = (↑oe.1 : ℤ) then φ x else if (↑oe.1 : ℤ) - 2 ^ jh ≤
        layerOf L x ∧ layerOf L x < (↑oe.1 : ℤ) + 2 ^ jh then primaryField ω x else primaryField
        old x;
    let ρ : ℝ := Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑L : ℝ) t;
    (0 < L) →
    (0 < (↑L : ℝ)) →
    ((↑L : ℝ) / (↑r : ℝ) ≤ η) →
    (0 < (↑r : ℝ)) →
    (∀ (z : Vertex 1), kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) →
    (∀ (g : Bool), os g ∈ siteSet h₀ (k ^ 20) L d (pp g).m) →
    (∀ (g : Bool), (pp g).m < 2 * respLayers (h₀ / 100) k) →
    (8 * (↑r : ℝ) ≤ (↑oe.1 : ℝ) * (↑L : ℝ)) →
    ((↑oe.1 : ℝ) * (↑L : ℝ) + 8 * (↑r : ℝ) ≤ (↑pe.m : ℝ) * (↑L : ℝ)) →
    (0 < oe.1) →
    (oe.1 + 1 < pe.m) →
    let base : ℝ := (levelMin μ t L pe J (primaryField ωe)).toReal;
    let _c₀ : ℝ := witC0 μ t L pe oe ωe (πw e);
    (optionValue μ t L d pe J (primaryField ω) (auxField ω) W ≤ (↑(base + (-∑ j : Fin 4, S j + 1)
        * Q) : EReal)) →
    (W.y₀ ∈ pe.grp J) →
    (0 ≤ ρ) →
    (ρ ≤ Q) →
    ((∃ (i : Fin 4), VisitsBox L (box i) W.pre ∨ VisitsBox L (box i) W.post) ∨ ∃ (v : Vertex 1),
        (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧ |scaledU O (↑r : ℝ) v| ≤ 1
        ∧ |scaledY μ t O (↑r : ℝ) v| ≤ D + 2) →
    (h * (↑r : ℝ) = (↑((2 : ℤ) ^ jh) : ℝ) * (↑L : ℝ)) →
    (hitCompactEstimate μ t k r Bw (Cst Cw) O (primaryField ωe)) →
    (hitCompactEstimate μ t k r Bs (Cst Cs) O (primaryField ωe)) →
    (hitCompactEstimate μ t k r Bw (Cst Cw) O sf) →
    (hitCompactEstimate μ t k r Bs (Cst Cs) O sf) →
    (hitCompactEstimate μ t k r Bc (Cst Cc) O sf) →
    (hitSplitEstimate μ t k r Bw (Cst Tw) O sf sf) →
    (hitSplitEstimate μ t k r Bs (Cst Ts) O sf sf) →
    (hitSplitEstimate μ t k r Bc (Cst Tc) O sf sf) →
    (∀ (g : Bool) (J : Cls) (c : ℤ), |(↑(c - (↑(os g).1 : ℤ)) : ℝ) * (↑L : ℝ)| ≤ 3 * (↑r : ℝ) →
        |witY μ t L d (pp g) (os g) (↑r : ℝ) (πw g) J c| ≤ C₁ ∧ |witX μ t L (pp g) (os g)
        (sampleOf g z) (πw g) J c| ≤ C₁ * Q ∧ |witZ μ t L (pp g) (os g) (sampleOf g z) (πw g) J c|
        ≤ C₁ * Q) →
    (∀ (u : ℝ), u = -3 ∨ u = 3 → |(↑(scaledCut L (↑r : ℝ) oe u - (↑oe.1 : ℤ)) : ℝ) * (↑L : ℝ)| ≤ 3
        * (↑r : ℝ)) →
    let y₁ : Cls → ℝ := fun (J : Cls) ↦ witY μ t L d pe oe (↑r : ℝ) (πw e) J (scaledCut L (↑r : ℝ)
      oe (-2));
    let x₁ : Cls → ℝ := fun (J : Cls) ↦ witX μ t L pe oe ωe (πw e) J (scaledCut L (↑r : ℝ) oe
      (-2));
    let y₂ : Cls → ℝ :=
      fun (J : Cls) ↦ witY μ t L d (pp f) (os f) (↑r : ℝ) (πw f) J (scaledCut L (↑r : ℝ) (os f)
        (-1 / 2));
    let x₂ : Cls → ℝ :=
      fun (J : Cls) ↦ witX μ t L (pp f) (os f) (sampleOf f z) (πw f) J (scaledCut L (↑r : ℝ) (os
        f) (-1 / 2));
    let y₃ : ℝ :=
      witY μ t L d (pp f) (os f) (↑r : ℝ) (πw f) Cls.A (scaledCut L (↑r : ℝ) (os f) (1 / 2));
    let z₃ : ℝ :=
      witZ μ t L (pp f) (os f) (sampleOf f z) (πw f) Cls.A (scaledCut L (↑r : ℝ) (os f) (1 / 2));
    let y₄ : ℝ := witY μ t L d pe oe (↑r : ℝ) (πw e) Cls.A (scaledCut L (↑r : ℝ) oe 2);
    let z₄ : ℝ := witZ μ t L pe oe ωe (πw e) Cls.A (scaledCut L (↑r : ℝ) oe 2);
    (∀ (J : Cls), |y₁ J| ≤ A) →
    (∀ (J : Cls), |y₂ J| ≤ A) →
    (|y₃| ≤ A) →
    (|y₄| ≤ A) →
    (∀ (j : Fin 2), -A ≤ -x₁ (clsOf j) / Q - εv) →
    (∀ (j : Fin 2), -A ≤ x₂ (clsOf j) / Q - εv) →
    (-A ≤ z₃ / Q - εv) →
    (-A ≤ -z₄ / Q - εv) →
    (∃ (l : Fin 2) (a₀ : ℕ) (b₀ : ℕ) (a₁ : ℕ) (b₁ : ℕ) (a₂ : ℕ) (b₂ : ℕ) (a₃ : ℕ) (b₃ : ℕ),
        IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l a₀ b₀ a₁
        b₁ a₂ b₂ a₃ b₃) ∧ ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k
        h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ → (∀ (m :
        ℕ), b₁ ≤ m → m ≤ W.pre.length → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe)
        (↑r : ℝ) (W.pre.getVert m)| ≤ Cst Tc) ∧ (∀ v ∈ W.mid.support, |scaledY μ t (siteVertex (k
        ^ 19) (respShift μ k t) oe) (↑r : ℝ) v| ≤ Cst Tc) ∧ ∀ m ≤ a₂, |scaledY μ t (siteVertex (k
        ^ 19) (respShift μ k t) oe) (↑r : ℝ) (W.post.getVert m)| ≤ Cst Tc :=
  hit_confine_prescribed_segments_core

private abbrev hitWitnessCutEstimate
    (μ : PtNorm 1)
    (c₁ : ℝ)
    (uStar : ℝ)
    (ε : ℝ)
    (Cε : ℝ)
    (lam : ℝ)
    (h₀ : ℝ)
    (Cpl : ℝ)
    (Bpl : ℝ)
    (Z : ℝ)
    (D₁ : ℝ)
    (C₁ : ℝ)
    (kw : ℕ) : Prop :=
  ∀ (k : ℕ),
    kw ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ r ∈ markRadii h₀ k,
            ∀ (pr : LayerProblem),
              respLayers (h₀ / 100) k ≤ pr.m →
                pr.m < 2 * respLayers (h₀ / 100) k →
                  ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
                    ∀ (D₀ ξ ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
                      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o
                          ω →
                        IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
                            (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl *
                              scaleR μ (↑(k ^ 19) : ℝ) t)
                            (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl *
                              scaleW μ (↑(k ^ 19) : ℝ) t)
                            ω π →
                          ∀ (J : Cls) (c : ℤ),
                            |(↑(c - (↑o.1 : ℤ)) : ℝ) * (↑(k ^ 19) : ℝ)| ≤
                                3 * (↑r : ℝ) →
                              |witY μ t (k ^ 19) (respShift μ k t) pr o (↑r : ℝ) π J
                                        c| +
                                    |witX μ t (k ^ 19) pr o ω π J c| /
                                      scaleR μ (↑r : ℝ) t +
                                  |witZ μ t (k ^ 19) pr o ω π J c| /
                                    scaleR μ (↑r : ℝ) t ≤
                                C₁

/-- The conclusion of `hit_compare_frame_cuts`. -/
private abbrev HitCompareFrameCutsConclusion : Prop :=
    ∀ (μ : PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ),
    (0 < h₀) →
    (h₀ < 1 / 10000) →
    ∀ (Cpl : ℝ) (Bpl : ℝ) (Z : ℝ),
    (1 ≤ Z) →
    ∀ (D₁ : ℝ),
    (0 ≤ Z) →
    ∀ (C₁ : ℝ),
    (0 < C₁) →
    ∀ (kw : ℕ),
    (@hitWitnessCutEstimate μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kw) →
    ∀ (DW : ℝ),
    (0 < DW) →
    (∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → scaleW μ s t ≤ DW * s) →
    let A : ℝ := C₁ + 1;
    let Bs : ℝ := C₁ + 7;
    (0 ≤ A) →
    (3 ≤ Bs) →
    ∀ (Cs : ℝ),
    (0 < Cs) →
    ∀ (ks : ℕ),
    (hitCompactSchedule μ c₁ uStar ε Cε lam Bs Cs ks) →
    ∀ (Ts : ℝ),
    (0 < Ts) →
    ∀ (js : ℕ),
    (hitSplitSchedule μ c₁ uStar ε Cε lam Bs Ts js) →
    let Cst : ℝ → ℝ := fun (x : ℝ) ↦ x * (1 + Z) ^ x;
    (∀ (x : ℝ), 0 < x → 0 < Cst x) →
    let Es : ℝ := Cst Cs + Cst Ts + C₁ + 4;
    let Bc : ℝ := max Bs (1 + 4 * A + 4 * Es) + 2;
    (Bs ≤ Bc) →
    (1 + 4 * A + 4 * Es ≤ Bc) →
    ∀ (Cc : ℝ),
    (0 < Cc) →
    ∀ (kc : ℕ),
    (hitCompactSchedule μ c₁ uStar ε Cε lam Bc Cc kc) →
    ∀ (Tc : ℝ) (jc : ℕ),
    (hitSplitSchedule μ c₁ uStar ε Cε lam Bc Tc jc) →
    ∀ (D₀ : ℝ) (D : ℝ),
    (C₁ + 4 ≤ D) →
    let Bw : ℝ := D + 4;
    (3 ≤ Bw) →
    ∀ (Cw : ℝ),
    (0 < Cw) →
    ∀ (kWide : ℕ),
    (hitCompactSchedule μ c₁ uStar ε Cε lam Bw Cw kWide) →
    ∀ (Tw : ℝ),
    (0 < Tw) →
    ∀ (jWide : ℕ),
    (hitSplitSchedule μ c₁ uStar ε Cε lam Bw Tw jWide) →
    let Ew : ℝ := Cst Cw + Cst Tw + C₁ + 4;
    ∀ (Hs : ℝ),
    (max 1 (2 * Ew + 5 * Ew + 4 * A + 1) ≤ Hs) →
    ∀ (ξ : ℝ) (b : ℝ) (ξ' : ℝ),
    let v : ℝ := (Cst Cc + 1)⁻¹;
    (0 < v) →
    let η : ℝ := min (1 / (16 * (A + 2))) (v ^ 20 / 3);
    (η ≤ 1 / (16 * (A + 2))) →
    (η ≤ v ^ 20 / 3) →
    (η ≤ 1 / 16) →
    ∀ (h : ℝ) (εv : ℝ),
    (h < 1 / 16) →
    (0 < εv) →
    (εv ≤ η) →
    ∀ (Smax : ℝ),
    let BW : ℝ := max Bw Bc;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    ∀ (pr : LayerProblem) (o : Site) (ō : Site) (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)),
    ∀ (πw : (g : Bool) →
        Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m),
    ∀ (z : PairSample) (z' : PairSample) (ζ : PairSample) (e : Bool) (f : Bool),
    (∀ (i : Fin 4), 10 * Hs ≤ S i ∧ S i ≤ Smax) →
    (MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō
        πw z z' ζ e f) →
    let pe : LayerProblem := pairProblem pr (refProblem μ t (h₀ / 100) k) e;
    let oe : Site := pairSite o ō e;
    let ω : RSample :=
      assignment
        (scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D
          (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion
          (scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D
            (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ);
    ∀ (J : Cls) (κ : OptionKind),
    (OptionKind.IsAdmissible (siteCell (respShift μ k t) oe.2) κ) →
    ∀ (W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ),
    (kw ≤ k) →
    (ks ≤ k) →
    (js ≤ k) →
    (kc ≤ k) →
    (jc ≤ k) →
    (kWide ≤ k) →
    (jWide ≤ k) →
    (2 ≤ k) →
    (4 + (D + 2) * DW ≤ (↑k : ℝ) ^ 20) →
    ((↑k : ℝ) ^ 19 ≤ (↑r : ℝ)) →
    ((↑k : ℝ) ^ 19 / (↑r : ℝ) ≤ η) →
    (0 < scaleR μ (↑r : ℝ) t) →
    (0 < scaleW μ (↑r : ℝ) t) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    ((↑(respShift μ k t) : ℝ) ≤ scaleW μ (↑r : ℝ) t) →
    ∀ (s : ℕ) (jh : ℕ),
    (0 < s) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑(k ^ 19) : ℝ)) →
    (h * (↑r : ℝ) = (2 : ℝ) ^ jh * (↑(k ^ 19) : ℝ)) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    let pp : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr (refProblem μ t (h₀ / 100) k)
      g;
    let os : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let O : Vertex 1 := siteVertex L d oe;
    let Q : ℝ := scaleR μ (↑r : ℝ) t;
    let a : Vertex 1 := siteShift L d o ō;
    let X : Vertex 1 := siteVertex L d o;
    let C : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D X;
    let ωe : RSample := sampleOf e z;
    let old : RSample := assignment C a e f z;
    let φ : Config 1 := OptionKind.field L t d (↑oe.1 : ℤ) κ (primaryField ω) (auxField ω);
    let _sf : Config 1 :=
      fun (x : Edge 1) ↦
        if layerOf L x = (↑oe.1 : ℤ) then φ x
        else
          if (↑oe.1 : ℤ) - 2 ^ jh ≤ layerOf L x ∧ layerOf L x < (↑oe.1 : ℤ) + 2 ^ jh then
            primaryField ω x
          else primaryField old x;
    let ρ : ℝ := Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑L : ℝ) t;
    (0 < L) →
    (0 < (↑L : ℝ)) →
    ((↑L : ℝ) / (↑r : ℝ) ≤ η) →
    (0 < (↑r : ℝ)) →
    (|t| ≤ 5 / 4) →
    (∀ (z : Vertex 1), kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) →
    (∀ (g : Bool), os g ∈ siteSet h₀ (k ^ 20) L d (pp g).m) →
    (∀ (g : Bool), respLayers (h₀ / 100) k ≤ (pp g).m) →
    (∀ (g : Bool), (pp g).m < 2 * respLayers (h₀ / 100) k) →
    (∀ (B : ℝ), 0 < B → B ≤ BW → (↑r : ℝ) ≤ 4 * ((↑k : ℝ) ^ 20) ^ (101 / 100 : ℝ) / (2 * B)) →
    (8 * (↑r : ℝ) ≤ (↑oe.1 : ℝ) * (↑L : ℝ)) →
    ((↑oe.1 : ℝ) * (↑L : ℝ) + 8 * (↑r : ℝ) ≤ (↑pe.m : ℝ) * (↑L : ℝ)) →
    (0 < oe.1) →
    (oe.1 + 1 < pe.m) →
    (SampleInput μ t k (pairProblem pr (refProblem μ t (h₀ / 100) k) e) c₁ uStar ε Cε lam
        Z Cpl Bpl D₁ D₀ ξ ξ' b r (pairSite o ō e) (sampleOf e z)) →
    let base : ℝ := (levelMin μ t L pe J (primaryField ωe)).toReal;
    let _c₀ : ℝ := witC0 μ t L pe oe ωe (πw e);
    (optionValue μ t L d pe J (primaryField ω) (auxField ω) W ≤
        (↑(base + (-∑ j : Fin 4, S j + 1) * Q) : EReal)) →
    (W.y₀ ∈ pe.grp J) →
    (0 ≤ ρ) →
    (ρ ≤ Q) →
    ((∃ (i : Fin 4), VisitsBox L (box i) W.pre ∨ VisitsBox L (box i) W.post) ∨
        ∃ (v : Vertex 1),
          (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧
            |scaledU O (↑r : ℝ) v| ≤ 1 ∧ |scaledY μ t O (↑r : ℝ) v| ≤ D + 2) →
    (∃ (l : Fin 2) (a₀ : ℕ) (b₀ : ℕ) (a₁ : ℕ) (b₁ : ℕ) (a₂ : ℕ) (b₂ : ℕ) (a₃ : ℕ) (b₃ :
        ℕ),
        IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l
          a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧
      ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
        IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l
            a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          (∀ (m : ℕ),
              b₁ ≤ m →
                m ≤ W.pre.length →
                  |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) (↑r : ℝ)
                        (W.pre.getVert m)| ≤
                    Cst Tc) ∧
            (∀ v ∈ W.mid.support,
                |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) (↑r : ℝ) v| ≤
                  Cst Tc) ∧
              ∀ m ≤ a₂,
                |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) (↑r : ℝ)
                      (W.post.getVert m)| ≤
                  Cst Tc

/-- The proof of `hit_compare_frame_cuts`, stated with names for its long hypotheses and its
conclusion. -/
private theorem hit_compare_frame_cuts_core :
    HitCompareFrameCutsConclusion := by
  unfold HitCompareFrameCutsConclusion
  intro μ c₁ uStar ε Cε lam h₀ hh₀ hh₀' Cpl Bpl Z hZ D₁ hZ₀ C₁ hC₁ kw hkw DW hDW hwidth A Bs hA
    hBs Cs hCs ks hCsAt Ts hTs js hTsAt Cst hpos Es Bc hBc hBcCost Cc hCc kc hCcAt Tc jc hTcAt D₀
    D hD Bw hBw Cw hCw kWide hCwAt Tw hTw jWide hTwAt Ew Hs hHs ξ b ξ' v hv η hη₁ hη₂ hηsmall h εv
    hh₁₆ hεv hεvη Smax BW k t ht r hr pr o ō S box πw z z' ζ e f hS hF pe oe ω J κ hκ W hk_kw
    hk_ks hk_js hk_kc hk_jc hk_kWide hk_jWide hk₂ hn hLr hratio hQ hWpos hW hd s jh hs hRad hHole
    L d pp os O Q a X C ωe old φ sf ρ hLp hLp' hratio' hrp ht' htangent hsites hml hmh hrN' hleft
    hright hoPos hoNext hOrig base c₀ hcap hy hρ hρ' hmark
  have hOrigShell := sep_shellZ_le hLp hrp μ t _ c₁ uStar ε Cε lam Z oe ωe hOrig.1
  have hHole' : h * r = (((2 : ℤ) ^ jh : ℤ) : ℝ) * L := by push_cast; exact hHole
  have hPastedShell := hit_option_shellZ_hole_paste μ t L d (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
    c₁ uStar ε Cε lam Z r h oe jh old ω hLp' hrp hHole (hF.1.2.1 e f) (hF.2.2.2.2.1 e f).1 κ hκ
  have hShellCast (ψ : Config 1)
      (h : shellZ μ t (((oe.2 * d : ℤ) : ℝ) - t * ((oe.1 : ℝ) * L)) L
        (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam oe.1 r ψ ≤ ENNReal.ofReal Z) :
      shellZ μ t (↑(oe.2 * d) - t * (↑(oe.1 : ℤ) * (k ^ 19 : ℝ))) L
        (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam oe.1 r ψ ≤ ENNReal.ofReal Z := by
    simpa only [L, Int.cast_natCast, Nat.cast_pow] using h
  have oldS := hShellCast (primaryField ωe) hOrigShell
  have fieldS := hShellCast sf hPastedShell
  have Bwide_le : Bw ≤ BW := le_max_left ..
  have Bcore_le : Bc ≤ BW := le_max_right ..
  have Bsmall_le : Bs ≤ BW := hBc.trans Bcore_le
  have hCompactOrigW := hCwAt k hk_kWide t ht' r hLr (hrN' Bw (zero_lt_three.trans_le hBw) Bwide_le)
    oe.1 (oe.2 * d) (primaryField ωe) Z hZ₀ oldS
  have hCompactOrigS := hCsAt k hk_ks t ht' r hLr (hrN' Bs (zero_lt_three.trans_le hBs) Bsmall_le)
    oe.1 (oe.2 * d) (primaryField ωe) Z hZ₀ oldS
  have hCompactW := hCwAt k hk_kWide t ht' r hLr (hrN' Bw (zero_lt_three.trans_le hBw) Bwide_le)
    oe.1 (oe.2 * d) sf Z hZ₀ fieldS
  have hCompactS := hCsAt k hk_ks t ht' r hLr (hrN' Bs (zero_lt_three.trans_le hBs) Bsmall_le)
    oe.1 (oe.2 * d) sf Z hZ₀ fieldS
  have hCompactC := hCcAt k hk_kc t ht' r hLr
    (hrN' Bc (by linarith only [hBc, hBs]) Bcore_le) oe.1 (oe.2 * d) sf Z hZ₀ fieldS
  have hSplitW := hTwAt k hk_jWide t ht' r hLr (hrN' Bw (zero_lt_three.trans_le hBw) Bwide_le)
    oe.1 (oe.2 * d) sf sf Z hZ₀ fieldS fieldS
  have hSplitS := hTsAt k hk_js t ht' r hLr (hrN' Bs (zero_lt_three.trans_le hBs) Bsmall_le)
    oe.1 (oe.2 * d) sf sf Z hZ₀ fieldS fieldS
  have hSplitC := hTcAt k hk_jc t ht' r hLr
    (hrN' Bc (by linarith only [hBc, hBs]) Bcore_le) oe.1 (oe.2 * d) sf sf Z hZ₀ fieldS fieldS
  have hWit (g : Bool) (J : Cls) (c : ℤ) (hc : |((c - (os g).1 : ℤ) : ℝ) * L| ≤ 3 * r) :
      |witY μ t L d (pp g) (os g) r (πw g) J c| +
        |witX μ t L (pp g) (os g) (sampleOf g z) (πw g) J c| / Q +
        |witZ μ t L (pp g) (os g) (sampleOf g z) (πw g) J c| / Q ≤ C₁ :=
    hkw k hk_kw t ht r hr (pp g) (hml g) (hmh g) (os g) (hsites g)
      D₀ ξ ξ' b (sampleOf g z) (πw g) (hF.1.1 g) (hF.2.1 g) J c hc
  have hdata (g : Bool) (J : Cls) (c : ℤ) (hc : |((c - (os g).1 : ℤ) : ℝ) * L| ≤ 3 * r) :
      |witY μ t L d (pp g) (os g) r (πw g) J c| ≤ C₁ ∧
      |witX μ t L (pp g) (os g) (sampleOf g z) (πw g) J c| ≤ C₁ * Q ∧
      |witZ μ t L (pp g) (os g) (sampleOf g z) (πw g) J c| ≤ C₁ * Q := by
    have hh := hWit g J c hc
    have hx : 0 ≤ |witX μ t L (pp g) (os g) (sampleOf g z) (πw g) J c| / Q := by positivity
    have hz : 0 ≤ |witZ μ t L (pp g) (os g) (sampleOf g z) (πw g) J c| / Q := by positivity
    exact ⟨by linarith only [hh, hx, hz],
      (div_le_iff₀ hQ).mp (by linarith only [hh, hz, abs_nonneg (witY μ t L d (pp g) (os g) r (πw g)
      J c)]),
      (div_le_iff₀ hQ).mp (by linarith only [hh, hx, abs_nonneg (witY μ t L d (pp g) (os g) r (πw g)
      J c)])⟩
  have hAt (g : Bool) (u : ℝ) (hu : |u| ≤ 2) :
      |((scaledCut L r (os g) u - (os g).1 : ℤ) : ℝ) * L| ≤ 3 * r := by
    have ha := sep_scaledCut_bounds hLp (os g) hrp u
    obtain ⟨hl, hh⟩ := abs_le.mp hu
    have hh' : |(((scaledCut L r (os g) u - (os g).1 : ℤ) : ℝ) * L) / r| ≤ 3 :=
      abs_le.mpr ⟨by linarith only [hl, ha.1, hratio'.trans hηsmall], by linarith only [hh, ha.2]⟩
    rwa [abs_div, abs_of_pos hrp, div_le_iff₀ hrp] at hh'
  have hFar (u : ℝ) (hu : u = -3 ∨ u = 3) :
      |((scaledCut L r oe u - oe.1 : ℤ) : ℝ) * L| ≤ 3 * r := by
    obtain ⟨ha, hb⟩ := hit_far_cut_times (d := d) oe s hrp hLp'.ne' hRad 0
    rw [sep_scaledU_cutSite] at ha hb
    have hh' : |(((scaledCut L r oe u - oe.1 : ℤ) : ℝ) * L) / r| ≤ 3 := by
      rcases hu with rfl | rfl
      · rw [ha]; norm_num
      · rw [hb]; norm_num
    rwa [abs_div, abs_of_pos hrp, div_le_iff₀ hrp] at hh'
  let y₁ (J : Cls) := witY μ t L d pe oe r (πw e) J (scaledCut L r oe (-2))
  let x₁ (J : Cls) := witX μ t L pe oe ωe (πw e) J (scaledCut L r oe (-2))
  let y₂ (J : Cls) := witY μ t L d (pp f) (os f) r (πw f) J (scaledCut L r (os f) (-1 / 2))
  let x₂ (J : Cls) := witX μ t L (pp f) (os f) (sampleOf f z) (πw f) J (scaledCut L r (os f) (-1 /
  2))
  let y₃ := witY μ t L d (pp f) (os f) r (πw f) .A (scaledCut L r (os f) (1 / 2))
  let z₃ := witZ μ t L (pp f) (os f) (sampleOf f z) (πw f) .A (scaledCut L r (os f) (1 / 2))
  let y₄ := witY μ t L d pe oe r (πw e) .A (scaledCut L r oe 2)
  let z₄ := witZ μ t L pe oe ωe (πw e) .A (scaledCut L r oe 2)
  have hy₁ (J : Cls) : |y₁ J| ≤ A :=
    ((hdata e J _ (hAt e (-2) (by norm_num))).1).trans (by dsimp [A]; linarith only [])
  have hy₂ (J : Cls) : |y₂ J| ≤ A :=
    ((hdata f J _ (hAt f (-1 / 2) (by norm_num))).1).trans (by dsimp [A]; linarith only [])
  have hy₃ : |y₃| ≤ A :=
    ((hdata f .A _ (hAt f (1 / 2) (by norm_num))).1).trans (by dsimp [A]; linarith only [])
  have hy₄ : |y₄| ≤ A := ((hdata e .A _ (hAt e 2 (by norm_num))).1).trans (by dsimp [A]; linarith
  only [])
  have hOffsets (x : ℝ) (hx : |x| ≤ C₁ * Q) : -A ≤ x / Q - εv := by
    have hneg : -C₁ ≤ x / Q := (le_div_iff₀ hQ).mpr (by rw [neg_mul]; exact (abs_le.mp hx).1)
    dsimp [A]
    linarith only [hneg, hεvη.trans hηsmall]
  have hX₁ (j : Fin 2) : -A ≤ -x₁ (clsOf j) / Q - εv := by
    apply hOffsets
    rw [abs_neg]
    exact (hdata e _ _ (hAt e (-2) (by norm_num))).2.1
  have hX₂ (j : Fin 2) : -A ≤ x₂ (clsOf j) / Q - εv :=
    hOffsets _ (hdata f _ _ (hAt f (-1 / 2) (by norm_num))).2.1
  have hZ₃ : -A ≤ z₃ / Q - εv := hOffsets _ (hdata f .A _ (hAt f (1 / 2) (by norm_num))).2.2
  have hZ₄ : -A ≤ -z₄ / Q - εv := by
    apply hOffsets
    rw [abs_neg]
    exact (hdata e .A _ (hAt e 2 (by norm_num))).2.2
  exact @hit_confine_prescribed_segments μ c₁ uStar ε Cε lam h₀ hh₀ hh₀' Cpl Bpl Z hZ D₁ C₁ hC₁ DW
    hDW hwidth hA hBs Cs hCs Ts hTs hpos hBc hBcCost Cc hCc Tc D₀ D hD hBw Cw hCw Tw hTw Hs hHs ξ
    b ξ' hv hη₁ hη₂ hηsmall h εv hh₁₆ hεv hεvη Smax k t ht r hr pr o ō S box πw z z' ζ e f hS hF J
    κ hκ W hk₂ hn hLr hratio hQ hWpos hW hd s jh hs hRad hLp hLp' hratio' hrp htangent hsites hmh
    hleft hright hoPos hoNext hcap hy hρ hρ' hmark hHole' hCompactOrigW hCompactOrigS hCompactW
    hCompactS hCompactC hSplitW hSplitS hSplitC hdata hFar hy₁ hy₂ hy₃ hy₄ hX₁ hX₂ hZ₃ hZ₄

private theorem hit_compare_frame_cuts :
    ∀ (μ : PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ),
    (0 < h₀) →
    (h₀ < 1 / 10000) →
    ∀ (Cpl : ℝ) (Bpl : ℝ) (Z : ℝ),
    (1 ≤ Z) →
    ∀ (D₁ : ℝ),
    (0 ≤ Z) →
    ∀ (C₁ : ℝ),
    (0 < C₁) →
    ∀ (kw : ℕ),
    (@hitWitnessCutEstimate μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kw) →
    ∀ (DW : ℝ),
    (0 < DW) →
    (∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → scaleW μ s t ≤ DW * s) →
    let A : ℝ := C₁ + 1;
    let Bs : ℝ := C₁ + 7;
    (0 ≤ A) →
    (3 ≤ Bs) →
    ∀ (Cs : ℝ),
    (0 < Cs) →
    ∀ (ks : ℕ),
    (hitCompactSchedule μ c₁ uStar ε Cε lam Bs Cs ks) →
    ∀ (Ts : ℝ),
    (0 < Ts) →
    ∀ (js : ℕ),
    (hitSplitSchedule μ c₁ uStar ε Cε lam Bs Ts js) →
    let Cst : ℝ → ℝ := fun (x : ℝ) ↦ x * (1 + Z) ^ x;
    (∀ (x : ℝ), 0 < x → 0 < Cst x) →
    let Es : ℝ := Cst Cs + Cst Ts + C₁ + 4;
    let Bc : ℝ := max Bs (1 + 4 * A + 4 * Es) + 2;
    (Bs ≤ Bc) →
    (1 + 4 * A + 4 * Es ≤ Bc) →
    ∀ (Cc : ℝ),
    (0 < Cc) →
    ∀ (kc : ℕ),
    (hitCompactSchedule μ c₁ uStar ε Cε lam Bc Cc kc) →
    ∀ (Tc : ℝ) (jc : ℕ),
    (hitSplitSchedule μ c₁ uStar ε Cε lam Bc Tc jc) →
    ∀ (D₀ : ℝ) (D : ℝ),
    (C₁ + 4 ≤ D) →
    let Bw : ℝ := D + 4;
    (3 ≤ Bw) →
    ∀ (Cw : ℝ),
    (0 < Cw) →
    ∀ (kWide : ℕ),
    (hitCompactSchedule μ c₁ uStar ε Cε lam Bw Cw kWide) →
    ∀ (Tw : ℝ),
    (0 < Tw) →
    ∀ (jWide : ℕ),
    (hitSplitSchedule μ c₁ uStar ε Cε lam Bw Tw jWide) →
    let Ew : ℝ := Cst Cw + Cst Tw + C₁ + 4;
    ∀ (Hs : ℝ),
    (max 1 (2 * Ew + 5 * Ew + 4 * A + 1) ≤ Hs) →
    ∀ (ξ : ℝ) (b : ℝ) (ξ' : ℝ),
    let v : ℝ := (Cst Cc + 1)⁻¹;
    (0 < v) →
    let η : ℝ := min (1 / (16 * (A + 2))) (v ^ 20 / 3);
    (η ≤ 1 / (16 * (A + 2))) →
    (η ≤ v ^ 20 / 3) →
    (η ≤ 1 / 16) →
    ∀ (h : ℝ) (εv : ℝ),
    (h < 1 / 16) →
    (0 < εv) →
    (εv ≤ η) →
    ∀ (Smax : ℝ),
    let BW : ℝ := max Bw Bc;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    ∀ (pr : LayerProblem) (o : Site) (ō : Site) (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)),
    ∀ (πw : (g : Bool) →
        Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m),
    ∀ (z : PairSample) (z' : PairSample) (ζ : PairSample) (e : Bool) (f : Bool),
    (∀ (i : Fin 4), 10 * Hs ≤ S i ∧ S i ≤ Smax) →
    (MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō
        πw z z' ζ e f) →
    let pe : LayerProblem := pairProblem pr (refProblem μ t (h₀ / 100) k) e;
    let oe : Site := pairSite o ō e;
    let ω : RSample :=
      assignment
        (scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D
          (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion
          (scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D
            (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ);
    ∀ (J : Cls) (κ : OptionKind),
    (OptionKind.IsAdmissible (siteCell (respShift μ k t) oe.2) κ) →
    ∀ (W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ),
    (kw ≤ k) →
    (ks ≤ k) →
    (js ≤ k) →
    (kc ≤ k) →
    (jc ≤ k) →
    (kWide ≤ k) →
    (jWide ≤ k) →
    (2 ≤ k) →
    (4 + (D + 2) * DW ≤ (↑k : ℝ) ^ 20) →
    ((↑k : ℝ) ^ 19 ≤ (↑r : ℝ)) →
    ((↑k : ℝ) ^ 19 / (↑r : ℝ) ≤ η) →
    (0 < scaleR μ (↑r : ℝ) t) →
    (0 < scaleW μ (↑r : ℝ) t) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    ((↑(respShift μ k t) : ℝ) ≤ scaleW μ (↑r : ℝ) t) →
    ∀ (s : ℕ) (jh : ℕ),
    (0 < s) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑(k ^ 19) : ℝ)) →
    (h * (↑r : ℝ) = (2 : ℝ) ^ jh * (↑(k ^ 19) : ℝ)) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    let pp : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr (refProblem μ t (h₀ / 100) k)
      g;
    let os : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let O : Vertex 1 := siteVertex L d oe;
    let Q : ℝ := scaleR μ (↑r : ℝ) t;
    let a : Vertex 1 := siteShift L d o ō;
    let X : Vertex 1 := siteVertex L d o;
    let C : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D X;
    let ωe : RSample := sampleOf e z;
    let old : RSample := assignment C a e f z;
    let φ : Config 1 := OptionKind.field L t d (↑oe.1 : ℤ) κ (primaryField ω) (auxField ω);
    let _sf : Config 1 :=
      fun (x : Edge 1) ↦
        if layerOf L x = (↑oe.1 : ℤ) then φ x
        else
          if (↑oe.1 : ℤ) - 2 ^ jh ≤ layerOf L x ∧ layerOf L x < (↑oe.1 : ℤ) + 2 ^ jh then
            primaryField ω x
          else primaryField old x;
    let ρ : ℝ := Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑L : ℝ) t;
    (0 < L) →
    (0 < (↑L : ℝ)) →
    ((↑L : ℝ) / (↑r : ℝ) ≤ η) →
    (0 < (↑r : ℝ)) →
    (|t| ≤ 5 / 4) →
    (∀ (z : Vertex 1), kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) →
    (∀ (g : Bool), os g ∈ siteSet h₀ (k ^ 20) L d (pp g).m) →
    (∀ (g : Bool), respLayers (h₀ / 100) k ≤ (pp g).m) →
    (∀ (g : Bool), (pp g).m < 2 * respLayers (h₀ / 100) k) →
    (∀ (B : ℝ), 0 < B → B ≤ BW → (↑r : ℝ) ≤ 4 * ((↑k : ℝ) ^ 20) ^ (101 / 100 : ℝ) / (2 * B)) →
    (8 * (↑r : ℝ) ≤ (↑oe.1 : ℝ) * (↑L : ℝ)) →
    ((↑oe.1 : ℝ) * (↑L : ℝ) + 8 * (↑r : ℝ) ≤ (↑pe.m : ℝ) * (↑L : ℝ)) →
    (0 < oe.1) →
    (oe.1 + 1 < pe.m) →
    (SampleInput μ t k (pairProblem pr (refProblem μ t (h₀ / 100) k) e) c₁ uStar ε Cε lam
        Z Cpl Bpl D₁ D₀ ξ ξ' b r (pairSite o ō e) (sampleOf e z)) →
    let base : ℝ := (levelMin μ t L pe J (primaryField ωe)).toReal;
    let _c₀ : ℝ := witC0 μ t L pe oe ωe (πw e);
    (optionValue μ t L d pe J (primaryField ω) (auxField ω) W ≤
        (↑(base + (-∑ j : Fin 4, S j + 1) * Q) : EReal)) →
    (W.y₀ ∈ pe.grp J) →
    (0 ≤ ρ) →
    (ρ ≤ Q) →
    ((∃ (i : Fin 4), VisitsBox L (box i) W.pre ∨ VisitsBox L (box i) W.post) ∨
        ∃ (v : Vertex 1),
          (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧
            |scaledU O (↑r : ℝ) v| ≤ 1 ∧ |scaledY μ t O (↑r : ℝ) v| ≤ D + 2) →
    (∃ (l : Fin 2) (a₀ : ℕ) (b₀ : ℕ) (a₁ : ℕ) (b₁ : ℕ) (a₂ : ℕ) (b₂ : ℕ) (a₃ : ℕ) (b₃ :
        ℕ),
        IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l
          a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧
      ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
        IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l
            a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          (∀ (m : ℕ),
              b₁ ≤ m →
                m ≤ W.pre.length →
                  |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) (↑r : ℝ)
                        (W.pre.getVert m)| ≤
                    Cst Tc) ∧
            (∀ v ∈ W.mid.support,
                |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) (↑r : ℝ) v| ≤
                  Cst Tc) ∧
              ∀ m ≤ a₂,
                |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) (↑r : ℝ)
                      (W.post.getVert m)| ≤
                  Cst Tc :=
  hit_compare_frame_cuts_core

/-- The conclusion of `row_hit_of_useful`. -/
private abbrev RowHitOfUsefulConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β C₂ : ℝ, 0 < C ∧ 0 < β ∧ 0 < C₂ ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ,
    k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
      (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
      (z z' ζ : PairSample) (e f : Bool),
      (∀ i, 10 * Hs ≤ S i ∧ S i ≤ Smax) →
      MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
      ζ
        e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
      o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)
      let _err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) →
      ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ,
        optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) (auxField ω) W ≤
          levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
            (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) →
        (∃ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
        Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
        Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧
          (∀ v ∈ W.mid.support, |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧
          (∀ m : ℕ, m ≤ a₂ →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert m)| ≤ C₂)

/-- The proof of `row_hit_of_useful`, stated with names for its long hypotheses and its
conclusion. -/
private theorem row_hit_of_useful_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    RowHitOfUsefulConclusion μ := by
  unfold RowHitOfUsefulConclusion
  intro c₁ uStar hc₁ huStar hu
  obtain ⟨εc, hεc, compact⟩ := compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu
  obtain ⟨εs, hεs, split⟩ := compact_split_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu
  obtain ⟨εw, hεw, witness⟩ := witness_bounds_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar hu
  refine ⟨min εc (min εs εw), lt_min hεc (lt_min hεs hεw), ?_⟩
  intro ε hε hε₀ Cε hCε
  obtain ⟨lamc, hlamc, compact⟩ := compact ε hε (hε₀.trans_le (min_le_left ..)) Cε hCε
  obtain ⟨lams, hlams, split⟩ := split ε hε (hε₀.trans_le ((min_le_right ..).trans (min_le_left
  ..))) Cε hCε
  obtain ⟨lamw, hlamw, witness⟩ := witness ε hε (hε₀.trans_le ((min_le_right ..).trans (min_le_right
  ..))) Cε hCε
  refine ⟨min lamc (min lams lamw), lt_min hlamc (lt_min hlams hlamw), ?_⟩
  intro lam hlam hlam₀ h₀ hh₀ hh₀' Cpl Bpl hCpl _hBpl Z hZ D₁ hD₁
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  specialize compact lam hlam (hlam₀.trans (min_le_left ..))
  specialize split lam hlam (hlam₀.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨C₁, hC₁, hwit⟩ := witness lam hlam (hlam₀.trans ((min_le_right ..).trans (min_le_right
  ..)))
    h₀ hh₀ hh₀' Z hZ D₁ hD₁
  obtain ⟨kw, hkw⟩ := hwit Cpl Bpl hCpl _hBpl
  obtain ⟨DW, hDW, hwidth⟩ := hit_scaleW_le_linear μ
  let A := C₁ + 1
  let Bs := C₁ + 7
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBs : 3 ≤ Bs := by dsimp [Bs]; linarith only [hC₁]
  obtain ⟨Cs, hCs, ks, hCsAt⟩ := compact Bs (hBs.trans' (by norm_num))
  obtain ⟨Ts, hTs, js, hTsAt⟩ := split Bs (hBs.trans' (by norm_num))
  let Cst (x : ℝ) := x * (1 + Z) ^ x
  have hpos (x : ℝ) (hx : 0 < x) : 0 < Cst x := by dsimp [Cst]; positivity
  let Es := Cst Cs + Cst Ts + C₁ + 4
  let Bc := max Bs (1 + 4 * A + 4 * Es) + 2
  have hBc : Bs ≤ Bc := le_add_of_nonneg_right (by norm_num) |>.trans' (le_max_left ..)
  have hBcCost : 1 + 4 * A + 4 * Es ≤ Bc :=
    (le_max_right ..).trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨Cc, hCc, kc, hCcAt⟩ := compact Bc ((by norm_num : (2 : ℝ) ≤ 3).trans (hBs.trans hBc))
  obtain ⟨Tc, hTc, jc, hTcAt⟩ := split Bc ((by norm_num : (2 : ℝ) ≤ 3).trans (hBs.trans hBc))
  refine ⟨1, 1, Cst Tc, one_pos, one_pos, hpos Tc hTc, 1, ?_⟩
  intro D₀ _hD₀bar hD₀
  refine ⟨C₁ + 4, ?_⟩
  intro D hD _hDD₀
  let Bw := D + 4
  have hBw : 3 ≤ Bw := by dsimp [Bw]; linarith only [hD, hC₁]
  obtain ⟨Cw, hCw, kWide, hCwAt⟩ := compact Bw (hBw.trans' (by norm_num))
  obtain ⟨Tw, hTw, jWide, hTwAt⟩ := split Bw (hBw.trans' (by norm_num))
  let Ew := Cst Cw + Cst Tw + C₁ + 4
  refine ⟨max 1 (2 * Ew + 5 * Ew + 4 * A + 1), ?_⟩
  intro Hs hHs ξ _hξ _hξ₁
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro b _hb _hbb _hb₄ ξ' _hξ' _hξ'₁
  let v := (Cst Cc + 1)⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  let η := min (1 / (16 * (A + 2))) (v ^ 20 / 3)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 / (16 * (A + 2)) := min_le_left ..
  have hη₂ : η ≤ v ^ 20 / 3 := min_le_right ..
  have hηsmall : η ≤ 1 / 16 := hη₁.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only
  [hA]))
  refine ⟨η, hη, ?_⟩
  intro h εv hh hhη hh₁₆ ⟨j, hj⟩ hεv hεvη Smax
  obtain ⟨ka, hka⟩ := hit_mark_hole_alignment h₀ h hh₀ hh₀' j hj
  let BW := max Bw Bc
  have hBW : 0 < BW := by dsimp [BW]; linarith only [le_max_left Bw Bc, hBw]
  have hEvent := sep_mark_window h₀ BW η hh₀ hh₀' hBW hη
  have hPoly := hit_mark_scales_of_useful F hU P hP μ hμ h₀ Cpl Bpl 1 hh₀ hh₀' hCpl one_pos
  have hWidth := hit_mark_width_of_useful F hU P hP μ hμ h₀ hh₀ hh₀'
  have hnLarge : ∀ᶠ k : ℕ in atTop, 4 + (D + 2) * DW ≤ (k : ℝ) ^ 20 :=
    ((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    _
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hEvent.and (hPoly.and (hWidth.and hnLarge)))
  let k₀ := max k₁ (max ka (max kw (max ks (max js (max kc (max jc (max kWide jWide)))))))
  refine ⟨k₀, ?_⟩
  intro k hk t ht r hr x _hx pr _hpr hmlo hmhi _hne _hgrp _hsep _hprice _hzero
    o ho ō hō S box πw z z' ζ e f hS hF pe _pf oe _of ω _err Sstar J κ hκ W hcomp
  have hk_k₁ : k₁ ≤ k := ((le_max_left k₁ _)).trans hk
  have hk_ka : ka ≤ k := (((le_max_left ka _)).trans (le_max_right k₁ _)).trans hk
  have hk_kw : kw ≤ k := ((((le_max_left kw _)).trans (le_max_right ka _)).trans (le_max_right k₁
  _)).trans hk
  have hk_ks : ks ≤ k := (((((le_max_left ks _)).trans (le_max_right kw _)).trans (le_max_right ka
  _)).trans (le_max_right k₁ _)).trans hk
  have hk_js : js ≤ k := ((((((le_max_left js _)).trans (le_max_right ks _)).trans (le_max_right kw
  _)).trans (le_max_right ka _)).trans (le_max_right k₁ _)).trans hk
  have hk_kc : kc ≤ k := (((((((le_max_left kc _)).trans (le_max_right js _)).trans (le_max_right ks
  _)).trans (le_max_right kw _)).trans (le_max_right ka _)).trans (le_max_right k₁ _)).trans hk
  have hk_jc : jc ≤ k := ((((((((le_max_left jc _)).trans (le_max_right kc _)).trans (le_max_right
  js _)).trans (le_max_right ks _)).trans (le_max_right kw _)).trans (le_max_right ka _)).trans
  (le_max_right k₁ _)).trans hk
  have hk_kWide : kWide ≤ k := (((((((((le_max_left kWide _)).trans (le_max_right jc _)).trans
  (le_max_right kc _)).trans (le_max_right js _)).trans (le_max_right ks _)).trans (le_max_right kw
  _)).trans (le_max_right ka _)).trans (le_max_right k₁ _)).trans hk
  have hk_jWide : jWide ≤ k := (((((((((le_max_right kWide _)).trans (le_max_right jc _)).trans
  (le_max_right kc _)).trans (le_max_right js _)).trans (le_max_right ks _)).trans (le_max_right kw
  _)).trans (le_max_right ka _)).trans (le_max_right k₁ _)).trans hk
  obtain ⟨⟨hk₂, hmarks⟩, hpoly, hww, hn⟩ := hk₁ k hk_k₁
  obtain ⟨hLr, hratio, hrN, hmargin⟩ := hmarks r hr
  obtain ⟨hQ, hWpos, hρQ, _⟩ := hpoly t ht r hr
  obtain ⟨hW, hd⟩ := hww t ht r hr
  obtain ⟨s, jh, hs, hRad, hHole⟩ := hka k hk_ka r hr
  let L := k ^ 19
  let d := respShift μ k t
  let pp (g : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) g
  let os (g : Bool) := pairSite o ō g
  let O := siteVertex L d oe
  let Q := scaleR μ r t
  let a := siteShift L d o ō
  let X := siteVertex L d o
  let C := scaledBox t r (scaleW μ r t) 1 D X
  let U := scaledBox t r (scaleW μ r t) h D X
  let ωe := sampleOf e z
  let old := assignment C a e f z
  let φ := κ.field L t d oe.1 (primaryField ω) (auxField ω)
  let sf : Config 1 := fun x => if layerOf L x = oe.1 then φ x
    else if (oe.1 : ℤ) - (2 : ℤ) ^ jh ≤ layerOf L x ∧ layerOf L x < oe.1 + (2 : ℤ) ^ jh
      then primaryField ω x else primaryField old x
  let ρ := Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ L t
  have hLp : 0 < L := pow_pos (zero_lt_two.trans_le hk₂) _
  have hLp' : (0 : ℝ) < L := by exact_mod_cast hLp
  have hratio' : (L : ℝ) / r ≤ η := by simpa only [L, Nat.cast_pow] using hratio
  have hrp : 0 < (r : ℝ) := (show (0 : ℝ) < (k : ℝ) ^ 19 by positivity).trans_le hLr
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have htangent := kernelPrice_eq_tangentLine F hU P hP μ hμ t ht'
  have hsites (g : Bool) : os g ∈ siteSet h₀ (k ^ 20) L d (pp g).m := by
    cases g
    · exact ho
    · exact hō
  have hml (g : Bool) : respLayers (h₀ / 100) k ≤ (pp g).m := by
    cases g
    · exact hmlo
    · exact le_rfl
  have hmh (g : Bool) : (pp g).m < 2 * respLayers (h₀ / 100) k := by
    cases g
    · exact hmhi
    · change respLayers (h₀ / 100) k < 2 * respLayers (h₀ / 100) k
      have hh := Finset.mem_filter.mp hō
      have h := Finset.mem_range.mp (Finset.mem_product.mp hh.1).1
      omega
  have hrN' (B : ℝ) (hB : 0 < B) (hBW' : B ≤ BW) :
      (r : ℝ) ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) := by
    exact hrN.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  have hsMargin := hmargin pe.m d oe (hsites e)
  have hleft : 8 * r ≤ (oe.1 : ℝ) * L := by simpa only [L, Nat.cast_pow] using hsMargin.1
  have hright : (oe.1 : ℝ) * L + 8 * r ≤ (pe.m : ℝ) * L := by simpa only [L, Nat.cast_pow] using
  hsMargin.2
  have hoPos : 0 < oe.1 := by
    by_contra! h
    have hz : oe.1 = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hleft
    linarith only [hleft, hrp]
  have hoNext : oe.1 + 1 < pe.m := by
    have hLr' : (L : ℝ) ≤ r := by simpa only [L, Nat.cast_pow] using hLr
    have hll : ((oe.1 : ℝ) + 1) * L < (pe.m : ℝ) * L := by
      rw [add_mul, one_mul]
      linarith only [hright, hrp, hLr']
    exact_mod_cast (lt_of_mul_lt_mul_right hll hLp'.le)
  have hOrig := hF.1.1 e
  have hbot := (hOrig.2.1 J).2.1
  have htop := (hOrig.2.1 J).2.2
  let base := (levelMin μ t L pe J (primaryField ωe)).toReal
  let c₀ := witC0 μ t L pe oe ωe (πw e)
  have hcap : optionValue μ t L d pe J (primaryField ω) (auxField ω) W ≤
      ((base + (-(∑ j, S j) + 1) * Q : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal htop hbot]
    exact hcomp
  have hy : W.y₀ ∈ pe.grp J := by
    by_contra hy
    simp only [optionValue, arrival, ite_eq_right hy, EReal.top_add_coe] at hcap
    exact (EReal.coe_ne_top _ (top_le_iff.mp hcap))
  have hρ : 0 ≤ ρ := by
    dsimp [ρ]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast ((by decide : 1 ≤ 2).trans hk₂)
    exact mul_nonneg (mul_nonneg hCpl.le (Real.rpow_nonneg (Real.log_nonneg (one_le_pow₀ hk')) _))
      (FPPLattice.Provider.scaleR_spec μ hLp' t).1.le
  have hρ' : ρ ≤ Q := by simpa only [one_mul] using hρQ
  have hmark : (∃ i : Fin 4, VisitsBox L (box i) W.pre ∨ VisitsBox L (box i) W.post) ∨
      ∃ v, (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧
        |scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2 := by
    have hOne : 1 ≤ Hs := (le_max_left ..).trans hHs
    have hg₀ := (hS 0).1
    have hg₁ := (hS 1).1
    have hg₂ := (hS 2).1
    have hg₃ := (hS 3).1
    have hsum : (2 : ℝ) < ∑ j, S j := by rw [Fin.sum_univ_four]; linarith only [hOne, hg₀, hg₁, hg₂,
    hg₃]
    have herr : (-Sstar + 1) * Q + ρ < 0 := by
      have h := mul_lt_mul_of_pos_right (show -Sstar + 1 < -1 by linarith only [hsum]) hQ
      linarith only [h, hρ']
    exact hit_exists_mark_of_competitive hF hrp hLp s hs hRad ht (hh₁₆.le.trans (by norm_num)) hW hd
      Sstar herr (lt_of_le_of_lt (Nat.le_succ _) hoNext) J κ hκ W hcomp
  exact @hit_compare_frame_cuts μ c₁ uStar ε Cε lam h₀ hh₀ hh₀' Cpl Bpl Z hZ D₁ hZ₀ C₁ hC₁ kw hkw
    DW hDW hwidth hA hBs Cs hCs ks hCsAt Ts hTs js hTsAt hpos hBc hBcCost Cc hCc kc hCcAt Tc jc
    hTcAt D₀ D hD hBw Cw hCw kWide hCwAt Tw hTw jWide hTwAt Hs hHs ξ b ξ' hv hη₁ hη₂ hηsmall h εv
    hh₁₆ hεv hεvη Smax k t ht r hr pr o ō S box πw z z' ζ e f hS hF J κ hκ W hk_kw hk_ks hk_js
    hk_kc hk_jc hk_kWide hk_jWide hk₂ hn hLr hratio hQ hWpos hW hd s jh hs hRad hHole hLp hLp'
    hratio' hrp ht' htangent hsites hml hmh hrN' hleft hright hoPos hoNext hOrig hcap hy hρ hρ'
    hmark

/-- **y:hit** (pl:4806–4824): in the frame at `(e, f)`, every option at the site of sample `e` (any
admissible kind) whose priced value in the assignment is at most `M_J^e − S_* Q_r + Q_r` (y:comp)
visits a box in every row; its first-to-last box segments cost at most `(−S_i + H_*) Q_r`,
  follow one
prescribed curve as in v:force, and the two incoming rows use the same curve index `l`. For EVERY
  such
decomposition the option between the end of row 1 and the start of row 2 (end of the prefix, the
middle piece, start of the suffix) has scaled height at most `C₂` about the site, `C₂` chosen before
`D₀, D, H_*, S` (AUD-P4c P6, pl:4856). Changes are confined to the boxes by `MatchFrame`
(CX-YDEFS2, AUD-P4c P3). -/
theorem row_hit_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β C₂ : ℝ, 0 < C ∧ 0 < β ∧ 0 < C₂ ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ,
    k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
      (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
      (z z' ζ : PairSample) (e f : Bool),
      (∀ i, 10 * Hs ≤ S i ∧ S i ≤ Smax) →
      MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
      ζ
        e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
      o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)
      let _err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) →
      ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ,
        optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) (auxField ω) W ≤
          levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
            (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) →
        (∃ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
        Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
        Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧
          (∀ v ∈ W.mid.support, |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧
          (∀ m : ℕ, m ≤ a₂ →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert m)| ≤ C₂) :=
  row_hit_of_useful_core F hU P hP μ hμ

end FPPCurvature
