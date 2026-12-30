/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Finw09
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Schedule
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Supports
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.RowLift
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Independent
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.ChannelTransport
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.ChannelData
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Measurable
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.FinCases

/-! The parameter schedule and simultaneous local changes of y:main (pl:4917–4923). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

private abbrev ymainFinishMatchingChangebnd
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
    (kb : ℕ) : Prop :=
  ∀ (k : ℕ),
    kb ≤ k →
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

private abbrev ymainFinishMatchingChangesep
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
    (D₀ : ℝ)
    (_ : ℝ)
    (ξ : ℝ)
    (δ₁ : ℝ)
    (ks : ℕ) : Prop :=
  ∀ (k : ℕ),
    ks ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ r ∈ markRadii h₀ k,
            ∀ (pr : LayerProblem),
              respLayers (h₀ / 100) k ≤ pr.m →
                pr.m < 2 * respLayers (h₀ / 100) k →
                  ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
                    ∀ (ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
                      (∀ y ∈ pr.grp Cls.A, ∀ y' ∈ pr.grp Cls.B, y < y') →
                        SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r
                            o ω →
                          IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
                              (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl *
                                scaleR μ (↑(k ^ 19) : ℝ) t)
                              (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl *
                                scaleW μ (↑(k ^ 19) : ℝ) t)
                              ω π →
                            ∀ (u : ℝ),
                              u = -2 ∨ u = -1 / 2 →
                                δ₁ ≤
                                  witY μ t (k ^ 19) (respShift μ k t) pr o (↑r : ℝ) π
                                      Cls.B (scaledCut (k ^ 19) (↑r : ℝ) o u) -
                                    witY μ t (k ^ 19) (respShift μ k t) pr o (↑r : ℝ) π
                                      Cls.A (scaledCut (k ^ 19) (↑r : ℝ) o u)

private abbrev ymainFinishMatchingChangeframe
    (μ : PtNorm 1)
    (c₁ : ℝ)
    (uStar : ℝ)
    (ε : ℝ)
    (Cε : ℝ)
    (lam : ℝ)
    (h₀ : ℝ)
    (B₀ : ℝ)
    (Cpl : ℝ)
    (Bpl : ℝ)
    (Z : ℝ)
    (D₁ : ℝ)
    (D₀ : ℝ)
    (_ : ℝ)
    (D : ℝ)
    (Hs : ℝ)
    (ξ : ℝ)
    (b : ℝ)
    (ξ' : ℝ)
    (h : ℝ)
    (εv : ℝ)
    (C : ℝ)
    (kf : ℕ) : Prop :=
  ∀ (k : ℕ),
    kf ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ r ∈ markRadii h₀ k,
            ∀ (x : ℝ),
              |x| ≤ 1 →
                ∀ (pr : LayerProblem),
                  pr.q = respTilt μ k t x →
                    respLayers (h₀ / 100) k ≤ pr.m →
                      pr.m < 2 * respLayers (h₀ / 100) k →
                        (∀ (J : Cls), (pr.grp J).Nonempty) →
                          (∀ (J : Cls),
                              ∀ y ∈ pr.grp J,
                                |(↑y : ℝ)| ≤
                                  ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t) →
                            (∀ y ∈ pr.grp Cls.A,
                                ∀ y' ∈ pr.grp Cls.B,
                                  ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                      scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                    (↑y' : ℝ) - (↑y : ℝ)) →
                              (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                                (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                  ∀
                                    o ∈
                                      siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
                                        pr.m,
                                    ∀
                                      ō ∈
                                        siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
                                          (respLayers (h₀ / 100) k),
                                      ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
                                        (πw :
                                          (g : Bool) →
                                            Cls →
                                              FullWalk (k ^ 19)
                                                (pairProblem pr
                                                    (refProblem μ t (h₀ / 100) k) g).m)
                                        (z z' ζ : PairSample) (e f : Bool),
                                        (∀ (i : Fin 4), 10 * Hs ≤ S i ∧ S i ≤ C) →
                                          MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z
                                              Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o
                                              ō πw z z' ζ e f →
                                            MatchConclusionAt μ t k h₀ B₀ pr D h b
                                              (∑ i : Fin 4, S i) r o ō z
                                              (completion
                                                (scaledBox t (↑r : ℝ)
                                                  (scaleW μ (↑r : ℝ) t) h D
                                                  (siteVertex (k ^ 19)
                                                    (respShift μ k t) o))
                                                (siteShift (k ^ 19) (respShift μ k t) o
                                                  ō)
                                                z' ζ)
                                              e f

private abbrev ymainFinishMatchingChangesuccess
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (Dc : ℝ)
    (Hs : ℝ)
    (δ : ℝ)
    (_ : ℝ)
    (_ : ℕ)
    (εv : ℝ)
    (C : ℝ)
    (k : ℕ)
    (t : ℝ)
    (r : ℕ)
    (L : ℕ)
    (gain : Fin 4 → ℝ)
    (_ : ℝ)
    (cut : Fin 4 → ℤ)
    (base : Fin 4 → ℤ)
    (N : Fin 4 → ℕ)
    (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1))
    (T : (i : Fin 4) →
        (j : Fin (N i)) →
          LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^ 19) (boxes i j))
            (ENNReal.ofReal C))
    (Pass : Fin 4 → Set (Fin 2 → Config 1))
    (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) × Fresh)) : Prop :=
  ∀ (i : Fin 4),
    ∀ ω ∈ Pass i,
      (∀ (κ κ' : Fin 2),
          ∀
            e ∈
              channelRegion μ t (↑r : ℝ) (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i)
                (base i) Dc,
            ω κ e = ω κ' e) →
        1 / 2 ≤ (freshLaw : Set Fresh → ℝ≥0∞) {u : Fresh | (ω, u) ∈ PassFresh i} ∧
          ∀ (u : Fresh),
            (ω, u) ∈ PassFresh i →
              ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ),
                IsChannelData Dc δ (rowLength i) f b →
                  ∃ (j : Fin (N i)),
                    ∀ (κ : Fin 2),
                      ChannelPrescribes μ t (↑r : ℝ) (rowLength i) (gain i) Hs εv
                        (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) f b
                        (boxes i j) ((T i j).toFun (ω κ, u))

/-- The conclusion of `ymain_finish_matching_change`. -/
private abbrev YmainFinishMatchingChangeConclusion : Prop :=
    ∀ (F : Measure ℝ≥0) [probabilityF : IsProbabilityMeasure F] (μ : PtNorm 1) (c₁ : ℝ) (uStar :
      ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ) (B₀ : ℝ) (Cpl : ℝ) (Bpl : ℝ) (Z : ℝ) (D₁ : ℝ) (C₁ :
      ℝ) (kb : ℕ),
    (@ymainFinishMatchingChangebnd μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kb) →
    ∀ (D₀bar : ℝ),
    let D₀ : ℝ := max D₁ D₀bar;
    ∀ (Dbar : ℝ),
    let B : ℝ := max 1 C₁;
    let Dc : ℝ := 4 * B + 1;
    let D : ℝ := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)));
    (Dc + 3 ≤ D) →
    ∀ (Hbar : ℝ),
    let Hs : ℝ := max Hbar (Dc + 1);
    ∀ (kw : ℕ),
    (∀ (k : ℕ), kw ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), (↑k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t) →
    ∀ (ka : ℕ),
    (∀ (k : ℕ), ka ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (pr : LayerProblem) (o : Site) (c₁ uStar ε Cε lam
        Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample), SampleInput μ t k pr c₁ uStar ε Cε lam
        Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω → ∃ (π : Cls → FullWalk (k ^ 19) pr.m), IsApproachWitness μ t
        (k ^ 19) (respShift μ k t) pr o (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑(k ^
        19) : ℝ) t) (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleW μ (↑(k ^ 19) : ℝ) t) ω π) →
    ∀ (ξ : ℝ) (δ₁ : ℝ) (ks : ℕ),
    (@ymainFinishMatchingChangesep μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ D₀ B ξ δ₁ ks) →
    let δ : ℝ := min δ₁ (1 / 2);
    ∀ (bbar : ℝ),
    let b : ℝ := min bbar (1 / 8);
    ∀ (ξ' : ℝ) (hbar : ℝ),
    (ℕ) →
    ∀ (j : ℕ) (η : ℝ),
    let h : ℝ := (2 : ℝ)⁻¹ ^ j;
    ((2 : ℝ)⁻¹ ^ j < 1 / 16) →
    let εv : ℝ := min hbar (δ / 40);
    ∀ (C : ℝ),
    (ℕ) →
    ∀ (kf : ℕ),
    (@ymainFinishMatchingChangeframe μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ D₀ B D Hs ξ b ξ' h εv
      C kf) →
    let Cn : ℝ := max 1 C;
    let pstar : ℝ := (1 / 2 / Cn) ^ 8;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    (kw ≤ k) →
    (ka ≤ k) →
    (kb ≤ k) →
    (ks ≤ k) →
    (kf ≤ k) →
    (2 ≤ k) →
    (0 < k) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    (0 < L) →
    ∀ (s : ℕ),
    (0 < s) →
    (r = 2 * s * k ^ 19) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑L : ℝ)) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    (0 < scaleR μ (↑r : ℝ) t) →
    ∀ (gain : Fin 4 → ℝ),
    (∀ (i : Fin 4), 10 * Hs ≤ gain i) →
    (∀ (i : Fin 4), gain i ≤ C) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ)
        ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A, ∀ y' ∈ pr.grp Cls.B, ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k :
        ℝ) ^ 20) t ≤ (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (o : Site),
    (o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) →
    ∀ (ō : Site),
    (ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) →
    let ref : LayerProblem := refProblem μ t (h₀ / 100) k;
    let problem : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr ref g;
    let site : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let a : Vertex 1 := siteShift L d o ō;
    let o₀ : Vertex 1 := siteVertex L d o;
    let swap : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D o₀;
    let hole : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D o₀;
    let region : Set (Bool × RCoord) := pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t)
      D o₀) a;
    let cut : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowCut L (↑r : ℝ) o i;
    let layers : Fin 4 → ℕ := fun (i : Fin 4) ↦ rowLayers L (↑r : ℝ) i;
    let base : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowBase t L d (↑r : ℝ) o i;
    let band : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ layerBand L (cut i) (cut i + (↑(layers i)
      : ℤ));
    let channel : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ channelRegion μ t (↑r : ℝ) L (cut i)
      (layers i) (base i) Dc;
    ∀ (N : Fin 4 → ℕ) (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1)),
    ∀ (T : (i : Fin 4) → (j : Fin (N i)) → LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^
        19) (boxes i j)) (ENNReal.ofReal C)),
    (∀ (i : Fin 4), (↑(N i) : ℝ) ≤ C) →
    (∀ (i : Fin 4) (j : Fin (N i)), edgesWithin (k ^ 19) (boxes i j) ⊆ channelRegion μ t (↑r : ℝ)
        (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) Dc) →
    (∀ (i : Fin 4) (j : Fin (N i)), (T i j).ReadsOutside (edgesWithin (k ^ 19) (boxes i j))ᶜ) →
    ∀ (Pass : Fin 4 → Set (Fin 2 → Config 1)) (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) ×
      Fresh)),
    (@ymainFinishMatchingChangesuccess F μ Dc Hs δ b j εv C k t r L gain x cut base N boxes T Pass
        PassFresh) →
    let I : Type := Fin 4 × Bool;
    let ix : Fin 8 ≃ I := (finCongr (show 8 = Fintype.card I by simp [I,
      Fintype.card_prod])).trans (Fintype.equivFin I).symm;
    let env : Fin 4 → Bool → PairSample → Fin 2 → Edge 1 → ℝ≥0 := fun (i : Fin 4) (g : Bool) ↦
      yMainEnvironments swap a (yMainInner i) g;
    (∀ (i : Fin 4) {p : Edge 1}, p ∈ channel i → ((WeightKind.primary, p) ∈ swap ↔ yMainInner i =
        true)) →
    (∀ (i : Fin 4) (g : Bool) (z : PairSample) (κ κ' : Fin 2), ∀ p ∈ channel i, env i g z κ p =
        env i g z κ' p) →
    let pass : Fin 4 → Bool → Set PairSample := fun (i : Fin 4) (g : Bool) ↦ env i g ⁻¹' Pass i;
    let embed : Bool → Edge 1 → Bool × RCoord := fun (g : Bool) (p : Edge 1) ↦ yMainAligned a g
      (WeightKind.primary, p);
    let support : Fin 4 → Bool → Set (Bool × RCoord) := fun (i : Fin 4) (g : Bool) ↦ embed g ''
      channel i;
    ∀ (hsub : ⋃ (i : Fin 8), support ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2 ⊆ region),
    ∀ (lifted : (i : Fin 4) → (g : Bool) → Fin (N i) → LocalChange (fun (c : Bool × RCoord) ↦
        coordLaw F c.2.1) (support i g) (ENNReal.ofReal C)),
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)) (q : (Bool × RCoord → ℝ≥0) × Fresh), ∀ c ∉ embed
      g '' edgesWithin L (boxes i entry), (lifted i g entry).toFun q c = q.1 c) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)) (q : PairSample × Fresh) (p : Edge 1), (lifted i
      g entry).toFun q (embed g p) = (T i entry).toFun (fun (y : Edge 1) ↦ q.1 (embed g y), q.2)
      p) →
    let Test : Set PairSample := ⋂ (i : Fin 8), pass ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I)
      i).2;
    (MeasurableSet Test) →
    (ENNReal.ofReal (1 - η) ≤ (pairLaw F : Set PairSample → ℝ≥0∞) Test) →
    (IsDeterminedOutside (pairRegion {c : RCoord | 1 / 2 * (↑r : ℝ) ≤ |(edgeMidpoint c.2).1 -
        (↑o₀.1 : ℝ)| ∧ |(edgeMidpoint c.2).1 - (↑o₀.1 : ℝ)| ≤ 2 * (↑r : ℝ)} a)ᶜ Test) →
    let Wit : Type := (g : Bool) → Cls → FullWalk L (problem g).m;
    let cutAt : Bool → ℝ → ℤ := fun (g : Bool) (u : ℝ) ↦ scaledCut L (↑r : ℝ) (site g) u;
    let Y : Wit → Bool → ℝ → Cls → ℝ :=
      fun (w : Wit) (g : Bool) (u : ℝ) (J : Cls) ↦ witY μ t L d (problem g) (site g) (↑r : ℝ) (w
        g) J (cutAt g u);
    let X : PairSample → Wit → Bool → ℝ → Cls → ℝ :=
      fun (z : PairSample) (w : Wit) (g : Bool) (u : ℝ) (J : Cls) ↦ witX μ t L (problem g) (site
        g) (sampleOf g z) (w g) J (cutAt g u);
    let Zcost : PairSample → Wit → Bool → ℝ → Cls → ℝ :=
      fun (z : PairSample) (w : Wit) (g : Bool) (u : ℝ) (J : Cls) ↦ witZ μ t L (problem g) (site
        g) (sampleOf g z) (w g) J (cutAt g u);
    let ρ : ℝ := Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl;
    let approaches : Wit → PairSample → Prop :=
      fun (w : Wit) (z : PairSample) ↦ ∀ (g : Bool), IsApproachWitness μ t L d (problem g) (site
        g) (ρ * scaleR μ (↑L : ℝ) t) (ρ * scaleW μ (↑L : ℝ) t) (sampleOf g z) (w g);
    let curve : Wit → (i : Fin 4) → Bool → Fin (yMainRowCount i) → ℝ → ℝ :=
      fun (w : Wit) (i : Fin 4) (g : Bool) (l : Fin (yMainRowCount i)) (u : ℝ) ↦
        let ends : ℝ × ℝ :=
          yMainRowHeights (Y w g (-2)) (Y w g (-1 / 2)) (Y w g (1 / 2) Cls.A) (Y w g 2 Cls.A) i l;
            lerp ends.1 ends.2 (u / rowLength i) - rowShift μ t L d (↑r : ℝ) o i;
    let offset : PairSample → Wit → (i : Fin 4) → Bool → Fin (yMainRowCount i) → ℝ :=
      fun (z : PairSample) (w : Wit) (i : Fin 4) (g : Bool) ↦ yMainRowOffsets (scaleR μ (↑r : ℝ)
        t) (X z w g (-2)) (X z w g (-1 / 2)) (Zcost z w g (1 / 2) Cls.A) (Zcost z w g 2 Cls.A) i;
    let Good : Wit → (i : Fin 4) → Bool → Fin (N i) → Set (PairSample × Fresh) :=
      fun (w : Wit) (i : Fin 4) (g : Bool) (entry : Fin (N i)) ↦ {q : PairSample × Fresh |
        approaches w q.1 ∧ ∀ (κ : Fin 2), ChannelPrescribes μ t (↑r : ℝ) (rowLength i) (gain i) Hs
        εv L (cut i) (layers i) (base i) (curve w i g) (offset q.1 w i g) (boxes i entry) ((T i
        entry).toFun (env i g q.1 κ, q.2))};
    ∀ (U : LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1) (⋃ (i : Fin 8), support ((ix :
        Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2) (ENNReal.ofReal C ^ 8)),
    ∀ (E : Set ((Bool × RCoord → ℝ≥0) × Fresh)),
    (U.IsDecreasing) →
    (MeasurableSet E) →
    (∀ (z : Bool × RCoord → ℝ≥0) (u : Fresh), (z, u) ∈ E → ∃ (w : Wit) (j : (i : Fin 8) → Fin (N
        ((ix : Fin 8 → I) i).1)) (v : Fresh), (∀ (i : Fin 8), (z, yMainFresh 8 v i) ∈ Good w ((ix
        : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2 (j i)) ∧ ∀ (i : Fin 8), ∀ x ∈ support ((ix : Fin
        8 → I) i).1 ((ix : Fin 8 → I) i).2, U.toFun (z, u) x = (lifted ((ix : Fin 8 → I) i).1 ((ix
        : Fin 8 → I) i).2 (j i)).toFun (z, yMainFresh 8 v i) x) →
    (∀ (w : Wit) (z : Bool × RCoord → ℝ≥0), (∏ i : Fin 8, (freshLaw : Set Fresh → ℝ≥0∞) {u : Fresh
        | ∃ (j : Fin (N ((ix : Fin 8 → I) i).1)), (z, u) ∈ Good w ((ix : Fin 8 → I) i).1 ((ix :
        Fin 8 → I) i).2 j}) / ∏ i : Fin 8, (↑(N ((ix : Fin 8 → I) i).1) : ℝ≥0∞) ≤ (freshLaw : Set
        Fresh → ℝ≥0∞) {u : Fresh | (z, u) ∈ E}) →
    let U' : LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1) region (ENNReal.ofReal C ^
      8) := U.mono hsub;
    (U'.ReadsOutside regionᶜ) →
    ∃ (Test : Set PairSample) (T : LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
      (pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D (siteVertex (k ^ 19) (respShift
      μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)) (ENNReal.ofReal C ^ 8)) (E : Set
      (PairSample × Fresh)), IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ
      ξ' b ((2 : ℝ)⁻¹ ^ j) η pstar (ENNReal.ofReal C ^ 8) (∑ i : Fin 4, gain i) r o ō Test T E

/-- The proof of `ymain_finish_matching_change`, stated with names for its long hypotheses and its
conclusion. -/
private theorem ymain_finish_matching_change_core :
    YmainFinishMatchingChangeConclusion := by
  unfold YmainFinishMatchingChangeConclusion
  intro F probabilityF μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ C₁ kb hbnd D₀bar D₀ Dbar B Dc D hDcD
    Hbar Hs kw hwidth ka happ ξ δ₁ ks hsep δ bbar b ξ' hbar j₀ j η h hhsmall εv C kc kf hframe Cn
    pstar k t ht r hr hkw' hka' hkb' hks' hkf' hk₂ hkpos L d hL s hs hrs hrs' hW hQ gain hgainLow
    hgainHigh x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō ref problem site a
    o₀ swap hole region cut layers base band channel N boxes T hN hbox hread Pass PassFresh
    hsuccess I ix env hside henvEq pass embed support hsub lifted hliftFixed hliftAct Test hTestM
    hTestProb hTestLocal Wit cutAt Y X Zcost ρ approaches curve offset Good U E hUdec hEM hEact
    hEprob U' hU'read
  refine ⟨Test, U', E, hTestM, hTestProb, hTestLocal, hUdec, hU'read, hEM, ?_, ?_⟩
  · intro z hz hin
    choose w hw using fun g : Bool =>
      happ k hka' t ht (problem g) (site g) c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r
        (sampleOf g z) (hin.1 g)
    have hsite (g : Bool) : site g ∈ siteSet h₀ (k ^ 20) L d (problem g).m := by
      cases g
      · exact ho
      · exact hō
    have hrefM : 0 < ref.m :=
      repair_one_le_respLayers (show 1 ≤ k by omega) _
    have hm₁ (g : Bool) : respLayers (h₀ / 100) k ≤ (problem g).m := by
      cases g
      · exact hm
      · exact le_rfl
    have hm₂ (g : Bool) : (problem g).m < 2 * respLayers (h₀ / 100) k := by
      cases g
      · exact hm'
      · change ref.m < 2 * ref.m
        omega
    have horder (g : Bool) : ∀ y ∈ (problem g).grp .A, ∀ y' ∈ (problem g).grp .B, y < y' := by
      cases g
      · intro y hy y' hy'
        have hp : 0 < ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t :=
          mul_pos (by positivity) (scaleW_pos μ (by positivity) t)
        have hlt : (y : ℝ) < y' := sub_pos.mp (hp.trans_le (hspacing y hy y' hy'))
        exact_mod_cast hlt
      · intro y hy y' hy'
        change y ∈ ({0} : Finset ℤ) at hy
        change y' ∈ ({⌊scaleW μ ((k : ℝ) ^ 20) t⌋} : Finset ℤ) at hy'
        rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hy']
        have hwidth' := hwidth k hkw' t ht ((k : ℝ) ^ 20)
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by decide))
        have hf : (1 : ℤ) ≤ ⌊scaleW μ ((k : ℝ) ^ 20) t⌋ := Int.le_floor.mpr (by exact_mod_cast
        hwidth')
        omega
    have hbound (g : Bool) (u : ℝ) (J : Cls)
        (hu : u = -2 ∨ u = -1 / 2 ∨ u = 1 / 2 ∨ u = 2) :
        |Y w g u J| + |X z w g u J| / scaleR μ r t + |Zcost z w g u J| / scaleR μ r t ≤ B := by
      have hcut : |((cutAt g u - (site g).1 : ℤ) : ℝ) * L| ≤ 3 * r := by
        simp only [cutAt, hrs']
        exact yMain_witness_cut_bound hL s (site g) u hu
      exact (hbnd k hkb' t ht r hr (problem g) (hm₁ g) (hm₂ g) (site g) (hsite g)
        D₀ ξ ξ' b (sampleOf g z) (w g) (hin.1 g) (hw g) J (cutAt g u) hcut).trans (le_max_right _ _)
    have hseparated (g : Bool) (u : ℝ) (hu : u = -2 ∨ u = -1 / 2) :
        δ ≤ Y w g u .B - Y w g u .A :=
      (min_le_left _ _).trans (hsep k hks' t ht r hr (problem g) (hm₁ g) (hm₂ g)
        (site g) (hsite g) ξ' b (sampleOf g z) (w g) (horder g) (hin.1 g) (hw g) u hu)
    have hdata (i : Fin 4) (g : Bool) :
        IsChannelData Dc δ (rowLength i) (curve w i g) (offset z w i g) := by
      have hσ := yMain_rowShift_mul μ t r L d o i (zero_lt_one.trans_le hW)
      have hσ' : |rowShift μ t L d r o i| ≤ 1 :=
        (le_mul_of_one_le_right (abs_nonneg _) hW).trans (hσ.trans (by norm_num))
      have hy (u : ℝ) (J : Cls) (hu : u = -2 ∨ u = -1 / 2 ∨ u = 1 / 2 ∨ u = 2) :
          |Y w g u J| ≤ B := by
        linarith only [hbound g u J hu, div_nonneg (abs_nonneg (X z w g u J)) hQ.le,
          div_nonneg (abs_nonneg (Zcost z w g u J)) hQ.le]
      have hxc (u : ℝ) (J : Cls) (hu : u = -2 ∨ u = -1 / 2) :
          |X z w g u J| / scaleR μ r t ≤ B := by
        linarith only [hbound g u J (hu.imp_right Or.inl), abs_nonneg (Y w g u J),
          div_nonneg (abs_nonneg (Zcost z w g u J)) hQ.le]
      have hzc (u : ℝ) (hu : u = 1 / 2 ∨ u = 2) :
          |Zcost z w g u .A| / scaleR μ r t ≤ B := by
        linarith only [hbound g u .A (Or.inr (Or.inr hu)), abs_nonneg (Y w g u .A),
          div_nonneg (abs_nonneg (X z w g u .A)) hQ.le]
      exact yMain_row_data (le_max_left _ _) le_rfl
        ((min_le_right _ _).trans (by norm_num)) hQ _ _ _ _ _ _ _ _
        (fun J => hy (-2) J (Or.inl rfl)) (fun J => hy (-1 / 2) J (Or.inr (Or.inl rfl)))
        (hy (1 / 2) .A (Or.inr (Or.inr (Or.inl rfl)))) (hy 2 .A (Or.inr (Or.inr (Or.inr rfl))))
        (fun J => hxc (-2) J (Or.inl rfl)) (fun J => hxc (-1 / 2) J (Or.inr rfl))
        (hzc (1 / 2) (Or.inl rfl)) (hzc 2 (Or.inr rfl))
        (hseparated g (-2) (Or.inl rfl)) (hseparated g (-1 / 2) (Or.inr rfl)) i _ hσ'
    have hsuccess' (i : Fin 8) :
        1 / 2 ≤ freshLaw {u | ∃ entry, (z, u) ∈ Good w (ix i).1 (ix i).2 entry} := by
      let i₀ := (ix i).1
      let g := (ix i).2
      have hp : env i₀ g z ∈ Pass i₀ := mem_iInter.mp hz i
      obtain ⟨hf, hsuc⟩ := hsuccess i₀ (env i₀ g z) hp (henvEq i₀ g z)
      refine hf.trans (measure_mono ?_)
      intro u hu
      obtain ⟨entry, hentry⟩ := hsuc u hu _ _ _ (hdata i₀ g)
      exact ⟨entry, hw, hentry⟩
    refine le_trans ?_ (hEprob w z)
    rw [show pstar = ((1 / 2 : ℝ) / Cn) ^ 8 from rfl, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_div_of_pos (show 0 < Cn from zero_lt_one.trans_le (le_max_left _ _)),
      div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
      norm_num
    rw [hhalf]
    apply ENNReal.div_le_div
    · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod fun i (_ : i ∈ (Finset.univ : Finset (Fin 8))) => hsuccess' i)
    · calc
        _ ≤ ∏ _ : Fin 8, ENNReal.ofReal Cn := by
          apply Finset.prod_le_prod
          intro i _
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal ((hN (ix i).1).trans (le_max_right _ _))
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro z u hu _ hin ζ hcomp e f
    -- Compare the completed field with the selected candidate on each row band.
    obtain ⟨w, entries, v, hgood, hact⟩ := hEact z u hu
    let fresh (i : Fin 4) (g : Bool) := yMainFresh 8 v (ix.symm (i, g))
    let changed := U'.toFun (z, u)
    have hselected (i : Fin 4) (g : Bool) : ∃ entry : Fin (N i),
        (z, fresh i g) ∈ Good w i g entry ∧
        ∀ p ∈ support i g, changed p = (lifted i g entry).toFun (z, fresh i g) p := by
      let J := ix.symm (i, g)
      let Success (p : I) := ∃ entry : Fin (N p.1),
        (z, yMainFresh 8 v J) ∈ Good w p.1 p.2 entry ∧
        ∀ q ∈ support p.1 p.2,
          changed q = (lifted p.1 p.2 entry).toFun (z, yMainFresh 8 v J) q
      have hsuc : Success (ix J) := ⟨entries J, hgood J, hact J⟩
      change Success (i, g)
      rw [← ix.apply_symm_apply (i, g)]
      exact hsuc
    choose chosen hgood' hact' using hselected
    let box (i : Fin 4) (g : Bool) := boxes i (chosen i g)
    have hbox' (i : Fin 4) (g : Bool) : edgesWithin L (box i g) ⊆ channel i := hbox i _
    have hWit : approaches w z := (hgood' 0 false).1
    have hfixed (g : Bool) (p : Edge 1) (hp : ∀ i, p ∉ edgesWithin L (box i g)) :
        changed (embed g p) = z (embed g p) := by
      by_cases hc : embed g p ∈ ⋃ i : Fin 8, support (ix i).1 (ix i).2
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hc
        obtain ⟨q, hq, heq⟩ := hi
        have hg : (ix i).2 = g := congrArg Prod.fst heq
        have hmem : embed g p ∈ support (ix i).1 g :=
          ⟨q, hq, (congrArg (fun b => embed b q) hg).symm.trans heq⟩
        rw [hact' (ix i).1 g _ hmem]
        apply hliftFixed
        rintro ⟨q', hq', heq'⟩
        have hpq : q' = p := by
          cases g
          · exact congrArg (fun c : Bool × RCoord => c.2.2) heq'
          · exact (edgeShift a).injective (congrArg (fun c : Bool × RCoord => c.2.2) heq')
        exact hp (ix i).1 (hpq ▸ hq')
      · exact U.apply_of_notMem (z, u) _ hc
    have hfixedRow (i : Fin 4) (g : Bool) (p : Edge 1) (hp : p ∈ band i)
        (hp' : p ∉ edgesWithin L (box i g)) : changed (embed g p) = z (embed g p) := by
      apply hfixed
      intro i' hi'
      by_cases he : i = i'
      · exact hp' (he ▸ hi')
      · have hb' : p ∈ band i' := (hbox' i' g hi').1
        apply Set.disjoint_left.mp (yMain_row_bands_disjoint hL s d o he)
        · simpa only [band, cut, layers, hrs'] using hp
        · simpa only [band, cut, layers, hrs'] using hb'
    have hhole (i : Fin 4) (p : Edge 1) (hp : p ∈ band i) : (WeightKind.primary, p) ∉ hole := by
      simp only [hole, o₀, hrs']
      exact yMain_row_not_in_hole hL hs d o t (scaleW μ (2 * s * L) t) h D
        (hhsmall.trans (by norm_num)) i (by simpa only [band, cut, layers, hrs'] using hp)
    let selected (i : Fin 4) := if yMainInner i then f else e
    let κ : Fin 2 := if e = f then 0 else 1
    let completed := completion hole a changed ζ
    let field := fun p : Edge 1 => primaryField (assignment swap a e f completed) (embed e p).2.2
    have hprescribed (i : Fin 4) : ChannelPrescribes μ t r (rowLength i) (gain i) Hs εv
        L (cut i) (layers i) (base i) (curve w i (selected i)) (offset z w i (selected i))
          (box i (selected i)) field := by
      let g := selected i
      let out := (T i (chosen i g)).toFun (env i g z κ, fresh i g)
      apply yMain_prescribes_congr (ω := out) ?_ ((hgood' i g).2 κ)
      intro p hp
      symm
      have hcoord : (WeightKind.primary, (embed e p).2.2) = (embed e p).2 := by cases e <;> rfl
      change assignment swap a e f completed (WeightKind.primary, (embed e p).2.2) = out p
      rw [hcoord]
      refine yMain_assignment_row_change a (yMainInner i) e f z changed ζ (band i)
        (fun g => edgesWithin L (box i g)) (fun g _ hp => hside i (hbox' i g hp))
        (hhole i) (hfixedRow i) out ?_ ?_ p hp
      · intro p hp
        have hpc := hbox' i g hp
        rw [hact' i g _ ⟨p, hpc, rfl⟩, hliftAct]
        refine hread i (chosen i g) ((fun y => z (embed g y)), fresh i g)
          (env i g z κ, fresh i g) rfl ?_ p hp
        intro q hq
        exact (yMain_environments_agree a (yMainInner i) g z κ
          (hside i (hbox' i g (not_not.mp hq)))).symm
      · exact (T i (chosen i g)).apply_of_notMem _
    have hrows : RowsPrescribed μ t r L d o gain Hs εv (fun i => box i (selected i))
        (Y w e (-2)) (X z w e (-2)) (Y w f (-1 / 2)) (X z w f (-1 / 2))
        (Y w f (1 / 2) .A) (Zcost z w f (1 / 2) .A) (Y w e 2 .A) (Zcost z w e 2 .A) field := by
      apply (yMain_rows_iff μ t r L d o gain Hs εv _ _ _ _ _ _ _ _ _ field).mpr
      intro i
      fin_cases i <;> exact hprescribed _
    have hf := yMain_frame_of_aligned_rows μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ'
      b h Dc gain Hs εv r o ō box w z changed ζ e f hkpos s hrs hW hDcD hbox' hin hWit
      (hUdec (z, u)) hfixed (U'.apply_of_notMem (z, u)) hcomp hrows
    exact hframe k hkf' t ht r hr x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō
      gain _ w z changed ζ e f (fun i => ⟨hgainLow i, hgainHigh i⟩) hf

private theorem ymain_finish_matching_change :
    ∀ (F : Measure ℝ≥0) [probabilityF : IsProbabilityMeasure F] (μ : PtNorm 1) (c₁ : ℝ) (uStar :
      ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ) (B₀ : ℝ) (Cpl : ℝ) (Bpl : ℝ) (Z : ℝ) (D₁ : ℝ) (C₁ :
      ℝ) (kb : ℕ),
    (@ymainFinishMatchingChangebnd μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kb) →
    ∀ (D₀bar : ℝ),
    let D₀ : ℝ := max D₁ D₀bar;
    ∀ (Dbar : ℝ),
    let B : ℝ := max 1 C₁;
    let Dc : ℝ := 4 * B + 1;
    let D : ℝ := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)));
    (Dc + 3 ≤ D) →
    ∀ (Hbar : ℝ),
    let Hs : ℝ := max Hbar (Dc + 1);
    ∀ (kw : ℕ),
    (∀ (k : ℕ), kw ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), (↑k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t) →
    ∀ (ka : ℕ),
    (∀ (k : ℕ), ka ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (pr : LayerProblem) (o : Site) (c₁ uStar ε Cε lam
        Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample), SampleInput μ t k pr c₁ uStar ε Cε lam
        Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω → ∃ (π : Cls → FullWalk (k ^ 19) pr.m), IsApproachWitness μ t
        (k ^ 19) (respShift μ k t) pr o (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑(k ^
        19) : ℝ) t) (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleW μ (↑(k ^ 19) : ℝ) t) ω π) →
    ∀ (ξ : ℝ) (δ₁ : ℝ) (ks : ℕ),
    (@ymainFinishMatchingChangesep μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ D₀ B ξ δ₁ ks) →
    let δ : ℝ := min δ₁ (1 / 2);
    ∀ (bbar : ℝ),
    let b : ℝ := min bbar (1 / 8);
    ∀ (ξ' : ℝ) (hbar : ℝ),
    (ℕ) →
    ∀ (j : ℕ) (η : ℝ),
    let h : ℝ := (2 : ℝ)⁻¹ ^ j;
    ((2 : ℝ)⁻¹ ^ j < 1 / 16) →
    let εv : ℝ := min hbar (δ / 40);
    ∀ (C : ℝ),
    (ℕ) →
    ∀ (kf : ℕ),
    (@ymainFinishMatchingChangeframe μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ D₀ B D Hs ξ b ξ' h εv
      C kf) →
    let Cn : ℝ := max 1 C;
    let pstar : ℝ := (1 / 2 / Cn) ^ 8;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    (kw ≤ k) →
    (ka ≤ k) →
    (kb ≤ k) →
    (ks ≤ k) →
    (kf ≤ k) →
    (2 ≤ k) →
    (0 < k) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    (0 < L) →
    ∀ (s : ℕ),
    (0 < s) →
    (r = 2 * s * k ^ 19) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑L : ℝ)) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    (0 < scaleR μ (↑r : ℝ) t) →
    ∀ (gain : Fin 4 → ℝ),
    (∀ (i : Fin 4), 10 * Hs ≤ gain i) →
    (∀ (i : Fin 4), gain i ≤ C) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ)
        ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A, ∀ y' ∈ pr.grp Cls.B, ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k :
        ℝ) ^ 20) t ≤ (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (o : Site),
    (o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) →
    ∀ (ō : Site),
    (ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) →
    let ref : LayerProblem := refProblem μ t (h₀ / 100) k;
    let problem : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr ref g;
    let site : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let a : Vertex 1 := siteShift L d o ō;
    let o₀ : Vertex 1 := siteVertex L d o;
    let swap : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D o₀;
    let hole : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D o₀;
    let region : Set (Bool × RCoord) := pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t)
      D o₀) a;
    let cut : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowCut L (↑r : ℝ) o i;
    let layers : Fin 4 → ℕ := fun (i : Fin 4) ↦ rowLayers L (↑r : ℝ) i;
    let base : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowBase t L d (↑r : ℝ) o i;
    let band : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ layerBand L (cut i) (cut i + (↑(layers i)
      : ℤ));
    let channel : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ channelRegion μ t (↑r : ℝ) L (cut i)
      (layers i) (base i) Dc;
    ∀ (N : Fin 4 → ℕ) (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1)),
    ∀ (T : (i : Fin 4) → (j : Fin (N i)) → LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^
        19) (boxes i j)) (ENNReal.ofReal C)),
    (∀ (i : Fin 4), (↑(N i) : ℝ) ≤ C) →
    (∀ (i : Fin 4) (j : Fin (N i)), edgesWithin (k ^ 19) (boxes i j) ⊆ channelRegion μ t (↑r : ℝ)
        (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) Dc) →
    (∀ (i : Fin 4) (j : Fin (N i)), (T i j).ReadsOutside (edgesWithin (k ^ 19) (boxes i j))ᶜ) →
    ∀ (Pass : Fin 4 → Set (Fin 2 → Config 1)) (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) ×
      Fresh)),
    (@ymainFinishMatchingChangesuccess F μ Dc Hs δ b j εv C k t r L gain x cut base N boxes T Pass
        PassFresh) →
    let I : Type := Fin 4 × Bool;
    let ix : Fin 8 ≃ I := (finCongr (show 8 = Fintype.card I by simp [I,
      Fintype.card_prod])).trans (Fintype.equivFin I).symm;
    let env : Fin 4 → Bool → PairSample → Fin 2 → Edge 1 → ℝ≥0 := fun (i : Fin 4) (g : Bool) ↦
      yMainEnvironments swap a (yMainInner i) g;
    (∀ (i : Fin 4) {p : Edge 1}, p ∈ channel i → ((WeightKind.primary, p) ∈ swap ↔ yMainInner i =
        true)) →
    (∀ (i : Fin 4) (g : Bool) (z : PairSample) (κ κ' : Fin 2), ∀ p ∈ channel i, env i g z κ p =
        env i g z κ' p) →
    let pass : Fin 4 → Bool → Set PairSample := fun (i : Fin 4) (g : Bool) ↦ env i g ⁻¹' Pass i;
    let embed : Bool → Edge 1 → Bool × RCoord := fun (g : Bool) (p : Edge 1) ↦ yMainAligned a g
      (WeightKind.primary, p);
    let support : Fin 4 → Bool → Set (Bool × RCoord) := fun (i : Fin 4) (g : Bool) ↦ embed g ''
      channel i;
    ∀ (hsub : ⋃ (i : Fin 8), support ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2 ⊆ region),
    ∀ (lifted : (i : Fin 4) → (g : Bool) → Fin (N i) → LocalChange (fun (c : Bool × RCoord) ↦
        coordLaw F c.2.1) (support i g) (ENNReal.ofReal C)),
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)) (q : (Bool × RCoord → ℝ≥0) × Fresh), ∀ c ∉ embed
      g '' edgesWithin L (boxes i entry), (lifted i g entry).toFun q c = q.1 c) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)) (q : PairSample × Fresh) (p : Edge 1), (lifted i
      g entry).toFun q (embed g p) = (T i entry).toFun (fun (y : Edge 1) ↦ q.1 (embed g y), q.2)
      p) →
    let Test : Set PairSample := ⋂ (i : Fin 8), pass ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I)
      i).2;
    (MeasurableSet Test) →
    (ENNReal.ofReal (1 - η) ≤ (pairLaw F : Set PairSample → ℝ≥0∞) Test) →
    (IsDeterminedOutside (pairRegion {c : RCoord | 1 / 2 * (↑r : ℝ) ≤ |(edgeMidpoint c.2).1 -
        (↑o₀.1 : ℝ)| ∧ |(edgeMidpoint c.2).1 - (↑o₀.1 : ℝ)| ≤ 2 * (↑r : ℝ)} a)ᶜ Test) →
    let Wit : Type := (g : Bool) → Cls → FullWalk L (problem g).m;
    let cutAt : Bool → ℝ → ℤ := fun (g : Bool) (u : ℝ) ↦ scaledCut L (↑r : ℝ) (site g) u;
    let Y : Wit → Bool → ℝ → Cls → ℝ :=
      fun (w : Wit) (g : Bool) (u : ℝ) (J : Cls) ↦ witY μ t L d (problem g) (site g) (↑r : ℝ) (w
        g) J (cutAt g u);
    let X : PairSample → Wit → Bool → ℝ → Cls → ℝ :=
      fun (z : PairSample) (w : Wit) (g : Bool) (u : ℝ) (J : Cls) ↦ witX μ t L (problem g) (site
        g) (sampleOf g z) (w g) J (cutAt g u);
    let Zcost : PairSample → Wit → Bool → ℝ → Cls → ℝ :=
      fun (z : PairSample) (w : Wit) (g : Bool) (u : ℝ) (J : Cls) ↦ witZ μ t L (problem g) (site
        g) (sampleOf g z) (w g) J (cutAt g u);
    let ρ : ℝ := Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl;
    let approaches : Wit → PairSample → Prop :=
      fun (w : Wit) (z : PairSample) ↦ ∀ (g : Bool), IsApproachWitness μ t L d (problem g) (site
        g) (ρ * scaleR μ (↑L : ℝ) t) (ρ * scaleW μ (↑L : ℝ) t) (sampleOf g z) (w g);
    let curve : Wit → (i : Fin 4) → Bool → Fin (yMainRowCount i) → ℝ → ℝ :=
      fun (w : Wit) (i : Fin 4) (g : Bool) (l : Fin (yMainRowCount i)) (u : ℝ) ↦
        let ends : ℝ × ℝ :=
          yMainRowHeights (Y w g (-2)) (Y w g (-1 / 2)) (Y w g (1 / 2) Cls.A) (Y w g 2 Cls.A) i l;
            lerp ends.1 ends.2 (u / rowLength i) - rowShift μ t L d (↑r : ℝ) o i;
    let offset : PairSample → Wit → (i : Fin 4) → Bool → Fin (yMainRowCount i) → ℝ :=
      fun (z : PairSample) (w : Wit) (i : Fin 4) (g : Bool) ↦ yMainRowOffsets (scaleR μ (↑r : ℝ)
        t) (X z w g (-2)) (X z w g (-1 / 2)) (Zcost z w g (1 / 2) Cls.A) (Zcost z w g 2 Cls.A) i;
    let Good : Wit → (i : Fin 4) → Bool → Fin (N i) → Set (PairSample × Fresh) :=
      fun (w : Wit) (i : Fin 4) (g : Bool) (entry : Fin (N i)) ↦ {q : PairSample × Fresh |
        approaches w q.1 ∧ ∀ (κ : Fin 2), ChannelPrescribes μ t (↑r : ℝ) (rowLength i) (gain i) Hs
        εv L (cut i) (layers i) (base i) (curve w i g) (offset q.1 w i g) (boxes i entry) ((T i
        entry).toFun (env i g q.1 κ, q.2))};
    ∀ (U : LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1) (⋃ (i : Fin 8), support ((ix :
        Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2) (ENNReal.ofReal C ^ 8)),
    ∀ (E : Set ((Bool × RCoord → ℝ≥0) × Fresh)),
    (U.IsDecreasing) →
    (MeasurableSet E) →
    (∀ (z : Bool × RCoord → ℝ≥0) (u : Fresh), (z, u) ∈ E → ∃ (w : Wit) (j : (i : Fin 8) → Fin (N
        ((ix : Fin 8 → I) i).1)) (v : Fresh), (∀ (i : Fin 8), (z, yMainFresh 8 v i) ∈ Good w ((ix
        : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2 (j i)) ∧ ∀ (i : Fin 8), ∀ x ∈ support ((ix : Fin
        8 → I) i).1 ((ix : Fin 8 → I) i).2, U.toFun (z, u) x = (lifted ((ix : Fin 8 → I) i).1 ((ix
        : Fin 8 → I) i).2 (j i)).toFun (z, yMainFresh 8 v i) x) →
    (∀ (w : Wit) (z : Bool × RCoord → ℝ≥0), (∏ i : Fin 8, (freshLaw : Set Fresh → ℝ≥0∞) {u : Fresh
        | ∃ (j : Fin (N ((ix : Fin 8 → I) i).1)), (z, u) ∈ Good w ((ix : Fin 8 → I) i).1 ((ix :
        Fin 8 → I) i).2 j}) / ∏ i : Fin 8, (↑(N ((ix : Fin 8 → I) i).1) : ℝ≥0∞) ≤ (freshLaw : Set
        Fresh → ℝ≥0∞) {u : Fresh | (z, u) ∈ E}) →
    let U' : LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1) region (ENNReal.ofReal C ^
      8) := U.mono hsub;
    (U'.ReadsOutside regionᶜ) →
    ∃ (Test : Set PairSample) (T : LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
      (pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D (siteVertex (k ^ 19) (respShift
      μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)) (ENNReal.ofReal C ^ 8)) (E : Set
      (PairSample × Fresh)), IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ
      ξ' b ((2 : ℝ)⁻¹ ^ j) η pstar (ENNReal.ofReal C ^ 8) (∑ i : Fin 4, gain i) r o ō Test T E :=
  ymain_finish_matching_change_core

/-- The conclusion of `ymain_compose_channel_changes`. -/
private abbrev YmainComposeChannelChangesConclusion : Prop :=
    ∀ (F : Measure ℝ≥0) [probabilityF : IsProbabilityMeasure F] (P : Measure (Config 1)) (μ :
      PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ) (B₀ : ℝ) (Cpl : ℝ) (Bpl :
      ℝ) (Z : ℝ) (D₁ : ℝ) (C₁ : ℝ) (kb : ℕ),
    (@ymainFinishMatchingChangebnd μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kb) →
    ∀ (D₀bar : ℝ),
    let D₀ : ℝ := max D₁ D₀bar;
    ∀ (Dbar : ℝ),
    let B : ℝ := max 1 C₁;
    let Dc : ℝ := 4 * B + 1;
    let D : ℝ := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)));
    (Dc + 3 ≤ D) →
    ∀ (Hbar : ℝ),
    let Hs : ℝ := max Hbar (Dc + 1);
    ∀ (kw : ℕ),
    (∀ (k : ℕ),
        kw ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), (↑k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t) →
    ∀ (ka : ℕ),
    (∀ (k : ℕ),
        ka ≤ k →
          ∀ (t : ℝ),
            |t| ≤ 1 →
              ∀ (pr : LayerProblem) (o : Site)
                (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample),
                SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
                  ∃ (π : Cls → FullWalk (k ^ 19) pr.m),
                    IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑(k ^ 19) : ℝ) t)
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleW μ (↑(k ^ 19) : ℝ) t) ω
                      π) →
    ∀ (ξ : ℝ) (δ₁ : ℝ) (ks : ℕ),
    (@ymainFinishMatchingChangesep μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ D₀ B ξ δ₁ ks) →
    let δ : ℝ := min δ₁ (1 / 2);
    ∀ (bbar : ℝ),
    let b : ℝ := min bbar (1 / 8);
    ∀ (ξ' : ℝ) (hbar : ℝ),
    (ℕ) →
    ∀ (j : ℕ) (η : ℝ),
    let h : ℝ := (2 : ℝ)⁻¹ ^ j;
    ((2 : ℝ)⁻¹ ^ j < 1 / 16) →
    let εv : ℝ := min hbar (δ / 40);
    ∀ (C : ℝ),
    (ℕ) →
    ∀ (kf : ℕ),
    (@ymainFinishMatchingChangeframe μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ D₀ B D Hs ξ b ξ' h εv
      C kf) →
    let Cn : ℝ := max 1 C;
    let pstar : ℝ := (1 / 2 / Cn) ^ 8;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    (kw ≤ k) →
    (ka ≤ k) →
    (kb ≤ k) →
    (ks ≤ k) →
    (kf ≤ k) →
    (2 ≤ k) →
    (0 < k) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    (0 < L) →
    ∀ (s : ℕ),
    (0 < s) →
    (r = 2 * s * k ^ 19) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑L : ℝ)) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    (0 < scaleR μ (↑r : ℝ) t) →
    ∀ (gain : Fin 4 → ℝ),
    (∀ (i : Fin 4), 10 * Hs ≤ gain i) →
    (∀ (i : Fin 4), gain i ≤ C) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (o : Site),
    (o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) →
    ∀ (ō : Site),
    (ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) →
    let ref : LayerProblem := refProblem μ t (h₀ / 100) k;
    let _problem : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr ref g;
    let _site : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let a : Vertex 1 := siteShift L d o ō;
    let o₀ : Vertex 1 := siteVertex L d o;
    let swap : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D o₀;
    let _hole : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D o₀;
    let region : Set (Bool × RCoord) := pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t)
      D o₀) a;
    let cut : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowCut L (↑r : ℝ) o i;
    let layers : Fin 4 → ℕ := fun (i : Fin 4) ↦ rowLayers L (↑r : ℝ) i;
    let base : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowBase t L d (↑r : ℝ) o i;
    let _band : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ layerBand L (cut i) (cut i + (↑(layers i)
      : ℤ));
    let channel : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ channelRegion μ t (↑r : ℝ) L (cut i)
      (layers i) (base i) Dc;
    ∀ (N : Fin 4 → ℕ) (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1)),
    ∀ (T : (i : Fin 4) →
        (j : Fin (N i)) →
          LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^ 19) (boxes i j))
            (ENNReal.ofReal C)),
    (∀ (i : Fin 4), (↑(N i) : ℝ) ≤ C) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        edgesWithin (k ^ 19) (boxes i j) ⊆
          channelRegion μ t (↑r : ℝ) (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) Dc) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        (T i j).ReadsOutside (edgesWithin (k ^ 19) (boxes i j))ᶜ) →
    ∀ (Pass : Fin 4 → Set (Fin 2 → Config 1)) (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) ×
      Fresh)),
    (@ymainFinishMatchingChangesuccess F μ Dc Hs δ b j εv C k t r L gain x cut base N boxes T Pass
        PassFresh) →
    let I : Type := Fin 4 × Bool;
    let ix : Fin 8 ≃ I := (finCongr (show 8 = Fintype.card I by simp [I,
      Fintype.card_prod])).trans (Fintype.equivFin I).symm;
    let env : Fin 4 → Bool → PairSample → Fin 2 → Edge 1 → ℝ≥0 := fun (i : Fin 4) (g : Bool) ↦
      yMainEnvironments swap a (yMainInner i) g;
    (∀ (i : Fin 4) (g : Bool) (κ : Fin 2),
        MeasurePreserving (fun (z : PairSample) ↦ env i g z κ) (pairLaw F) P) →
    (∀ (i : Fin 4) {p : Edge 1},
        p ∈ channel i → ((WeightKind.primary, p) ∈ swap ↔ yMainInner i = true)) →
    (∀ (i : Fin 4) (g : Bool) (z : PairSample) (κ κ' : Fin 2),
        ∀ p ∈ channel i, env i g z κ p = env i g z κ' p) →
    let pass : Fin 4 → Bool → Set PairSample := fun (i : Fin 4) (g : Bool) ↦ env i g ⁻¹' Pass i;
    ∀ (hNpos : ∀ (i : Fin 4), NeZero (N i)),
    let _local121 : ∀ (i : Fin 8), NeZero (N ((ix : Fin 8 → I) i).1) := fun (i : Fin 8) ↦ hNpos
      ((ix : Fin 8 → I) i).1;
    let embed : Bool → Edge 1 → Bool × RCoord := fun (g : Bool) (p : Edge 1) ↦ yMainAligned a g
      (WeightKind.primary, p);
    let support : Fin 4 → Bool → Set (Bool × RCoord) := fun (i : Fin 4) (g : Bool) ↦ embed g ''
      channel i;
    (Pairwise fun (i j : Fin 8) ↦
        Disjoint (support ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2)
          (support ((ix : Fin 8 → I) j).1 ((ix : Fin 8 → I) j).2)) →
    (⋃ (i : Fin 8), support ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2 ⊆ region) →
    ∀ (lifted : (i : Fin 4) →
        (g : Bool) →
          Fin (N i) →
            LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1) (support i g)
              (ENNReal.ofReal C)),
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)), (lifted i g entry).IsDecreasing) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)),
        (lifted i g entry).ReadsOutside (support i g)ᶜ) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i))
      (q : (Bool × RCoord → ℝ≥0) × Fresh),
        ∀ c ∉ embed g '' edgesWithin L (boxes i entry),
          (lifted i g entry).toFun q c = q.1 c) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i))
      (q : PairSample × Fresh) (p : Edge 1),
        (lifted i g entry).toFun q (embed g p) =
          (T i entry).toFun (fun (y : Edge 1) ↦ q.1 (embed g y), q.2) p) →
    let Test : Set PairSample := ⋂ (i : Fin 8), pass ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I)
      i).2;
    (MeasurableSet Test) →
    (ENNReal.ofReal (1 - η) ≤ (pairLaw F : Set PairSample → ℝ≥0∞) Test) →
    (IsDeterminedOutside
        (pairRegion
            {c : RCoord |
              1 / 2 * (↑r : ℝ) ≤ |(edgeMidpoint c.2).1 - (↑o₀.1 : ℝ)| ∧
                |(edgeMidpoint c.2).1 - (↑o₀.1 : ℝ)| ≤ 2 * (↑r : ℝ)}
            a)ᶜ
        Test) →
    ∃ (Test : Set PairSample) (T :
      LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
        (pairRegion
          (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D
            (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō))
        (ENNReal.ofReal C ^ 8))
      (E : Set (PairSample × Fresh)),
      IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b ((2 : ℝ)⁻¹ ^ j)
        η pstar (ENNReal.ofReal C ^ 8) (∑ i : Fin 4, gain i) r o ō Test T E

/-- The proof of `ymain_compose_channel_changes`, stated with names for its long hypotheses and
its conclusion. -/
private theorem ymain_compose_channel_changes_core :
    YmainComposeChannelChangesConclusion := by
  unfold YmainComposeChannelChangesConclusion
  intro F probabilityF P μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ C₁ kb hbnd D₀bar D₀ Dbar B Dc D
    hDcD Hbar Hs kw hwidth ka happ ξ δ₁ ks hsep δ bbar b ξ' hbar j₀ j η h hhsmall εv C kc kf
    hframe Cn pstar k t ht r hr hkw' hka' hkb' hks' hkf' hk₂ hkpos L d hL s hs hrs hrs' hW hQ gain
    hgainLow hgainHigh x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō ref problem
    site a o₀ swap hole region cut layers base band channel N boxes T hN hbox hread Pass PassFresh
    hsuccess I ix env henv hside henvEq pass hNpos local121 embed support hsupports hsub lifted
    hliftDec hliftRead hliftFixed hliftAct Test hTestM hTestProb hTestLocal
  let _ : Finite Cls :=
    Finite.of_injective (fun J => match J with | .A => false | .B => true)
      (by intro J J' hJ; cases J <;> cases J' <;> first | rfl | nomatch hJ)
  let Wit := (g : Bool) → Cls → FullWalk L (problem g).m
  let _ : ∀ g : Bool, Countable (Cls → FullWalk L (problem g).m) := fun g => by
    let _ := yMain_fullWalk_countable L (problem g).m
    infer_instance
  let _ : Countable Wit := by
    dsimp only [Wit]
    infer_instance
  let cutAt (g : Bool) (u : ℝ) := scaledCut L r (site g) u
  let Y (w : Wit) (g : Bool) (u : ℝ) (J : Cls) :=
    witY μ t L d (problem g) (site g) r (w g) J (cutAt g u)
  let X (z : PairSample) (w : Wit) (g : Bool) (u : ℝ) (J : Cls) :=
    witX μ t L (problem g) (site g) (sampleOf g z) (w g) J (cutAt g u)
  let Zcost (z : PairSample) (w : Wit) (g : Bool) (u : ℝ) (J : Cls) :=
    witZ μ t L (problem g) (site g) (sampleOf g z) (w g) J (cutAt g u)
  let ρ := Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl
  let approaches (w : Wit) (z : PairSample) :=
    ∀ g, IsApproachWitness μ t L d (problem g) (site g) (ρ * scaleR μ L t)
      (ρ * scaleW μ L t) (sampleOf g z) (w g)
  let curve (w : Wit) (i : Fin 4) (g : Bool) (l : Fin (yMainRowCount i)) (u : ℝ) :=
    let ends := yMainRowHeights (Y w g (-2)) (Y w g (-1 / 2)) (Y w g (1 / 2) .A) (Y w g 2 .A) i l
    lerp ends.1 ends.2 (u / rowLength i) - rowShift μ t L d r o i
  let offset (z : PairSample) (w : Wit) (i : Fin 4) (g : Bool) :=
    yMainRowOffsets (scaleR μ r t) (X z w g (-2)) (X z w g (-1 / 2))
      (Zcost z w g (1 / 2) .A) (Zcost z w g 2 .A) i
  let Good (w : Wit) (i : Fin 4) (g : Bool) (entry : Fin (N i)) : Set (PairSample × Fresh) :=
    {q | approaches w q.1 ∧ ∀ κ, ChannelPrescribes μ t r (rowLength i) (gain i) Hs εv
      L (cut i) (layers i) (base i) (curve w i g) (offset q.1 w i g) (boxes i entry)
        ((T i entry).toFun (env i g q.1 κ, q.2))}
  have hGoodM (w : Wit) (i : Fin 4) (g : Bool) (entry : Fin (N i)) :
      MeasurableSet (Good w i g entry) := by
    have hmA : MeasurableSet {q : PairSample × Fresh | approaches w q.1} := by
      unfold approaches
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun g => ((measurable_sampleOf g).comp measurable_fst)
        (yMain_measurable_approach μ t L d (problem g) (site g) _ _ (w g))
    have hmX (u : ℝ) (J : Cls) : Measurable (fun q : PairSample × Fresh => X q.1 w g u J) :=
      (yMain_measurable_witX μ t L (problem g) (site g) (w g) J (cutAt g u)).comp
        ((measurable_sampleOf g).comp measurable_fst)
    have hmZ (u : ℝ) (J : Cls) : Measurable (fun q : PairSample × Fresh => Zcost q.1 w g u J) :=
      (yMain_measurable_witZ μ t L (problem g) (site g) (w g) J (cutAt g u)).comp
        ((measurable_sampleOf g).comp measurable_fst)
    have hmOffset (l : Fin (yMainRowCount i)) :
        Measurable (fun q : PairSample × Fresh => offset q.1 w i g l) := by
      unfold offset yMainRowOffsets
      split
      · exact ((hmX (-2) _).neg).div_const _
      split
      · exact (hmX (-1 / 2) _).div_const _
      split
      · exact (hmZ (1 / 2) .A).div_const _
      · exact ((hmZ 2 .A).neg).div_const _
    dsimp only [Good]
    rw [Set.ofPred_and]
    refine hmA.inter ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun κ => ?_
    let changeInput (q : PairSample × Fresh) : Config 1 × Fresh := (env i g q.1 κ, q.2)
    have hInputM : Measurable changeInput :=
      ((henv i g κ).measurable.comp measurable_fst).prodMk measurable_snd
    have hOutputM : Measurable ((T i entry).toFun ∘ changeInput) :=
      (T i entry).measurable_toFun.comp hInputM
    exact yMain_measurable_prescribes μ t r (rowLength i) (gain i) Hs εv L (cut i) (layers i) (base
    i)
      (curve w i g) (fun l (q : PairSample × Fresh) => offset q.1 w i g l) (boxes i entry)
      ((T i entry).toFun ∘ changeInput) hmOffset hOutputM
  obtain ⟨U, E, hUdec, hUread, hEM, hEact, hEprob⟩ :=
    yMain_exists_product_mix (ν := fun c : Bool × RCoord => coordLaw F c.2.1) (W := Wit) 8 (fun i =>
    N (ix i).1)
      (fun i => support (ix i).1 (ix i).2) (ENNReal.ofReal C)
      (fun i entry => lifted (ix i).1 (ix i).2 entry) hsupports
      (fun i entry => hliftDec (ix i).1 (ix i).2 entry)
      (fun i entry => hliftRead (ix i).1 (ix i).2 entry)
      (fun w i entry => Good w (ix i).1 (ix i).2 entry) (fun w i => hGoodM w (ix i).1 (ix i).2)
  let U' := U.mono hsub
  have hU'read : U'.ReadsOutside regionᶜ := by
    intro q q' hf he p hp
    by_cases hpu : p ∈ ⋃ i : Fin 8, support (ix i).1 (ix i).2
    · exact hUread q q' hf (fun c hc => he c (not_not_intro (hsub (not_not.mp hc)))) p hpu
    · exact (U.apply_of_notMem q p hpu).trans
        ((he p (not_not_intro hp)).trans (U.apply_of_notMem q' p hpu).symm)
  exact @ymain_finish_matching_change F inferInstance μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ C₁ kb
    hbnd D₀bar Dbar hDcD Hbar kw hwidth ka happ ξ δ₁ ks hsep bbar ξ' hbar j₀ j η hhsmall C kc kf
    hframe k t ht r hr hkw' hka' hkb' hks' hkf' hk₂ hkpos hL s hs hrs hrs' hW hQ gain hgainLow
    hgainHigh x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō N boxes T hN hbox
    hread Pass PassFresh hsuccess hside henvEq hsub lifted hliftFixed hliftAct hTestM hTestProb
    hTestLocal U E hUdec hEM hEact hEprob hU'read

private theorem ymain_compose_channel_changes :
    ∀ (F : Measure ℝ≥0) [probabilityF : IsProbabilityMeasure F] (P : Measure (Config 1)) (μ :
      PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ) (B₀ : ℝ) (Cpl : ℝ) (Bpl :
      ℝ) (Z : ℝ) (D₁ : ℝ) (C₁ : ℝ) (kb : ℕ),
    (@ymainFinishMatchingChangebnd μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kb) →
    ∀ (D₀bar : ℝ),
    let D₀ : ℝ := max D₁ D₀bar;
    ∀ (Dbar : ℝ),
    let B : ℝ := max 1 C₁;
    let Dc : ℝ := 4 * B + 1;
    let D : ℝ := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)));
    (Dc + 3 ≤ D) →
    ∀ (Hbar : ℝ),
    let Hs : ℝ := max Hbar (Dc + 1);
    ∀ (kw : ℕ),
    (∀ (k : ℕ),
        kw ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), (↑k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t) →
    ∀ (ka : ℕ),
    (∀ (k : ℕ),
        ka ≤ k →
          ∀ (t : ℝ),
            |t| ≤ 1 →
              ∀ (pr : LayerProblem) (o : Site)
                (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample),
                SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
                  ∃ (π : Cls → FullWalk (k ^ 19) pr.m),
                    IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑(k ^ 19) : ℝ) t)
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleW μ (↑(k ^ 19) : ℝ) t) ω
                      π) →
    ∀ (ξ : ℝ) (δ₁ : ℝ) (ks : ℕ),
    (@ymainFinishMatchingChangesep μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ D₀ B ξ δ₁ ks) →
    let δ : ℝ := min δ₁ (1 / 2);
    ∀ (bbar : ℝ),
    let b : ℝ := min bbar (1 / 8);
    ∀ (ξ' : ℝ) (hbar : ℝ),
    (ℕ) →
    ∀ (j : ℕ) (η : ℝ),
    let h : ℝ := (2 : ℝ)⁻¹ ^ j;
    ((2 : ℝ)⁻¹ ^ j < 1 / 16) →
    let εv : ℝ := min hbar (δ / 40);
    ∀ (C : ℝ),
    (ℕ) →
    ∀ (kf : ℕ),
    (@ymainFinishMatchingChangeframe μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ D₀ B D Hs ξ b ξ' h εv
      C kf) →
    let Cn : ℝ := max 1 C;
    let pstar : ℝ := (1 / 2 / Cn) ^ 8;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    (kw ≤ k) →
    (ka ≤ k) →
    (kb ≤ k) →
    (ks ≤ k) →
    (kf ≤ k) →
    (2 ≤ k) →
    (0 < k) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    (0 < L) →
    ∀ (s : ℕ),
    (0 < s) →
    (r = 2 * s * k ^ 19) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑L : ℝ)) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    (0 < scaleR μ (↑r : ℝ) t) →
    ∀ (gain : Fin 4 → ℝ),
    (∀ (i : Fin 4), 10 * Hs ≤ gain i) →
    (∀ (i : Fin 4), gain i ≤ C) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (o : Site),
    (o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) →
    ∀ (ō : Site),
    (ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) →
    let ref : LayerProblem := refProblem μ t (h₀ / 100) k;
    let _problem : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr ref g;
    let _site : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let a : Vertex 1 := siteShift L d o ō;
    let o₀ : Vertex 1 := siteVertex L d o;
    let swap : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D o₀;
    let _hole : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D o₀;
    let region : Set (Bool × RCoord) := pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t)
      D o₀) a;
    let cut : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowCut L (↑r : ℝ) o i;
    let layers : Fin 4 → ℕ := fun (i : Fin 4) ↦ rowLayers L (↑r : ℝ) i;
    let base : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowBase t L d (↑r : ℝ) o i;
    let _band : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ layerBand L (cut i) (cut i + (↑(layers i)
      : ℤ));
    let channel : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ channelRegion μ t (↑r : ℝ) L (cut i)
      (layers i) (base i) Dc;
    ∀ (N : Fin 4 → ℕ) (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1)),
    ∀ (T : (i : Fin 4) →
        (j : Fin (N i)) →
          LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^ 19) (boxes i j))
            (ENNReal.ofReal C)),
    (∀ (i : Fin 4), (↑(N i) : ℝ) ≤ C) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        edgesWithin (k ^ 19) (boxes i j) ⊆
          channelRegion μ t (↑r : ℝ) (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) Dc) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        (T i j).ReadsOutside (edgesWithin (k ^ 19) (boxes i j))ᶜ) →
    ∀ (Pass : Fin 4 → Set (Fin 2 → Config 1)) (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) ×
      Fresh)),
    (@ymainFinishMatchingChangesuccess F μ Dc Hs δ b j εv C k t r L gain x cut base N boxes T Pass
        PassFresh) →
    let I : Type := Fin 4 × Bool;
    let ix : Fin 8 ≃ I := (finCongr (show 8 = Fintype.card I by simp [I,
      Fintype.card_prod])).trans (Fintype.equivFin I).symm;
    let env : Fin 4 → Bool → PairSample → Fin 2 → Edge 1 → ℝ≥0 := fun (i : Fin 4) (g : Bool) ↦
      yMainEnvironments swap a (yMainInner i) g;
    (∀ (i : Fin 4) (g : Bool) (κ : Fin 2),
        MeasurePreserving (fun (z : PairSample) ↦ env i g z κ) (pairLaw F) P) →
    (∀ (i : Fin 4) {p : Edge 1},
        p ∈ channel i → ((WeightKind.primary, p) ∈ swap ↔ yMainInner i = true)) →
    (∀ (i : Fin 4) (g : Bool) (z : PairSample) (κ κ' : Fin 2),
        ∀ p ∈ channel i, env i g z κ p = env i g z κ' p) →
    let pass : Fin 4 → Bool → Set PairSample := fun (i : Fin 4) (g : Bool) ↦ env i g ⁻¹' Pass i;
    ∀ (hNpos : ∀ (i : Fin 4), NeZero (N i)),
    let _local121 : ∀ (i : Fin 8), NeZero (N ((ix : Fin 8 → I) i).1) := fun (i : Fin 8) ↦ hNpos
      ((ix : Fin 8 → I) i).1;
    let embed : Bool → Edge 1 → Bool × RCoord := fun (g : Bool) (p : Edge 1) ↦ yMainAligned a g
      (WeightKind.primary, p);
    let support : Fin 4 → Bool → Set (Bool × RCoord) := fun (i : Fin 4) (g : Bool) ↦ embed g ''
      channel i;
    (Pairwise fun (i j : Fin 8) ↦
        Disjoint (support ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2)
          (support ((ix : Fin 8 → I) j).1 ((ix : Fin 8 → I) j).2)) →
    (⋃ (i : Fin 8), support ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I) i).2 ⊆ region) →
    ∀ (lifted : (i : Fin 4) →
        (g : Bool) →
          Fin (N i) →
            LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1) (support i g)
              (ENNReal.ofReal C)),
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)), (lifted i g entry).IsDecreasing) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i)),
        (lifted i g entry).ReadsOutside (support i g)ᶜ) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i))
      (q : (Bool × RCoord → ℝ≥0) × Fresh),
        ∀ c ∉ embed g '' edgesWithin L (boxes i entry),
          (lifted i g entry).toFun q c = q.1 c) →
    (∀ (i : Fin 4) (g : Bool) (entry : Fin (N i))
      (q : PairSample × Fresh) (p : Edge 1),
        (lifted i g entry).toFun q (embed g p) =
          (T i entry).toFun (fun (y : Edge 1) ↦ q.1 (embed g y), q.2) p) →
    let Test : Set PairSample := ⋂ (i : Fin 8), pass ((ix : Fin 8 → I) i).1 ((ix : Fin 8 → I)
      i).2;
    (MeasurableSet Test) →
    (ENNReal.ofReal (1 - η) ≤ (pairLaw F : Set PairSample → ℝ≥0∞) Test) →
    (IsDeterminedOutside
        (pairRegion
            {c : RCoord |
              1 / 2 * (↑r : ℝ) ≤ |(edgeMidpoint c.2).1 - (↑o₀.1 : ℝ)| ∧
                |(edgeMidpoint c.2).1 - (↑o₀.1 : ℝ)| ≤ 2 * (↑r : ℝ)}
            a)ᶜ
        Test) →
    ∃ (Test : Set PairSample) (T :
      LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
        (pairRegion
          (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D
            (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō))
        (ENNReal.ofReal C ^ 8))
      (E : Set (PairSample × Fresh)),
      IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b ((2 : ℝ)⁻¹ ^ j)
        η pstar (ENNReal.ofReal C ^ 8) (∑ i : Fin 4, gain i) r o ō Test T E :=
  ymain_compose_channel_changes_core

/-- The conclusion of `ymain_assemble_row_tests`. -/
private abbrev YmainAssembleRowTestsConclusion : Prop :=
    ∀ (F : Measure ℝ≥0) [_probabilityF : IsProbabilityMeasure F] (P : Measure (Config 1))
      [_probabilityP : IsProbabilityMeasure P],
    (IsIIDWeights P F) →
    ∀ (μ : PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ) (B₀ : ℝ) (Cpl : ℝ)
      (Bpl : ℝ) (Z : ℝ) (D₁ : ℝ) (C₁ : ℝ) (kb : ℕ),
    (@ymainFinishMatchingChangebnd μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kb) →
    ∀ (D₀bar : ℝ),
    let D₀ : ℝ := max D₁ D₀bar;
    ∀ (Dbar : ℝ),
    let B : ℝ := max 1 C₁;
    let Dc : ℝ := 4 * B + 1;
    let D : ℝ := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)));
    (Dc + 3 ≤ D) →
    (2 ≤ Dc) →
    ∀ (Hbar : ℝ),
    let Hs : ℝ := max Hbar (Dc + 1);
    ∀ (kw : ℕ),
    (∀ (k : ℕ),
        kw ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), (↑k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t) →
    ∀ (ka : ℕ),
    (∀ (k : ℕ),
        ka ≤ k →
          ∀ (t : ℝ),
            |t| ≤ 1 →
              ∀ (pr : LayerProblem) (o : Site)
                (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample),
                SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
                  ∃ (π : Cls → FullWalk (k ^ 19) pr.m),
                    IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑(k ^ 19) : ℝ) t)
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleW μ (↑(k ^ 19) : ℝ) t) ω
                      π) →
    ∀ (ξ : ℝ) (δ₁ : ℝ) (ks : ℕ),
    (@ymainFinishMatchingChangesep μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ D₀ B ξ δ₁ ks) →
    let δ : ℝ := min δ₁ (1 / 2);
    ∀ (bbar : ℝ),
    let b : ℝ := min bbar (1 / 8);
    ∀ (ξ' : ℝ) (hbar : ℝ),
    (ℕ) →
    ∀ (j : ℕ) (η : ℝ),
    (0 < η) →
    let h : ℝ := (2 : ℝ)⁻¹ ^ j;
    ((2 : ℝ)⁻¹ ^ j < 1 / 16) →
    let εv : ℝ := min hbar (δ / 40);
    let ηc : ℝ := min (η / 8) (1 / 2);
    ∀ (C : ℝ),
    (ℕ) →
    ∀ (kf : ℕ),
    (@ymainFinishMatchingChangeframe μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ D₀ B D Hs ξ b ξ' h εv C
      kf) →
    let Cn : ℝ := max 1 C;
    let pstar : ℝ := (1 / 2 / Cn) ^ 8;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    (kw ≤ k) →
    (ka ≤ k) →
    (kb ≤ k) →
    (ks ≤ k) →
    (kf ≤ k) →
    (2 ≤ k) →
    (0 < k) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    (0 < L) →
    ∀ (s : ℕ),
    (0 < s) →
    (r = 2 * s * k ^ 19) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑L : ℝ)) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    (0 < scaleR μ (↑r : ℝ) t) →
    ∀ (gain : Fin 4 → ℝ),
    (∀ (i : Fin 4), 10 * Hs ≤ gain i) →
    (∀ (i : Fin 4), gain i ≤ C) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (o : Site),
    (o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) →
    ∀ (ō : Site),
    (ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) →
    let ref : LayerProblem := refProblem μ t (h₀ / 100) k;
    let _problem : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr ref g;
    let _site : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let a : Vertex 1 := siteShift L d o ō;
    let o₀ : Vertex 1 := siteVertex L d o;
    let _swap : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D o₀;
    let _hole : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D o₀;
    let _region : Set (Bool × RCoord) := pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t)
      D o₀) a;
    let cut : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowCut L (↑r : ℝ) o i;
    let layers : Fin 4 → ℕ := fun (i : Fin 4) ↦ rowLayers L (↑r : ℝ) i;
    let base : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowBase t L d (↑r : ℝ) o i;
    let _band : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ layerBand L (cut i) (cut i + (↑(layers i)
      : ℤ));
    let _channel : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ channelRegion μ t (↑r : ℝ) L (cut i)
      (layers i) (base i) Dc;
    ∀ (N : Fin 4 → ℕ) (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1)),
    ∀ (T : (i : Fin 4) →
        (j : Fin (N i)) →
          LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^ 19) (boxes i j))
            (ENNReal.ofReal C)),
    (∀ (i : Fin 4), (↑(N i) : ℝ) ≤ C) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        edgesWithin (k ^ 19) (boxes i j) ⊆
          channelRegion μ t (↑r : ℝ) (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) Dc) →
    (∀ (i : Fin 4) (j : Fin (N i)), (T i j).IsDecreasing) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        (T i j).ReadsOutside (edgesWithin (k ^ 19) (boxes i j))ᶜ) →
    ∀ (Pass : Fin 4 → Set (Fin 2 → Config 1)) (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) ×
      Fresh)),
    (∀ (i : Fin 4), MeasurableSet (Pass i)) →
    (∀ (i : Fin 4) (Pm : Measure (Fin 2 → Config 1)),
        IsProbabilityMeasure Pm →
          (∀ (κ : Fin 2), Measure.map (fun (ω : Fin 2 → Config 1) ↦ ω κ) Pm = P) →
            (Pm : Set (Fin 2 → Config 1) → ℝ≥0∞) (Pass i)ᶜ ≤ ENNReal.ofReal ηc) →
    (∀ (i : Fin 4) (ω ω' : Fin 2 → Config 1),
        (∀ (κ : Fin 2),
            ∀ e ∈ layerBand (k ^ 19) (cut i) (cut i + (↑(rowLayers L (↑r : ℝ) i) : ℤ)),
              ω κ e = ω' κ e) →
          (ω ∈ Pass i ↔ ω' ∈ Pass i)) →
    (@ymainFinishMatchingChangesuccess F μ Dc Hs δ b j εv C k t r L gain x cut base N boxes T Pass
        PassFresh) →
    ∃ (Test : Set PairSample) (T :
      LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
        (pairRegion
          (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D
            (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō))
        (ENNReal.ofReal C ^ 8))
      (E : Set (PairSample × Fresh)),
      IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b ((2 : ℝ)⁻¹ ^ j)
        η pstar (ENNReal.ofReal C ^ 8) (∑ i : Fin 4, gain i) r o ō Test T E

/-- The proof of `ymain_assemble_row_tests`, stated with names for its long hypotheses and its
conclusion. -/
private theorem ymain_assemble_row_tests_core :
    YmainAssembleRowTestsConclusion := by
  unfold YmainAssembleRowTestsConclusion
  intro F probabilityF P probabilityP hP μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ C₁ kb hbnd D₀bar
    D₀ Dbar B Dc D hDcD hDc Hbar Hs kw hwidth ka happ ξ δ₁ ks hsep δ bbar b ξ' hbar j₀ j η hη h
    hhsmall εv ηc C kc kf hframe Cn pstar k t ht r hr hkw' hka' hkb' hks' hkf' hk₂ hkpos L d hL s
    hs hrs hrs' hW hQ gain hgainLow hgainHigh x hx pr hpr hm hm' hgrp hheight hspacing hprice
    hzero o ho ō hō ref problem site a o₀ swap hole region cut layers base band channel N boxes T
    hN hbox hdec hread Pass PassFresh hpassM hpassProb hpassLocal hsuccess
  let _ : IsProbabilityMeasure (pairLaw F) := by
    unfold pairLaw
    infer_instance
  -- Each row uses the same gain and list for both samples, with separate fresh choices.
  let I := Fin 4 × Bool
  let ix : Fin 8 ≃ I :=
    (finCongr (show 8 = Fintype.card I by simp [I, Fintype.card_prod])).trans (Fintype.equivFin
    I).symm
  let env (i : Fin 4) (g : Bool) := yMainEnvironments swap a (yMainInner i) g
  have henv (i : Fin 4) (g : Bool) (κ : Fin 2) :
      MeasurePreserving (fun z => env i g z κ) (pairLaw F) P :=
    yMain_environments_marginal F P hP swap a (yMainInner i) g κ
  have henvM (i : Fin 4) (g : Bool) : Measurable (env i g) :=
    Measurable.of_eval fun κ => (henv i g κ).measurable
  have hside (i : Fin 4) {p : Edge 1} (hp : p ∈ channel i) :
      (WeightKind.primary, p) ∈ swap ↔ yMainInner i = true := by
    have hW' : 1 ≤ scaleW μ (2 * s * L) t := hrs' ▸ hW
    simp only [channel, swap, cut, layers, base, o₀, hrs'] at hp ⊢
    exact yMain_channel_mem_swap hL s d o μ t Dc D i hW' hDcD hp
  have henvEq (i : Fin 4) (g : Bool) (z : PairSample) (κ κ' : Fin 2)
      (p : Edge 1) (hp : p ∈ channel i) : env i g z κ p = env i g z κ' p :=
    (yMain_environments_agree a (yMainInner i) g z κ (hside i hp)).trans
      (yMain_environments_agree a (yMainInner i) g z κ' (hside i hp)).symm
  let pass (i : Fin 4) (g : Bool) := env i g ⁻¹' Pass i
  have hpass (i : Fin 4) (g : Bool) : (pairLaw F) (pass i g)ᶜ ≤ ENNReal.ofReal ηc := by
    let Pm := (pairLaw F).map (env i g)
    have hPm : IsProbabilityMeasure Pm := by
      dsimp only [Pm]
      infer_instance
    have hmarg (κ : Fin 2) : Pm.map (fun ω => ω κ) = P := by
      dsimp only [Pm]
      rw [Measure.map_map (measurable_pi_apply κ) (henvM i g)]
      exact (henv i g κ).map_eq
    rw [show (pass i g)ᶜ = env i g ⁻¹' (Pass i)ᶜ from rfl,
      ← Measure.map_apply (henvM i g) (hpassM i).compl]
    exact hpassProb i Pm hPm hmarg
  have hNpos (i : Fin 4) : NeZero (N i) := by
    have hlt : ENNReal.ofReal ηc < 1 :=
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt (by norm_num)
    have hp : (pairLaw F) (pass i false) ≠ 0 := by
      intro hz
      have hm := measure_add_measure_compl (μ := pairLaw F) (henvM i false (hpassM i))
      rw [hz, zero_add, measure_univ] at hm
      exact (not_lt_of_ge (hm ▸ hpass i false)) hlt
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hp
    obtain ⟨hf, hentry⟩ := hsuccess i (env i false z) hz (henvEq i false z)
    obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero
      (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le hf))
    have hdata : IsChannelData Dc δ (rowLength i) (fun (_ : Fin 1) (_ : ℝ) => 0) (fun _ => 0) := by
      have hd : 0 ≤ Dc := (by norm_num : (0 : ℝ) ≤ 2).trans hDc
      refine ⟨by decide, by decide, fun _ _ _ => by simpa only [abs_zero] using hd,
        fun _ => LipschitzWith.const 0 |>.weaken zero_le |>.lipschitzOnWith, ?_,
        fun _ => by simpa only [abs_zero] using hd⟩
      intro l l' hll
      exact (not_lt_of_ge (le_of_eq (Subsingleton.elim l' l)) hll).elim
    obtain ⟨entry, _⟩ := hentry v hv 1 _ _ hdata
    exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt entry.isLt)⟩
  let _ : ∀ i : Fin 8, NeZero (N (ix i).1) := fun i => hNpos (ix i).1
  let embed (g : Bool) (p : Edge 1) := yMainAligned a g (WeightKind.primary, p)
  let support (i : Fin 4) (g : Bool) := embed g '' channel i
  have hsupports : Pairwise fun i j : Fin 8 => Disjoint
      (support (ix i).1 (ix i).2) (support (ix j).1 (ix j).2) := by
    have hd := yMain_channel_supports_disjoint hL s d o a μ t Dc
    intro i j hij
    change Disjoint (embed (ix i).2 '' channel (ix i).1) (embed (ix j).2 '' channel (ix j).1)
    simp only [channel, cut, layers, base, hrs']
    exact hd (fun h => hij (ix.injective h))
  have hsub : (⋃ i : Fin 8, support (ix i).1 (ix i).2) ⊆ region := by
    intro c hc
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hc
    have hW' : 1 ≤ scaleW μ (2 * s * L) t := hrs' ▸ hW
    simp only [channel, cut, layers, base, hrs'] at hp
    simp only [embed, region, o₀, hrs']
    exact yMain_aligned_channel_change hL s d o a μ t Dc D (ix i).1 (ix i).2 hW' hDcD hp
  have hembed (g : Bool) (p : Edge 1) :
      (g, (WeightKind.primary, edgeShift (if g then a else 0) p)) = embed g p := by
    cases g
    · congr 2
      apply Subtype.ext
      change Sym2.map (· + (0 : Vertex 1)) p.val = p.val
      simp only [add_zero, Sym2.map_id', id_eq]
    · rfl
  have hlift (i : Fin 4) (g : Bool) (entry : Fin (N i)) :
      ∃ V : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (support i g) (ENNReal.ofReal C),
        V.IsDecreasing ∧ V.ReadsOutside (support i g)ᶜ ∧
        (∀ q c, c ∉ embed g '' edgesWithin L (boxes i entry) → V.toFun q c = q.1 c) ∧
        ∀ (q : PairSample × Fresh) (p : Edge 1),
          V.toFun q (embed g p) = (T i entry).toFun (fun y => q.1 (embed g y), q.2) p := by
    have he : (fun p : Edge 1 => (g, (WeightKind.primary, edgeShift (if g then a else 0) p))) =
        embed g := funext (hembed g)
    unfold support
    rw [← he]
    exact yMain_lift_row_change F g (if g then a else 0) (hbox i entry) (T i entry)
      (hdec i entry) (hread i entry)
  choose lifted hliftDec hliftRead hliftFixed hliftAct using hlift
  let Test := ⋂ i : Fin 8, pass (ix i).1 (ix i).2
  have hTestM : MeasurableSet Test :=
    MeasurableSet.iInter fun i => henvM (ix i).1 (ix i).2 (hpassM (ix i).1)
  have hTestProb : ENNReal.ofReal (1 - η) ≤ pairLaw F Test := by
    rw [ENNReal.ofReal_sub 1 hη.le, ENNReal.ofReal_one]
    apply yMain_test_inter_measure (pairLaw F) 8 _ (fun i => henvM _ _ (hpassM (ix i).1))
    have hle (i : Fin 8) := (hpass (ix i).1 (ix i).2).trans
      (ENNReal.ofReal_le_ofReal (min_le_left (η / 8) (1 / 2)))
    calc
      _ ≤ ∑ _ : Fin 8, ENNReal.ofReal (η / 8) := Finset.sum_le_sum fun i _ => hle i
      _ = ENNReal.ofReal η := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hTestLocal : IsDeterminedOutside
      (pairRegion {c | (1 : ℝ) / 2 * r ≤ |(edgeMidpoint c.2).1 - ((o₀.1 : ℤ) : ℝ)| ∧
        |(edgeMidpoint c.2).1 - ((o₀.1 : ℤ) : ℝ)| ≤ 2 * r} a)ᶜ Test := by
    intro z z' he
    simp only [Test, mem_iInter]
    apply forall_congr'
    intro i
    apply hpassLocal (ix i).1
    intro κ p hp
    apply yMain_environments_congr
    intro g
    apply he
    apply not_not_intro
    simp only [cut, hrs'] at hp
    simp only [o₀, hrs']
    exact yMain_aligned_row_annulus hL s d o a (ix i).1 g hp
  -- A countable union over the shared walk witnesses gives a measurable success event.
  exact @ymain_compose_channel_changes F inferInstance P μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ C₁
    kb hbnd D₀bar Dbar hDcD Hbar kw hwidth ka happ ξ δ₁ ks hsep bbar ξ' hbar j₀ j η hhsmall C kc
    kf hframe k t ht r hr hkw' hka' hkb' hks' hkf' hk₂ hkpos hL s hs hrs hrs' hW hQ gain hgainLow
    hgainHigh x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō N boxes T hN hbox
    hread Pass PassFresh hsuccess henv hside henvEq hNpos hsupports hsub lifted hliftDec hliftRead
    hliftFixed hliftAct hTestM hTestProb hTestLocal

private theorem ymain_assemble_row_tests :
    ∀ (F : Measure ℝ≥0) [_probabilityF : IsProbabilityMeasure F] (P : Measure (Config 1))
      [_probabilityP : IsProbabilityMeasure P],
    (IsIIDWeights P F) →
    ∀ (μ : PtNorm 1) (c₁ : ℝ) (uStar : ℝ) (ε : ℝ) (Cε : ℝ) (lam : ℝ) (h₀ : ℝ) (B₀ : ℝ) (Cpl : ℝ)
      (Bpl : ℝ) (Z : ℝ) (D₁ : ℝ) (C₁ : ℝ) (kb : ℕ),
    (@ymainFinishMatchingChangebnd μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ C₁ kb) →
    ∀ (D₀bar : ℝ),
    let D₀ : ℝ := max D₁ D₀bar;
    ∀ (Dbar : ℝ),
    let B : ℝ := max 1 C₁;
    let Dc : ℝ := 4 * B + 1;
    let D : ℝ := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)));
    (Dc + 3 ≤ D) →
    (2 ≤ Dc) →
    ∀ (Hbar : ℝ),
    let Hs : ℝ := max Hbar (Dc + 1);
    ∀ (kw : ℕ),
    (∀ (k : ℕ),
        kw ≤ k → ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), (↑k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t) →
    ∀ (ka : ℕ),
    (∀ (k : ℕ),
        ka ≤ k →
          ∀ (t : ℝ),
            |t| ≤ 1 →
              ∀ (pr : LayerProblem) (o : Site)
                (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample),
                SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
                  ∃ (π : Cls → FullWalk (k ^ 19) pr.m),
                    IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleR μ (↑(k ^ 19) : ℝ) t)
                      (Cpl * Real.log ((↑k : ℝ) ^ 20) ^ Bpl * scaleW μ (↑(k ^ 19) : ℝ) t) ω
                      π) →
    ∀ (ξ : ℝ) (δ₁ : ℝ) (ks : ℕ),
    (@ymainFinishMatchingChangesep μ c₁ uStar ε Cε lam h₀ Cpl Bpl Z D₁ D₀ B ξ δ₁ ks) →
    let δ : ℝ := min δ₁ (1 / 2);
    ∀ (bbar : ℝ),
    let b : ℝ := min bbar (1 / 8);
    ∀ (ξ' : ℝ) (hbar : ℝ),
    (ℕ) →
    ∀ (j : ℕ) (η : ℝ),
    (0 < η) →
    let h : ℝ := (2 : ℝ)⁻¹ ^ j;
    ((2 : ℝ)⁻¹ ^ j < 1 / 16) →
    let εv : ℝ := min hbar (δ / 40);
    let ηc : ℝ := min (η / 8) (1 / 2);
    ∀ (C : ℝ),
    (ℕ) →
    ∀ (kf : ℕ),
    (@ymainFinishMatchingChangeframe μ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁ D₀ B D Hs ξ b ξ' h εv C
      kf) →
    let Cn : ℝ := max 1 C;
    let pstar : ℝ := (1 / 2 / Cn) ^ 8;
    ∀ (k : ℕ) (t : ℝ),
    (|t| ≤ 1) →
    ∀ (r : ℕ),
    (r ∈ markRadii h₀ k) →
    (kw ≤ k) →
    (ka ≤ k) →
    (kb ≤ k) →
    (ks ≤ k) →
    (kf ≤ k) →
    (2 ≤ k) →
    (0 < k) →
    let L : ℕ := k ^ 19;
    let d : ℕ := respShift μ k t;
    (0 < L) →
    ∀ (s : ℕ),
    (0 < s) →
    (r = 2 * s * k ^ 19) →
    ((↑r : ℝ) = 2 * (↑s : ℝ) * (↑L : ℝ)) →
    (1 ≤ scaleW μ (↑r : ℝ) t) →
    (0 < scaleR μ (↑r : ℝ) t) →
    ∀ (gain : Fin 4 → ℝ),
    (∀ (i : Fin 4), 10 * Hs ≤ gain i) →
    (∀ (i : Fin 4), gain i ≤ C) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (o : Site),
    (o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) →
    ∀ (ō : Site),
    (ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)) →
    let ref : LayerProblem := refProblem μ t (h₀ / 100) k;
    let _problem : Bool → LayerProblem := fun (g : Bool) ↦ pairProblem pr ref g;
    let _site : Bool → Site := fun (g : Bool) ↦ pairSite o ō g;
    let a : Vertex 1 := siteShift L d o ō;
    let o₀ : Vertex 1 := siteVertex L d o;
    let _swap : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) 1 D o₀;
    let _hole : Set RCoord := scaledBox t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) h D o₀;
    let _region : Set (Bool × RCoord) := pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t)
      D o₀) a;
    let cut : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowCut L (↑r : ℝ) o i;
    let layers : Fin 4 → ℕ := fun (i : Fin 4) ↦ rowLayers L (↑r : ℝ) i;
    let base : Fin 4 → ℤ := fun (i : Fin 4) ↦ rowBase t L d (↑r : ℝ) o i;
    let _band : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ layerBand L (cut i) (cut i + (↑(layers i)
      : ℤ));
    let _channel : Fin 4 → Set (Edge 1) := fun (i : Fin 4) ↦ channelRegion μ t (↑r : ℝ) L (cut i)
      (layers i) (base i) Dc;
    ∀ (N : Fin 4 → ℕ) (boxes : (i : Fin 4) → Fin (N i) → Set (Vertex 1)),
    ∀ (T : (i : Fin 4) →
        (j : Fin (N i)) →
          LocalChange (fun (_ : Edge 1) ↦ F) (edgesWithin (k ^ 19) (boxes i j))
            (ENNReal.ofReal C)),
    (∀ (i : Fin 4), (↑(N i) : ℝ) ≤ C) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        edgesWithin (k ^ 19) (boxes i j) ⊆
          channelRegion μ t (↑r : ℝ) (k ^ 19) (cut i) (rowLayers L (↑r : ℝ) i) (base i) Dc) →
    (∀ (i : Fin 4) (j : Fin (N i)), (T i j).IsDecreasing) →
    (∀ (i : Fin 4) (j : Fin (N i)),
        (T i j).ReadsOutside (edgesWithin (k ^ 19) (boxes i j))ᶜ) →
    ∀ (Pass : Fin 4 → Set (Fin 2 → Config 1)) (PassFresh : Fin 4 → Set ((Fin 2 → Config 1) ×
      Fresh)),
    (∀ (i : Fin 4), MeasurableSet (Pass i)) →
    (∀ (i : Fin 4) (Pm : Measure (Fin 2 → Config 1)),
        IsProbabilityMeasure Pm →
          (∀ (κ : Fin 2), Measure.map (fun (ω : Fin 2 → Config 1) ↦ ω κ) Pm = P) →
            (Pm : Set (Fin 2 → Config 1) → ℝ≥0∞) (Pass i)ᶜ ≤ ENNReal.ofReal ηc) →
    (∀ (i : Fin 4) (ω ω' : Fin 2 → Config 1),
        (∀ (κ : Fin 2),
            ∀ e ∈ layerBand (k ^ 19) (cut i) (cut i + (↑(rowLayers L (↑r : ℝ) i) : ℤ)),
              ω κ e = ω' κ e) →
          (ω ∈ Pass i ↔ ω' ∈ Pass i)) →
    (@ymainFinishMatchingChangesuccess F μ Dc Hs δ b j εv C k t r L gain x cut base N boxes T Pass
        PassFresh) →
    ∃ (Test : Set PairSample) (T :
      LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
        (pairRegion
          (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D
            (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō))
        (ENNReal.ofReal C ^ 8))
      (E : Set (PairSample × Fresh)),
      IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b ((2 : ℝ)⁻¹ ^ j)
        η pstar (ENNReal.ofReal C ^ 8) (∑ i : Fin 4, gain i) r o ō Test T E :=
  ymain_assemble_row_tests_core

/-- The matching change of y:main, conditional on the channel construction and the deterministic
splice. The gains are fixed before the problem data and both sites. -/
theorem matchChange_exists_of_useful_of_inputs (h_channel_main : ∀ (F : Measure ℝ≥0)
 [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
 (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀)
 (_hh₀' : h₀ < 1 / 10000) (m : ℕ) (D δ₀ H ε η₀ : ℝ) (_hD : 2 ≤ D) (_hδ₀ : 0 < δ₀) (_hδ₀' : δ₀ < 1)
 (_hH : D + 1 ≤ H) (_hε : 0 < ε) (_hε' : ε < δ₀ / 20) (_hη₀ : 0 < η₀), ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
 ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ ℓ :
 ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) → ∃ S : ℝ, 10 * H ≤ S ∧ S ≤ C ∧ ∀ (i₀ y₀ : ℤ), ∃ (N : ℕ)
 (V : Fin N → Set (Vertex 1)) (T : ∀ j : Fin N, LocalChange (fun _ : Edge 1 => F)
 (edgesWithin (k ^ 19) (V j)) (ENNReal.ofReal C)), (N : ℝ) ≤ C ∧
 (∀ j, edgesWithin (k ^ 19) (V j) ⊆ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D) ∧
 (∀ j, (T j).IsDecreasing) ∧ (∀ j, (T j).ReadsOutside (edgesWithin (k ^ 19) (V j))ᶜ) ∧ ∃
 (Pass : Set (Fin m → Config 1)) (E : Set ((Fin m → Config 1) × Fresh)), MeasurableSet Pass ∧
 MeasurableSet E ∧ (∀ Pm : Measure (Fin m → Config 1), IsProbabilityMeasure Pm →
 (∀ κ, Pm.map (fun ω => ω κ) = P) → Pm Passᶜ ≤ ENNReal.ofReal η₀) ∧ (∀ ω ω' : Fin m → Config 1,
 (∀ κ, ∀ e ∈ layerBand (k ^ 19) i₀ (i₀ + ℓ), ω κ e = ω' κ e) → (ω ∈ Pass ↔ ω' ∈ Pass)) ∧ (∀ ω ω' :
 Fin m → Config 1, ∀ u : Fresh, (∀ κ, ∀ e ∈ layerBand (k ^ 19) i₀ (i₀ + ℓ), ω κ e = ω' κ e) →
 ((ω, u) ∈ E ↔ (ω', u) ∈ E)) ∧ ∀ ω ∈ Pass,
 (∀ κ κ', ∀ e ∈ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D, ω κ e = ω κ' e) → 1 / 2 ≤ freshLaw
 {u | (ω, u) ∈ E} ∧ ∀ u, (ω, u) ∈ E → ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData
 D δ₀ α f b → ∃ j : Fin N, ∀ κ, ChannelPrescribes μ t r α S H ε (k ^ 19) i₀ ℓ y₀ f b (V j)
 ((T j).toFun (ω κ, u))) (h_matchConclusionAt_of_frame : ∀ (F : Measure ℝ≥0)
 [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
 (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∀ c₁ uStar : ℝ, 0 < c₁ → 0 <
 uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ :
 ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 <
 B₀ → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl → ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∃ D₀bar : ℝ, ∀ D₀ :
 ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ, ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar
 ≤ Hs → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 → ∀
 ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 →
 (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t :
 ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t
 x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
 (∀ J, (pr.grp J).Nonempty) →
 (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀
 y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤
 (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0)
 → ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19)
 (respShift μ k t) (respLayers (h₀ / 100) k), ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
 (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
 (z z' ζ : PairSample) (e f : Bool), (∀ i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁
 uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f → MatchConclusionAt μ t
 k h₀ B₀ pr D h b (∑ i, S i) r o ō z (completion
 (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
 (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ) e f) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
 (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
 (μ : PtNorm 1) (hμ : IsTimeConstant P μ) : ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃
 ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0
 < lam → lam ≤ lam₀ → ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 < B₀ → ∀ Cpl Bpl : ℝ, 0 <
 Cpl → 0 < Bpl → ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∃ D₀ D : ℝ, D₁ ≤ D₀ ∧ D₀ + 2 ≤ D ∧ 2 * D₁ + 2
 < D ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧ ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ j₀ : ℕ,
 4 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ η : ℝ, 0 < η → ∃ (pstar : ℝ) (CT : ℝ≥0∞) (k₀ : ℕ), 0 < pstar ∧ CT ≠
 ⊤ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∃ Sstar : ℝ, ∀ x : ℝ, |x| ≤ 1 → ∀
 pr : LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
 respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) →
 (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀
 y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤
 (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0)
 → ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19)
 (respShift μ k t) (respLayers (h₀ / 100) k), ∃ (Test : Set PairSample) (T : LocalChange
 (fun c : Bool × RCoord => coordLaw F c.2.1) (pairRegion
 (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
 (siteShift (k ^ 19) (respShift μ k t) o ō)) CT) (E : Set (PairSample × Fresh)), IsMatchChange F μ
 t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b ((2 : ℝ)⁻¹ ^ j) η pstar CT Sstar r o ō
 Test T E := by
  classical
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨εb, hεb, hbnd⟩ := witness_bounds_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  obtain ⟨εs, hεs, hsep⟩ := witness_sep_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  obtain ⟨εf, hεf, hframe⟩ :=
    h_matchConclusionAt_of_frame F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨min εb (min εs εf), lt_min hεb (lt_min hεs hεf), ?_⟩
  intro ε hε hε0 Cε hCε
  obtain ⟨lamB, hlamB, hbnd⟩ := hbnd ε hε (hε0.trans_le (min_le_left _ _)) Cε hCε
  obtain ⟨lamS, hlamS, hsep⟩ := hsep ε hε
    (hε0.trans_le ((min_le_right _ _).trans (min_le_left _ _))) Cε hCε
  obtain ⟨lamF, hlamF, hframe⟩ := hframe ε hε
    (hε0.trans_le ((min_le_right _ _).trans (min_le_right _ _))) Cε hCε
  refine ⟨min lamB (min lamS lamF), lt_min hlamB (lt_min hlamS hlamF), ?_⟩
  intro lam hlam hlam₀ h₀ hh₀ hh₀' B₀ hB₀ Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨C₁, _, hbnd⟩ := hbnd lam hlam (hlam₀.trans (min_le_left _ _)) h₀ hh₀ hh₀' Z hZ D₁ hD₁
  obtain ⟨kb, hbnd⟩ := hbnd Cpl Bpl hCpl hBpl
  have hsep := hsep lam hlam (hlam₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨D₀bar, hframe⟩ := hframe lam hlam
    (hlam₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    h₀ hh₀ hh₀' B₀ hB₀ Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  -- Choose the spatial and gain envelopes before the separation tolerance.
  let D₀ := max D₁ D₀bar
  have hD₀ : D₁ ≤ D₀ := le_max_left _ _
  obtain ⟨Dbar, hframe⟩ := hframe D₀ (le_max_right _ _) hD₀
  let B := max 1 C₁
  let Dc := 4 * B + 1
  let D := max Dbar (max (Dc + 7) (max (2 * D₁ + 3) (D₀ + 2)))
  have hD₁' : 2 * D₁ + 2 < D := (by linarith : 2 * D₁ + 2 < 2 * D₁ + 3).trans_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD₀' : D₀ + 2 ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDcD : Dc + 3 ≤ D := (by linarith : Dc + 3 ≤ Dc + 7).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hDc : 2 ≤ Dc := by dsimp [Dc]; linarith only [le_max_left 1 C₁]
  obtain ⟨Hbar, hframe⟩ := hframe D (le_max_left _ _) hD₀'
  let Hs := max Hbar (Dc + 1)
  have hframe := hframe Hs (le_max_left _ _)
  obtain ⟨kw, hkw, hwidth⟩ := yMain_eventually_width F hU P hP μ hμ
  obtain ⟨ka, happ⟩ := exists_isApproachWitness_of_useful F hU P hP μ hμ h₀ hh₀ hh₀'
  refine ⟨D₀, D, hD₀, hD₀', hD₁', ?_⟩
  intro ξ hξ hξ'
  obtain ⟨δ₁, hδ₁, ks, hsep⟩ := hsep D₀ ξ hD₀ hξ hξ'
  let δ := min δ₁ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
  have hδ' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨bbar, hbbar, hframe⟩ := hframe ξ hξ hξ'
  let b := min bbar (1 / 8)
  have hb : 0 < b := lt_min hbbar (by norm_num)
  have hb' : b < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hframe := hframe b hb (min_le_left _ _) hb'
  refine ⟨b, hb, hb', ?_⟩
  intro ξ' hξ'pos hξ'le
  obtain ⟨hbar, hhbar, hframe⟩ := hframe ξ' hξ'pos hξ'le
  obtain ⟨j₀, hj₀, hjdyad⟩ := yMain_eventually_dyadic hhbar
  refine ⟨j₀, hj₀, ?_⟩
  intro j hj η hη
  let h := (2 : ℝ)⁻¹ ^ j
  obtain ⟨hh, hh', hhsmall⟩ := hjdyad j hj
  let εv := min hbar (δ / 40)
  have hεv : 0 < εv := lt_min hhbar (by positivity)
  have hεvsmall : εv < δ / 20 := (min_le_right _ _).trans_lt (by linarith only [hδ])
  let ηc := min (η / 8) (1 / 2)
  have hηc : 0 < ηc := lt_min (by positivity) (by norm_num)
  obtain ⟨C, hC, kc, hchannel⟩ :=
    h_channel_main F hU P hP μ hμ h₀ hh₀ hh₀' 2 Dc δ Hs εv ηc hDc hδ hδ'
      (le_max_right _ _) hεv hεvsmall hηc
  obtain ⟨kf, hframe⟩ := hframe h εv hh hh' hhsmall ⟨j, rfl⟩ hεv (min_le_left _ _) C
  let k₀ := max kw (max ka (max kb (max ks (max kc kf))))
  let Cn := max 1 C
  let pstar := ((1 / 2 : ℝ) / Cn) ^ 8
  refine ⟨pstar, (ENNReal.ofReal C) ^ 8, k₀, by positivity, by simp, ?_⟩
  intro k hk t ht r hr
  have hkw' : kw ≤ k := by dsimp [k₀] at hk; omega
  have hka' : ka ≤ k := by dsimp [k₀] at hk; omega
  have hkb' : kb ≤ k := by dsimp [k₀] at hk; omega
  have hks' : ks ≤ k := by dsimp [k₀] at hk; omega
  have hkc' : kc ≤ k := by dsimp [k₀] at hk; omega
  have hkf' : kf ≤ k := by dsimp [k₀] at hk; omega
  have hk₂ : 2 ≤ k := hkw.trans hkw'
  have hkpos : 0 < k := by omega
  let L := k ^ 19
  let d := respShift μ k t
  have hL : 0 < L := pow_pos hkpos _
  obtain ⟨s, hs, hrs⟩ := yMain_dyadic_radius hh₀' hk₂ hr
  have hrs' : (r : ℝ) = 2 * (s : ℝ) * L := by
    change (r : ℝ) = 2 * (s : ℝ) * (k ^ 19 : ℕ)
    exact_mod_cast hrs
  have hrL : (L : ℝ) ≤ r := by
    rw [hrs']
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith only [hs', show 0 ≤ (L : ℝ) by positivity, mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤
    (L : ℝ) by positivity)]
  have hW : 1 ≤ scaleW μ r t := hwidth k hkw' t ht r (by simpa only [L, Nat.cast_pow] using hrL)
  have hQ : 0 < scaleR μ r t := (FPPLattice.Provider.scaleR_spec μ (by rw [hrs']; positivity) t).1
  have hlength (i : Fin 4) : (rowLayers L r i : ℝ) * L = rowLength i * r := by
    rw [hrs']
    exact yMain_row_length hL s i
  have hα (i : Fin 4) : rowLength i = 1 ∨ rowLength i = 1 / 2 := by
    fin_cases i <;> norm_num [rowLength]
  choose gain hgainLow hgainHigh hlists using
    fun i : Fin 4 => hchannel k hkc' t ht r hr (rowLength i) (hα i) (rowLayers L r i) (hlength i)
  refine ⟨∑ i, gain i, ?_⟩
  intro x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō
  let ref := refProblem μ t (h₀ / 100) k
  let problem (g : Bool) := pairProblem pr ref g
  let site (g : Bool) := pairSite o ō g
  let a := siteShift L d o ō
  let o₀ := siteVertex L d o
  let swap := scaledBox t r (scaleW μ r t) 1 D o₀
  let hole := scaledBox t r (scaleW μ r t) h D o₀
  let region := pairRegion (changeRegion t r (scaleW μ r t) D o₀) a
  let cut (i : Fin 4) := rowCut L r o i
  let layers (i : Fin 4) := rowLayers L r i
  let base (i : Fin 4) := rowBase t L d r o i
  let band (i : Fin 4) := layerBand L (cut i) (cut i + layers i)
  let channel (i : Fin 4) := channelRegion μ t r L (cut i) (layers i) (base i) Dc
  choose N boxes T hN hbox hdec hread Pass PassFresh hpassM hfreshM hpassProb hpassLocal
    hfreshLocal hsuccess using fun i : Fin 4 => hlists i (cut i) (base i)
  exact @ymain_assemble_row_tests F inferInstance P inferInstance hP μ c₁ uStar ε Cε lam h₀ B₀ Cpl
    Bpl Z D₁ C₁ kb hbnd D₀bar Dbar hDcD hDc Hbar kw hwidth ka happ ξ δ₁ ks hsep bbar ξ' hbar j₀ j
    η hη hhsmall C kc kf hframe k t ht r hr hkw' hka' hkb' hks' hkf' hk₂ hkpos hL s hs hrs hrs' hW
    hQ gain hgainLow hgainHigh x hx pr hpr hm hm' hgrp hheight hspacing hprice hzero o ho ō hō N
    boxes T hN hbox hdec hread Pass PassFresh hpassM hpassProb hpassLocal hsuccess

end FPPCurvature
