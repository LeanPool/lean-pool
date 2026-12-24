/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.GeometricScale
public import LeanPool.OrdinaryChowla.PrimeTwist.GeometryBudget
public import LeanPool.OrdinaryChowla.PrimeTwist.GraphTransfer

/-!
# A simultaneous horizontal obstruction on the retained vertices

The conclusion transfers directly from the iterated central graph.
No realization or choice of rational coefficients is required as input.
The degree, dimension and a common polynomial growth exponent are fixed.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {F : CentralLift.Geometry ι α} {V : Finset ι} {E G : Edges ι}
  {τ : ι → CentralLift.Coeff} {d Y : ℝ} {M : ℕ}
  {B : Bracket α} {W : α → ℝ} {b : ℕ} {D K h : ℝ}
  {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}

/-- Transport the conclusion of the graph iteration into the complete
terminal geometry theorem. -/
theorem transfer_terminal (g : CentralLift.Terminal F Y d E G V M τ)
    (hP : F.pos.P = dyadicPrimes F.pos.Q)
    (hs : Scale Y F.pos.Q (dyadicPrimes F.pos.Q).card)
    (hg : GeometricScale (Fintype.card α) F.pos.d b Y)
    (he : OriginalEdges F B K h v z E)
    (hv : ∀ i ∈ V, HorizontalControl W F.pos.d (sampleDegree F.pos.d b)
      K h Y (F.pos.X i) (v i))
    (hh : F.pos.Q ≤ h) (hh' : h ≤ Y) (hK : 1 ≤ K) (hk : K ≤ Y ^ b)
    (hB : B.Bounded D) (hD : D ≤ Y ^ b) (hW : ∀ t, |W t| ≤ Y ^ b)
    (h₁ : primeThreshold (sampleDegree F.pos.d b) F.pos.Q ≤ CentralLift.sideSize d ^ 2)
    (h₂ : testHeight (Fintype.card α) (sampleDegree F.pos.d b)
      (enlargedError F.pos.d (sampleDegree F.pos.d b) K) (CentralLift.sideSize d ^ 2) ≤ Y)
    (hρ : 0 < CentralLift.sideSize d ^ 2) :
    let N := F.pos.d
    let A := sampleDegree N b
    Terminal B W N (physicalPower N b) M (length Y (dyadicPrimes F.pos.Q).card)
      D (enlargedError N A K) ((2 * F.pos.Q) ^ N)
      (physicalError (Fintype.card α) N D K (Y ^ b) Y)
      h Y F.pos.Q (CentralLift.sideSize d ^ 2) F.pos.X v z τ G V := by
  have hp := g.labels
  have hl := g.walks
  rw [hP] at hp hl
  exact RawGraph.toTerminal (terminal_raw g he hv) hp hs hg hl g.large hh hh' hK hk hB hD hW
    hρ (terminal_mass g hP hs.npos) h₁ h₂

/-- The retained vertex set has positive density and admits a small horizontal form. -/
def geometryConclusion (r N b : ℕ) (D K h d Y : ℝ) (X : ι → ℝ)
    (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  let a := physicalPower N b
  let L := enlargedError N (sampleDegree N b) K
  let ρ := CentralLift.sideSize d ^ 2
  let M := formHeight r N a D L ρ
  ρ * Y ≤ V.card ∧ SmallForm N h X v V M (formSize r M (formMargin r N a D L ρ) L)

theorem eventually_geometry_from_lift (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (F : CentralLift.Geometry ι α)
      (B : Bracket α) (W : α → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (d D K h : ℝ) (E G : Edges ι) (V : Finset ι) (M : ℕ) (τ : ι → CentralLift.Coeff),
      Fintype.card α = r → F.pos.d = N → F.pos.P = dyadicPrimes F.pos.Q →
      Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
      0 < d → d ≤ 1 → F.pos.N ^ (-densityGap) ≤ 8 * d →
      F.pos.Q ≤ h → h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      B.Bounded D → D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      CentralLift.Terminal F Y d E G V M τ →
      OriginalEdges F B K h v z E →
      (∀ i ∈ V, HorizontalControl W N (sampleDegree N b) K h Y (F.pos.X i) (v i)) →
      geometryConclusion r N b D K h d Y F.pos.X v V := by
  filter_upwards [eventually_terminal_geometry hGRH (physicalPower N b),
    eventually_geometricScale r N b, eventually_scale hGRH,
    eventually_geometry_budget r N (sampleDegree N b),
    eventually_counts hGRH (eventually_side_budget (sampleDegree N b))]
    with Y ht hg hs htest hside
  intro α ι _ _ _ F B W v z d D K h E G V M τ hr hN hP hQ₁ hQ₂ hd hd' hn
    hh hh' hK hk hB hD hW g he hv
  subst r N
  have hs := hs F.pos.Q hQ₁ hQ₂
  unfold Clusters.Frame.N at hn
  rw [hP] at hn
  obtain ⟨h₁, hρ⟩ := hside F.pos.Q hQ₁ hQ₂ d hd hd' hn
  have hρ' : Y ^ (-(1 : ℝ) / 4) ≤ CentralLift.sideSize d ^ 2 :=
    (Real.rpow_le_rpow_of_nonpos hs.npos hs.size (by norm_num)).trans hρ
  have h₂ := htest K _ hK hk hρ'
  have hY := hs.ypos
  have hkb : K ≤ Y ^ b := by
    rw [← Real.rpow_natCast]
    exact hk.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.y16])
      ((smallLoss_le _).trans (by exact_mod_cast hb)))
  have h₀ : 0 < CentralLift.sideSize d ^ 2 := lt_of_lt_of_le (by positivity) hρ'
  have hw := transfer_terminal g hP hs hg he hv hh hh' hK hkb hB hD hW h₁ h₂ h₀
  exact ⟨hw.vertex_count, ht F.pos.Q hs.lower hs.upper B W F.pos.d M _ D _ _ _ h _ F.pos.X v z
    τ G V hw⟩

end Chowla.PrimeTwist.Spectrum
