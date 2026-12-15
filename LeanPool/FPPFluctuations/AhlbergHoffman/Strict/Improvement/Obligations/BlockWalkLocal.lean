/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkLocalAux

/-!
# Locality of the block walks

Source: Part V, Section 9.5 ("For locality read the two neighborhood sums near each end, the primary
crossings and the alternative path record for each
possible cut pair in the block. Every old link, prepared wall occurrence and gauge is evaluated by
its original fixed-radius rule. The excursions span at most
`b + a₁` old crossings and stay within `O_b(s)` of the nominal line. Only a fixed number of
neighboring blocks can contain a specified nominal point. Hence one
radius `L_b` about that point covers all inputs read, including the locations of the private
replacement weights. ... Each query still has the original finite
input radius. The bounds `C_tr, L_b` are uniform before fixing `s, T, J` and the final directions")
and Part V, Section 9.2 (`L` large enough for the locality of the `Z_i`, `K_{h₀}`).
For `L ≥ L₀` there is `L_b` (indexed by `b`, uniform before `s`) such that for a phase `a σ`, `n`
large and divisible, every nominal window `[α, β']` and every block `m` whose
possible range `[m b, (m + 1) b + a₁]` meets it, the selected ends `t_m, t_{m+1}` and the block walk
`blockWalk π L φ m` are unchanged when every input located
outside the tube `{z | ∃ τ ∈ [α, β'], ‖frame(z/n - τ A)‖ ≤ L_b}` is replaced by an independent copy
(`mergeWorld I x y`, almost surely in both worlds: the
replacement leaves the walk, hence the clock, unchanged). The tube is exactly the tube of
`AdmissibleRoad.locality` at scale `D n` in the old units: for `L_b / D ≤ 10`
the inputs read by the output road on the window `[α/D, β'/D]` are within `10` (in the new scaled
units) of the window.
Proof (assembly): `blockWalk` is the primary chain if `∑_{i ∈ [t_m, t_{m+1})} Z_i ≤ U(t_m, t_{m+1})`
for the selected pair, the alternative of the selected pair otherwise, and the selected ends and
pair are determined by
the selection bits; take `L_b` the maximum of the constants of `primaryBlockWalk_local` (selection
bits, selected ends, the primary cost sum, the primary chain) and `offerBlockWalk_local` (for each
of the four cut pairs the alternative
cost and path); a larger tube only enlarges the set of unchanged inputs, so both apply with the
common radius; then the comparison and the chosen walk are unchanged.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The block walks, with their selected ends, read only the inputs in a tube of radius `L_b` about
the nominal window (Part V, Section 9.5).
-/
theorem blockWalk_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ L_b : ℝ, 0 ≤ L_b ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          ∀ (α β' : ℝ) (m : ℤ), α ≤ β' → α ≤ (((m + 1) * blockLength L + blockShift L : ℤ) : ℝ) →
            ((m * blockLength L : ℤ) : ℝ) ≤ β' →
            ∀ I : Set Plane,
              I = {z : Plane | ∃ τ ∈ Icc α β', ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤
                L_b} →
              letI := worldMeasurableSpace π.U BlockLabel
              ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
                selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld I x y) =
                    selectedEnd π L ((a : ℝ) * rowSpacing g) m x ∧
                  selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (mergeWorld I x y) =
                    selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x ∧
                  blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld I x y) =
                    blockWalk π L ((a : ℝ) * rowSpacing g) m x := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hP⟩ := primaryBlockWalk_local P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hO⟩ := offerBlockWalk_local P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max L₁ L₂, hL₁.trans (le_max_left _ _), fun L hL => ?_⟩
  obtain ⟨Lb₁, hLb₁, hP'⟩ := hP L ((le_max_left _ _).trans hL)
  obtain ⟨Lb₂, hLb₂, hO'⟩ := hO L ((le_max_right _ _).trans hL)
  refine ⟨max Lb₁ Lb₂, hLb₁.trans (le_max_left _ _), ?_⟩
  intro q_s hq1 hq2 g hg hnear
  obtain ⟨N₁, q₁, hN₁⟩ := hP' q_s hq1 hq2 g hg (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, q₂, hN₂⟩ := hO' q_s hq1 hq2 g hg (hnear.mono (min_le_right _ _))
  refine ⟨max N₁ N₂, q₁ * q₂, ?_⟩
  intro n hn hqn π a ha α β' m hαβ hα hβ I hI
  have hqn' : (q₁ : ℕ) * (q₂ : ℕ) ∣ (n : ℕ) := by simpa using hqn
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : Set Plane,
      I₁ = {z : Plane | ∃ τ ∈ Icc α β', ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb₁} :=
        ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : Set Plane,
      I₂ = {z : Plane | ∃ τ ∈ Icc α β', ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb₂} :=
        ⟨_, rfl⟩
  have hsub₁ : I₁ ⊆ I := by
    rw [hI₁, hI]
    rintro z ⟨τ, hτ, hz⟩
    exact ⟨τ, hτ, hz.trans (le_max_left _ _)⟩
  have hsub₂ : I₂ ⊆ I := by
    rw [hI₂, hI]
    rintro z ⟨τ, hτ, hz⟩
    exact ⟨τ, hτ, hz.trans (le_max_right _ _)⟩
  have hPp := hN₁ n (le_trans (le_max_left _ _) hn) (dvd_of_mul_right_dvd hqn') π a ha α β' m hαβ
    hα hβ I₁ hI₁
  have hOo := hN₂ n (le_trans (le_max_right _ _) hn) (dvd_of_mul_left_dvd hqn') π a ha α β' m hαβ
    hα hβ I₂ hI₂
  let := worldMeasurableSpace π.U BlockLabel
  -- the primary data and the alternative data, as functions of the world
  let Fp : World π.U BlockLabel → ℕ × ℕ × ℤ × ℤ × ℝ × Option AnyWalk := fun z =>
    (selectedBit π L ((a : ℝ) * rowSpacing g) m z, selectedBit π L ((a : ℝ) * rowSpacing g) (m + 1)
      z,
      selectedEnd π L ((a : ℝ) * rowSpacing g) m z, selectedEnd π L ((a : ℝ) * rowSpacing g) (m +
        1) z,
      ∑ i ∈ Finset.Ico (selectedEnd π L ((a : ℝ) * rowSpacing g) m z)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) z), crossingCost π L ((a : ℝ) *
          rowSpacing g) i z,
      primaryBlockWalk π L ((a : ℝ) * rowSpacing g) m z)
  let Fo : World π.U BlockLabel → Fin 4 → ℝ × Option AnyWalk := fun z c =>
    (offerCost π L ((a : ℝ) * rowSpacing g) m c z, offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c
      z)
  have hFp : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      Fp (mergeWorld I₁ x y) = Fp x := by
    filter_upwards [hPp] with x hx
    filter_upwards [hx] with y hy
    obtain ⟨b₁, b₂, e₁, e₂, s, w⟩ := hy _ rfl
    simp only [Fp, Prod.mk.injEq]
    rw [e₁, e₂]
    exact ⟨b₁, b₂, rfl, rfl, s, w⟩
  have hFo : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      Fo (mergeWorld I₂ x y) = Fo x := by
    filter_upwards [hOo] with x hx
    filter_upwards [hx] with y hy
    funext c
    obtain ⟨h₁, h₂⟩ := hy _ rfl c
    simp only [Fo, Prod.mk.injEq]
    exact ⟨h₁, h₂⟩
  have hFp' := BlockWalkLocalAux.ae_ae_mergeWorld_mono P F hPF Fp hsub₁ hFp
  have hFo' := BlockWalkLocalAux.ae_ae_mergeWorld_mono P F hPF Fo hsub₂ hFo
  filter_upwards [hFp', hFo'] with x hx hx'
  filter_upwards [hx, hx'] with y hy hy'
  simp only [Fp, Prod.mk.injEq] at hy
  obtain ⟨b₁, b₂, e₁, e₂, s, w⟩ := hy
  rw [e₁, e₂] at s
  refine ⟨e₁, e₂, ?_⟩
  have hpair : selectedPair π L ((a : ℝ) * rowSpacing g) m (mergeWorld I x y) =
      selectedPair π L ((a : ℝ) * rowSpacing g) m x := by
    apply Fin.ext
    simp only [selectedPair, b₁, b₂]
  have hc := congrFun hy' (selectedPair π L ((a : ℝ) * rowSpacing g) m x)
  simp only [Fo, Prod.mk.injEq] at hc
  obtain ⟨hc₁, hc₂⟩ := hc
  unfold blockWalk
  rw [e₁, e₂, hpair, s, hc₁, hc₂, w]

end AhlbergHoffman.Strict.Improvement
