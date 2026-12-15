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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxBlock
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxAe

/-!
# Locality of the alternative paths

Source: Part V, Section 9.5 ("read the two neighborhood sums near each end, the primary crossings
and the alternative path record for each possible cut pair in the block ... The unbounded end
windows in (9.6)
specify which weights to supply when a local rule queries them. Each query still has the original
finite input radius"), Part V, Section 9.3. Part of `blockWalk_local`: the ALTERNATIVE half. For `L
≥ L₀` there is `L_b`
(indexed by `b`, uniform before `s`) such that, for a phase `a σ`, `n` large and divisible, every
window `[α, β']` meeting the range `[m b, (m+1) b + a₁]` and `I` the tube of radius `L_b` about it,
almost surely in `x` and `y`,
with `x' = mergeWorld I x y`, for each of the four cut pairs `c`: the alternative cost `offerCost π
L φ m c` and the alternative path `offerBlockWalk π L φ m c` are the same in `x'` as in `x`.
Proof: the alternative reads (i) the primary records at the two ends (the nodes `c_t, c_{u'}` and
the wall gauges, within `L` of the end), (ii) the portions of `G` near the ends, whose agreement
with the primary walk
up to the index shift is `longRoad_offer_agree` ( the rebasing `longShift` is a difference of cut
coordinates near the end, local), (iii) the walls, links and minimizing crossings of the columns `l
≤ j < k` in the retained strip
`|y - f_t(ξ₁)| ≤ s` and their fresh private arrays (all within `L_b` of the nominal segment `[t, u']
A` by the rows (9.5)), (iv) the retained end windows. The rows lie within `(3/4)(b + a₁) s + O(s)`
of the nominal line, so
the tube radius `L_b` is `b`-dependent.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5). Uses:
`offerCost_local` (`offerCost` locality in its end windows and its own labels),
`longRoad_offer_agree`, `crossingMinimizer_spec`, `copyWindow_local` (copy records),
`windowQuantities_local` (gauge locality), `link_locality` (link locality, radius uniform in `s`),
`markedGauge_independent_of_length` and `markedGauge_translate`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The alternative costs and paths of the four cut pairs read only the inputs in a tube of radius
`L_b` about the window (Part V, Sections 9.3 and 9.5).
-/
theorem offerBlockWalk_local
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
                ∀ x' : World π.U BlockLabel, x' = mergeWorld I x y →
                  ∀ c : Fin 4, offerCost π L ((a : ℝ) * rowSpacing g) m c x' = offerCost π L ((a :
                    ℝ) * rowSpacing g) m c x ∧
                    offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c x' = offerBlockWalk π L ((a :
                      ℝ) * rowSpacing g) m c x := by
  refine ⟨1, one_pos, 41, by norm_num, fun L hL => ⟨64 * (L : ℝ) + 130, by positivity, ?_⟩⟩
  intro q_s hq1 _ g hg _
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq1
  obtain ⟨q₂, hq₂⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  obtain ⟨N₀, hN₀⟩ := PrimaryBlockWalkLocalAux.exists_scale_bound g
  have hs0 : (0 : ℝ) < g.s := WallStripAux.s_pos_real g
  refine ⟨⟨(N₀ : ℕ) + ⌈4 * latticeConstant g / (g.s : ℝ)⌉₊, Nat.add_pos_left N₀.pos _⟩, q₂, ?_⟩
  intro n hn hqn π a ha α β' m hαβ hα hβ I hI
  have hn' : (N₀ : ℕ) + ⌈4 * latticeConstant g / (g.s : ℝ)⌉₊ ≤ (n : ℕ) := hn
  have hN0n : N₀ ≤ n := by
    change (N₀ : ℕ) ≤ (n : ℕ)
    omega
  obtain ⟨hK, hr⟩ := hN₀ n hN0n
  have hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n := by
    have h1 : ((⌈4 * latticeConstant g / (g.s : ℝ)⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_left _ _) hn')
    have h2 := Nat.le_ceil (4 * latticeConstant g / (g.s : ℝ))
    have h3 : 4 * latticeConstant g / (g.s : ℝ) ≤ n := h2.trans h1
    rw [div_le_iff₀ hs0] at h3
    linarith
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := PrimaryNodeSpecAux.rowSpacing_eq hq0 hg
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ0 : 0 ≤ (a : ℝ) * rowSpacing g := by rw [hσ]; positivity
  have hφ1 : (a : ℝ) * rowSpacing g < 1 := by
    rw [hσ, mul_one_div, div_lt_one hqpos]
    exact_mod_cast ha
  have hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ,
      ((n : ℝ) • ((j : ℝ) • directionA g + ((a : ℝ) * rowSpacing g) • directionB g)) i = z :=
    fun j i => hq₂ n hqn j a i
  have hL1 : 1 ≤ L := by omega
  have hL' : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  -- the point of the window nearest to the block range
  have hbl : blockLength L = 24 * (L : ℤ) := rfl
  have hsh : blockShift L = 12 * (L : ℤ) := rfl
  have hB : (m + 1) * blockLength L = m * blockLength L + 24 * (L : ℤ) := by rw [hbl]; ring
  set B : ℤ := m * blockLength L with hBdef
  have hα' : α ≤ (B : ℝ) + 36 * (L : ℝ) := by
    have h := hα
    have e : (m + 1) * blockLength L + blockShift L = B + 36 * (L : ℤ) := by rw [hB, hsh]; ring
    rw [e] at h
    push_cast at h
    exact h
  set τ₀ : ℝ := max α (B : ℝ) with hτ₀
  have hτ1 : α ≤ τ₀ := le_max_left _ _
  have hτ2 : (B : ℝ) ≤ τ₀ := le_max_right _ _
  have hτ3 : τ₀ ≤ β' := max_le hαβ hβ
  have hτ4 : τ₀ ≤ (B : ℝ) + 36 * (L : ℝ) := max_le hα' (by linarith)
  have hsub : PrimaryBlockWalkLocalAux.tubeBall g n τ₀ (64 * (L : ℝ) + 130) ⊆ I := by
    rw [hI]
    intro z hz
    exact ⟨τ₀, ⟨hτ1, hτ3⟩, hz⟩
  let := worldMeasurableSpace π.U BlockLabel
  have htrack : ∀ c' : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), LinkLocalityAux.Tracks π c' x :=
    fun c' => copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c'
  have hcompP := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have hall : ∀ c : Fin 4, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      offerCost π L ((a : ℝ) * rowSpacing g) m c (mergeWorld I x y) =
          offerCost π L ((a : ℝ) * rowSpacing g) m c x ∧
        offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c (mergeWorld I x y) =
          offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c x := by
    intro c
    obtain ⟨hb1, hb2, hb3, hb4⟩ := OfferBlockWalkLocalAux.pairEnds_bounds L m c
    have hb1' : (B : ℝ) ≤ (((pairEnds L m c).1 : ℤ) : ℝ) := by exact_mod_cast hb1
    have hb2' : (((pairEnds L m c).1 : ℤ) : ℝ) ≤ (B : ℝ) + 12 * (L : ℝ) := by exact_mod_cast hb2
    have hb3' : (B : ℝ) + 24 * (L : ℝ) ≤ (((pairEnds L m c).2 : ℤ) : ℝ) := by exact_mod_cast hb3
    have hb4' : (((pairEnds L m c).2 : ℤ) : ℝ) ≤ (B : ℝ) + 36 * (L : ℝ) := by exact_mod_cast hb4
    have ht : |(((pairEnds L m c).1 : ℤ) : ℝ) - τ₀| ≤ 36 * (L : ℝ) := abs_le.mpr ⟨by linarith,
      by linarith⟩
    have hu : |(((pairEnds L m c).2 : ℤ) : ℝ) - τ₀| ≤ 36 * (L : ℝ) := abs_le.mpr ⟨by linarith,
      by linarith⟩
    have hut : (((pairEnds L m c).2 : ℤ) : ℝ) - ((pairEnds L m c).1 : ℤ) ≤ 36 * (L : ℝ) :=
      by linarith
    have htu : (pairEnds L m c).1 + 3 ≤ (pairEnds L m c).2 := by omega
    have hReg := OfferBlockWalkLocalAux.offerRegion_of_ball L ((a : ℝ) * rowSpacing g) (pairEnds L
      m c).1
      (pairEnds L m c).2 τ₀ I hL1 hφ0 hφ1 hex ht hu hut hsub
    have hcompO := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L (.offer m c)
    exact OfferBlockWalkLocalAux.offer_ae F hPF π L ((a : ℝ) * rowSpacing g) m c I hL hφ0 hφ1 hK
      hKs hr hex hut
      htu hReg htrack hcompP hcompO
  filter_upwards [ae_all_iff.2 hall] with x hx
  filter_upwards [ae_all_iff.2 hx] with y hy
  intro x' hx' c
  subst hx'
  exact hy c

end AhlbergHoffman.Strict.Improvement
