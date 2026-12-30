/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleLocalityAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleLocalityAuxTube

/-!
# The output rule is exactly local

Source: Part V, Section 9.5 ("Hence one radius `L_b` about that point covers all inputs read ...
Each query still has the original finite input radius") and Part V, Section 9.5 ("locality ten at `D
n`"). Piece of `blockRoadA`: the field `locality` of an admissible
road. FORMAL (a property of the shared description): for `L > 0`, every `D` with `(Lb + 3 b)/D ≤ 10`
(`b = 24 L`) and EVERY rule `Rw` of the description, the record of every nominal window `[a', b']`
of the output road (new scale `D n`) is unchanged when
the world is changed outside the tube `{z | ∃ t ∈ [a', b'], ‖frame(z/(D n) - t A)‖ ≤ 10}`
(`mergeWorld`), for EVERY pair of worlds `x, y` (exactly, no null sets).
Proof: the record (`roadRecord`: the vertex pairs, endpoint fractions and nominal maps of the
occurrences in the window) is invariant under re-indexation, so depends only on the pieces `P_m`
whose nominal range `[T m, T (m+1)] / D ⊂ [m b, (m+1) b + a₁]/D` meets the
window, and on the preceding block through the connector; these pieces are functions of the
localized walks of the blocks `m - 1`, `m` (each a function of the inputs in `tube (m - 1)`, `tube
m` only: the localization), and each such block tube lies in the window tube
(`Lb + 3 b ≤ 10 D`: the block range is within `2 b + a₁ ≤ 3 b` of the window along `A`, `‖frame A‖ =
1`); hence the record is the same for `x` and `mergeWorld I x y`. The passage from this exact
invariance to the measurability required by the
field is by `Rw x = Rw (mergeWorld I x q₀)` (measurable by `blockRule_measurable`) in `blockRoadA`.
No dependencies (formal given the description); `blockRule_measurable` is used by the assembly.

Shared description of the output rule (`hRw`, common to all the pieces `blockRule_*`, including the
existence piece `blockRule_exists`; the same technique as for the pieces `concatRule_*`: every piece
takes ANY rule satisfying
the description, plus one existence statement). The rule is a function `Rw` of the master world `x`
(the output road is `q ↦ Rw (Ψ q)` for an encoding `Ψ`, `blockEncoding`). Fix a block tube radius
`Lb`, the tubes
`tube m` of the blocks (the tube of radius `Lb` about the nominal range `[m b, (m + 1) b + a₁]` of
the block `m`, in old scaled units), a reference world `y₀`, a family `conn a b` of lattice walks
from `a` to `b` with `conn a a` empty, and
default block walks `blk m` of positive length (the grid is connected; these only serve the null
event where a block walk is missing or has no admissible clock). For the world `x` the LOCALIZED
block walk of the block `m` is
`blockWalk π L φ m (mergeWorld (tube m) x y₀)` (exactly a function of the inputs in `tube m`), `T m`
is its selected end `selectedEnd π L φ m (mergeWorld (tube m) x y₀)`, `good m w` says that `w` has
positive length and that its clock
`walkClock g n (T m) (T (m+1)) w` is continuous, strictly increasing and runs from `T m` to `T
(m+1)`; the used block `W m` is the localized block walk if it exists and is good, else `blk m`,
with the clock `θ m` (the `walkClock`, resp. the
linear clock from `T m` to `T (m+1)` for a default block). Consecutive blocks are joined by the
connector `conn (W (m-1)).finish (W m).start` (empty when they match), traversed at the constant
nominal level `T m`. The rule visits the
vertices of the connector and then of `W m` at the occurrence labels `idx m + i + k`, with `idx 0 =
0`, `idx (m + 1) = idx m + len (connector) + len (W m)` and the normalization `k`, and its nominal
clock is the clock of the pieces divided by `D`
(scale `D n`). These conditions determine the rule uniquely (the normalization of a
`ParametrizedWalk` fixes `k`), so a piece quantified over every `Rw` satisfying them is not vacuous
(`blockRule_exists`). On the full-measure event where the
localized walks equal the unlocalized ones (`hy₀`, `blockWalk_reference`), all block walks exist
with a good clock (`blockWalk_tracking`) and consecutive walks join (`blockWalk_chain`), this is the
concatenation of the block walks of the paper (Part V, Section 9.5).
By construction the rule is exactly local (the default and the connectors are functions of the
neighboring localized blocks).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every rule of the shared description is exactly local with the radius-ten tube at scale `D n`
(Part V, Section 9.5).
-/
theorem blockRule_locality
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (L : ℕ) (hL : 0 < L) (a :
      ℕ) (D : ℕ+) :
    ∀ (Lb : ℝ) (tube : ℤ → Set Plane)
              (_htube : ∀ m : ℤ, tube m = {z : Plane | ∃ τ ∈ Icc (((m * blockLength L : ℤ) : ℝ))
                  ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
                  ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb})
              (y₀ : World π.U BlockLabel)
              (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (_hconn : ∀ a : ℤ × ℤ, (conn a a).length = 0)
              (blk : ℤ → AnyWalk) (_hblk : ∀ m : ℤ, 1 ≤ (blk m).length)
              (Rw : World π.U BlockLabel → ParametrizedWalk)
              (_hRw : ∀ x : World π.U BlockLabel,
                ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) (good : ℤ →
                  AnyWalk → Prop),
                  idx 0 = 0 ∧
                  (∀ m : ℤ, T m = selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x
                    y₀)) ∧
                  (∀ (m : ℤ) (w : AnyWalk), good m w ↔
                    (1 ≤ w.length ∧
                      ContinuousOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ)
                        (w.length : ℝ)) ∧
                      StrictMonoOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ)
                        (w.length : ℝ)) ∧
                      walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w 0 = (T m : ℝ) ∧ walkClock g n (T m
                        : ℝ) (T (m + 1) : ℝ) w (w.length : ℝ) = (T (m + 1) : ℝ))) ∧
                  (∀ (m : ℤ) (w : AnyWalk),
                    blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = some w →
                      good m w →
                      W m = w ∧ θ m = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) ∧
                  (∀ m : ℤ, (¬ ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld
                    (tube m) x y₀) = some w ∧ good m w) →
                    W m = blk m ∧ ∀ y : ℝ, θ m y =
                      (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))) ∧
                  (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length :
                    ℤ) + ((W m).length : ℤ)) ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
                    (Rw x).val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W
                      m).start).getVert i) ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
                    (Rw x).val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i :
                      ℤ) + k) = (W m).2.2.getVert i) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length :
                    ℝ) →
                    (Rw x).val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
                    (Rw x).val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k :
                      ℤ) : ℝ) + y) = θ m y / (D : ℝ)))
              (_hLb : (Lb + 3 * (blockLength L : ℝ)) / (D : ℝ) ≤ 10),
              ∀ (a' b' : ℝ) (hab : a' ≤ b') (x y x' : World π.U BlockLabel),
                x' = mergeWorld {z : Plane | ∃ t ∈ Icc a' b',
                    ‖g.frame ((1 / ((D * n : ℕ+) : ℝ)) • z - t • directionA g)‖ ≤ 10} x y →
                  roadRecord (Rw x') a' b' hab = roadRecord (Rw x) a' b' hab := by
  intro Lb tube htube y₀ conn hconn blk hblk Rw hRw hLb a' b' hab x y x' hx'
  subst hx'
  set I : Set Plane := {z : Plane | ∃ t ∈ Icc a' b',
      ‖g.frame ((1 / ((D * n : ℕ+) : ℝ)) • z - t • directionA g)‖ ≤ 10} with hI
  obtain ⟨k, idx, W, T, θ, good, -, hT, hgood, hWgood, hWdef, hidx, hv1, hv2, hc1, hc2⟩ := hRw x
  obtain ⟨k', idx', W', T', θ', good', -, hT', hgood', hWgood', hWdef', hidx', hv1', hv2', hc1',
    hc2'⟩ :=
    hRw (mergeWorld I x y)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D.pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hβ : ((blockLength L : ℤ) : ℝ) = 24 * (L : ℝ) := by unfold blockLength; push_cast; ring
  have hα : ((blockShift L : ℤ) : ℝ) = 12 * (L : ℝ) := by unfold blockShift; push_cast; ring
  have hβpos : (0 : ℝ) < ((blockLength L : ℤ) : ℝ) := by rw [hβ]; positivity
  have hαβ : ((blockShift L : ℤ) : ℝ) < ((blockLength L : ℤ) : ℝ) := by rw [hα, hβ]; linarith
  obtain ⟨hlo1, hlo2⟩ := BlockRuleLocalityAux.lower_window ((blockLength L : ℤ) : ℝ) ((D : ℝ) * a')
    ((blockShift L : ℤ) : ℝ) hβpos hαβ
  obtain ⟨hup1, hup2⟩ := BlockRuleLocalityAux.upper_window ((blockLength L : ℤ) : ℝ) ((D : ℝ) * b')
    ((blockShift L : ℤ) : ℝ) hβpos hαβ.le
  set m₁ : ℤ := ⌊(D : ℝ) * a' / ((blockLength L : ℤ) : ℝ)⌋ - 1 with hm₁
  set m₂ : ℤ := ⌊(D : ℝ) * b' / ((blockLength L : ℤ) : ℝ)⌋ + 1 with hm₂
  have hm12 : m₁ < m₂ := by
    have : ⌊(D : ℝ) * a' / ((blockLength L : ℤ) : ℝ)⌋ ≤ ⌊(D : ℝ) * b' / ((blockLength L : ℤ) : ℝ)⌋
      :=
      Int.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hDpos.le) hβpos.le)
    omega
  -- the block tubes of the blocks `m₁ - 1, …, m₂` lie in the window tube
  have hsub : ∀ j : ℤ, m₁ - 1 ≤ j → j ≤ m₂ → tube j ⊆ I := by
    intro j hj1 hj2 z hz
    rw [htube j] at hz
    obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ⟩ := hz
    have e1 := hlo2 j hj1
    have e2 := hup2 j hj2
    have c1 : (((j * blockLength L : ℤ)) : ℝ) = (j : ℝ) * ((blockLength L : ℤ) : ℝ) :=
      by push_cast; ring
    have c2 : ((((j + 1) * blockLength L + blockShift L : ℤ)) : ℝ) =
        ((j : ℝ) + 1) * ((blockLength L : ℤ) : ℝ) + ((blockShift L : ℤ) : ℝ) := by push_cast; ring
    rw [c1] at hτ1
    rw [c2] at hτ2
    exact BlockRuleLocalityAux.exists_window_point g n D Lb ((blockLength L : ℤ) : ℝ) a' b' τ hab
      hβpos.le z hLb
      (by linarith) (by linarith) hτ
  have hmerge : ∀ j : ℤ, m₁ - 1 ≤ j → j ≤ m₂ →
      mergeWorld (tube j) (mergeWorld I x y) y₀ = mergeWorld (tube j) x y₀ :=
    fun j h1 h2 => BlockRuleLocalityAux.mergeWorld_mergeWorld (hsub j h1 h2) x y y₀
  have hTeq : ∀ j : ℤ, m₁ - 1 ≤ j → j ≤ m₂ → T' j = T j := by
    intro j h1 h2
    rw [hT j, hT' j, hmerge j h1 h2]
  -- the blocks `m₁ - 1 ≤ m < m₂` agree
  have hblock : ∀ m : ℤ, m₁ - 1 ≤ m → m + 1 ≤ m₂ → W' m = W m ∧ θ' m = θ m := by
    intro m h1 h2
    have hm := hmerge m h1 (by omega)
    have hT0 := hTeq m h1 (by omega)
    have hT1 := hTeq (m + 1) (by omega) h2
    by_cases hex : ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x
      y₀) = some w ∧
        good m w
    · obtain ⟨w, hw, hg⟩ := hex
      have hg' : good' m w := by
        rw [hgood']
        rw [hgood] at hg
        rw [hT0, hT1]
        exact hg
      have hw' : blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) (mergeWorld I x y)
        y₀) = some w := by
        rw [hm]; exact hw
      obtain ⟨e1, e2⟩ := hWgood m w hw hg
      obtain ⟨e1', e2'⟩ := hWgood' m w hw' hg'
      refine ⟨by rw [e1, e1'], ?_⟩
      rw [e2, e2', hT0, hT1]
    · have hex' : ¬ ∃ w : AnyWalk,
          blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) (mergeWorld I x y) y₀) =
            some w ∧
            good' m w := by
        rintro ⟨w, hw, hg⟩
        apply hex
        refine ⟨w, by rw [← hm]; exact hw, ?_⟩
        rw [hgood]
        rw [hgood'] at hg
        rw [← hT0, ← hT1]
        exact hg
      obtain ⟨e1, e2⟩ := hWdef m hex
      obtain ⟨e1', e2'⟩ := hWdef' m hex'
      refine ⟨by rw [e1, e1'], ?_⟩
      funext y'
      rw [e2, e2', hT0, hT1]
  have hs : BlockRuleLocalityAux.ChunkSpec conn D (Rw x) k idx W T θ := ⟨hidx, hv1, hv2, hc1, hc2⟩
  have hs' : BlockRuleLocalityAux.ChunkSpec conn D (Rw (mergeWorld I x y)) k' idx' W' T' θ' :=
    ⟨hidx', hv1', hv2', hc1', hc2'⟩
  obtain ⟨s, hsv, hsc⟩ := BlockRuleLocalityAux.chunk_agree hs hs' m₁ m₂ hm12
    (fun m h1 h2 => (hblock m h1 (by omega)).1) (fun m h1 h2 => hTeq m (by omega) (by omega))
    (fun m h1 h2 => (hblock m (by omega) (by omega)).2)
  -- the clock at the two ends of the window of labels
  have hTlo : ∀ m : ℤ, ((m * blockLength L : ℤ) : ℝ) ≤ (T m : ℝ) := by
    intro m
    rw [hT m]
    have : m * blockLength L ≤ selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x
      y₀) := by
      rcases selectedEnd_mem π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) with h | h
      · rw [h]
      · rw [h]; unfold blockShift; omega
    exact_mod_cast this
  have hThi : ∀ m : ℤ, (T m : ℝ) ≤ ((m * blockLength L + blockShift L : ℤ) : ℝ) := by
    intro m
    rw [hT m]
    have : selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) ≤
        m * blockLength L + blockShift L := by
      rcases selectedEnd_mem π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) with h | h
      · rw [h]; unfold blockShift; omega
      · rw [h]
    exact_mod_cast this
  have hclock : ∀ m : ℤ, (Rw x).val.2 ((idx m + k : ℤ) : ℝ) = (T m : ℝ) / (D : ℝ) := by
    intro m
    have := hc1 m 0 le_rfl (Nat.cast_nonneg _)
    simpa using this
  have hA : (Rw x).val.2 ((idx m₁ + k : ℤ) : ℝ) < a' := by
    rw [hclock, div_lt_iff₀ hDpos]
    have h1 := hThi m₁
    push_cast at h1
    nlinarith
  have hB : b' < (Rw x).val.2 ((idx m₂ + k : ℤ) : ℝ) := by
    rw [hclock, lt_div_iff₀ hDpos]
    have h1 := hTlo m₂
    push_cast at h1
    nlinarith
  exact BlockRuleLocalityAux.roadRecord_eq_of_agree (Rw (mergeWorld I x y)) (Rw x) a' b' hab s
    (idx m₁ + k) (idx m₂ + k) hA hB hsv hsc

end AhlbergHoffman.Strict.Improvement
