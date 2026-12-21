/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeCompactWallClearance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallClearanceEvents
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeLowerWallPositivity

/-! # CH measurable wall conditioning -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PathLaws.DL

/-- Compact-time strict row order is measurable: each continuous pairwise gap
has a positive uniform minimum. Source: Corwin–Hammond Definition 2.3. -/
theorem measurableSet_compact_strict_row_order {T : ℝ≥0}
    {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Set (Icc (0 : ℝ) (T : ℝ))) (hS : IsCompact S) :
    MeasurableSet {p : ι → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ S, StrictMono (fun i => p i t)} := by
  classical
  have heq : {p : ι → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ S, StrictMono (fun i => p i t)} =
      ⋂ i, ⋂ j, ⋂ (_ : i < j), ⋃ k : ℕ,
        {p | ∀ t ∈ S, (1 / (k + 1 : ℝ)) ≤ p j t - p i t} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hp i j hij
      obtain ⟨ε, hε, hεS⟩ := hS.exists_forall_le'
        (((p j).continuous.sub (p i).continuous).continuousOn)
        (fun t ht => sub_pos.mpr (hp t ht hij))
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact ⟨k, fun t ht => hk.le.trans (hεS t ht)⟩
    · intro hp t ht i j hij
      obtain ⟨k, hk⟩ := hp i j hij
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      exact sub_pos.mp (hpos.trans_le (hk t ht))
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k => ?_
  have hc : IsClosed {p : ι → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ t ∈ S, (1 / (k + 1 : ℝ)) ≤ p j t - p i t} := by
    have hs : {p : ι → C(Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ S, (1 / (k + 1 : ℝ)) ≤ p j t - p i t} =
        ⋂ t ∈ S, {p | (1 / (k + 1 : ℝ)) ≤ p j t - p i t} := by ext p; simp
    rw [hs]
    exact isClosed_biInter fun t _ => isClosed_le continuous_const
      (((continuous_eval_const t).comp (continuous_apply j)).sub
        ((continuous_eval_const t).comp (continuous_apply i)))
  exact hc.measurableSet

/-- For physical independent bridge products, the literal strict wall event is
almost surely the measurable uniform-clearance representative, has positive
mass, and gives the same conditional law. Source: Corwin–Hammond Definition
2.3 and Lemma 5.10; scalar extension
`ch_bridge_compact_wall_clearance_ae`, positivity `ordered_bridge_above_wall_pos`. -/
theorem ch_bridge_product_measurable_wall_conditioning (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (n : ℕ) (x y : Fin (n+1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (S : Set (Icc (0 : ℝ) (T : ℝ))) (hS : IsCompact S)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, hT.le⟩ < x 0) (hyg : g ⟨T, hT.le, le_rfl⟩ < y 0) :
    let μ := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let A : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
    let B : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p 0 t}
    MeasurableSet B ∧ NullMeasurableSet A μ ∧ A =ᵐ[μ] B ∧ 0 < μ A ∧ cond μ A = cond μ B := by
  classical
  let ν := fun i : Fin (n+1) => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let μ := Measure.pi ν
  let A : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
  let B : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p 0 t}
  -- Compactness makes row order Borel, and uniform wall clearance is Borel.
  have hB : MeasurableSet B := (measurableSet_compact_strict_row_order S hS).inter
    ((measurableSet_continuousMap_uniform_wall_clearance S f).preimage (measurable_pi_apply 0))
  -- Transfer the scalar almost-sure equality through the bottom-row marginal.
  have hscalar := (ch_bridge_compact_wall_clearance_ae T hT (x 0) (y 0) S hS f g hfg hxg hyg).2
  have hrow := (measurePreserving_eval ν 0).quasiMeasurePreserving.ae hscalar
  have hAB : A =ᵐ[μ] B := by
    filter_upwards [hrow] with p hp
    exact propext (and_congr_right fun _ => Iff.of_eq hp)
  have hA : NullMeasurableSet A μ := hB.nullMeasurableSet.congr hAB.symm
  -- The whole-interval event above the continuous majorant lies inside A.
  have hpos : 0 < μ A := by
    apply (ordered_bridge_above_wall_pos (Nat.succ_pos n) T hT x y hx hy g hxg hyg).trans_le
    apply measure_mono
    intro p hp
    exact ⟨fun t _ => hp.1 t, fun t _ => lt_of_le_of_lt (hfg t) (hp.2 t 0)⟩
  refine ⟨hB, hA, hAB, hpos, ?_⟩
  -- Restriction and normalization depend only on the event modulo null sets.
  change ProbabilityTheory.cond μ A = ProbabilityTheory.cond μ B
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hAB,
    Measure.restrict_congr_set hAB]

end PathLaws.DL
