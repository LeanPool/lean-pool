/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridSequence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CountableBoxJointTightness

/-! # Brownian temporal grid local limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PathLaws.DL

variable (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b)
  (hbc : b < c) (hcd : c ≤ d)

local notation "K" => brownianPhysicalRectangle R a b c d
local notation "B" => brownianSequenceRadius R a b c d hR hab hbc hcd
local notation "n[" k "]" => brownianSequenceIndex R a b c d hR hab hbc hcd k
local notation "N[" k "]" => brownianSequenceLeftCount R a b c d hR hab hbc hcd k
local notation "M[" k "]" => brownianSequenceRightCount R a b c d hR hab hbc hcd k

/-- The floor sequence supplies the guarded physical meshes of
`brownianPhysicalMesh_laws_tight` (DOV §11). -/
noncomputable def brownianSequenceMesh (k : ℕ) : BrownianPhysicalMesh K B := by
  -- Retain the chosen floor indices, guards, labels and physical inclusions.
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  let m := brownianSequence_mesh R a b c d hR hab hbc hcd k
  let ι := brownianSequenceInclusion R a b c d hR hab hbc hcd k
  refine {
    n := n[k], t := (⌊n[k] * a⌋ : ℝ) / n[k],
    s := (⌊n[k] * c⌋ : ℝ) / n[k], ℓ := -⌊n[k] * a⌋,
    k := -⌊n[k] * c⌋, N := N[k], M := M[k], hn := g.1,
    hscale := g.2.2.2.2, htime := fun i => abs_le.mpr (g.2.1 i),
    hstime := fun j => abs_le.mpr (g.2.2.1 j),
    hgap := fun i j => (g.2.2.2.1 i j).1,
    hupper := fun i j => (g.2.2.2.1 i j).2,
    hℓ := m.2.2.1, hk := m.2.2.2,
    hx := ?_, hy := ?_, ht := ?_, hs := ?_ }
  · intro x hx
    exact (ι ⟨x, hx⟩).1.1.1.property
  · intro x hx
    exact (ι ⟨x, hx⟩).1.1.2.property
  · intro x hx
    exact (ι ⟨x, hx⟩).1.2.property
  · intro x hx
    exact (ι ⟨x, hx⟩).2.property

/-- The mesh restriction agrees with `brownianSequenceField` at every physical
coordinate (DOV §11). -/
theorem brownianSequenceMesh_field {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (k : ℕ) (ω : Ω) :
    (brownianSequenceMesh R a b c d hR hab hbc hcd k).field W
      (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 ω =
    brownianSequenceField R a b c d hR hab hbc hcd W k ω := by
  -- Both inclusions retain exactly the four physical coordinates.
  rfl

/-- The laws of the actual restricted floor interpolants are tight, by
`brownianPhysicalMesh_laws_tight` (DOV §11). -/
theorem brownianSequenceLaw_tight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(K, ℝ) => P.toMeasure) ''
      Set.range (brownianSequenceLaw R a b c d hR hab hbc hcd μ W hW)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle R a b c
    d)
  let : Nonempty K := (brownianPhysicalRectangle_nonempty R a b c d hR hab hcd).to_subtype
  -- Compactness supplies a common bound for all physical coordinates.
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isCompact_brownianPhysicalRectangle R a b c
    d).isBounded
  have hbox : ∀ x ∈ K, ∀ i, |x i| ≤ max C 1 := by
    intro x hx i
    have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i)
    exact hi.trans
      ((hC x hx).trans (le_max_left _ _))
  have ht := brownianPhysicalMesh_laws_tight B (max C 1)
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hbox
    (brownianSequenceMesh R a b c d hR hab hbc hcd) (fun _ : ℕ => μ)
    (fun _ => W) (fun _ => hW) (fun _ => hind)
  -- Completion does not change the pushforward of the measurable field.
  have hlaw (k : ℕ) :
      (brownianSequenceMesh R a b c d hR hab hbc hcd k).law
        (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 μ W =
      brownianSequenceLaw R a b c d hR hab hbc hcd μ W hW k := by
    apply ProbabilityMeasure.toMeasure_injective
    change μ.completion.map _ = μ.map _
    have heq : (fun ω : NullMeasurableSpace Ω μ =>
        (brownianSequenceMesh R a b c d hR hab hbc hcd k).field W
          (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 ω) =
        (fun ω : NullMeasurableSpace Ω μ => brownianSequenceField R a b c d hR hab hbc hcd W k ω)
          := by
      funext ω
      exact brownianSequenceMesh_field R a b c d hR hab hbc hcd W k ω
    rw [heq]
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply (show Measurable (fun ω : NullMeasurableSpace Ω μ => brownianSequenceField
      R a b c d hR hab hbc hcd W k ω) from measurable_brownianSequenceField R a b c d hR hab hbc hcd
      μ W hW k) hA,
      Measure.map_apply_of_aemeasurable (aemeasurable_brownianSequenceField R a b c d hR hab hbc hcd
        μ W hW k) hA]
    rfl
  simpa only [hlaw] using ht

/-- Every subsequence of the actual floor laws has a weakly convergent further
subsequence, by `brownianSequenceLaw_tight` and Prokhorov's theorem (DOV §11). -/
theorem brownianSequenceLaw_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (ψ : ℕ → ℕ) :
    ∃ P : ProbabilityMeasure C(K, ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun k => brownianSequenceLaw R a b c d hR hab hbc hcd μ W hW (ψ (φ
        k))) atTop (𝓝 P) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle R a b c
    d)
  -- Prokhorov compactifies the full family in the weak topology.
  have hc : IsCompact (closure (Set.range (brownianSequenceLaw R a b c d hR hab hbc hcd μ W hW)))
    := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using
      brownianSequenceLaw_tight R a b c d hR hab hbc hcd μ W hW hind
  -- Compactness extracts a subsequence of the requested indices.
  obtain ⟨P, _, φ, hφ, hP⟩ := hc.tendsto_subseq fun k => subset_closure (mem_range_self (ψ k))
  exact ⟨P, φ, hφ, hP⟩

end PathLaws.DL
