/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTwoTimeTail
import Mathlib.Topology.Order.Compact

/-! # Finite endpoint continuity -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

private def unitInterval : TimeInterval := ⟨(0, 1), by norm_num⟩

private def affineTuple {k : ℕ} (xy : TimeInterval) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i => xy.val.1 + (xy.val.2 - xy.val.1) * u i

private theorem affine_mem {k : ℕ} (xy : TimeInterval) {u : Fin k → ℝ}
    (hu : u ∈ jumpSimplex k unitInterval) : affineTuple xy u ∈ jumpSimplex k xy := by
  -- A nonnegative slope preserves the bounds and weak ordering.
  have hd : 0 ≤ xy.val.2 - xy.val.1 := sub_nonneg.mpr xy.property
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    dsimp [affineTuple]
    exact le_add_of_nonneg_right (mul_nonneg hd (hu.1.1 i))
  · intro i
    dsimp [affineTuple]
    have := mul_le_mul_of_nonneg_left (hu.1.2 i) hd
    dsimp [unitInterval] at this
    nlinarith
  · intro i j hij
    change xy.val.1 + _ ≤ xy.val.1 + _
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hu.2 hij) hd)

private theorem affine_surjective {k : ℕ} (xy : TimeInterval) (v : jumpSimplex k xy) :
    ∃ u ∈ jumpSimplex k unitInterval, affineTuple xy u = v.val := by
  -- Positive length permits division; on the diagonal every coordinate is fixed.
  by_cases h : xy.val.1 = xy.val.2
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · exact ⟨⟨fun _ => le_rfl, fun _ => by norm_num [unitInterval]⟩, monotone_const⟩
    · funext i
      dsimp [affineTuple]
      have := v.property.1.1 i
      have := v.property.1.2 i
      linarith
  · have hd : 0 < xy.val.2 - xy.val.1 := sub_pos.mpr (lt_of_le_of_ne xy.property h)
    refine ⟨fun i => (v.val i - xy.val.1) / (xy.val.2 - xy.val.1), ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        exact div_nonneg (sub_nonneg.mpr (v.property.1.1 i)) hd.le
      · intro i
        dsimp [unitInterval]
        apply (div_le_one hd).2
        linarith [v.property.1.2 i]
      · intro i j hij
        exact div_le_div_of_nonneg_right (sub_le_sub_right (v.property.2 hij) _) hd.le
    · funext i
      dsimp [affineTuple]
      field_simp
      ring

private def normalizedLength {k : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (u : Fin k → ℝ) : ℝ :=
  ∑ j : Fin (k + 1),
    (f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 (affineTuple xy u) j.succ) -
     f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 (affineTuple xy u) j.castSucc))

private theorem continuous_normalizedLength {k : ℕ} :
    Continuous (fun p : (RowProfiles k × TimeInterval) × (Fin k → ℝ) =>
      normalizedLength p.1.1 p.1.2 p.2) := by
  -- Endpoint-extended coordinates are endpoint projections or affine coordinates.
  have hc (j : Fin (k + 2)) : Continuous (fun p : (RowProfiles k × TimeInterval) × (Fin k → ℝ) =>
      PathLaws.Simplex.withEndpoints k p.1.2.val.1 p.1.2.val.2 (affineTuple p.1.2 p.2) j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_fst.snd.subtype_val.fst
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
          (continuous_fst.snd.subtype_val.snd : Continuous (fun p : (RowProfiles k × TimeInterval) ×
            (Fin k → ℝ) => p.1.2.val.2))
      · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc, affineTuple]
        fun_prop
  -- Joint evaluation of the varying row and argument preserves continuity.
  apply continuous_finsetSum
  intro j _
  exact ((continuous_eval).comp (((continuous_apply j).comp continuous_fst.fst).prodMk (hc
    j.succ))).sub
    ((continuous_eval).comp (((continuous_apply j).comp continuous_fst.fst).prodMk (hc j.castSucc)))

/-- The last-passage value of DOV §2.1, E:jump, is jointly continuous in profiles and ordered
endpoints. -/
theorem continuous_lastPassage {k : ℕ} :
    Continuous (fun p : RowProfiles k × TimeInterval => lastPassage p.1 p.2) := by
  -- The affine map takes the fixed compact unit simplex onto each weak simplex.
  have hrange (f : RowProfiles k) (xy : TimeInterval) :
      (normalizedLength f xy) '' jumpSimplex k unitInterval = Set.range (pathLength f xy) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨affineTuple xy u, affine_mem xy hu⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨u, hu, heq⟩ := affine_surjective xy v
      refine ⟨u, hu, ?_⟩
      simp only [normalizedLength, pathLength, heq]
  -- The supremum over the fixed compact set varies continuously.
  have h := (isCompact_jumpSimplex_ordinary k unitInterval).continuous_sSup
    (f := fun p : RowProfiles k × TimeInterval => normalizedLength p.1 p.2)
    continuous_normalizedLength
  simpa only [hrange, lastPassage] using h

/-- The last-passage value of DOV §2.1, E:jump, is continuous in its ordered endpoints. -/
theorem continuous_lastPassage_endpoints {k : ℕ} (f : RowProfiles k) :
    Continuous (fun xy : TimeInterval => lastPassage f xy) := by
  -- Specialize joint continuity to the constant row profile.
  exact continuous_lastPassage.comp (continuous_const.prodMk continuous_id)

/-- The centered grid readout `brownianPublicGridReadout` is continuous on its spatial box. -/
theorem continuous_brownianPublicGridReadout {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hupper : s - t ≤ 2 * b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) (ω : Ω) :
    Continuous (fun p : {p : ℝ × ℝ // |p.1| ≤ b ∧ |p.2| ≤ b} =>
      brownianPublicGridReadout B b n p.val.1 p.val.2 t s ℓ k hb hn hgap hupper
        p.property.1 p.property.2 hscale hℓ hk ω) := by
  -- The physical endpoints depend continuously on the spatial coordinates.
  have he : Continuous (fun p : {p : ℝ × ℝ // |p.1| ≤ b ∧ |p.2| ≤ b} =>
      (⟨(t + 2 * p.val.1 * n ^ (-(1 : ℝ) / 3),
        s + 2 * p.val.2 * n ^ (-(1 : ℝ) / 3)),
        grid_physical_endpoints_ordered b n p.val.1 p.val.2 t s hb hn hgap hupper
          p.property.1 p.property.2 hscale⟩ : TimeInterval)) := by
    apply Continuous.subtype_mk
    fun_prop
  -- Apply endpoint continuity and retain the original affine centering.
  unfold brownianPublicGridReadout
  exact continuous_const.mul (((continuous_lastPassage_endpoints _).comp he).sub (by fun_prop))

end PathLaws.DL

end
