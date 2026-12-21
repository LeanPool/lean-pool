/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity

/-! # Airy same box maximum -/

@[expose] public section

namespace PathLaws.DL

/-- DOV T:airy-lp, Step 3 E:Xk: all ordered same-box passage values,
with zero included for degenerate cases. -/
def sameBoxValues {k m : ℕ} (f : RowProfiles k) (s : Fin (m + 1) → ℝ)
    (block : Fin (k + 1) → Fin m) : Set ℝ :=
  {z | z = 0 ∨ ∃ (p : Fin m × Fin m) (l r : Fin (k + 1)) (hlr : l ≤ r)
    (t : TimeInterval), block l = p.1 ∧ block r = p.1 ∧
      t.val.1 ∈ Set.Icc (s p.2.castSucc) (s p.2.succ) ∧
      t.val.2 ∈ Set.Icc (s p.2.castSucc) (s p.2.succ) ∧
      z = lastPassage (rowSlice f l r hlr) t}

/-- DOV T:airy-lp, Step 3 E:Xk: the supremum over all same-box passage values. -/
noncomputable def sameBoxSup {k m : ℕ} (f : RowProfiles k) (s : Fin (m + 1) → ℝ)
    (block : Fin (k + 1) → Fin m) : ℝ := sSup (sameBoxValues f s block)

/-- DOV T:airy-lp, Step 3 E:Xk: the same-box passage values form a compact set. -/
theorem isCompact_sameBoxValues {k m : ℕ} (f : RowProfiles k)
    (s : Fin (m + 1) → ℝ) (block : Fin (k + 1) → Fin m) :
    IsCompact (sameBoxValues f s block) := by
  classical
  -- The ordered endpoints in each closed cell form a compact set.
  let I := {q : (Fin m × Fin m) × (Fin (k + 1) × Fin (k + 1)) |
    q.2.1 ≤ q.2.2 ∧ block q.2.1 = q.1.1 ∧ block q.2.2 = q.1.1}
  let cell (i : I) : Set TimeInterval :=
    (Subtype.val : TimeInterval → ℝ × ℝ) ⁻¹'
      (Set.Icc (s i.val.1.2.castSucc) (s i.val.1.2.succ) ×ˢ
       Set.Icc (s i.val.1.2.castSucc) (s i.val.1.2.succ))
  have hc (i : I) : IsCompact (cell i) := by
    apply (isClosed_le continuous_fst continuous_snd :
      IsClosed {p : ℝ × ℝ | p.1 ≤ p.2}).isClosedEmbedding_subtypeVal.isCompact_preimage
    exact isCompact_Icc.prod isCompact_Icc
  let values (i : I) : Set ℝ :=
    (fun t => lastPassage (rowSlice f i.val.2.1 i.val.2.2 i.property.1) t) '' cell i
  have hv (i : I) : IsCompact (values i) :=
    (hc i).image (continuous_lastPassage_endpoints _)
  -- There are finitely many valid boxes and row pairs; include zero.
  have heq : sameBoxValues f s block = {0} ∪ ⋃ i : I, values i := by
    ext z
    constructor
    · rintro (hz | ⟨p, l, r, hlr, t, hl, hr, ht₁, ht₂, hz⟩)
      · exact Or.inl (by simpa using hz)
      · right
        refine Set.mem_iUnion.mpr ⟨⟨(p, l, r), hlr, hl, hr⟩, ?_⟩
        exact ⟨t, ⟨ht₁, ht₂⟩, hz.symm⟩
    · rintro (hz | hz)
      · left; simpa using hz
      · obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hz
        exact Or.inr ⟨i.val.1, i.val.2.1, i.val.2.2, i.property.1, t,
          i.property.2.1, i.property.2.2, ht.1, ht.2, rfl⟩
  rw [heq]
  exact isCompact_singleton.union (isCompact_iUnion hv)

/-- DOV T:airy-lp, Step 3 E:Xk: the same-box supremum is attained. -/
theorem isGreatest_sameBoxSup {k m : ℕ} (f : RowProfiles k)
    (s : Fin (m + 1) → ℝ) (block : Fin (k + 1) → Fin m) :
    IsGreatest (sameBoxValues f s block) (sameBoxSup f s block) := by
  -- Zero ensures nonemptiness, so compactness supplies the greatest value.
  exact (isCompact_sameBoxValues f s block).isGreatest_sSup ⟨0, Or.inl rfl⟩

end PathLaws.DL
