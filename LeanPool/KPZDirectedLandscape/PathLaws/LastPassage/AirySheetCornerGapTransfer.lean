/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumSheetExtremeMaximizers

/-! # Airy sheet corner gap transfer -/

@[expose] public section

open Set

namespace PathLaws.DL

/-- Auxiliary Lean derivation for DOV Proposition 9.2. DOV Lemma 9.1 supplies
the quadrangle inequalities; the diagonal-corner gap bounds are supplied
inputs here. The two ordered comparisons transfer the same margin `η` to
every endpoint pair in the square. -/
theorem sheetSeam_corner_gap_transfer (A B : ℝ × ℝ → ℝ)
    (hA : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      A (x, y') + A (x', y) ≤ A (x, y) + A (x', y'))
    (hB : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      B (x, y') + B (x', y) ≤ B (x, y) + B (x', y'))
    (k R η : ℝ) (hR : k ≤ R)
    (hleft : ∀ w < -R, A (-k, w) + B (w, -k) + η ≤ A (-k, -k) + B (-k, -k))
    (hright : ∀ w > R, A (k, w) + B (w, k) + η ≤ A (k, k) + B (k, k))
    (x y : ℝ) (hx : x ∈ Set.Icc (-k) k) (hy : y ∈ Set.Icc (-k) k) :
    (∀ w < -R, A (x, w) + B (w, y) + η ≤ A (x, -k) + B (-k, y)) ∧
    (∀ w > R, A (x, w) + B (w, y) + η ≤ A (x, k) + B (k, y)) := by
  constructor
  · intro w hw
    have hwk : w ≤ -k := by linarith
    have hquadA := hA (-k) x w (-k) hx.1 hwk
    have hquadB := hB w (-k) (-k) y hwk hy.1
    have hcorner := hleft w hw
    linarith
  · intro w hw
    have hkw : k ≤ w := by linarith
    have hquadA := hA x k k w hx.2 hkw
    have hquadB := hB k w y k hkw hy.2
    have hcorner := hright w hw
    linarith

/-- Auxiliary Lean derivation for DOV Proposition 9.2. With the corner gap
bounds supplied, positivity of `η` excludes every maximizer outside the
confining interval by comparison with the fixed corner witnesses. The
attainment conclusion of Proposition 9.2 supplies nonemptiness separately. -/
theorem sheetSeamMaximizers_subset_Icc_of_corner_gap
    (A B : ℝ × ℝ → ℝ)
    (hA : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      A (x, y') + A (x', y) ≤ A (x, y) + A (x', y'))
    (hB : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      B (x, y') + B (x', y) ≤ B (x, y) + B (x', y'))
    (k R η : ℝ) (hR : k ≤ R) (hη : 0 < η)
    (hleft : ∀ w < -R, A (-k, w) + B (w, -k) + η ≤ A (-k, -k) + B (-k, -k))
    (hright : ∀ w > R, A (k, w) + B (w, k) + η ≤ A (k, k) + B (k, k))
    (x y : ℝ) (hx : x ∈ Set.Icc (-k) k) (hy : y ∈ Set.Icc (-k) k) :
    sheetSeamMaximizers A B (x, y) ⊆ Set.Icc (-R) R := by
  intro z hz
  have htransfer := sheetSeam_corner_gap_transfer A B hA hB k R η hR hleft hright x y hx hy
  constructor
  · by_contra hnot
    have hw : z < -R := lt_of_not_ge hnot
    have hgap := htransfer.1 z hw
    have hmax : A (x, -k) + B (-k, y) ≤ A (x, z) + B (z, y) := hz (-k)
    linarith
  · by_contra hnot
    have hw : R < z := lt_of_not_ge hnot
    have hgap := htransfer.2 z hw
    have hmax : A (x, k) + B (k, y) ≤ A (x, z) + B (z, y) := hz k
    linarith

/-- Auxiliary Lean derivation for DOV Proposition 9.2. Continuity makes each
seam evaluation inequality closed; the closed intersection argument below
establishes closedness of the full seam argmax. -/
theorem isClosed_sheetSeamMaximizers (A B : C(ℝ × ℝ, ℝ)) (p : ℝ × ℝ) :
    IsClosed (sheetSeamMaximizers (fun z => A z) (fun z => B z) p) := by
  rw [sheetSeamMaximizers]
  have heval (w : ℝ) : IsClosed {y : ℝ |
      A (p.1, w) + B (w, p.2) ≤ A (p.1, y) + B (y, p.2)} := by
    have hcont : Continuous (fun y : ℝ => A (p.1, y) + B (y, p.2)) := by
      exact (A.continuous.comp (continuous_const.prodMk continuous_id)).add
        (B.continuous.comp (continuous_id.prodMk continuous_const))
    exact isClosed_le continuous_const hcont
  have hrepr : {y : ℝ | ∀ w : ℝ,
      A (p.1, w) + B (w, p.2) ≤ A (p.1, y) + B (y, p.2)} =
      ⋂ w : ℝ, {y : ℝ |
        A (p.1, w) + B (w, p.2) ≤ A (p.1, y) + B (y, p.2)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hrepr]
  exact isClosed_iInter fun w => heval w

/-- Auxiliary Lean derivation for DOV Proposition 9.2. Given the supplied
corner gap bounds, positivity of `η` confines every maximizer to a compact
interval. The Lean proof combines that containment with the closedness
argument and compactness of the interval. Attainment supplies nonemptiness
separately. -/
theorem isCompact_sheetSeamMaximizers_of_corner_gap
    (A B : C(ℝ × ℝ, ℝ)) (p : ℝ × ℝ)
    (k R η : ℝ) (hR : k ≤ R) (hη : 0 < η)
    (hA : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      A (x, y') + A (x', y) ≤ A (x, y) + A (x', y'))
    (hB : ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
      B (x, y') + B (x', y) ≤ B (x, y) + B (x', y'))
    (hleft : ∀ w < -R, A (-k, w) + B (w, -k) + η ≤ A (-k, -k) + B (-k, -k))
    (hright : ∀ w > R, A (k, w) + B (w, k) + η ≤ A (k, k) + B (k, k))
    (hp : p.1 ∈ Set.Icc (-k) k ∧ p.2 ∈ Set.Icc (-k) k) :
    IsCompact (sheetSeamMaximizers (fun z => A z) (fun z => B z) p) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (-R) R))
    (isClosed_sheetSeamMaximizers A B p)
  exact sheetSeamMaximizers_subset_Icc_of_corner_gap
    (fun z => A z) (fun z => B z) hA hB k R η hR hη hleft hright p.1 p.2 hp.1 hp.2

end PathLaws.DL
