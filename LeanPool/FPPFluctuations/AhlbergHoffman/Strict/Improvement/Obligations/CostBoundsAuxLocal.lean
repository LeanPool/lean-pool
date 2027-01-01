/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTailAuxLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTailAuxBasic

/-! # Offset-indexed corrected costs and switch differences -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace AhlbergHoffman.Strict.Improvement.CostBoundsAux
open GaugeTailAux
variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Cut offset obtained by adding `v` to the cut at the rounded lower window endpoint. -/
noncomputable def offset (π : RoadPair P g n) (c : RoadCopy Λ) (lo : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (v : ℝ) : ℝ := copyCut π c x (⌊lo c⌋ : ℝ) + v

/-- Window excess for a compatible pair of road cuts, with zero contribution outside the
comparison. -/
noncomputable def zFam (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (i : Bool × RoadCopy Λ × RoadCopy Λ × ℝ × ℝ) (x : World π.U Λ) : ℝ≥0∞ :=
  open scoped Classical in
  let c := i.2.1
  let d := i.2.2.1
  let u := offset π c lo x i.2.2.2.1
  let u' := offset π d lo x i.2.2.2.2
  if c ∈ S ∧ d ∈ S ∧ InWindow π c (lo c) (hi c) x i.2.2.2.1 ∧
      InWindow π d (lo d) (hi d) x i.2.2.2.2 ∧
      (if i.1 then walkPoint (copyWalk π c x) u = walkPoint (copyWalk π d x) u' else d = c) then
    if i.1 then ENNReal.ofReal |gaugeAt π c x u - gaugeAt π d x u'|
    else ENNReal.ofReal |correctedCost π c x u u'|
  else 0

theorem zFam_le_merge (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (I : Set Plane) (x y : World π.U Λ) (h : ∀ c ∈ S, LocalAt π c (lo c) (hi c) I x y) :
    ∀ i, zFam π S lo hi i x ≤ zFam π S lo hi i (mergeWorld I x y) := by
  classical
  rintro ⟨b, c, d, v, w⟩
  simp only [zFam]
  by_cases hv : c ∈ S ∧ d ∈ S ∧ InWindow π c (lo c) (hi c) x v ∧
      InWindow π d (lo d) (hi d) x w ∧
      (if b then walkPoint (copyWalk π c x) (offset π c lo x v) =
        walkPoint (copyWalk π d x) (offset π d lo x w) else d = c)
  · obtain ⟨hc, hd, hv, hw, hp⟩ := hv
    obtain ⟨hc1, hc2⟩ := h c hc
    obtain ⟨hd1, _⟩ := h d hd
    obtain ⟨he, hpt, hg⟩ := hc1 v hv.1 hv.2
    obtain ⟨he', hpt', hg'⟩ := hd1 w hw.1 hw.2
    have hv' : InWindow π c (lo c) (hi c) (mergeWorld I x y) v := by
      unfold InWindow
      rw [he]
      exact hv
    have hw' : InWindow π d (lo d) (hi d) (mergeWorld I x y) w := by
      unfold InWindow
      rw [he']
      exact hw
    have hp' : (if b then walkPoint (copyWalk π c (mergeWorld I x y)) (offset π c lo (mergeWorld I
      x y) v) =
        walkPoint (copyWalk π d (mergeWorld I x y)) (offset π d lo (mergeWorld I x y) w) else d =
          c) := by
      cases b
      · exact hp
      · change walkPoint _ _ = walkPoint _ _
        exact hpt.trans (hp.trans hpt'.symm)
    simp only [hc, hd, hv, hw, hv', hw', hp, hp', and_self, ↓reduceIte]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      subst d
      have hex := hc2 v w hv.1 hv.2 hw.1 hw.2
      change ENNReal.ofReal |correctedCost π c x (offset π c lo x v) (offset π c lo x w)| ≤ _
      unfold correctedCost offset
      rw [hex, hg, hg']
    · simp only [↓reduceIte]
      change ENNReal.ofReal |gaugeAt π c x _ - gaugeAt π d x _| ≤ _
      unfold offset
      rw [hg, hg']
  · simp only [hv, ↓reduceIte]
    exact zero_le

theorem zFam_le_of_bounds (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (B : ℝ≥0∞)
    (hC : ∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
      ENNReal.ofReal |correctedCost π c x u u'| ≤ B)
    (hG : ∀ c ∈ S, ∀ d ∈ S, ∀ u u' : ℝ,
      lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo d ≤ (copyWalk π d x).val.2 u' → (copyWalk π d x).val.2 u' ≤ hi d →
      walkPoint (copyWalk π c x) u = walkPoint (copyWalk π d x) u' →
      ENNReal.ofReal |gaugeAt π c x u - gaugeAt π d x u'| ≤ B) :
    ∀ i, zFam π S lo hi i x ≤ B := by
  classical
  rintro ⟨b, c, d, v, w⟩
  cases b
  · simp only [zFam, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      obtain ⟨hc, _hd, hv, hw, hp⟩ := h
      subst d
      exact hC c hc _ _ hv.1 hv.2 hw.1 hw.2
    · exact zero_le
  · simp only [zFam, ↓reduceIte]
    split
    · rename_i h
      obtain ⟨hc, hd, hv, hw, hp⟩ := h
      exact hG c hc d hd _ _ hv.1 hv.2 hw.1 hw.2 hp
    · exact zero_le

theorem bounds_of_zFam_le (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (B : ℝ≥0∞) (h : ∀ i, zFam π S lo hi i x ≤ B) :
    (∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
      ENNReal.ofReal |correctedCost π c x u u'| ≤ B) ∧
    (∀ c ∈ S, ∀ d ∈ S, ∀ u u' : ℝ,
      lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo d ≤ (copyWalk π d x).val.2 u' → (copyWalk π d x).val.2 u' ≤ hi d →
      walkPoint (copyWalk π c x) u = walkPoint (copyWalk π d x) u' →
      ENNReal.ofReal |gaugeAt π c x u - gaugeAt π d x u'| ≤ B) := by
  classical
  have hoff (c : RoadCopy Λ) (u : ℝ) : offset π c lo x (u - copyCut π c x (⌊lo c⌋ : ℝ)) = u :=
    add_sub_cancel _ _
  have hw (c : RoadCopy Λ) (u : ℝ) (h1 : lo c ≤ (copyWalk π c x).val.2 u)
      (h2 : (copyWalk π c x).val.2 u ≤ hi c) :
      InWindow π c (lo c) (hi c) x (u - copyCut π c x (⌊lo c⌋ : ℝ)) := by
    simpa only [InWindow, lvl, add_sub_cancel] using And.intro h1 h2
  constructor
  · intro c hc u u' h1 h2 h3 h4
    have hh := h (false, c, c, u - copyCut π c x (⌊lo c⌋ : ℝ), u' - copyCut π c x (⌊lo c⌋ : ℝ))
    simpa only [zFam, hc, hw c u h1 h2, hw c u' h3 h4, hoff, Bool.false_eq_true,
      ↓reduceIte, and_self] using hh
  · intro c hc d hd u u' h1 h2 h3 h4 hp
    have hh := h (true, c, d, u - copyCut π c x (⌊lo c⌋ : ℝ), u' - copyCut π d x (⌊lo d⌋ : ℝ))
    simpa only [zFam, hc, hd, hw c u h1 h2, hw d u' h3 h4, hoff, hp,
      ↓reduceIte, and_self] using hh

end AhlbergHoffman.Strict.Improvement.CostBoundsAux
