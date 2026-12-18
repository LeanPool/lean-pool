/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CellChart

/-!
# Retaining cells under a quotient

The chosen open cells meet each fibre in exactly one point in total.
Every image of a boundary point has a representative in a chosen cell
of smaller dimension. These properties give injective open charts and
exclude identifications between an interior point and a boundary point
of the same parameter disk. Compactness of that disk then gives the
continuity of the inverse chart.
-/

@[expose] public section

open Set Metric Topology
noncomputable section
namespace WhiteheadDirect
universe u

/-- An index of a cell in the original CW complex. -/
abbrev OldCell (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] (n : ℕ) :=
  RelCWComplex.cell (univ : Set X) n

variable {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)] [TopologicalSpace Y]

/-- Conditions for the retained cells to give a CW structure on the target. -/
structure RetainedCW (q : C(X, Y)) (K : ℕ → Type u) (keep : ∀ n, K n → OldCell X n) : Prop where
  finite : ∀ n, Finite (K n)
  dim : ∀ n, 2 < n → IsEmpty (K n)
  cover : ∀ x : X, ∃ n, ∃ i : K n, ∃ y ∈ RelCWComplex.openCell n (keep n i), q y = q x
  lower : ∀ n (i : K n) (x : X), x ∈ RelCWComplex.cellFrontier n (keep n i) →
    ∃ k, k < n ∧ ∃ j : K k, ∃ y ∈ RelCWComplex.openCell k (keep k j), q y = q x
  inj : ∀ n (i : K n) k (j : K k) (x y : X),
    x ∈ RelCWComplex.openCell n (keep n i) → y ∈ RelCWComplex.openCell k (keep k j) →
    q x = q y → x = y
  emb : ∀ n, Function.Injective (keep n)
  onto : Function.Surjective q

namespace RetainedCW

variable {q : C(X, Y)} {K : ℕ → Type u} {keep : ∀ n, K n → OldCell X n}
  (h : RetainedCW q K keep)

include h in
theorem same {n k : ℕ} (i : K n) (j : K k) {x y : X}
    (hx : x ∈ RelCWComplex.openCell n (keep n i))
    (hy : y ∈ RelCWComplex.openCell k (keep k j)) (he : q x = q y) :
    (⟨n,i⟩ : Σ n, K n) = ⟨k,j⟩ := by
  have eq := h.inj n i k j x y hx hy he
  have hh : (⟨n,keep n i⟩ : Σ t, OldCell X t) = ⟨k,keep k j⟩ := by
    by_contra hn
    exact disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hn) hx (eq.symm ▸ hy)
  obtain ⟨rfl,hi⟩ := Sigma.mk.inj hh
  rw [h.emb n (eq_of_heq hi)]

include h in
theorem unique (n : ℕ) (i : K n) {x y : Fin n → ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1)
    (he : q (RelCWComplex.map n (keep n i) x) = q (RelCWComplex.map n (keep n i) y)) :
    x = y := by
  have ho : y ∈ ball 0 1 := by
    rw [mem_ball]
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro hb
    obtain ⟨k,hk,j,z,hz,he'⟩ := h.lower n i _ ⟨y,hb,rfl⟩
    have hh := h.same i j ⟨x,hx,rfl⟩ hz (he.trans he'.symm)
    exact hk.ne (Sigma.mk.inj hh).1.symm
  exact (RelCWComplex.map n (keep n i)).injOn (by rwa [RelCWComplex.source_eq])
    (by rwa [RelCWComplex.source_eq]) (h.inj n i n i _ _ ⟨x,hx,rfl⟩ ⟨y,ho,rfl⟩ he)

/-- The induced characteristic chart of a retained cell. -/
def chart (n : ℕ) (i : K n) : PartialEquiv (Fin n → ℝ) Y :=
  Set.InjOn.toPartialEquiv (q ∘ RelCWComplex.map n (keep n i)) (ball 0 1)
    (fun _ hx _ hy he => h.unique n i hx (ball_subset_closedBall hy) he)

theorem chart_continuous (n : ℕ) (i : K n) :
    ContinuousOn (h.chart n i) (closedBall 0 1) :=
  q.continuous.comp_continuousOn (RelCWComplex.continuousOn n (keep n i))

theorem inverse_continuous [T2Space Y] (n : ℕ) (i : K n) :
    ContinuousOn (h.chart n i).symm (h.chart n i).target :=
  CellChart.inverse (h.chart n i) rfl (h.chart_continuous n i) (h.unique n i)

theorem separate :
    (univ : Set (Σ n, K n)).PairwiseDisjoint (fun z => h.chart z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,i⟩ _ ⟨k,j⟩ _ hn
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hn (h.same i j ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he.symm)

theorem frontier (n : ℕ) (i : K n) :
    MapsTo (h.chart n i) (sphere 0 1)
      (⋃ k, ⋃ (_ : k < n), ⋃ j, h.chart k j '' closedBall 0 1) := by
  intro z hz
  obtain ⟨k,hk,j,_,⟨w,hw,rfl⟩,he⟩ := h.lower n i _ ⟨z,hz,rfl⟩
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr
    ⟨j,w,ball_subset_closedBall hw,he⟩⟩⟩

theorem covers : (⋃ n, ⋃ i, h.chart n i '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨x,rfl⟩ := h.onto y
  obtain ⟨n,i,_,⟨w,hw,rfl⟩,he⟩ := h.cover x
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,w,ball_subset_closedBall hw,he⟩⟩

include h in
theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (K n) :=
  Filter.eventually_atTop.mpr ⟨3,fun n hn => h.dim n hn⟩

variable [T2Space Y]

/-- The resulting CW complex whose cells are the retained indices. -/
@[instance_reducible] def cw : CWComplex (univ : Set Y) :=
  CWComplex.mkFinite _ K h.chart h.eventually_empty h.finite
    (fun _ _ => rfl) h.chart_continuous h.inverse_continuous h.separate h.frontier h.covers

theorem finiteCW : letI := h.cw; CWComplex.Finite (univ : Set Y) := by
  let := h.cw
  exact { eventually_isEmpty_cell := h.eventually_empty, finite_cell := h.finite }

theorem dimCW : letI := h.cw; CyclicTowers.Topology.DimLETwo (univ : Set Y) :=
  h.dim

theorem map_eq (n : ℕ) (i : K n) (z : Fin n → ℝ) (_hz : z ∈ closedBall 0 1) :
    letI := h.cw
    RelCWComplex.map (C := (univ : Set Y)) n i z = q (RelCWComplex.map n (keep n i) z) := rfl

theorem openCell_eq (n : ℕ) (i : K n) :
    letI := h.cw
    RelCWComplex.openCell (C := (univ : Set Y)) n i =
      q '' RelCWComplex.openCell n (keep n i) :=
  (Set.image_image q (RelCWComplex.map n (keep n i)) (ball 0 1)).symm

theorem cellFrontier_eq (n : ℕ) (i : K n) :
    letI := h.cw
    RelCWComplex.cellFrontier (C := (univ : Set Y)) n i =
      q '' RelCWComplex.cellFrontier n (keep n i) :=
  (Set.image_image q (RelCWComplex.map n (keep n i)) (sphere 0 1)).symm

end RetainedCW
end WhiteheadDirect
