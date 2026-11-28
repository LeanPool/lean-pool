/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
module

public import LeanPool.CircularArcChoosability.Main
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tao's Theorem 1.1 in the language of the paper (arXiv:2611.20947v1)

Restated from the paper's text without the project's encodings: "For every circular-arc graph
`G`, `χ(G) = χ_L(G)`." Here:
* a circular-arc graph is the intersection graph of a finite SET of nonempty closed arcs of the
  circle `AddCircle (1 : ℝ)`, so distinct vertices carry distinct arcs;
* a closed arc is the image of a closed interval `[a, a + ℓ]` (`ℓ ≥ 0`) under `ℝ → ℝ / ℤ`;
* `χ` is Mathlib's `SimpleGraph.chromaticNumber`;
* `χ_L` is the least `k` for which every `k`-list assignment has a proper list colouring (lists of
  naturals, colourings as plain functions).

`isKChoosable_of_colorable` allows repeated arcs (an indexed family), which is slightly more
general; the injectivity hypothesis is simply dropped when applying it.
-/

@[expose] public section

open SimpleGraph

namespace CircularArcChoosability

/-- The closed arc of `ℝ / ℤ` covered by `[a, a + ℓ]`. -/
def closedArc (a ℓ : ℝ) : Set (AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a (a + ℓ)

/-- `G` is the intersection graph of a (finite) SET of nonempty closed arcs: distinct vertices
carry distinct arcs, as in the paper. -/
def IsCAGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a ℓ : V → ℝ, (∀ v, 0 ≤ ℓ v) ∧ Function.Injective (fun v => closedArc (a v) (ℓ v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (closedArc (a u) (ℓ u) ∩ closedArc (a v) (ℓ v)).Nonempty)

/-- `G` is `k`-choosable (plain functions as colourings). -/
def Choosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The list chromatic number. -/
noncomputable def chiL {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Choosable G k}

theorem mem_closedArc_iff (a ℓ x : ℝ) (_hℓ : 0 ≤ ℓ) :
    (x : AddCircle (1 : ℝ)) ∈ closedArc a ℓ ↔ Int.fract (x - a) ≤ ℓ := by
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, hyx⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 hyx)
    have hxy : x - a = (y - a) + n := by simp at hn; linarith
    rw [hxy, Int.fract_add_intCast]
    have h0 : (0 : ℝ) ≤ ⌊y - a⌋ := Int.cast_nonneg (Int.floor_nonneg.2 (by linarith))
    unfold Int.fract; linarith
  · intro h
    refine ⟨a + Int.fract (x - a), ⟨by linarith [Int.fract_nonneg (x - a)], by linarith⟩, ?_⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨⌊x - a⌋, by simp only [zsmul_eq_mul, mul_one]; unfold Int.fract; ring⟩

theorem isCAGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsCAGraph G → IsCircularArcGraph G := by
  rintro ⟨a, ℓ, hℓ, -, h⟩
  refine ⟨a, ℓ, hℓ, fun u v huv => (h u v huv).trans ?_⟩
  constructor
  · rintro ⟨p, hu, hv⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
    exact ⟨x, (mem_closedArc_iff _ _ _ (hℓ u)).1 hu, (mem_closedArc_iff _ _ _ (hℓ v)).1 hv⟩
  · rintro ⟨x, hu, hv⟩
    exact ⟨x, (mem_closedArc_iff _ _ _ (hℓ u)).2 hu, (mem_closedArc_iff _ _ _ (hℓ v)).2 hv⟩

/-- **Tao, Theorem 1.1.** For every (finite) circular-arc graph `G`, `χ(G) = χ_L(G)`. -/
theorem tao_theorem_1_1 {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsCAGraph G) :
    G.chromaticNumber = (chiL G : ℕ∞) := by
  have hCA := isCAGraph_iff G hG
  have hcol : ∀ k, G.Colorable k → Choosable G k := fun k hk L hL => by
    obtain ⟨C, hC⟩ := isKChoosable_of_colorable G hCA k hk L hL
    exact ⟨C, hC, fun u v h => C.valid h⟩
  have hch : ∀ k, Choosable G k → G.Colorable k := fun k hk => by
    obtain ⟨c, hc, hp⟩ := hk (fun _ => Finset.range k) (fun _ => Finset.card_range k)
    exact ⟨Coloring.mk (fun v => ⟨c v, Finset.mem_range.1 (hc v)⟩)
      fun h heq => hp _ _ h (congrArg Fin.val heq)⟩
  have hset : {k | Choosable G k} = {k | G.Colorable k} :=
    Set.ext fun k => ⟨hch k, hcol k⟩
  rw [chiL, hset, Colorable.chromaticNumber_eq_sInf (colorable_chromaticNumber_of_fintype G)]

end CircularArcChoosability

