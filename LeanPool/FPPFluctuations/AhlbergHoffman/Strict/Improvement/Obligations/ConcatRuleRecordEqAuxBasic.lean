/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadRecord

/-!
# Relabeling of occurrence indices in a road record

Source: Part V, Definition 3.2 and Section 3.3. Two parametrized walks whose vertices and nominal
clocks agree after an integer
shift of the occurrence coordinate, on an integer window containing the first hit of `a` and the end
of the sublevel
set of `b`, have the same record on `[a, b]`: the vertex pairs, the edge fractions `u - i`, `v - i`
and the clock
samples on the edge pieces do not change.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleRecordEqAux

open AhlbergHoffman.Strict

/-- The microscopic position at an occurrence coordinate is invariant under an integer relabeling
that matches the
vertices on a window containing the coordinate. -/
theorem walkPoint_eq_of_shift (p q : ParametrizedWalk) (Δ lo hi : ℤ)
    (hv : ∀ i : ℤ, lo ≤ i → i ≤ hi → p.val.1 i = q.val.1 (i - Δ))
    (u' : ℝ) (hlo : (lo : ℝ) ≤ u' + Δ) (hhi : u' + Δ ≤ hi) :
    walkPoint p (u' + Δ) = walkPoint q u' := by
  unfold walkPoint
  have hfl : ⌊u' + (Δ : ℝ)⌋ = ⌊u'⌋ + Δ := Int.floor_add_intCast u' Δ
  simp only [hfl]
  have hlo' : lo ≤ ⌊u'⌋ + Δ := by
    rw [← hfl]
    exact Int.le_floor.mpr hlo
  have hfr : u' + (Δ : ℝ) - ((⌊u'⌋ + Δ : ℤ) : ℝ) = u' - (⌊u'⌋ : ℝ) := by push_cast; ring
  rw [hfr]
  have e0 : p.val.1 (⌊u'⌋ + Δ) = q.val.1 ⌊u'⌋ := by
    have := hv (⌊u'⌋ + Δ) hlo' (by
      have h1 : ((⌊u'⌋ + Δ : ℤ) : ℝ) ≤ u' + Δ := by push_cast; linarith [Int.floor_le u']
      have h2 : ((⌊u'⌋ + Δ : ℤ) : ℝ) ≤ hi := h1.trans hhi
      exact_mod_cast h2)
    simpa using this
  by_cases hf : u' - (⌊u'⌋ : ℝ) = 0
  · rw [hf]
    simp [e0]
  · have hlt : (⌊u'⌋ : ℝ) < u' := lt_of_le_of_ne (Int.floor_le u') (fun h => hf (by linarith))
    have h3 : ((⌊u'⌋ + Δ : ℤ) : ℝ) < hi := by push_cast; linarith
    have h4 : ⌊u'⌋ + Δ + 1 ≤ hi := by
      have : ⌊u'⌋ + Δ < hi := by exact_mod_cast h3
      omega
    have e1 : p.val.1 (⌊u'⌋ + Δ + 1) = q.val.1 (⌊u'⌋ + 1) := by
      have := hv (⌊u'⌋ + Δ + 1) (by omega) h4
      have e : ⌊u'⌋ + Δ + 1 - Δ = ⌊u'⌋ + 1 := by ring
      rw [e] at this
      exact this
    rw [e0, e1]

/-- One entry of a record: the edge occurrence `i` restricted to the nominal window `[u, v]`, when
nonempty.
-/
noncomputable def pieceData (p : ParametrizedWalk) (i : ℤ) (u v : ℝ) :
    Option (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ)) :=
  if u < v then
    some ((p.val.1 i, p.val.1 (i + 1)), (u - i, v - i),
      ⟨fun t => p.val.2 (u + (t : ℝ) * (v - u)), p.val.2.continuous.comp (by fun_prop)⟩)
  else none

/-- The record of a window, unfolded into the end points `l`, `r` and the list of entries. -/
theorem roadRecord_eq_pieces (p : ParametrizedWalk) (a b : ℝ) (hab : a ≤ b) (l r : ℝ)
    (hl : l = cutParameter p a) (hr : r = sSup {u : ℝ | p.val.2 u ≤ b}) :
    roadRecord p a b hab = ((walkPoint p l, walkPoint p r),
      (List.range ((⌈r⌉ - ⌊l⌋).toNat + 1)).filterMap fun k =>
        let i : ℤ := ⌊l⌋ + k
        pieceData p i (max l i) (min r ((i : ℝ) + 1))) := by
  subst hl hr
  unfold roadRecord pieceData
  rfl

/-- One entry of the record: the data attached to an occurrence index `j` of `q` and to `j + Δ` of
`p` agree.
-/
theorem pieceData_eq_of_shift (p q : ParametrizedWalk) (Δ lo hi j : ℤ) (u v u' v' : ℝ)
    (hv : ∀ i : ℤ, lo ≤ i → i ≤ hi → p.val.1 i = q.val.1 (i - Δ))
    (hc : ∀ w : ℝ, (lo : ℝ) ≤ w → w ≤ hi → p.val.2 w = q.val.2 (w - Δ))
    (hu : u = u' + Δ) (hv' : v = v' + Δ)
    (hjlo : lo ≤ j + Δ) (hu_lo : (lo : ℝ) ≤ u) (hv_hi : v ≤ hi) (hju : (j : ℝ) ≤ u') :
    pieceData p (j + Δ) u v = pieceData q j u' v' := by
  subst hu hv'
  unfold pieceData
  by_cases h : u' < v'
  · have h' : u' + Δ < v' + Δ := by linarith
    simp only [h, h', ↓reduceIte]
    have hcast : ((j + Δ : ℤ) : ℝ) = (j : ℝ) + Δ := by push_cast; ring
    have hjhi : j + Δ + 1 ≤ hi := by
      have h3 : ((j + Δ : ℤ) : ℝ) < hi := by
        rw [hcast]; linarith
      have : j + Δ < hi := by exact_mod_cast h3
      omega
    have e0 : p.val.1 (j + Δ) = q.val.1 j := by
      have := hv (j + Δ) hjlo (by omega)
      have e : j + Δ - Δ = j := by ring
      rw [e] at this
      exact this
    have e1 : p.val.1 (j + Δ + 1) = q.val.1 (j + 1) := by
      have := hv (j + Δ + 1) (by omega) hjhi
      have e : j + Δ + 1 - Δ = j + 1 := by ring
      rw [e] at this
      exact this
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨⟨e0, e1⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hcast]; ring
    · rw [hcast]; ring
    · ext t
      simp only [ContinuousMap.coe_mk]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hlow : u' + Δ ≤ u' + Δ + (t : ℝ) * (v' + Δ - (u' + Δ)) := by
        nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ v' + Δ - (u' + Δ))]
      have hupp : u' + Δ + (t : ℝ) * (v' + Δ - (u' + Δ)) ≤ v' + Δ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : (0 : ℝ) ≤ v' + Δ - (u' + Δ))]
      have key := hc (u' + Δ + (t : ℝ) * (v' + Δ - (u' + Δ))) (by linarith) (by linarith)
      rw [key]
      congr 1
      ring
  · have h' : ¬ (u' + Δ < v' + Δ) := by
      intro h2; exact h (by linarith)
    simp only [h, h', ↓reduceIte]

/-- The record of a window is unchanged by an integer relabeling of the occurrence indices that
matches the vertices
and the clock on an integer window containing the first hit of `a` and the end of the sublevel set
  of `b`. -/
theorem roadRecord_eq_of_shift (p q : ParametrizedWalk) (a b : ℝ) (hab : a ≤ b) (Δ lo hi : ℤ)
    (hl : cutParameter p a = cutParameter q a + Δ)
    (hr : sSup {u : ℝ | p.val.2 u ≤ b} = sSup {u : ℝ | q.val.2 u ≤ b} + Δ)
    (hl_lo : (lo : ℝ) ≤ cutParameter p a) (hl_hi : cutParameter p a ≤ hi)
    (hr_lo : (lo : ℝ) ≤ sSup {u : ℝ | p.val.2 u ≤ b}) (hr_hi : sSup {u : ℝ | p.val.2 u ≤ b} ≤ hi)
    (hv : ∀ i : ℤ, lo ≤ i → i ≤ hi → p.val.1 i = q.val.1 (i - Δ))
    (hc : ∀ w : ℝ, (lo : ℝ) ≤ w → w ≤ hi → p.val.2 w = q.val.2 (w - Δ)) :
    roadRecord p a b hab = roadRecord q a b hab := by
  rw [roadRecord_eq_pieces p a b hab _ _ rfl rfl, roadRecord_eq_pieces q a b hab _ _ rfl rfl]
  generalize cutParameter p a = l at hl hl_lo hl_hi ⊢
  generalize cutParameter q a = l' at hl ⊢
  generalize sSup {u : ℝ | p.val.2 u ≤ b} = r at hr hr_lo hr_hi ⊢
  generalize sSup {u : ℝ | q.val.2 u ≤ b} = r' at hr ⊢
  subst hl hr
  have hW1 := walkPoint_eq_of_shift p q Δ lo hi hv l' hl_lo hl_hi
  have hW2 := walkPoint_eq_of_shift p q Δ lo hi hv r' hr_lo hr_hi
  have hfl : ⌊l' + (Δ : ℝ)⌋ = ⌊l'⌋ + Δ := Int.floor_add_intCast l' Δ
  have hce : ⌈r' + (Δ : ℝ)⌉ = ⌈r'⌉ + Δ := Int.ceil_add_intCast r' Δ
  have hlen : ⌈r' + (Δ : ℝ)⌉ - ⌊l' + (Δ : ℝ)⌋ = ⌈r'⌉ - ⌊l'⌋ := by
    rw [hfl, hce]; ring
  rw [hW1, hW2, hlen]
  congr 1
  apply List.filterMap_congr rfl
  intro k hk
  have hk0 : 0 ≤ k := by
    simp only [List.bind_eq_flatMap, List.mem_flatMap] at hk
    obtain ⟨a, -, ha⟩ := hk
    change k ∈ [(a : ℤ)] at ha
    rw [List.mem_singleton] at ha
    rw [ha]
    exact Int.natCast_nonneg a
  simp only []
  rw [hfl]
  have hcast : (((⌊l'⌋ + Δ + k : ℤ)) : ℝ) = ((⌊l'⌋ + k : ℤ) : ℝ) + Δ := by push_cast; ring
  have e : ⌊l'⌋ + Δ + k = (⌊l'⌋ + k) + Δ := by ring
  have hjl : ⌊l'⌋ ≤ ⌊l'⌋ + k := by omega
  rw [e]
  generalize hj : ⌊l'⌋ + k = j at hjl
  have hjlo : lo ≤ j + Δ := by
    have h2 : lo ≤ ⌊l' + (Δ : ℝ)⌋ := Int.le_floor.mpr hl_lo
    omega
  have hju : (j : ℝ) ≤ max l' (j : ℝ) := le_max_right _ _
  have hu_lo : (lo : ℝ) ≤ max (l' + (Δ : ℝ)) ((j + Δ : ℤ) : ℝ) :=
    hl_lo.trans (le_max_left _ _)
  have hv_hi : min (r' + (Δ : ℝ)) (((j + Δ : ℤ) : ℝ) + 1) ≤ hi := (min_le_left _ _).trans hr_hi
  have hcast' : ((j + Δ : ℤ) : ℝ) = (j : ℝ) + Δ := by push_cast; ring
  refine pieceData_eq_of_shift p q Δ lo hi j _ _ _ _ hv hc ?_ ?_ hjlo hu_lo hv_hi hju
  · rw [hcast']; exact max_add_add_right _ _ _
  · have h1 : (j : ℝ) + Δ + 1 = ((j : ℝ) + 1) + Δ := by ring
    rw [hcast', h1]; exact min_add_add_right _ _ _

end AhlbergHoffman.Strict.Improvement.ConcatRuleRecordEqAux
