/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Uniqueness of a continuous strict upward crossing

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transition discussion at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_StrictUpcrossingUnique`.

This generic real-analysis lemma expands the topological step omitted from the
source-section argument. It is an agent-written expansion, not a separately stated
manuscript theorem. Strict local signs at every zero, together with continuity,
force a single zero and the corresponding signs on the whole open interval.

The statement uses Mathlib's existing interval and continuity notions.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- A continuous function whose every zero is a strict upward crossing has a unique
anchored zero and strict signs on either side throughout its open interval.

Source: the source TeX §§2.1–2.3, lines 166–250, and lines 269–274;
DAG `G08_StrictUpcrossingUnique`, expanding the source-section crossing argument.

Continuity is required only on `Ioo a b`. Each zero has its own positive radius,
and both local sign implications are restricted to that same open interval.
No derivative, monotonicity, endpoint extension or finiteness of the zero set is
assumed. In particular, a cubic crossing with zero derivative is allowed.

Proof relative to the named DAG dependencies:
1. Suppose x < y are two zeros in I = (a,b). Take the crossing radius delta_x
   at x and put h = min(delta_x,y-x)/2, u = x+h. Then 0 < h < delta_x and
   h < y-x, so x < u < y and g(u) > 0. The interval [u,y] lies in I, so the
   given continuity restricts to that closed interval.
2. Put Z = [u,y] intersect the inverse image of {0} under g. Both [u,y] and
   {0} are closed. Apply `M_G08_ClosedRestrictedPreimage`
   (`ContinuousOn.preimage_isClosed_of_isClosed`) to the restricted continuity:
   Z is closed in the reals. Continuity of g outside I is not needed.
3. By `M_G01T_CompactRealInterval`, [u,y] is compact. By
   `M_G08_CompactClosedSubset`, its closed subset Z is compact. Also y belongs
   to Z, so Z is nonempty.
4. Apply `M_G11_CompactMinimum` to the continuous identity function on Z.
   There is t in Z with t <= z for every z in Z. Thus u <= t <= y, g(t) = 0
   and t is in I. Since g(u) > 0, t is not u and therefore u < t.
5. Take the crossing radius delta_t at t and put k = min(delta_t,t-u)/2,
   v = t-k. Then u < v < t and t-delta_t < v, so g(v) < 0. Apply
   `M_G10_IntermediateValueDescending` to g on [u,v], which lies in I:
   g(v) < 0 < g(u) gives z in [u,v] with g(z) = 0. This z belongs to Z,
   so minimality gives t <= z, whereas z <= v < t. This is a contradiction.
6. Real-order trichotomy now shows that any two zeros in I coincide. The
   anchor c belongs to I and satisfies g(c) = 0, so for r in I, g(r) = 0
   implies r = c. Conversely r = c implies g(r) = 0 by substitution.
7. If c < r in I, take the radius delta_c at c and put
   u = c+min(delta_c,r-c)/2. Then c < u < r and g(u) > 0. If g(r) <= 0,
   `M_G10_IntermediateValueDescending` on [u,r] gives a zero z >= u > c,
   contradicting step 6. Hence 0 < g(r), including exclusion of g(r) = 0.
8. If r < c in I, put v = c-min(delta_c,c-r)/2 using the radius at c.
   Then r < v < c and g(v) < 0. If g(r) >= 0, the same descending IVT on
   [r,v] gives a zero z <= v < c, again contradicting step 6. Thus g(r) < 0.
   At r = c the two strict-side implications have false antecedents.
   Together with steps 6 and 7 this is exactly the stated conjunction.
-/
theorem strictUpcrossingUnique {a b c : ℝ} {g : ℝ → ℝ}
    (hc : c ∈ Ioo a b) (hg : ContinuousOn g (Ioo a b)) (hgc : g c = 0)
    (hcross : ∀ t ∈ Ioo a b, g t = 0 →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ r ∈ Ioo a b, t - δ < r → r < t → g r < 0) ∧
        (∀ r ∈ Ioo a b, t < r → r < t + δ → 0 < g r)) :
    ∀ r ∈ Ioo a b,
      (g r = 0 ↔ r = c) ∧ (r < c → g r < 0) ∧ (c < r → 0 < g r) := by
  -- Choose points in the local sign neighborhoods, still between the given endpoints.
  have right_sign : ∀ x ∈ Ioo a b, g x = 0 →
      ∀ y ∈ Ioo a b, x < y → ∃ u ∈ Ioo x y, 0 < g u := by
    intro x hx hx0 y hy hxy
    obtain ⟨δ, hδ, _, hright⟩ := hcross x hx hx0
    obtain ⟨u, hxu, hu⟩ := exists_between (lt_min hxy (lt_add_of_pos_right x hδ))
    have huy := (lt_min_iff.mp hu).1
    exact ⟨u, ⟨hxu, huy⟩,
      hright u ⟨hx.1.trans hxu, huy.trans hy.2⟩ hxu (lt_min_iff.mp hu).2⟩
  have left_sign : ∀ y ∈ Ioo a b, g y = 0 →
      ∀ x ∈ Ioo a b, x < y → ∃ v ∈ Ioo x y, g v < 0 := by
    intro y hy hy0 x hx hxy
    obtain ⟨δ, hδ, hleft, _⟩ := hcross y hy hy0
    obtain ⟨v, hv, hvy⟩ := exists_between (max_lt hxy (sub_lt_self y hδ))
    have hxv := (max_lt_iff.mp hv).1
    exact ⟨v, ⟨hxv, hvy⟩,
      hleft v ⟨hx.1.trans hxv, hvy.trans hy.2⟩ (max_lt_iff.mp hv).2 hvy⟩
  have interval_subset : ∀ {x y : ℝ}, x ∈ Ioo a b → y ∈ Ioo a b →
      Icc x y ⊆ Ioo a b := by
    intro x y hx hy z hz
    exact ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have no_two : ∀ x ∈ Ioo a b, g x = 0 →
      ∀ y ∈ Ioo a b, g y = 0 → x < y → False := by
    intro x hx hx0 y hy hy0 hxy
    obtain ⟨u, hu, hgu⟩ := right_sign x hx hx0 y hy hxy
    have hui : u ∈ Ioo a b := ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    let Z := Icc u y ∩ g ⁻¹' {0}
    have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
      ((hg.mono (interval_subset hui hy)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨t, ht, hmin⟩ := hZ.exists_isMinOn
      (show Z.Nonempty from ⟨y, ⟨hu.2.le, le_rfl⟩, hy0⟩) continuous_id.continuousOn
    have ht0 : g t = 0 := ht.2
    have hti : t ∈ Ioo a b := interval_subset hui hy ht.1
    have hut : u < t := lt_of_le_of_ne ht.1.1 (by
      intro heq
      exact (ne_of_gt hgu) (heq.symm ▸ ht0))
    obtain ⟨v, hv, hgv⟩ := left_sign t hti ht0 u hui hut
    have hvi : v ∈ Ioo a b := ⟨hui.1.trans hv.1, hv.2.trans hti.2⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hv.1.le
      (hg.mono (interval_subset hui hvi)) ⟨hgv.le, hgu.le⟩
    have htz : t ≤ z := hmin ⟨⟨hz.1, hz.2.trans (hv.2.le.trans ht.1.2)⟩, hz0⟩
    exact (not_lt_of_ge htz) (hz.2.trans_lt hv.2)
  have unique : ∀ r ∈ Ioo a b, g r = 0 → r = c := by
    intro r hr hr0
    rcases lt_trichotomy r c with hrc | hrc | hcr
    · exact (no_two r hr hr0 c hc hgc hrc).elim
    · exact hrc
    · exact (no_two c hc hgc r hr hr0 hcr).elim
  intro r hr
  refine ⟨⟨unique r hr, fun hrc ↦ hrc ▸ hgc⟩, ?_, ?_⟩
  · intro hrc
    obtain ⟨v, hv, hgv⟩ := left_sign c hc hgc r hr hrc
    have hvi : v ∈ Ioo a b := ⟨hr.1.trans hv.1, hv.2.trans hc.2⟩
    by_contra hgr
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hv.1.le
      (hg.mono (interval_subset hr hvi)) ⟨hgv.le, le_of_not_gt hgr⟩
    have hzc := unique z (interval_subset hr hvi hz) hz0
    exact (ne_of_lt (hz.2.trans_lt hv.2)) hzc
  · intro hcr
    obtain ⟨u, hu, hgu⟩ := right_sign c hc hgc r hr hcr
    have hui : u ∈ Ioo a b := ⟨hc.1.trans hu.1, hu.2.trans hr.2⟩
    by_contra hgr
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hu.2.le
      (hg.mono (interval_subset hui hr)) ⟨le_of_not_gt hgr, hgu.le⟩
    have hzc := unique z (interval_subset hui hr hz) hz0
    exact (ne_of_gt (hu.1.trans_le hz.1)) hzc

end Hilbert16
