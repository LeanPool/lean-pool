/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Strip walks are preserved by composition, reversal, and loop erasure. An interior
column gives a short connecting path between any two vertices of a strip of width at least two. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- Concatenating strip walks stays inside the same strip. -/
theorem IsStripWalk.append {a b : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hp : IsStripWalk a b p) (hq : IsStripWalk a b q) : IsStripWalk a b (p.append q) := by
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  exact hd.elim (hp d) (hq d)

/-- Reversing a strip walk preserves its unoriented edges. -/
theorem IsStripWalk.reverse {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsStripWalk a b p) : IsStripWalk a b p.reverse := by
  intro d hd
  have hm := hp d.symm (Walk.mem_darts_reverse.mp hd)
  simpa only [Dart.edge_symm] using hm

/-- Loop erasure only uses darts of the original walk. -/
theorem IsStripWalk.bypass {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsStripWalk a b p) : IsStripWalk a b p.bypass :=
  fun d hd => hp d (p.darts_bypass_subset_darts hd)

private theorem stripEdgeSet_of_endpoints {a b : ℤ} (d : (latticeGraph 1).Dart)
    (hx : InStrip a b d.fst) (hy : InStrip a b d.snd)
    (hface : ∀ c ∈ ({a, b} : Set ℤ), d.fst.1 = c → d.snd.1 ≠ c) :
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b := by
  refine ⟨fun x hx' => ?_, ?_⟩
  · rcases Sym2.mem_iff.mp hx' with rfl | rfl
    · exact hx
    · exact hy
  · rintro ⟨c, hc, heq⟩
    exact hface c hc (heq _ (Sym2.mem_mk_left _ _)) (heq _ (Sym2.mem_mk_right _ _))

private theorem exists_stripLongitudinal {a b : ℤ} (x : Vertex 1) (c : ℤ)
    (hx : InStrip a b x) (hc : a ≤ c ∧ c ≤ b) :
    ∃ p : (latticeGraph 1).Walk x (c, x.2), IsStripWalk a b p ∧ (p.length : ℤ) = |x.1 - c| := by
  obtain ⟨p, hlen, hs⟩ := exists_longitudinal_walk x c
  refine ⟨p, ?_, hlen⟩
  intro d hd
  have hfst := hs _ (p.dart_fst_mem_support_of_mem_darts hd)
  have hsnd := hs _ (p.dart_snd_mem_support_of_mem_darts hd)
  have hmin : a ≤ min x.1 c := le_min hx.1 hc.1
  have hmax : max x.1 c ≤ b := max_le hx.2 hc.2
  refine stripEdgeSet_of_endpoints d ⟨hmin.trans hfst.2.1, hfst.2.2.trans hmax⟩
    ⟨hmin.trans hsnd.2.1, hsnd.2.2.trans hmax⟩ fun z _ hf hg => ?_
  exact d.adj.ne (Prod.ext (hf.trans hg.symm) (hfst.1.trans hsnd.1.symm))

private theorem exists_stripTransverse {a b c : ℤ} (s t : Fin 1 → ℤ)
    (ha : a < c) (hb : c < b) :
    ∃ p : (latticeGraph 1).Walk (c, s) (c, t),
      IsStripWalk a b p ∧ (p.length : ℤ) = ∑ j, |s j - t j| := by
  have hn : 0 ≤ ∑ j, |s j - t j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨p, hl, hs⟩ := exists_transverse_walk t (∑ j, |s j - t j|).toNat
    ((c, s) : Vertex 1) (Int.toNat_of_nonneg hn).symm
  refine ⟨p, ?_, hl.trans (Int.toNat_of_nonneg hn)⟩
  intro d hd
  have hfst := hs _ (p.dart_fst_mem_support_of_mem_darts hd)
  have hsnd := hs _ (p.dart_snd_mem_support_of_mem_darts hd)
  refine stripEdgeSet_of_endpoints d ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    fun z hz hf _ => ?_
  rcases hz with hz | hz
  · change z = a at hz
    omega
  · have hz' : z = b := hz
    omega

/-- The prescribed connecting path of lattice.tex l.134: at most `‖v − u‖₁ + 2` edges. -/
theorem exists_isStripWalk_isPath_length_le {a b : ℤ} (hab : a + 2 ≤ b) {u v : Vertex 1}
    (hu : InStrip a b u) (hv : InStrip a b v) :
    ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
      p.length ≤ l1Norm (v - u) + 2 := by
  classical
  obtain ⟨c, hca, hcb, hclose⟩ : ∃ c : ℤ, a < c ∧ c < b ∧ |u.1 - c| ≤ 1 := by
    obtain ⟨hua, hub⟩ := hu
    by_cases ha : u.1 = a
    · exact ⟨a + 1, by omega, by omega, by rw [abs_of_nonpos (by omega)]; omega⟩
    by_cases hb : u.1 = b
    · exact ⟨b - 1, by omega, by omega, by rw [abs_of_nonneg (by omega)]; omega⟩
    exact ⟨u.1, by omega, by omega, by simp⟩
  obtain ⟨p, hp, hpLen⟩ := exists_stripLongitudinal u c hu ⟨hca.le, hcb.le⟩
  obtain ⟨q, hq, hqLen⟩ := exists_stripTransverse u.2 v.2 hca hcb
  obtain ⟨r, hr, hrLen⟩ := exists_stripLongitudinal v c hv ⟨hca.le, hcb.le⟩
  let walk := (p.append q).append r.reverse
  have hwalk : IsStripWalk a b walk := (hp.append hq).append hr.reverse
  refine ⟨walk.bypass, hwalk.bypass, walk.bypass_isPath,
    walk.length_bypass_le_length.trans ?_⟩
  have hdetour : |v.1 - c| ≤ |v.1 - u.1| + |u.1 - c| := by
    rw [← sub_add_sub_cancel v.1 u.1 c]
    exact abs_add_le _ _
  have hnorm : (l1Norm (v - u) : ℤ) = |v.1 - u.1| + ∑ j, |u.2 j - v.2 j| := by
    simp only [l1Norm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Nat.cast_add,
      Int.natCast_natAbs, Fin.sum_univ_one]
    rw [abs_sub_comm (v.2 0) (u.2 0)]
  have hlen : (walk.length : ℤ) = |u.1 - c| + (∑ j, |u.2 j - v.2 j|) + |v.1 - c| := by
    simp only [walk, Walk.length_append, Walk.length_reverse, Nat.cast_add, hpLen, hqLen, hrLen]
  omega

end FPPLattice
