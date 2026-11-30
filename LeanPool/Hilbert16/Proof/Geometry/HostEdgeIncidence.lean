/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation

/-! # Incidence of closed source edges

Source: §2.1, lines 185–193, and §2.4, lines 269–280. The Jordan edge partition
identifies all possible coincidences of two closed edge points, including the cyclic seam.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostSourceFamily

-- Reuse the cyclic identity from HostCornerOrientation and preserve this module's
-- existing simp interface for incoming edge endpoints.
attribute [simp] next_previous

@[simp] theorem previous_next {s : ℕ} (k : Edge s) :
    previous (ChebyshevGeometry.next k) = k := by
  apply Fin.ext
  simp only [ChebyshevGeometry.next, previous]
  have hk := k.isLt
  have hn : 0 < ChebyshevGeometry.size s := by unfold ChebyshevGeometry.size; omega
  by_cases hz : k.val + 1 = ChebyshevGeometry.size s
  · rw [hz, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show k.val + 1 < ChebyshevGeometry.size s by omega),
      show k.val + 1 + ChebyshevGeometry.size s - 1 =
        k.val + ChebyshevGeometry.size s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

end Hilbert16.HostSourceFamily

namespace Hilbert16.HostSectionGaps
open HostSourceFamily
variable {s : ℕ} (d : HostSourceFamily.Data s)

/-- An open edge avoids every vertex, by the supplied Jordan partition. -/
theorem edgePoint_ne_vertex (e k : Edge s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    edgePoint d e t ≠ vertexPoint d k := by
  intro h
  have heq : d.labeling.geometry.edge e t = d.labeling.geometry.vertex k :=
    (finTwoArrowEquiv ℝ).symm.injective h
  have hm : d.labeling.geometry.edge e t ∈
      ChebyshevData.boundary s \ range d.labeling.geometry.vertex := by
    rw [d.labeling.geometry.edge_partition]
    exact mem_iUnion.mpr ⟨e, ⟨t, ht, rfl⟩⟩
  exact hm.2 ⟨k, heq.symm⟩

/-- Every coincidence of closed source edges is either on the same edge at the same
parameter or at a shared endpoint. Source: §2.1, Jordan contour partition.
Proof: open-edge disjointness handles interior points; the partition excludes all
vertices from an open edge. At endpoints use the cyclic endpoint identities and
vertex injectivity. This also handles the last/first seam. -/
theorem edgePoint_eq_cases {e f : Edge s} {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : edgePoint d e t = edgePoint d f u) :
    (e = f ∧ t = u) ∨
      (t = 0 ∧ u = 1 ∧ e = ChebyshevGeometry.next f) ∨
      (t = 1 ∧ u = 0 ∧ ChebyshevGeometry.next e = f) := by
  have hp : d.labeling.geometry.edge e t = d.labeling.geometry.edge f u :=
    (finTwoArrowEquiv ℝ).symm.injective h
  by_cases ht0 : t = 0
  · subst t
    by_cases hu0 : u = 0
    · subst u
      exact Or.inl ⟨d.labeling.geometry.vertex_injective
        (by simpa only [d.labeling.geometry.edge_start] using hp), rfl⟩
    by_cases hu1 : u = 1
    · subst u
      exact Or.inr (Or.inl ⟨rfl, rfl, d.labeling.geometry.vertex_injective
        (by simpa only [d.labeling.geometry.edge_start, d.labeling.geometry.edge_finish]
          using hp)⟩)
    exact False.elim (edgePoint_ne_vertex d f e
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
      (by simpa only [edgePoint, vertexPoint, d.labeling.geometry.edge_start] using h.symm))
  by_cases ht1 : t = 1
  · subst t
    by_cases hu0 : u = 0
    · subst u
      exact Or.inr (Or.inr ⟨rfl, rfl, d.labeling.geometry.vertex_injective
        (by simpa only [d.labeling.geometry.edge_start, d.labeling.geometry.edge_finish]
          using hp)⟩)
    by_cases hu1 : u = 1
    · subst u
      have he := d.labeling.geometry.vertex_injective
        (by simpa only [d.labeling.geometry.edge_finish] using hp)
      exact Or.inl ⟨by simpa using congrArg previous he, rfl⟩
    exact False.elim (edgePoint_ne_vertex d f (ChebyshevGeometry.next e)
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
      (by simpa only [edgePoint, vertexPoint, d.labeling.geometry.edge_finish] using h.symm))
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact edgePoint_ne_vertex d e f ht'
      (by simpa only [edgePoint, vertexPoint, d.labeling.geometry.edge_start] using h)
  have hu1 : u ≠ 1 := by
    rintro rfl
    exact edgePoint_ne_vertex d e (ChebyshevGeometry.next f) ht'
      (by simpa only [edgePoint, vertexPoint, d.labeling.geometry.edge_finish] using h)
  have hef : e = f := by
    by_contra hn
    exact Set.disjoint_left.mp (d.labeling.geometry.edge_disjoint e f hn)
      ⟨t, ht', rfl⟩ ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩, hp.symm⟩
  subst f
  exact Or.inl ⟨rfl, d.labeling.geometry.edge_injective e ht hu hp⟩

end Hilbert16.HostSectionGaps
