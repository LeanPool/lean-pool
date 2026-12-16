/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.ProjectedMeet

/-! A short representative with the same image at the origin. Its
conjugation action can be estimated algebraically in the permutation
group, then evaluated using the local multiplication law. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {S T : Finset (Perm (Window L A))}
  {a x y z g w b : Perm (Window L A)} {k i j l m n p r : ℕ}

omit [DecidableEq G] [Fintype (Window L A)] in
theorem conjugate_value (aw : Acts h w 4 22) (ag : Acts h g 4 38)
    (ab : Acts h b 4 38) (eq : atId h w = atId h x) :
    atId h (w⁻¹ * g * w * b) =
      L.total (L.inv (atId h x)) (L.total (L.total (atId h g) (atId h x)) (atId h b)) := by
  have inv := aw.inv (by decide) (r := 18) (by decide) (by decide)
  have gw : Acts h (g * w) 8 12 := ag.mul aw (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have gwb : Acts h (g * w * b) 12 4 := gw.mul ab (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [mul_assoc w⁻¹, mul_assoc w⁻¹, inv.total gwb.loc (by decide) (by decide),
    aw.inv_point (by decide) (by decide) (by decide), gw.total ab.loc (by decide) (by decide),
    ag.total aw.loc (by decide) (by decide), eq]

/-- Radius of the word ball used when padding the projected product pool. -/
@[irreducible] def projectionPadding : ℕ := 200

/-- Number of projected products tested in the compressed representative. -/
@[irreducible] def projectionTestLength : ℕ := 72

theorem projectionPadding_eq : projectionPadding = 200 := by
  unfold projectionPadding
  rfl

theorem projectionTestLength_eq : projectionTestLength = 72 := by
  unfold projectionTestLength
  rfl

namespace Band
variable (P : Band h S T k i n)
include P

open Classical in
theorem pool (ij : j ≤ i + 4 * projectionPadding) (mn : m ≤ n * k ^ slabExponent + n)
    (rr : r ≤ projectionPadding) (hx : x ∈ Pool S T j m r) : Acts h x 4 38 := by
  have action := P.act
  simp only [← projectionPadding_eq] at action
  exact action x (pool_mono P.s P.t ij mn rr hx)

open Classical in
theorem spin (ij : j ≤ i + 4 * projectionPadding) (mn : m ≤ n * k ^ slabExponent + n)
    (hx : x ∈ (Gap.spin S T j) ^ m) : Acts h x 4 38 :=
  P.pool ij mn (Nat.zero_le _) (mem_mul.mpr ⟨_, hx, 1, one_mem_pow P.s.unit, mul_one _⟩)

open Classical in
theorem padded (hx : x ∈ S ^ r) (le : r ≤ projectionPadding) : Acts h x 4 38 :=
  P.pool (j := i) (m := 0) (Nat.le_add_right _ _) (by omega) le (mem_mul.mpr
    ⟨1, one_mem_pow (spin_alpha P.s P.t i).unit, x, hx, one_mul _⟩)

open Classical in
theorem representative
    (ha : a ∈ (Gap.spin S T (i + 4 * projectionPadding)) ^ (n * k ^ slabExponent))
    (hx : x ∈ S ^ projectionPadding) :
    ∃ w, Acts h w 4 22 ∧ atId h w = atId h (a * x) ∧
      ∀ g ∈ T, ∀ m : ℕ,
        w⁻¹ * g ^ m * w ∈ (Gap.spin S T (i + 3 * projectionPadding)) ^ (4 * n + m) := by
  have growth := P.grow
  simp only [← projectionPadding_eq] at growth
  obtain ⟨y, hy, z, hz, e⟩ := pool_meet P.s P.t (i := i) (Nat.le_add_right _ _) growth ha
  have short {p} (hp : p ∈ Pool S T i n projectionPadding) : Acts h p 4 38 :=
    P.pool (by omega) (by omega) le_rfl hp
  have spinAction := P.spin le_rfl (by omega) ha
  have paddedAction : Acts h x 4 38 := by
    apply P.padded (r := projectionPadding) _ le_rfl
    with_reducible exact hx
  have ag := agree_right spinAction (short hy) (short hz) paddedAction e
  have product : a * x ∈ Pool S T (i + 4 * projectionPadding) (n * k ^ slabExponent)
      projectionPadding := by
    apply mul_mem_mul
    · exact ha
    · with_reducible exact hx
  have ax := P.pool le_rfl (Nat.le_add_right _ _) le_rfl product
  refine ⟨z * y⁻¹ * x, ⟨ag.2 ▸ ax.loc, ag.1.app⟩, ag.2.symm,?_⟩
  obtain ⟨u, hu, v, hv, w, hw, eq⟩ := pool_form P.s P.t (r := projectionPadding) hy hz
  rw [eq]
  intro g hg m
  refine compressed_conj (R := projectionPadding) (i := i) (n := n) P.s P.t hu ?_ hw ?_ hg m
  · with_reducible exact hv
  · with_reducible exact hx

open Classical in
theorem short_conj (room : 2 * projectionTestLength * p ≤ n * k ^ slabExponent)
    (hx : x ∈ (slab S T (i + 3 * projectionPadding) 1 p) ^ projectionTestLength) :
    ∃ w, Acts h w 4 22 ∧ atId h w = atId h x ∧
      ∀ g ∈ T, ∀ m : ℕ,
        w⁻¹ * g ^ m * w ∈ (Gap.spin S T (i + 3 * projectionPadding)) ^ (4 * n + m) := by
  have radius : projectionTestLength * 1 ≤ projectionPadding := by
    rw [projectionTestLength_eq, projectionPadding_eq]
    decide
  have subset := slab_pool P.s P.t (i := i) (k := projectionTestLength) (r := 1) (p := p)
    (R := projectionPadding) radius room
  have member : x ∈ Pool S T (i + 4 * projectionPadding) (n * k ^ slabExponent)
      projectionPadding := by
    apply @subset x
    with_reducible exact hx
  obtain ⟨v, hv, r, hr, rfl⟩ := mem_mul.mp member
  apply P.representative hv
  with_reducible exact hr

end Band

end BGT.Root
