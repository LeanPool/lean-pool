/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Kinds

/-! # The angles along one polygon

The turning of the boundary curves in Lemma 3.2. Let a polygon have `m`
corners. If it is the outer one, the angles of the region at its corners add up to `π (m - 2)`; if
it is a hole, they add up to `π (m + 2)`. For the proof, the inside of this polygon is triangulated
alone. -/

@[expose] public section

open Filter Topology Real

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Tiling

variable {O : Loops V} {I : Finset V}

/-- the triangulation of the inside of one polygon is connected -/
theorem conn_one (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (h1 : O.One I) : T.Conn := by
  intro d hd
  have hB := part_comp T d
  refine Finset.Subset.antisymm hB.sub fun e he => ?_
  have h2 := h1 (fun v => v ∈ crn (T.comp d)) (fun v => propext (hB.crn_inv hI hr v)) d.1 e.1
    ⟨mem_I hr hd, mem_I hr he⟩
  have h3 : e.1 ∈ crn (T.comp d) := by rw [← h2]; exact mem_crn.2 ⟨d, self_comp hd, rfl⟩
  obtain ⟨g, hg, hge⟩ := mem_crn.1 h3
  exact hB.one_run hI hr hg he hge

/-- **The angles of a simple polygon with `m` corners add up to `π (m - 2)`.** -/
theorem sum_one (hr : Rim O.p (O.W Finset.univ)) (T : Tiling O.p (O.W Finset.univ))
    (h1 : O.One Finset.univ) [Nonempty V] : ∑ v, T.tot v = π * (Fintype.card V - 2) := by
  have hI : ∀ v, O.σ v ∈ (Finset.univ : Finset V) ↔ v ∈ (Finset.univ : Finset V) := by simp
  have h2 := count hI hr T (conn_one hI hr T h1) Finset.univ_nonempty (fun _ => ()) (fun _ => rfl)
    fun g hg u v _ => h1 g hg u v ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have h3 : (Finset.univ.image fun _ : V => ()).card = 1 := by
    rw [Finset.image_const Finset.univ_nonempty]; rfl
  rw [h3, Finset.card_univ] at h2
  have h4 : (T.D.card : ℝ) + 12 = 6 * 1 + 3 * Fintype.card V := by exact_mod_cast h2
  rw [sum_tot, show (T.D.card : ℝ) = 3 * (Fintype.card V - 2) by linarith]; ring

end Tiling

namespace Loops

variable (O : Loops V) {J : Finset V}

/-- the polygons with corners in `J` alone, with the corners in `J` as their type of corners -/
def only (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) : Loops J where
  p v := O.p v
  σ := Equiv.Perm.subtypePerm (p := (· ∈ J)) O.σ hJ
  inj _ _ h := Subtype.ext (O.inj h)
  two v h := O.two v (congrArg Subtype.val h)
  on u v h := (O.on u v h).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  dis u v h := O.dis u v fun e => h (Subtype.ext e)

omit [DecidableEq V] [Fintype V] in
theorem only_σ (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (v : J) :
    ((O.only hJ).σ v : V) = O.σ v := rfl

omit [DecidableEq V] [Fintype V] in
theorem only_symm (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (v : J) :
    ((O.only hJ).σ.symm v : V) = O.σ.symm v := by
  classical
  rw [Equiv.eq_symm_apply, ← only_σ O hJ, Equiv.apply_symm_apply]

theorem wind_only (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (x : Pt) :
    wind (O.only hJ).p (ind ((O.only hJ).W Finset.univ)) x = wind O.p (ind (O.W J)) x := by
  rw [wind_W, wind_W]
  exact Finset.sum_coe_sort J fun v => (cr (O.p v) (O.p (O.σ v)) x : ℚ)

theorem wind_rev (x : Pt) :
    wind O.rev.p (ind (O.rev.W Finset.univ)) x = - wind O.p (ind (O.W Finset.univ)) x := by
  rw [wind_W, wind_W, ← Equiv.sum_comp O.σ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rev_σ, rev_p, Equiv.symm_apply_apply, cr_swap]; push_cast; ring

variable {O}

omit [DecidableEq V] [Fintype V] in
theorem One.only (h : O.One J) (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) :
    (O.only hJ).One Finset.univ := by
  classical
  intro α g hg u v _
  have h1 := h (fun v => if h : v ∈ J then some (g ⟨v, h⟩) else none) (fun v => ?_) u v ⟨u.property,
      v.property⟩
  · simpa using h1
  · by_cases hv : v ∈ J
    · have := hg ⟨v, hv⟩
      simp only [hv, (hJ v).2 hv, dite_true]
      exact congrArg some this
    · have hv' : O.σ v ∉ J := fun h => hv ((hJ v).1 h)
      simp only [hv, hv', dite_false]

omit [DecidableEq V] [Fintype V] in
theorem One.rev (h : O.One J) : O.rev.One J := by
  classical
  intro α g hg u v huv
  refine h g (fun v => ?_) u v huv
  have := hg (O.σ v)
  rw [rev_σ, Equiv.symm_apply_apply] at this
  exact this.symm

end Loops

namespace Tiling

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)} {J : Finset V}

/-- **At the `m` corners of the outer polygon, the angles of the region add up to `π (m - 2)`.** -/
theorem outer_sum (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hJI : J ⊆ I) (hne : J.Nonempty) (h1 : O.One J) (ho : O.Outer J) :
    ∑ v ∈ J, T.tot v = π * (J.card - 2) := by
  have hr' : Rim (O.only hJ).p ((O.only hJ).W Finset.univ) := (O.only hJ).rim (by
    simp only [O.wind_only hJ]; exact ho)
  obtain ⟨T'⟩ := hr'.tiling
  have : Nonempty J := hne.to_subtype
  have h2 := sum_one hr' T' (h1.only hJ)
  rw [Fintype.card_coe] at h2
  rw [← h2, ← Finset.sum_coe_sort J]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hU : ∀ v, (O.only hJ).σ v ∈ (Finset.univ : Finset J) ↔ v ∈ (Finset.univ : Finset J) := by
    simp
  have a1 := tot_lt hI hr T (hJI v.property)
  have a2 := tot_pos hr T (hJI v.property)
  have b1 := tot_lt hU hr' T' (Finset.mem_univ v)
  have b2 := tot_pos hr' T' (Finset.mem_univ v)
  refine eq_of_coe ?_ (by linarith) (by linarith)
  rw [tot_coe hI hr T (hJI v.property), tot_coe hU hr' T' (Finset.mem_univ v)]
  simp only [Loops.only, ← O.only_symm hJ]
  rfl

/-- at a corner of a hole, the angle of the region and the angle inside the hole add up to 360
degrees -/
theorem hole_turn (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hJI : J ⊆ I)
    (hr' : Rim (O.only hJ).rev.p ((O.only hJ).rev.W Finset.univ))
    (T' : Tiling (O.only hJ).rev.p ((O.only hJ).rev.W Finset.univ)) (v : J) :
    T.tot v + T'.tot v = 2 * π := by
  have hU : ∀ v, (O.only hJ).rev.σ v ∈ (Finset.univ : Finset J) ↔ v ∈ (Finset.univ : Finset J) :=
    by simp
  have a1 := tot_lt hI hr T (hJI v.property)
  have a2 := tot_pos hr T (hJI v.property)
  have b1 := tot_lt hU hr' T' (Finset.mem_univ v)
  have b2 := tot_pos hr' T' (Finset.mem_univ v)
  refine eq_of_coe ?_ (by linarith) (by linarith)
  have e1 : ((O.only hJ).rev.σ v : V) = O.σ.symm v := O.only_symm hJ v
  have e2 : ((O.only hJ).rev.σ.symm v : V) = O.σ v := by
    have : (O.only hJ).rev.σ.symm v = (O.only hJ).σ v := by
      rw [Equiv.symm_apply_eq, Loops.rev_σ, Equiv.symm_apply_apply]
    rw [this]; rfl
  have e3 : ∀ u : J, (O.only hJ).rev.p u = O.p u := fun _ => rfl
  rw [Real.Angle.coe_add, tot_coe hI hr T (hJI v.property), tot_coe hU hr' T' (Finset.mem_univ v),
    Real.Angle.coe_two_pi, e3, e3, e3, e1, e2]
  abel

/-- **At the `m` corners of a hole, the angles of the region add up to `π (m + 2)`.** -/
theorem hole_sum (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hJI : J ⊆ I) (hne : J.Nonempty) (h1 : O.One J) (ho : O.Hole J) :
    ∑ v ∈ J, T.tot v = π * (J.card + 2) := by
  have hr' : Rim (O.only hJ).rev.p ((O.only hJ).rev.W Finset.univ) := (O.only hJ).rev.rim (by
    simp only [Loops.wind_rev, O.wind_only hJ]
    filter_upwards [ho] with y hy
    rcases hy with h | h <;> rw [h] <;> norm_num)
  obtain ⟨T'⟩ := hr'.tiling
  have : Nonempty J := hne.to_subtype
  have h2 := sum_one hr' T' (Loops.One.rev (h1.only hJ))
  rw [Fintype.card_coe] at h2
  have h3 : ∑ v : J, (T.tot v + T'.tot v) = ∑ v : J, 2 * π :=
    Finset.sum_congr rfl fun v _ => hole_turn hI hr T hJ hJI hr' T' v
  rw [Finset.sum_add_distrib, h2, Finset.sum_coe_sort J fun v => T.tot v, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h3
  linarith

end Tiling

end VertexGuards
