/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Angle
public import LeanPool.VertexGuards.Plane.Sides
public import LeanPool.VertexGuards.Plane.Region

/-! # The angle of the region at a corner

`T.tot v` is the sum of the angles at `v` of all triangles, in radians. It is the difference of the
directions of the two walls at `v`, measured from a suitable direction (`tot_eq`), so modulo 360
degrees it does not depend on the triangulation (`tot_coe`). It lies strictly between 0 and `2 π`
(`tot_pos`, `tot_lt`): this is condition (C3) of Definition 2.1. A set of triangles
that is closed under links contains all triangles at `v` or none (`Part.one_run`). -/

@[expose] public section

open Filter Topology Real

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Tiling

section
variable {p : V → Pt} {W : Finset (V × V)} (T : Tiling p W)

/-- the angle at the first corner of `d` in the triangle on the left of `d` -/
noncomputable def ang (d : V × V) : ℝ := angl (p d.1) (p d.2) (p (T.th d))

/-- the angles at `v` of the triangles in `B` -/
noncomputable def totB (B : Finset (V × V)) (v : V) : ℝ := ∑ d ∈ B with d.1 = v, T.ang d

/-- the angle of the region at `v` -/
noncomputable def tot (v : V) : ℝ := T.totB T.D v

/-- a set of whole triangles that no link leaves -/
structure Part (B : Finset (V × V)) : Prop where
  sub : B ⊆ T.D
  rho : ∀ d ∈ B, T.rho d ∈ B
  lk : ∀ d ∈ B, d.swap ∈ T.D → d.swap ∈ B

variable {T} {B : Finset (V × V)}

omit [Fintype V] in
theorem ang_pos {d : V × V} (hd : d ∈ T.D) : 0 < T.ang d := (angl_mem (T.pos d hd)).1

omit [Fintype V] in
theorem part_all [Finite V] : T.Part T.D := ⟨subset_rfl, fun _ h => rho_mem h, fun _ _ h => h⟩

omit [Fintype V] in
theorem Part.compl [Finite V] (h : T.Part B) : T.Part (T.D \ B) := by
  classical
  refine ⟨Finset.sdiff_subset, fun d hd => ?_, fun d hd hs => ?_⟩
  · have hd := Finset.mem_sdiff.1 hd
    refine Finset.mem_sdiff.2 ⟨rho_mem hd.1, fun h1 => hd.2 ?_⟩
    rw [← rho3 hd.1]; exact h.rho _ (h.rho _ h1)
  · have hd := Finset.mem_sdiff.1 hd
    refine Finset.mem_sdiff.2 ⟨hs, fun h1 => hd.2 ?_⟩
    have := h.lk _ h1 (by rw [Prod.swap_swap]; exact hd.1)
    rwa [Prod.swap_swap] at this

omit [Fintype V] in
/-- Sum over the triangles at `v` a function of the third corner: this is a sum over the sides that
end at `v`. -/
theorem Part.sum_th [Finite V] (h : T.Part B) (v : V) {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ d ∈ B with d.1 = v, f (T.th d) = ∑ d ∈ B with d.2 = v, f d.1 := by
  classical
  refine Finset.sum_nbij' (fun d => T.rho (T.rho d)) T.rho ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hd := Finset.mem_filter.1 hd
    refine Finset.mem_filter.2 ⟨h.rho _ (h.rho _ hd.1), ?_⟩
    rw [rho2 (h.sub hd.1)]; exact hd.2
  · intro d hd
    have hd := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨h.rho _ hd.1, hd.2⟩
  · intro d hd; exact rho3 (h.sub (Finset.mem_filter.1 hd).1)
  · intro d hd; exact rho3 (h.sub (Finset.mem_filter.1 hd).1)
  · intro d hd; rw [rho2 (h.sub (Finset.mem_filter.1 hd).1)]

theorem sum_fst (B : Finset (V × V)) (v : V) (f : V → ℝ) :
    ∑ d ∈ B with d.1 = v, f d.2 = ∑ b, (ind B v b : ℝ) * f b := by
  have h : ∀ b, (ind B v b : ℝ) * f b = if (v, b) ∈ B then f b else 0 := by
    intro b; simp only [ind]; split_ifs <;> simp
  simp only [h]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' Prod.snd (fun b => (v, b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hd
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
  · intro b hb
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).2, rfl⟩
  · rintro ⟨a, b⟩ hd
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hd
    rfl
  · intro b _; rfl
  · intro b _; rfl

theorem sum_snd (B : Finset (V × V)) (v : V) (f : V → ℝ) :
    ∑ d ∈ B with d.2 = v, f d.1 = ∑ b, (ind B b v : ℝ) * f b := by
  have h : ∀ b, (ind B b v : ℝ) * f b = if (b, v) ∈ B then f b else 0 := by
    intro b; simp only [ind]; split_ifs <;> simp
  simp only [h]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' Prod.fst (fun b => (b, v)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hd
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
  · intro b hb
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).2, rfl⟩
  · rintro ⟨a, b⟩ hd
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hd
    rfl
  · intro b _; rfl
  · intro b _; rfl

/-- the differences over the triangles at `v` cancel except at walls -/
theorem Part.sum_diff (h : T.Part B) (v : V) (f : V → ℝ) :
    ∑ d ∈ B with d.1 = v, (f (T.th d) - f d.2) = - ∑ b, (net (ind B) v b : ℝ) * f b := by
  rw [Finset.sum_sub_distrib, h.sum_th v f, sum_fst, sum_snd, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [net]; push_cast; ring

omit [Fintype V] in
/-- the walls of a part -/
theorem Part.net (hW : ∀ a b, (a, b) ∈ W → (b, a) ∉ W) (h : T.Part B) (a b : V) :
    net (ind B) a b = net (ind (W.filter (· ∈ B))) a b := by
  have k : ∀ a b, (a, b) ∈ B → ((b, a) ∈ B ↔ (a, b) ∉ W) := fun a b h1 =>
    ⟨fun h2 => (swap_iff hW (h.sub h1)).1 (h.sub h2), fun h2 => h.lk _ h1 ((swap_iff hW (h.sub
      h1)).2 h2)⟩
  have k1 := k a b
  have k2 := k b a
  have k3 := hW a b
  simp only [VertexGuards.net, ind, Finset.mem_filter]
  by_cases h1 : (a, b) ∈ B <;> by_cases h2 : (b, a) ∈ B <;> by_cases h3 : (a, b) ∈ W <;>
    by_cases h4 : (b, a) ∈ W <;> simp_all

end

section
variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)} {B : Finset (V × V)}

omit [Fintype V] in
theorem mem_wall {v : V} : (v, O.σ v) ∈ O.W I ↔ v ∈ I := by rw [O.mem_W]; simp

theorem wall_D (T : Tiling O.p (O.W I)) (hr : Rim O.p (O.W I)) {v : V} (hv : v ∈ I) : (v, O.σ v) ∈
  T.D :=
  (wall_mem hr.asym (mem_wall.2 hv)).1

theorem mem_I (hr : Rim O.p (O.W I)) {d : V × V} (hd : d ∈ T.D) : d.1 ∈ I := by
  obtain ⟨b, hb⟩ := on_mem hr hd; exact (O.mem_W.1 hb).1

/-- at every corner a part has at most two walls, one that starts there and one that ends there -/
theorem Part.net_eq (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {v : V}
    (hv : v ∈ I) (b : V) : VertexGuards.net (ind B) v b =
      (if b = O.σ v then (if (v, O.σ v) ∈ B then 1 else 0) else 0) -
      (if b = O.σ.symm v then (if (O.σ.symm v, v) ∈ B then 1 else 0) else 0) := by
  have hv' : O.σ.symm v ∈ I := by rw [← hI, Equiv.apply_symm_apply]; exact hv
  have e : ∀ b, v = O.σ b ↔ b = O.σ.symm v := fun b => by rw [Equiv.eq_symm_apply, eq_comm]
  rw [h.net hr.asym]
  simp only [VertexGuards.net, ind, Finset.mem_filter, O.mem_W, hv, true_and, e]
  congr 1
  · by_cases h1 : b = O.σ v
    · subst h1; simp
    · simp [h1]
  · by_cases h1 : b = O.σ.symm v
    · subst h1; simp [hv']
    · simp [h1]

theorem Part.net_eqR (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {v : V}
    (hv : v ∈ I) (b : V) : (VertexGuards.net (ind B) v b : ℝ) =
      (if b = O.σ v then (if (v, O.σ v) ∈ B then 1 else 0) else 0) -
      (if b = O.σ.symm v then (if (O.σ.symm v, v) ∈ B then 1 else 0) else 0) := by
  rw [h.net_eq hI hr hv]; push_cast; congr 1 <;> split_ifs <;> simp

/-- there is a direction at `v` that lies in the angle of no triangle at `v`; it is given by a point
`e` different from `v` -/
theorem exists_out (hr : Rim O.p (O.W I)) {v : V} (hv : v ∈ I) : ∃ e, O.p v ≠ e ∧
    ∀ d ∈ T.D, d.1 = v → ¬ (0 ≤ ccw (O.p v) (O.p d.2) e ∧ 0 ≤ ccw (O.p v) e (O.p (T.th d))) := by
  have h1 : ∀ᶠ y in 𝓝 (O.p v), ∀ d ∈ T.D, d.1 = v → 0 ≤ ccw (O.p v) (O.p d.2) y →
      0 ≤ ccw (O.p v) y (O.p (T.th d)) → y ∈ T.cl d := by
    rw [Filter.eventually_all_finset]
    intro d hd
    by_cases h : d.1 = v
    · subst h
      filter_upwards [cone_near (T.pos d hd)] with y hy _ using hy
    · exact Eventually.of_forall fun y h2 => (h h2).elim
  obtain ⟨U, hU, ho, hvU⟩ := mem_nhds_iff.1 h1
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := O.p (O.σ v)) (ho.mem_nhds hvU)
  have hmo : s • O.p v + t • O.p (O.σ v) ∈ openSegment ℝ (O.p v) (O.p (O.σ v)) := ⟨s, t, hs, ht,
    hst, rfl⟩
  have n1 : (GmL (O.p (O.σ v)) (O.p v) (s • O.p v + t • O.p (O.σ v))).NeBot :=
    gmL_neBot (O.pne v).symm (by rw [ccw_swap, ccw_seg (openSegment_subset_segment _ _ _ hmo),
      neg_zero])
  have h2 : ∀ᶠ y in Al, ∀ d ∈ T.D, y ∈ T.cl d → wind O.p (ind (O.W I)) y = 1 := by
    rw [Filter.eventually_all_finset]
    intro d hd
    obtain ⟨k1, k2, k3⟩ := ne_of_ccw (T.pos d hd).ne'
    filter_upwards [one_op hr hd, ae_off k1, ae_off k2, ae_off k3] with y h3 h4 h5 h6 h7
    exact h3 ⟨lt_of_le_of_ne h7.1 h4.symm, lt_of_le_of_ne h7.2.1 h5.symm, lt_of_le_of_ne h7.2.2
      h6.symm⟩
  have h3 : ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) (s • O.p v + t • O.p (O.σ v)), y ∈ U :=
    mem_inf_of_left (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm))
  obtain ⟨y, e1, ⟨e2, e3⟩, e4⟩ := (((hr.sides (mem_wall.2 hv) hmo).2).and
    (((h2.and (ae_ne (O.p v))).filter_mono inf_le_right).and h3)).exists
  refine ⟨y, e3.symm, fun d hd hdv h3 => ?_⟩
  have := e2 d hd (hU e4 d hd hdv h3.1 h3.2)
  rw [e1] at this
  exact zero_ne_one this

/-- the angle of a part at `v`, as a difference of directions -/
theorem Part.totB_eq (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {v : V}
    (hv : v ∈ I) {e : Pt} (he : O.p v ≠ e) (hout : ∀ d ∈ T.D, d.1 = v →
      ¬ (0 ≤ ccw (O.p v) (O.p d.2) e ∧ 0 ≤ ccw (O.p v) e (O.p (T.th d)))) :
    T.totB B v = (if (O.σ.symm v, v) ∈ B then dir (O.p v) e (O.p (O.σ.symm v)) else 0) -
      if (v, O.σ v) ∈ B then dir (O.p v) e (O.p (O.σ v)) else 0 := by
  have h1 : T.totB B v = ∑ d ∈ B with d.1 = v, (dir (O.p v) e (O.p (T.th d)) - dir (O.p v) e (O.p
    d.2)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd', rfl⟩ := Finset.mem_filter.1 hd
    exact angl_cut (T.pos d (h.sub hd')) he (hout d (h.sub hd') rfl)
  rw [h1, h.sum_diff v fun b => dir (O.p v) e (O.p b)]
  simp only [h.net_eqR hI hr hv]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- a part contains the wall that ends at `v` exactly if it contains the wall that starts at `v` -/
theorem Part.in_out (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {v : V}
    (hv : v ∈ I) : (O.σ.symm v, v) ∈ B ↔ (v, O.σ v) ∈ B := by
  have h1 := h.sum_diff v fun _ => 1
  simp only [h.net_eqR hI hr hv] at h1
  simp only [sub_self, Finset.sum_const_zero, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h1
  by_cases h2 : (O.σ.symm v, v) ∈ B <;> by_cases h3 : (v, O.σ v) ∈ B <;> simp [h2, h3] at h1 ⊢

omit [Fintype V] in
theorem Part.totB_nonneg [Finite V] (h : T.Part B) (v : V) : 0 ≤ T.totB B v :=
  Finset.sum_nonneg fun _ hd => (ang_pos (h.sub (Finset.mem_filter.1 hd).1)).le

omit [Fintype V] in
theorem Part.totB_pos [Finite V] (h : T.Part B) {d : V × V} (hd : d ∈ B) : 0 < T.totB B d.1 :=
  Finset.sum_pos (fun _ hd => ang_pos (h.sub (Finset.mem_filter.1 hd).1))
    ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩⟩

/-- a part with a triangle at `v` contains the wall that starts at `v` -/
theorem Part.wall (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {d : V × V}
    (hd : d ∈ B) : (d.1, O.σ d.1) ∈ B := by
  have hv := mem_I hr (h.sub hd)
  by_contra h1
  obtain ⟨e, he, hout⟩ := exists_out (T := T) hr hv
  have h2 := h.totB_eq hI hr hv he hout
  rw [ite_eq_right h1, ite_eq_right fun h3 => h1 ((h.in_out hI hr hv).1 h3), sub_zero] at h2
  exact (h.totB_pos hd).ne' h2

/-- **A part that contains one triangle at a corner contains all of them.** -/
theorem Part.one_run (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B)
    {d e : V × V} (hd : d ∈ B) (he : e ∈ T.D) (hde : d.1 = e.1) : e ∈ B := by
  by_contra h1
  have h2 := h.wall hI hr hd
  have h3 := h.compl.wall hI hr (Finset.mem_sdiff.2 ⟨he, h1⟩)
  rw [← hde] at h3
  exact (Finset.mem_sdiff.1 h3).2 h2

/-- **The angle at a corner is the difference of the directions of its two walls**, measured from a
suitable direction `e`. -/
theorem tot_eq (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I)) {v : V}
    (hv : v ∈ I) : ∃ e, O.p v ≠ e ∧
      T.tot v = dir (O.p v) e (O.p (O.σ.symm v)) - dir (O.p v) e (O.p (O.σ v)) := by
  obtain ⟨e, he, hout⟩ := exists_out (T := T) hr hv
  refine ⟨e, he, ?_⟩
  have h1 : (v, O.σ v) ∈ T.D := wall_D T hr hv
  rw [tot, part_all.totB_eq hI hr hv he hout, ite_eq_left h1,
    ite_eq_left ((part_all.in_out hI hr hv).2 h1)]

theorem tot_pos (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I)) {v : V} (hv : v ∈ I) : 0 < T.tot v
  :=
  part_all.totB_pos (wall_D T hr hv)

theorem tot_lt (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I)) {v : V}
    (hv : v ∈ I) : T.tot v < 2 * π := by
  obtain ⟨e, he, h1⟩ := tot_eq hI hr T hv
  have h2 := Complex.arg_le_pi (vec (O.p v) (O.p (O.σ.symm v)) / - vec (O.p v) e)
  have h3 := Complex.neg_pi_lt_arg (vec (O.p v) (O.p (O.σ v)) / - vec (O.p v) e)
  rw [h1, dir, dir]; linarith

/-- the angle at a corner modulo 360 degrees, from the wall that starts there to the wall that ends
there -/
theorem tot_coe (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I)) {v :
  V}
    (hv : v ∈ I) : (T.tot v : Real.Angle) =
      (vec (O.p v) (O.p (O.σ.symm v))).arg - (vec (O.p v) (O.p (O.σ v))).arg := by
  obtain ⟨e, he, h1⟩ := tot_eq hI hr T hv
  have he' : - vec (O.p v) e ≠ 0 := neg_ne_zero.2 (vec_ne he)
  have n1 : O.p v ≠ O.p (O.σ.symm v) := by
    have := (O.pne (O.σ.symm v)).symm; rwa [Equiv.apply_symm_apply] at this
  rw [h1, Real.Angle.coe_sub, dir, dir, Complex.arg_div_coe_angle (vec_ne n1) he',
    Complex.arg_div_coe_angle (vec_ne (O.pne v)) he']
  abel

/-- all angles together: `π` for each triangle -/
theorem sum_tot (T : Tiling O.p (O.W I)) : ∑ v, T.tot v = π * T.D.card / 3 := by
  have h1 : ∑ v, T.tot v = ∑ d ∈ T.D, T.ang d := by
    simp only [tot, totB]
    exact Finset.sum_fiberwise _ _ _
  have h2 := sum_rho (T := T) T.ang
  have h3 := sum_rho (T := T) fun d => T.ang (T.rho d)
  have h4 : ∑ d ∈ T.D, (T.ang d + T.ang (T.rho d) + T.ang (T.rho (T.rho d))) = ∑ d ∈ T.D, π := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have e1 : T.th (T.rho d) = d.1 := th_rho hd
    have e2 : T.th (T.rho (T.rho d)) = d.2 := th_rho (rho_mem hd)
    have := angl_sum (T.pos d hd)
    rw [ang, ang, ang, e1, e2, rho2 hd]
    exact this
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h2, Finset.sum_const, nsmul_eq_mul] at h4
  rw [h1]; linarith

end

end Tiling

end VertexGuards
