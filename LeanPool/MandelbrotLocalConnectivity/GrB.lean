/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GrA

/-! # The cells of the stars: package T10 of `notes-review/AL-blueprint-B.md`, II

`Stars r Z`: the centers with all their rays. The *cell* of a flower: the component of the
complement of `Stars` that contains one of its petals.
* `cell_ray`: a cell contains no ray of another flower. `cell_adj`: **a center in the closure of
  the cell of the flower `j` faces the flower `j`.**

*Proof of `cell_adj`.* From a point of the cell near `z` one comes along a circle to the side of a
ray `x` at `z` (`StarRot.Ex.near`). Take the next ray in play on this side. If it is a ray at a
cusp, it is in the cell. It is not a ray of another center, for the
two centers are separated by a cusp; and not a ray of `z`, for the rays of the flower `j` are in
the cell too. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Gr
open MLC.StarRot MLC.Prim MLC.Nc

/-- all centers with their rays -/
def Stars (r : ℝ → ℝ → ℂ) (Z : Set ℂ) : Set ℂ :=
  {w | ∃ y ∈ Z, w = y ∨ ∃ x t, Ld r x y ∧ 0 < t ∧ w = r x t}

variable {c : ℂ} {r : ℝ → ℝ → ℂ} {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

lemma ry_stars {z : ℂ} {x : ℝ} (hz : z ∈ Z) (hx : Ld r x z) : ry r z x ⊆ Stars r Z := by
  rintro w (rfl | ⟨t, ht, rfl⟩)
  exacts [⟨w, hz, Or.inl rfl⟩, ⟨z, hz, Or.inr ⟨x, t, hx, ht, rfl⟩⟩]

variable (N : Nest c r p q K a θ Z)
include N

/-- the star of one center is closed -/
lemma star_closed {z : ℂ} (hz : z ∈ Z) :
    IsClosed {w | w = z ∨ ∃ x t, Ld r x z ∧ 0 < t ∧ w = r x t} :=
  by
  have h1 := N.z_ang z hz
  have hfr : ∀ x : ℝ, x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x := fun x => by
    rw [Int.fract]
    push_cast; ring
  have e :
    {w | w = z ∨ ∃ x t, Ld r x z ∧ 0 < t ∧ w = r x t} =
      { z } ∪ ⋃ x ∈ (fun x : ℝ => Int.fract x) '' An r z, ry r z x :=
    by
    ext w; constructor
    · rintro (rfl | ⟨x, t, hx, ht, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr (mem_iUnion₂.2 ⟨_, ⟨x, hx, rfl⟩, Or.inr ⟨t, ht, ?_⟩⟩)
        have := N.ex.add x (-⌊x⌋) ht
        rwa [hfr] at this
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := mem_iUnion₂.1 h
        rcases h with h | ⟨t, ht, rfl⟩
        · exact Or.inl h
        · exact
            Or.inr
              ⟨Int.fract x, t, by have := N.ex.ld_add (-⌊x⌋) hx; rwa [hfr] at this, ht, rfl⟩
  rw [e]
  refine isClosed_singleton.union (h1.isClosed_biUnion ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact N.ex.ry_closed (by have := N.ex.ld_add (-⌊x⌋) hx; rwa [hfr] at this)

omit [NeZero p] [NeZero q] N in
lemma stars_eq (Z : Set ℂ) :
    Stars r Z = ⋃ z ∈ Z, {w | w = z ∨ ∃ x t, Ld r x z ∧ 0 < t ∧ w = r x t} := by
  ext w; simp only [Stars, mem_iUnion₂, mem_ofPred_eq, exists_prop]

lemma stars_closed : IsClosed (Stars r Z) := by
  rw [stars_eq]
  exact N.z_fin.isClosed_biUnion fun z hz => star_closed N hz

/-- a ray in the stars is a ray at a center -/
lemma ray_star {s t : ℝ} (ht : 0 < t) (h : r s t ∈ Stars r Z) : ∃ z ∈ Z, Ld r s z := by
  obtain ⟨z, hz, h | ⟨x, t', hx, ht', e⟩⟩ := h
  · exact absurd (h ▸ N.z_sub hz) (N.ex.esc s t ht)
  · obtain ⟨-, n, hn⟩ := (N.ex.inj _ _ _ _ ht ht').1 e
    have := N.ex.ld_add (-n) hx
    rw [hn] at this
    exact ⟨z, hz, by simpa using this⟩

lemma petal_star {i : Pt p q} {w : ℂ} (h : w ∈ K i) : w ∉ Stars r Z := by
  rintro ⟨z, hz, rfl | ⟨x, t, -, ht, rfl⟩⟩
  exacts [N.z_off _ hz i h, N.ex.esc x t ht (N.sub i h)]

lemma cusp_star (l : Pt p q) {t : ℝ} (ht : 0 < t) : r (θ l) t ∉ Stars r Z := fun h => by
  obtain ⟨z, hz, h⟩ := ray_star N ht h
  exact N.z_off z hz l (tendsto_nhds_unique (N.land l) h ▸ N.mem l)

/-- the cell of a flower contains its rays -/
lemma cell_own {i : Pt p q} {w : ℂ} (hw : w ∈ K i) {t : ℝ} (ht : 0 < t) :
    r (θ i) t ∈ connectedComponentIn (Stars r Z)ᶜ w :=
  by
  have h1 : IsPreconnected (K i ∪ ry r (a (fl i)) (θ i)) :=
    (N.conn i).isPreconnected.union (a (fl i)) (N.mem i) (Or.inl rfl)
      (N.ex.ry_conn (N.land i))
  refine h1.subset_connectedComponentIn (Or.inl hw) ?_ (Or.inr (Or.inr ⟨t, ht, rfl⟩))
  rintro v (h | rfl | ⟨s, hs, rfl⟩)
  exacts [petal_star N h, petal_star N (N.mem i), cusp_star N i hs]

/-- two rays in one cell are in the same arc at each center -/
lemma cell_arc {w z : ℂ} (hz : z ∈ Z) {u v : ℝ} (hu : Ld r u z) (hv : Ld r v z) (h1 : u < v)
    (h2 : v < u + 1) {x s x' s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hx : x ∈ Ioo u v)
    (h : r x s ∈ connectedComponentIn (Stars r Z)ᶜ w)
    (h' : r x' s' ∈ connectedComponentIn (Stars r Z)ᶜ w) : ∃ k : ℤ, x' + k ∈ Ioo u v :=
  by
  have dis : ∀ y, Ld r y z → Disjoint (connectedComponentIn (Stars r Z)ᶜ w) (ry r z y) :=
    fun y hy =>
    disjoint_left.2 fun v hv hv' => connectedComponentIn_subset _ _ hv (ry_stars hz hy hv')
  exact
    Rg.arc_of N.ex RayL.janiszewski (N.z_sub hz) hu hv h1 h2
      isPreconnected_connectedComponentIn (dis u hu) (dis v hv) hs hs' hx h h'

/-- **the cell of a flower contains no ray of another flower** -/
theorem cell_ray {i l : Pt p q} {w v : ℂ} (hw : w ∈ K i)
    (hv : v ∈ connectedComponentIn (Stars r Z)ᶜ w) (h : On r θ l v) : fl l = fl i :=
  by
  by_contra hne
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨z, hz, u, v, h1, h2, h3, h4, h5, h6⟩ := N.sepF _ _ (Ne.symm hne)
  obtain ⟨k, hk⟩ := h5 _ (N.land i)
  have h7 := cell_own N hw ht
  rw [← N.ex.add _ k ht] at h7
  have h8 := cell_arc N hz h1 h2 h3 h4 ht ht hk h7 hv
  exact
    InA.not (A := {θ l}) (singleton_nonempty _)
      (fun x hx => by rw [mem_singleton_iff.1 hx]; exact h8) fun x hx => by
      rw [mem_singleton_iff.1 hx]; exact h6 _ (N.land l)

/-- the next angles in play beside a ray at a center -/
lemma next {z : ℂ} (hz : z ∈ Z) {x : ℝ} (hx : Ld r x z) :
    (∃ y ∈ Th r a Z, x < y ∧ y < x + 1 ∧ ∀ s ∈ Th r a Z, s ∉ Ioo x y) ∧
      ∃ y ∈ Th r a Z, y < x ∧ x < y + 1 ∧ ∀ s ∈ Th r a Z, s ∉ Ioo y x :=
  by
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos (θ 0) x
  rw [zsmul_eq_mul, mul_one] at hk1 hk2
  have h0 : Ld r (θ 0 + k) (a (fl (0 : Pt p q))) := N.ex.ld_add k (N.land 0)
  have hne : θ 0 + k ≠ x := fun e =>
    N.z_off z hz 0 (tendsto_nhds_unique h0 (e ▸ hx) ▸ N.mem 0)
  have h1 : x < θ 0 + k := lt_of_le_of_ne hk1 hne.symm
  constructor
  · have hf : {y | y ∈ Th r a Z ∧ y ∈ Ioo x (x + 1)}.Finite :=
      (Ga.th_fin N x (x + 1)).subset fun y hy => ⟨hy.1, hy.2.1.le, hy.2.2.le⟩
    obtain ⟨y, hy, hmin⟩ := exists_min_image _ id hf ⟨θ 0 + k, Or.inl ⟨_, h0⟩, h1, hk2⟩
    refine ⟨y, hy.1, hy.2.1, hy.2.2, fun s hs hs' => ?_⟩
    exact absurd (hmin s ⟨hs, hs'.1, hs'.2.trans hy.2.2⟩) (not_le.2 hs'.2)
  · have hf : {y | y ∈ Th r a Z ∧ y ∈ Ioo (x - 1) x}.Finite :=
      (Ga.th_fin N (x - 1) x).subset fun y hy => ⟨hy.1, hy.2.1.le, hy.2.2.le⟩
    obtain ⟨y, hy, hmax⟩ :=
      exists_max_image _ id hf
        ⟨θ 0 + k + ((-1 : ℤ) : ℝ), Or.inl ⟨_, N.ex.ld_add (-1) h0⟩, by push_cast; linarith,
          by push_cast; linarith⟩
    refine ⟨y, hy.1, hy.2.2, by linarith [hy.2.1], fun s hs hs' => ?_⟩
    exact absurd (hmax s ⟨hs, hy.2.1.trans hs'.1, hs'.2⟩) (not_le.2 hs'.1)

/-- **A center in the closure of the cell of a flower faces this flower.** -/
theorem cell_adj {i : Pt p q} {w z : ℂ} (hw : w ∈ K i) (hz : z ∈ Z) (hn : (An r z).Nonempty)
    (h : z ∈ closure (connectedComponentIn (Stars r Z)ᶜ w)) : Adj r a θ Z z (fl i) := by
  have E := N.ex
  obtain ⟨x₀, hx₀⟩ := hn
  -- near `z` there is only the star of `z`
  have h1 : IsClosed (Stars r (Z \ {z})) := by
    rw [stars_eq]
    exact N.z_fin.sdiff.isClosed_biUnion fun y hy => star_closed N hy.1
  have h2 : z ∉ Stars r (Z \ {z}) := by
    rintro ⟨y, hy, h | ⟨x, t, -, ht, h⟩⟩
    exacts [hy.2 h.symm, E.esc x t ht (h ▸ N.z_sub hz)]
  obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 h1.isOpen_compl z h2
  obtain ⟨T, hT⟩ := E.inf (ball z ρ) isBounded_ball
  obtain ⟨u, hu, huρ⟩ := Metric.mem_closure_iff.1 h ρ hρ
  have huG := connectedComponentIn_subset _ _ hu
  obtain ⟨x, hx, h4⟩ := E.near (G := Stars r Z) (stars_closed N) (ρ := ρ) (Θ := An r z)
      (fun v hv hv1 hv2 => by
      obtain ⟨y, hy, hv⟩ := hv
      by_cases hyz : y = z
      · subst hyz
        obtain ⟨x, t, hx, ht, e⟩ := hv.resolve_left hv2
        exact ⟨x, hx, t, ht, e⟩
      · exact absurd ⟨y, ⟨hy, hyz⟩, hv⟩ (h3 hv1)) (fun x hx t ht => ry_stars hz hx (Or.inr ⟨t, ht,
          rfl⟩)) hx₀ hx₀
    ⟨max T 1, by positivity, hT _ _ (le_max_left _ _) (by positivity)⟩ (u := u) (by rwa [mem_ball,
        dist_comm]) huG (fun e => huG (e ▸ ⟨z, hz, Or.inl rfl⟩))
  rw [← connectedComponentIn_eq hu] at h4
  obtain ⟨⟨y₁, a1, a2, a3, a4⟩, y₂, b1, b2, b3, b4⟩ := next N hz hx
  -- the next ray `y` on the side where the cell is
  obtain ⟨y, δ, t, hy, hb, hyx, hy1, ht, hδ, hD⟩ : ∃ y δ t : ℝ, y ∈ Th r a Z ∧ Nb (Th r a Z)
      x y ∧ y ≠ x ∧ |y - x| < 1 ∧ 0 < t ∧ x + δ ∈ Ioo (min x y) (max x y) ∧ r (x + δ)
      t ∈ connectedComponentIn (Stars r Z)ᶜ w := by
    obtain ⟨δ, t, d1, d2, d3, d4⟩ := h4 (min (y₁ - x) (x - y₂)) (lt_min (by linarith) (by linarith))
    obtain ⟨d5, d6⟩ := abs_lt.1 (d2.trans_le (min_le_left _ _))
    obtain ⟨d7, d8⟩ := abs_lt.1 (d2.trans_le (min_le_right _ _))
    rcases lt_or_gt_of_ne d1 with h | h
    · refine ⟨y₂, δ, t, b1, fun s hs => by
        rw [min_eq_right b2.le, max_eq_left b2.le]
        exact b4 s hs,
        b2.ne, abs_lt.2 ⟨by linarith, by linarith⟩, d3, ?_, d4⟩
      rw [min_eq_right b2.le, max_eq_left b2.le]; constructor <;> linarith
    · refine ⟨y₁, δ, t, a1, fun s hs => by
        rw [min_eq_left a2.le, max_eq_right a2.le]
        exact a4 s hs,
        a2.ne', abs_lt.2 ⟨by linarith, by linarith⟩, d3, ?_, d4⟩
      rw [min_eq_left a2.le, max_eq_right a2.le]; constructor <;> linarith
  rcases hy with ⟨j, hj⟩ | ⟨z', hz', hy⟩
  · obtain ⟨l, rfl, n, rfl⟩ := N.all y j hj
    refine ⟨x, l, hx, cell_ray N hw (v := r (θ l + n) t) ?_ ⟨t, ht, E.add _ n ht⟩, n, hb⟩
    -- the segment from `x + δ` to the ray `l`
    have h5 : IsPreconnected ((fun s => r s t) '' uIcc (x + δ) (θ l + n)) :=
        isPreconnected_uIcc.image _ (E.cont.comp (f := fun s : ℝ => (s, t)) (by fun_prop)
        fun s _ => ⟨mem_univ _, ht⟩)
    rw [connectedComponentIn_eq hD]
    refine h5.subset_connectedComponentIn ⟨_, left_mem_uIcc, rfl⟩ ?_ ⟨_, right_mem_uIcc, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ hs'
    obtain ⟨z', hz', h6⟩ := ray_star N ht hs'
    by_cases h7 : s = θ l + n
    · rw [h7] at h6; exact N.z_off z' hz' l (tendsto_nhds_unique hj h6 ▸ N.mem l)
    · refine hb s (Or.inr ⟨z', hz', h6⟩) ?_
      rcases lt_or_gt_of_ne hyx with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hδ ⊢
        rw [uIcc_of_ge hδ.1.le] at hs
        exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h7), hs.2.trans_lt hδ.2⟩
      · rw [min_eq_left h.le, max_eq_right h.le] at hδ ⊢
        rw [uIcc_of_le hδ.2.le] at hs
        exact ⟨hδ.1.trans_le hs.1, lt_of_le_of_ne hs.2 h7⟩
  · exfalso
    by_cases hzz : z = z'
    · subst hzz
      have h5 := cell_own N hw one_pos
      have key : ∃ k : ℤ, θ i + k ∈ Ioo (min x y) (max x y) := by
        obtain ⟨c1, c2⟩ := abs_lt.1 hy1
        rcases lt_or_gt_of_ne hyx with h | h
        · rw [min_eq_right h.le, max_eq_left h.le] at hδ ⊢
          exact cell_arc N hz hy hx h (by linarith) ht one_pos hδ hD h5
        · rw [min_eq_left h.le, max_eq_right h.le] at hδ ⊢
          exact cell_arc N hz hx hy h (by linarith) ht one_pos hδ hD h5
      obtain ⟨k, hk⟩ := key
      exact hb _ (Or.inl ⟨_, E.ld_add k (N.land i)⟩) hk
    · obtain ⟨j, hj⟩ := N.sepZ z hz z' hz' hzz
      obtain ⟨s, h5, h6⟩ := sep_btw E hj (s := x) (t := y) hx hy
      exact hb s (Or.inl ⟨j, h5⟩) h6
end MLC.Gr
