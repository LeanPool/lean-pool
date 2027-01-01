/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RectFactA
public import LeanPool.MandelbrotLocalConnectivity.RectFactB

/-!
# Rectangles between homotopic arcs, part D

Maps of the boundary of a square, and neighborhoods of the base and the roof.
-/

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval

noncomputable section
namespace MLC.RectF
open MLC.SCov

/-! ## 1. Maps of the boundary of the square -/

section quad
variable {T : Type} {a b : I → T} {c d : I → T}

open Classical in
/--
the map with the values `a`, `b` on the left and right side, `c`, `d` on the base and the roof
-/
def quad (a b c d : I → T) (z : Sq) : T :=
  if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else if z.2 = 0 then c z.1 else d z.1

/-- the values fit at the corners -/
structure Fit (a b c d : I → T) : Prop where
  h00 : a 0 = c 0
  h10 : b 0 = c 1
  h01 : a 1 = d 0
  h11 : b 1 = d 1

lemma quad_l (y : I) : quad a b c d (0, y) = a y := by simp [quad]
lemma quad_r (y : I) : quad a b c d (1, y) = b y := by simp [quad]
lemma quad_b (h : Fit a b c d) (x : I) : quad a b c d (x, 0) = c x := by
  unfold quad; split_ifs with h1 h2 h3
  · rw [show x = 0 from h1]; exact h.h00
  · rw [show x = 1 from h2]; exact h.h10
  · rfl
  · exact absurd rfl h3
lemma quad_t (h : Fit a b c d) (x : I) : quad a b c d (x, 1) = d x := by
  unfold quad; split_ifs with h1 h2 h3
  · rw [show x = 0 from h1]; exact h.h01
  · rw [show x = 1 from h2]; exact h.h11
  · exact absurd h3 one_ne_zero
  · rfl

lemma bd_cases {z : Sq} (hz : z ∈ Osᶜ) :
    z = (0, z.2) ∨ z = (1, z.2) ∨ z = (z.1, 0) ∨ z = (z.1, 1) :=
  by
  have h : ∀ x : I, x = 0 ∨ x = 1 ∨ x ∈ Ioo (0 : I) 1 := fun x =>
    by
    rcases eq_or_ne x 0 with h | h
    · exact .inl h
    · rcases eq_or_ne x 1 with h' | h'
      · exact .inr (.inl h')
      · exact
          .inr
            (.inr ⟨unitInterval.pos_iff_ne_zero.2 h, unitInterval.lt_one_iff_ne_one.2 h'⟩)
  rcases h z.1 with h1 | h1 | h1
  · exact .inl (Prod.ext h1 rfl)
  · exact .inr (.inl (Prod.ext h1 rfl))
  · rcases h z.2 with h2 | h2 | h2
    · exact .inr (.inr (.inl (Prod.ext rfl h2)))
    · exact .inr (.inr (.inr (Prod.ext rfl h2)))
    · exact absurd ⟨h1, h2⟩ hz

lemma quad_comp {T' : Type} (f : T → T') (z : Sq) :
    f (quad a b c d z) = quad (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) z := by
  unfold quad; split_ifs <;> rfl

lemma quad_cont [TopologicalSpace T] (h : Fit a b c d) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    ContinuousOn (quad a b c d) Osᶜ :=
  by
  have c1 : IsClosed {z : Sq | z.1 = 0} := isClosed_eq continuous_fst continuous_const
  have c2 : IsClosed {z : Sq | z.1 = 1} := isClosed_eq continuous_fst continuous_const
  have c3 : IsClosed {z : Sq | z.2 = 0} := isClosed_eq continuous_snd continuous_const
  have c4 : IsClosed {z : Sq | z.2 = 1} := isClosed_eq continuous_snd continuous_const
  have h1 : ContinuousOn (quad a b c d) {z : Sq | z.1 = 0} :=
    (ha.comp continuous_snd).continuousOn.congr fun z hz => by
      obtain ⟨x, y⟩ := z; obtain rfl : x = 0 := hz; exact quad_l y
  have h2 : ContinuousOn (quad a b c d) {z : Sq | z.1 = 1} :=
    (hb.comp continuous_snd).continuousOn.congr fun z hz => by
      obtain ⟨x, y⟩ := z
      obtain rfl : x = 1 := hz; exact quad_r y
  have h3 : ContinuousOn (quad a b c d) {z : Sq | z.2 = 0} :=
    (hc.comp continuous_fst).continuousOn.congr fun z hz => by
      obtain ⟨x, y⟩ := z
      obtain rfl : y = 0 := hz
      exact quad_b h x
  have h4 : ContinuousOn (quad a b c d) {z : Sq | z.2 = 1} :=
    (hd.comp continuous_fst).continuousOn.congr fun z hz => by
      obtain ⟨x, y⟩ := z
      obtain rfl : y = 1 := hz
      exact quad_t h x
  refine
    (((h1.union_of_isClosed h2 c1 c2).union_of_isClosed h3 (c1.union c2)
              c3).union_of_isClosed
          h4 ((c1.union c2).union c3) c4).mono
      fun z hz => ?_
  rcases bd_cases hz with h | h | h | h <;> rw [h] <;> simp

/-- what is needed for injectivity on the boundary -/
structure Emb (a b c d : I → T) : Prop where
  ia : Injective a
  ib : Injective b
  ic : Injective c
  id : Injective d
  ab : ∀ y y', a y ≠ b y'
  cd : ∀ x x', c x ≠ d x'
  ac : ∀ y x, a y = c x → y = 0 ∧ x = 0
  bc : ∀ y x, b y = c x → y = 0 ∧ x = 1
  ad : ∀ y x, a y = d x → y = 1 ∧ x = 0
  bd : ∀ y x, b y = d x → y = 1 ∧ x = 1

lemma quad_inj (h : Fit a b c d) (e : Emb a b c d) : InjOn (quad a b c d) Osᶜ :=
  by
  intro z hz w hw
  rcases bd_cases hz with h1 | h1 | h1 | h1 <;>
          rcases bd_cases hw with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;>
      simp only [quad_l, quad_r, quad_b h, quad_t h] <;>
    intro he
  · rw [e.ia he]
  · exact absurd he (e.ab _ _)
  · obtain ⟨h3, h4⟩ := e.ac _ _ he; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.ad _ _ he; rw [h3, h4]
  · exact absurd he.symm (e.ab _ _)
  · rw [e.ib he]
  · obtain ⟨h3, h4⟩ := e.bc _ _ he; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.bd _ _ he; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.ac _ _ he.symm; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.bc _ _ he.symm; rw [h3, h4]
  · rw [e.ic he]
  · exact absurd he (e.cd _ _)
  · obtain ⟨h3, h4⟩ := e.ad _ _ he.symm; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.bd _ _ he.symm; rw [h3, h4]
  · exact absurd he.symm (e.cd _ _)
  · rw [e.id he]

end quad

/-! ## 2. Affine parameters -/

/-- the point at the time `x` between `u` and `v` -/
def lin (u v : ℝ) (x : I) : ℝ := u + x * (v - u)

lemma lin_cont (u v : ℝ) : Continuous (lin u v) := by unfold lin; fun_prop
lemma lin_zero (u v : ℝ) : lin u v 0 = u := by simp [lin]
lemma lin_one (u v : ℝ) : lin u v 1 = v := by simp [lin]
lemma lin_inj {u v : ℝ} (h : u ≠ v) : Injective (lin u v) := fun x y e => by
  have h1 : (x : ℝ) * (v - u) = y * (v - u) := by unfold lin at e; linarith
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 h.symm) h1)
lemma lin_mem {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (x : I) :
    lin u v x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := x.property.1; have h2 := x.property.2
  have e : lin u v x = (1 - x) * u + x * v := by unfold lin; ring
  rw [e]
  exact (convex_Ioo (0 : ℝ) 1) hu hv (sub_nonneg.2 h2) h1 (sub_add_cancel _ _)
lemma lin_image {u v : ℝ} (h : u ≠ v) : lin u v '' Ioo 0 1 = uIoo u v :=
  by
  have key : ∀ {u v : ℝ}, u < v → lin u v '' Ioo 0 1 = Ioo u v := fun {u v} h =>
    by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : (0 : ℝ) < x := hx.1; have h2 : (x : ℝ) < 1 := hx.2
      constructor <;> unfold lin <;> nlinarith
    · intro ht
      have h0 : 0 < v - u := by linarith
      have h1 : 0 < (t - u) / (v - u) := div_pos (by linarith [ht.1]) h0
      have h2 : (t - u) / (v - u) < 1 := (div_lt_one h0).2 (by linarith [ht.2])
      exact ⟨⟨_, h1.le, h2.le⟩, ⟨h1, h2⟩, by unfold lin; field_simp; ring⟩
  rcases h.lt_or_gt with h | h
  · rw [key h, uIoo_of_lt h]
  · rw [uIoo_comm, uIoo_of_lt h, ← key h]
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      exact
        ⟨unitInterval.symm x,
          ⟨by simpa [unitInterval.pos_iff_ne_zero] using hx.2.ne, by
            simpa [unitInterval.lt_one_iff_ne_one] using hx.1.ne'⟩,
          by simp only [lin, unitInterval.coe_symm_eq]; ring⟩
    · rintro ⟨x, hx, rfl⟩
      exact
        ⟨unitInterval.symm x,
          ⟨by simpa [unitInterval.pos_iff_ne_zero] using hx.2.ne, by
            simpa [unitInterval.lt_one_iff_ne_one] using hx.1.ne'⟩,
          by simp only [lin, unitInterval.coe_symm_eq]; ring⟩

/-! ## 3. Rings -/

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- the parameter of a path on the circle minus the forbidden point is continuous -/
lemma param_cont {C : SCov.Ring X} {h : I → X} (hc : Continuous h) {τ : I → ℝ}
    (h1 : ∀ s, τ s ∈ Ioo (0 : ℝ) 1) (h2 : ∀ s, h s = C.c (τ s)) : Continuous τ :=
  by
  rw [continuous_iff_continuousAt]
  intro s V hV
  obtain ⟨V', hV', ho, hm⟩ := mem_nhds_iff.1 (inter_mem hV (Ioo_mem_nhds (h1 s).1 (h1 s).2))
  have h3 : C.E '' (V' ×ˢ Ioo (-1) 1) ∈ 𝓝 (h s) :=
    (C.opn _ (prod_mono (subset_univ _) subset_rfl) (ho.prod isOpen_Ioo)).mem_nhds
      ⟨(τ s, 0), ⟨hm, by norm_num⟩, (h2 s).symm⟩
  change ∀ᶠ s' in 𝓝 s, τ s' ∈ V
  filter_upwards [hc.continuousAt h3] with s' hs'
  obtain ⟨⟨t, r⟩, ⟨ht, hr⟩, he⟩ := hs'
  obtain rfl : r = 0 := (C.inj _ _ _ hr 0 (by norm_num) (he.trans (h2 s'))).1
  have h4 : t = τ s' := C.c_injOn (hV' ht).2 (h1 s') (he.trans (h2 s'))
  exact h4 ▸ (hV' ht).1

/--
**Neighborhoods of the base.** Let `Op` be an open set in the interior of `S` that contains every
connected set that it meets and that misses the circle `C` and the closed set `Q`. If the
closure of `Op` contains a point of `C` off `Q`, then `Op` with an arc of `C` is a neighborhood of
this point in `S`.
-/
lemma base_nhds {C : SCov.Ring X} (sC : Side S C) {Q Op : Set X} (hQ : IsClosed Q)
    (hO : Op ⊆ interior S)
    (hA :
      ∀ A : Set X,
        IsPreconnected A →
          A ⊆ interior S → Disjoint A (range C.c ∪ Q) → (A ∩ Op).Nonempty → A ⊆ Op)
    {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) (htQ : C.c t ∉ Q)
    (hcl : C.c t ∈ closure Op) : ∃ N, IsOpen N ∧ C.c t ∈ N ∧ N ∩ S ⊆ Op ∪ C.c '' J :=
  by
  have h1 : IsOpen (Dm ∩ C.E ⁻¹' Qᶜ) := C.cont.isOpen_inter_preimage Dm_open hQ.isOpen_compl
  have h2 : ((Dm ∩ C.E ⁻¹' Qᶜ) ∩ (J ×ˢ univ)) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
    (h1.inter (hJ.prod isOpen_univ)).mem_nhds ⟨⟨⟨trivial, by norm_num⟩, htQ⟩, ht, trivial⟩
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
  rw [← ball_prod_same] at h3
  have hsub : Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε ⊆ Dm := fun z hz => (h3 hz).1.1
  have hN : IsOpen (C.E '' (Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε)) :=
    C.opn _ hsub (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hm : C.c t ∈ C.E '' (Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε) :=
    ⟨(t, 0), ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, rfl⟩
  let B : Set (ℝ × ℝ) := Metric.ball t ε ×ˢ (Metric.ball (0 : ℝ) ε ∩ Ioi 0)
  have hB : B ⊆ Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε :=
    prod_mono subset_rfl inter_subset_left
  have hBc : IsPreconnected (C.E '' B) :=
    ((convex_ball t ε).prod
          ((convex_ball (0 : ℝ) ε).inter (convex_Ioi 0))).isPreconnected.image
      _ (C.cont.mono (hB.trans hsub))
  have hpos : ∀ s r, (s, r) ∈ B → C.E (s, r) ∈ interior S := fun s r h =>
    side_int sC s ⟨h.2.2, (hsub (hB h)).2.2⟩
  have hAO : C.E '' B ⊆ Op :=
    by
    refine hA _ hBc (by rintro _ ⟨⟨s, r⟩, h, rfl⟩; exact hpos s r h) ?_ ?_
    · rw [disjoint_left]
      rintro _ ⟨⟨s, r⟩, h, rfl⟩ (⟨s', h'⟩ | h')
      · have := (C.inj _ _ 0 (by norm_num) _ (hsub (hB h)).2 h').1
        have h5 : (0 : ℝ) < r := h.2.2
        exact h5.ne this
      · exact (h3 (hB h)).1.2 h'
    · obtain ⟨y, ⟨⟨s, r⟩, h, rfl⟩, hy⟩ := mem_closure_iff_nhds.1 hcl _ (hN.mem_nhds hm)
      have h4 : 0 ≤ r := (sC s r (hsub h).2).1 (interior_subset (hO hy))
      have h5 : r ≠ 0 := by rintro rfl; exact (side_bd sC s).2 (hO hy)
      exact ⟨_, ⟨(s, r), ⟨h.1, h.2, lt_of_le_of_ne h4 h5.symm⟩, rfl⟩, hy⟩
  refine ⟨_, hN, hm, ?_⟩
  rintro _ ⟨⟨⟨s, r⟩, h, rfl⟩, hS⟩
  rcases ((sC s r (hsub h).2).1 hS).eq_or_lt with h4 | h4
  · right; exact ⟨s, (h3 h).2.1, by rw [← h4]; rfl⟩
  · left; exact hAO ⟨(s, r), ⟨h.1, h.2, h4⟩, rfl⟩

end MLC.RectF
