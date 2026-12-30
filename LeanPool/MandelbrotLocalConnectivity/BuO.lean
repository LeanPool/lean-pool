/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuJ
public import LeanPool.MandelbrotLocalConnectivity.BuK

/-! # True arcs, VII: both sides of the sector

The sheets of `BuI`, `BuK` start at the first ray `t` of the sector. Here they start at either
boundary ray: `Dir t t' τ e` = the ray `τ = t` with the direction `e = 1`, or `τ = t'` with `e =
-1`; `shd c τ e z` = the point of angle `τ + e (re z)` and potential `im z`.
An access of the next bush is in the first or in the last part of the sector (`Tn.Deep.arc`), so
both directions are needed. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Pt MLC.Rg
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.Delay (Om)

noncomputable section
namespace MLC.Bus

/-- a boundary ray of the sector, with the direction into it -/
def Dir (t t' τ e : ℝ) : Prop := (τ = t ∧ e = 1) ∨ (τ = t' ∧ e = -1)

/-- the sheet of the rays from `τ` on in the direction `e` -/
def shd (c : ℂ) (τ e : ℝ) (z : ℂ) : ℂ := Rb c (τ + e * z.re) z.im

lemma shd_at {c : ℂ} {τ e : ℝ} (x s : ℝ) : shd c τ e (x + s * I) = Rb c (τ + e * x) s := by
  have h1 : ((x : ℂ) + s * I).re = x ∧ ((x : ℂ) + s * I).im = s := by simp
  rw [shd, h1.1, h1.2]

section chain
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
  (C : Chain c (N + 2) n t t' ρ y) {τ e : ℝ} (d : Dir (t (N + 1)) (t' (N + 1)) τ e)
include C d

lemma Dir.land : Ld (Rb c) τ (y (N + 1)) := by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  rcases d with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact L.A.C.land
  · exact L.A.C.land'

lemma Dir.per : ∃ z : ℤ, 2 ^ n (N + 1) * τ = τ + z := by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  rcases d with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact L.A.C.per
  · exact L.A.C.per'

variable {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)

include hq
/-- **the sheet `j` is in `W j`** and outside `fill c` -/
theorem shd_off {j : ℕ} (hj : j ≤ q) {x u : ℝ}
    (hx : x ∈ Ico 0 ((t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1)))
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2 ^ n (N + 1))) :
    (f c)^[n N * j] (Rb c (τ + e * x) u) ∉ fill c ∧
      (f c)^[n N * j] (Rb c (τ + e * x) u) ∉
        SltR c (Sum.elim (a₁ c n N) (a₂ c n N (k := (j : ZMod q))))
          (Sum.elim (z₁ c n N y) (z₂ c n N y)) (Sum.elim (f₁ n N t) (f₂ n N t)) :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  have X := L.dyn
  have H := slt₂ C (j : ZMod q)
  have hp : 0 < n N := S.n_pos (by omega)
  have hjm : n N * j ≤ n (N + 1) := by rw [hq]; exact Nat.mul_le_mul_left _ hj
  have e1 :
    (f c)^[n N * j] (Rb c (τ + e * x) u) =
      Rb c (2 ^ (n N * j) * (τ + e * x)) (2 ^ (n N * j) * u) :=
    X.step_iter _ _ _ hu.1
  have hu' : (0 : ℝ) < 2 ^ (n N * j) * u := mul_pos (by positivity) hu.1
  have hf : (f c)^[n N * j] (Rb c (τ + e * x) u) ∉ fill c := by rw [e1]; exact X.esc _ _ hu'
  refine ⟨hf, ?_⟩
  have hd :
    (f c)^[n N * j] (Rb c (τ + e * x) u) ∈
        Sp c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1)) (n N * j) ∨
      (f c)^[n N * j] (Rb c (τ + e * x) u) = Rb c (2 ^ (n N * j) * τ) (2 ^ (n N * j) * u) :=
    by
    rcases hx.1.eq_or_lt with rfl | h0
    · right; rw [e1, mul_zero, add_zero]
    · left
      obtain ⟨z, hz, hz'⟩ :
        Rb c (τ + e * x) u ∈
          Sp c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1)) 0 :=
        by
        rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := L.near (i := 0) (x := x) (s := u) h0 (by simpa using hx.2) hu.1
          simpa using this
        · have := L.near' (i := 0) (x := x) (s := u) h0 (by simpa using hx.2) hu.1
          simpa [sub_eq_add_neg] using this
      exact ⟨z, hz, by rw [show (f c)^[0] z = z from rfl] at hz'; rw [hz']⟩
  have hα : Ld (Rb c) (2 ^ (n N * j) * τ) (y (N + 1)) := by
    have := L.dyn.ld_iter (d.land C) (n N * j); rwa [iter_α C] at this
  rintro (h1 | h1)
  · have h1 : 1 ≤ Gr c ((f c)^[n N * j] (Rb c (τ + e * x) u)) := h1
    rw [e1, X.gr _ _ hu'] at h1
    have h2 : (2 : ℝ) ^ (n N * j) ≤ 2 ^ n (N + 1) := pow_le_pow_right₀ one_le_two hjm
    have h3 := hu.2
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [hu.1]
  obtain ⟨i, h2 | h2⟩ := mem_iUnion.1 h1
  · refine hf ?_
    rcases i with i | i
    · exact bsh_fill C i.val h2
    · exact lit_fill C (yp_lit C _ h2)
  rcases i with i | i
  · -- a ray at another cusp
    have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
    have hl : Ld (Rb c) (f₁ n N t i) (z₁ c n N y i) := (slt₁ C).land i
    have e2 : z₁ c n N y i = (f c)^[i.val + (n (N + 1) - 1)] (y (N + 1)) := by
      rw [z₁, cu, Function.iterate_add_apply]
    rcases hd with hd | hd
    · have :=
        L.star_strip hjm (j := i.val + (n (N + 1) - 1)) (θ := f₁ n N t i) (by rwa [← e2])
      rw [← e2] at this
      exact disjoint_left.1 this hd h2
    · rw [hd] at h2
      refine ray_ray X (bsh_fill C i.val ((slt₁ C).mem i)) (fun e => ?_) hl hα hu' h2
      exact
        i.property.2
          ((bsh_mem C' (cu_mem C' i.val)).1
            (by change z₁ c n N y i ∈ _; rw [e]; exact (y_mem C).1))
  · -- a ray at the base point of another hole
    obtain ⟨g1, g2, g3, g4⟩ := z_strip hq S i.val
    have hl : Ld (Rb c) (f₂ n N t i) (z₂ c n N y i) := H.land (Sum.inr i)
    have h3 := L.ray_strip g1.le g3 g2 hl h2
    rcases hd with hd | hd
    · rcases hj.eq_or_lt with rfl | hjq
      · have h0 : 0 < i.val.val :=
          Nat.pos_of_ne_zero fun h => i.property (by rw [(ZMod.val_eq_zero _).1 h]; simp)
        refine disjoint_left.1 (strip_sec L (Nat.mul_pos hp h0) g1 (iter_α C _)) h3 ?_
        obtain ⟨z, hz, hz'⟩ := hd
        rw [← hz', ← hq]; exact L.maps hz
      · have hne : n N * i.val.val ≠ n N * j := fun h =>
          i.property
            (by
              have := Nat.eq_of_mul_eq_mul_left hp h
              have h' := congrArg (Nat.cast : ℕ → ZMod q) this
              rwa [ZMod.natCast_zmod_val] at h')
        exact
          disjoint_left.1
            (L.strip_disj hne g1 (by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hjq hp)) h3
            hd
    · rw [hd] at h2; exact ray_ray X g3 g4 hl hα hu' h2

theorem shd_w {j : ℕ} (hj : j ≤ q) {x u : ℝ}
    (hx : x ∈ Ico 0 ((t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1)))
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2 ^ n (N + 1))) :
    (f c)^[n N * j] (Rb c (τ + e * x) u) ∈ WDk c n N t y (j : ZMod q) :=
  by
  have X := (slt₁ C).X
  set I : Set (ℝ × ℝ) :=
    Ico 0 ((t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1)) ×ˢ Ioo 0 (1 / 2 ^ n (N + 1)) with hI
  set g : ℝ × ℝ → ℂ := fun z => (f c)^[n N * j] (Rb c (τ + e * z.1) z.2) with hg
  have gc : ContinuousOn g I :=
    (Pseudo.f_iter_diff c _).continuous.comp_continuousOn
      (X.cont.comp (f := fun z : ℝ × ℝ => (τ + e * z.1, z.2)) (by fun_prop) fun z hz =>
        ⟨mem_univ _, hz.2.1⟩)
  have h1 : IsPreconnected (g '' I) :=
    (isPreconnected_Ico.prod isPreconnected_Ioo).image _ gc
  have h2 : Tendsto (fun u : ℝ => g (0, u)) (𝓝[>] 0) (𝓝 (y (N + 1))) :=
    by
    have h3 : Ld (Rb c) τ (y (N + 1)) := d.land C
    have h4 := ((Pseudo.f_iter_diff c (n N * j)).continuous.tendsto _).comp h3
    rw [iter_α C] at h4
    exact h4.congr fun u => by simp [g]
  have x0 := hx.1.trans_lt hx.2
  have h3 : y (N + 1) ∈ closure (g '' I) :=
    mem_closure_of_tendsto h2
      (by
        filter_upwards [Ioo_mem_nhdsGT
            (show (0 : ℝ) < 1 / 2 ^ n (N + 1) by positivity)] with
          u hu using ⟨(0, u), ⟨⟨le_rfl, x0⟩, hu⟩, rfl⟩)
  have h4 : IsPreconnected (insert (y (N + 1)) (g '' I)) :=
    h1.subset_closure (subset_insert _ _) (insert_subset h3 subset_closure)
  refine h4.subset_connectedComponentIn (mem_insert _ _) ?_ (Or.inr ⟨(x, u), ⟨hx, hu⟩, rfl⟩)
  rintro _ (rfl | ⟨z, hz, rfl⟩)
  · exact q_off C hq (α_mem C _)
  · exact (shd_off C d hq hj hz.1 hz.2).2

omit hq
omit [NeZero q] d in
lemma sh_cont' (j : ℕ) {w H : ℝ} :
    ContinuousOn (fun z => (f c)^[n N * j] (shd c τ e z)) (Kr w H) :=
  (Pseudo.f_iter_diff c _).continuous.comp_continuousOn
    ((slt₁ C).X.cont.comp (f := fun z : ℂ => (τ + e * z.re, z.im)) (by fun_prop) fun z hz =>
      ⟨mem_univ _, hz.2.1⟩)

omit [NeZero q] in
lemma sh_base' (j : ℕ) :
    Tendsto (fun u : ℝ => (f c)^[n N * j] (shd c τ e ((0 : ℝ) + u * I))) (𝓝[>] 0)
      (𝓝 (y (N + 1))) :=
  by
  have h3 : Tendsto (Rb c τ) (𝓝[>] 0) (𝓝 (y (N + 1))) := d.land C
  have h4 := ((Pseudo.f_iter_diff c (n N * j)).continuous.tendsto _).comp h3
  rw [iter_α C] at h4
  exact h4.congr fun u => by simp [shd]

omit d in
include hq in
lemma sh_end' {j : ℕ} (hj : j ≤ q) {x : ℝ}
    (hx : Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2)))) :
    Tendsto (fun u : ℝ => (f c)^[n N * j] (shd c τ e (x + u * I))) (𝓝[>] 0)
      (𝓝 (cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 (j : ZMod q)))) :=
  by
  have h4 := ((Pseudo.f_iter_diff c (n N * j)).continuous.tendsto _).comp hx
  rw [hole_pt C hq hj] at h4
  exact h4.congr fun u => by simp [shd]

include hq in
lemma sh_w' {j : ℕ} (hj : j ≤ q) {z : ℂ} (hz : z ∈ Kr (w₁ n N t t') (H₁ n N)) :
    (f c)^[n N * j] (shd c τ e z) ∈ WDk c n N t y (j : ZMod q) ∧
      (f c)^[n N * j] (shd c τ e z) ∉ fill c :=
  ⟨shd_w C d hq hj hz.1 hz.2, (shd_off C d hq hj hz.1 hz.2).1⟩

include hq in
omit [NeZero q] in
/-- the sheet from `t` to `t'`: the last one in the angles of the plane -/
lemma gs_last' {z : ℂ} (hz : z ∈ Kr (w₁ n N t t') (H₁ n N)) :
    (f c)^[n N * q] (shd c τ e z) = shd c τ e (2 ^ n (N + 1) * z) :=
  by
  obtain ⟨z', hz'⟩ := d.per C
  have X := (slt₁ C).X
  have h0 := hz.2.1
  have e1 :
    ((2 : ℂ) ^ n (N + 1) * z).re = 2 ^ n (N + 1) * z.re ∧
      ((2 : ℂ) ^ n (N + 1) * z).im = 2 ^ n (N + 1) * z.im :=
    by
    rw [show (2 : ℂ) ^ n (N + 1) = ((2 ^ n (N + 1) : ℝ) : ℂ) by push_cast; rfl]
    exact ⟨re_ofReal_mul _ _, im_ofReal_mul _ _⟩
  rw [← hq, shd, shd, X.step_iter _ _ _ h0, e1.1, e1.2, mul_add, hz',
    show τ + (z' : ℝ) + 2 ^ n (N + 1) * (e * z.re) = τ + e * (2 ^ n (N + 1) * z.re) + z' by
      ring]
  exact Btt.fam.add_int (c_mem C) _ (mul_pos (pow_pos two_pos _) h0) _

variable {K : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ} {ι ee : ℂ → ℂ}
  (B :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) 1 (cu c (n (N + 1)) (y (N + 1)) 1) q X' σ E hX PX
      h P h₀ P₀ u v a ι ee)
variable {g : ℂ → ℂ} (G : Gl c n N t y X' σ g)
include B G hq

/-- the sheet `j` in the disk of the bush -/
structure Gs' (c : ℂ) (n : ℕ → ℕ) (N : ℕ) (t t' : ℕ → ℝ) (y : ℕ → ℂ) (τ e : ℝ) {q : ℕ}
    (X' : Set ℂ) (σ g : ℂ → ℂ) (j : ℕ) : Prop where
  nd : Nd (g '' WDk c n N t y (j : ZMod q))
  petal : Qtr c (n N) (n (N + 1)) 1 X' σ (j : ZMod q) ⊆ g '' WDk c n N t y (j : ZMod q)
  uo :
    g '' WDk c n N t y (j : ZMod q) ⊆
      Uo (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (j : ZMod q)
  cont :
    ContinuousOn (fun z => g ((f c)^[n N * j] (shd c τ e z))) (Kr (w₁ n N t t') (H₁ n N))
  mem :
    MapsTo (fun z => g ((f c)^[n N * j] (shd c τ e z))) (Kr (w₁ n N t t') (H₁ n N))
      (g '' WDk c n N t y (j : ZMod q))
  maps :
    MapsTo (fun z => g ((f c)^[n N * j] (shd c τ e z))) (Kr (w₁ n N t t') (H₁ n N))
      (ball 0 1 \ ⋃ i, Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ (i : ZMod q))
  base :
    Tendsto (fun u : ℝ => g ((f c)^[n N * j] (shd c τ e ((0 : ℝ) + u * I)))) (𝓝[>] 0) (𝓝 0)
  eq :
    ∀ z ∈ Kr (w₁ n N t t') (H₁ n N),
      σ (g ((f c)^[n N * j] (shd c τ e z))) = (f c)^[n N * j] (shd c τ e z)
  ends :
    ∀ x : ℝ,
      Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2))) →
        ∀ O,
          IsOpen O →
            Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ (j : ZMod q) ⊆ O →
              ∀ᶠ u : ℝ in 𝓝[>] 0, g ((f c)^[n N * j] (shd c τ e (x + u * I))) ∈ O

theorem gs_facts' {j : ℕ} (hj : j ≤ q) : Gs' c n N t t' y τ e (q := q) X' σ g j :=
  by
  have wo := w_sub_o (c := c) (n := n) (N := N) (t := t) (y := y) (j : ZMod q)
  have sX : ∀ x ∈ X', σ x ∈ Bsh c (n N) (n (N + 1)) 1 := fun x hx =>
    B.fill.img ▸ mem_image_of_mem σ hx
  have gc : ∀ x ∈ ODk c n N t y, ContinuousAt g x := fun x hx =>
    G.holo.continuousOn.continuousAt (G.opn.mem_nhds hx)
  have αO : y (N + 1) ∈ ODk c n N t y := x_sub_o C (y_mem C).1
  have vY :
    cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 (j : ZMod q)) ∈
      Yp c (n N) (n (N + 1)) (n (N + 2)) 1 (j : ZMod q) :=
    cu_mem C _
  have vX :
    cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 (j : ZMod q)) ∈ Bsh c (n N) (n (N + 1)) 1 :=
    qp_sub (N := N + 1) C (by omega) (i := 1) _
      (yp_sub (N := N + 1) C (by omega) (i := 1) _ vY)
  refine
    ⟨G.nd B.fill.holo (w_nd C hq _) wo, fun x hx =>
      ⟨σ x, q_sub_w C hq _ hx.2, G.back x hx.1⟩, ?_,
      G.holo.continuousOn.comp (sh_cont' C j) fun z hz => wo (sh_w' C d hq hj hz).1,
      fun z hz => ⟨_, (sh_w' C d hq hj hz).1, rfl⟩, fun z hz => ?_, ?_, fun z hz =>
      G.eq _ (wo (sh_w' C d hq hj hz).1), fun x hx O o1 o2 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨G.maps (wo hx), fun h => ?_⟩
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 h
    have h2 : σ (g x) ∈ Yp c (n N) (n (N + 1)) (n (N + 2)) 1 i := hi'.2
    rw [G.eq _ (wo hx)] at h2
    exact disjoint_left.1 (w_yp hi) hx h2
  · obtain ⟨h1, h2⟩ := sh_w' C d hq hj hz
    refine ⟨G.maps (wo h1), fun h => ?_⟩
    obtain ⟨i, hi'⟩ := mem_iUnion.1 h
    have h3 :
      σ (g ((f c)^[n N * j] (shd c τ e z))) ∈ Yp c (n N) (n (N + 1)) (n (N + 2)) 1 i :=
      hi'.2
    rw [G.eq _ (wo h1)] at h3
    exact h2 (lit_fill C (yp_lit C _ h3))
  · have := (gc _ αO).tendsto.comp (sh_base' C d j)
    rwa [G.zero] at this
  · refine
      ((gc _ (x_sub_o C vX)).tendsto.comp (sh_end' C hq hj hx)).eventually
        (o1.mem_nhds (o2 ⟨G.bush _ vX, ?_⟩))
    rw [mem_preimage, G.eq _ (x_sub_o C vX)]; exact vY

end chain

end MLC.Bus
