/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZB

/-! # True arcs, II: sheets of rays and their lifts

`Kr w H` = the box `0 ≤ re z < w`, `0 < im z < H`: `z = x + u i` stands for the ray of angle `t +
x` at the potential `u`. A sheet `g : Kr w H → Ω` that tends to `p 0` on the first ray has exactly
one lift through the universal covering `p` that tends to `0`
on the first ray (`Shl`, `exists_shl`, `Shl.uniq`). `Shl.step`: the lifts of inverse branches
carry lifts to lifts; `Shl.ends`: on every ray that ends in a hole the lift ends in the strips of
that hole. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Pt
open MLC.CanonProof (AF)

noncomputable section
namespace MLC.Bus

/-- two lifts through a locally injective map that have the same limit at the end of a curve
-/
lemma lift_uq {Φ : ℂ → ℂ} {K : Set ℂ} (hK : IsPreconnected K) {f g : ℂ → ℂ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ z ∈ K, ∃ V, IsOpen V ∧ f z ∈ V ∧ InjOn Φ V) (he : ∀ z ∈ K, Φ (f z) = Φ (g z))
    {a : ℂ} (ha : ∃ V, IsOpen V ∧ a ∈ V ∧ InjOn Φ V) {c : ℝ → ℂ}
    (hc : ∀ᶠ u in 𝓝[>] (0 : ℝ), c u ∈ K) (h1 : Tendsto (fun u => f (c u)) (𝓝[>] 0) (𝓝 a))
    (h2 : Tendsto (fun u => g (c u)) (𝓝[>] 0) (𝓝 a)) : ∀ z ∈ K, f z = g z :=
  by
  obtain ⟨V, v1, v2, v3⟩ := ha
  obtain ⟨u, a1, a2, a3⟩ :=
    (hc.and ((h1.eventually (v1.mem_nhds v2)).and (h2.eventually (v1.mem_nhds v2)))).exists
  exact lift_eq hK hf hg h he a1 (v3 a2 a3 (he _ a1))

/-- a germ of a curve is lifted through a locally injective map of the disk -/
lemma lift_germ' {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1)) (h0 : deriv Φ 0 ≠ 0)
    {c : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn c (Ioo 0 ε))
    (c0 : Tendsto c (𝓝[>] 0) (𝓝 (Φ 0))) :
    ∃ b : ℝ → ℂ,
      ∃ δ > 0,
        δ ≤ ε ∧
          ContinuousOn b (Ioo 0 δ) ∧
            Tendsto b (𝓝[>] 0) (𝓝 0) ∧ ∀ s ∈ Ioo 0 δ, ‖b s‖ < 1 ∧ Φ (b s) = c s :=
  by
  obtain ⟨V, v1, v2, v3⟩ := inj_of_deriv hd (x := 0) (by simp) h0
  have h1 : ContinuousOn (fun s : ℝ => if s = 0 then 0 else c s - Φ 0) (Ico 0 ε) :=
    ext_zero (hc.sub continuousOn_const) (by simpa using c0.sub_const (Φ 0))
  obtain ⟨δ, d0, d1, x, x1, x2, x3⟩ :=
    lift_germ (v1.inter isOpen_ball) (hd.mono inter_subset_right)
      (v3.mono inter_subset_left) ⟨v2, mem_ball_self one_pos⟩ hε
      (h1.add (continuousOn_const (c := Φ 0))) (by simp)
  refine
    ⟨x, δ, d0, d1, x1.mono Ioo_subset_Ico_self, x2 ▸ tends_of d0 x1, fun s hs =>
      ⟨mem_ball1.1 (x3 s ⟨hs.1.le, hs.2⟩).1.2, ?_⟩⟩
  have := (x3 s ⟨hs.1.le, hs.2⟩).2
  simpa [hs.1.ne'] using this

/-- the box of angles and potentials -/
def Kr (w H : ℝ) : Set ℂ := {z | z.re ∈ Ico 0 w ∧ z.im ∈ Ioo 0 H}

lemma kr_convex (w H : ℝ) : Convex ℝ (Kr w H) :=
  ((convex_Ico (0 : ℝ) w).linear_preimage reLm).inter ((convex_Ioo (0 : ℝ) H).linear_preimage imLm)

lemma kr_mem {w H x u : ℝ} (hx : x ∈ Ico 0 w) (hu : u ∈ Ioo 0 H) :
    (x + u * I : ℂ) ∈ Kr w H := by simp only [Kr, mem_ofPred_eq]; simpa using ⟨hx, hu⟩

lemma kr_ev {w H x : ℝ} (hx : x ∈ Ico 0 w) (hH : 0 < H) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, (x + u * I : ℂ) ∈ Kr w H := by
  filter_upwards [Ioo_mem_nhdsGT hH] with u hu using kr_mem hx hu

/-- **the lift of a sheet** -/
structure Shl (p g : ℂ → ℂ) (w H : ℝ) (L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L (Kr w H)
  lt : ∀ z ∈ Kr w H, ‖L z‖ < 1
  eq : ∀ z ∈ Kr w H, p (L z) = g z
  base : Tendsto (fun u : ℝ => L ((0 : ℝ) + u * I)) (𝓝[>] 0) (𝓝 0)

section
variable {Ω : Set ℂ} {p g : ℂ → ℂ} {w H : ℝ}

theorem exists_shl (hp : Univ Ω p) (hΩ : IsOpen Ω) (hw : 0 < w) (hH : 0 < H)
    (hg : ContinuousOn g (Kr w H)) (hm : MapsTo g (Kr w H) Ω)
    (h0 : Tendsto (fun u : ℝ => g ((0 : ℝ) + u * I)) (𝓝[>] 0) (𝓝 (p 0))) :
    ∃ L, Shl p g w H L :=
  by
  have m : ∀ u ∈ Ioo 0 H, ((0 : ℝ) + u * I : ℂ) ∈ Kr w H := fun u hu =>
    kr_mem ⟨le_rfl, hw⟩ hu
  have cc : ContinuousOn (fun u : ℝ => ((0 : ℝ) + u * I : ℂ)) (Ioo 0 H) := by fun_prop
  obtain ⟨b, δ, d0, d1, b1, b2, b3⟩ :=
    lift_germ' hp.diff (hp.deriv_ne 0 (mem_ball_self one_pos)) hH (hg.comp cc m) h0
  have hh : δ / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  have sub : Ioo 0 δ ⊆ Ioo 0 H := Ioo_subset_Ioo_right d1
  obtain ⟨L, l1, l2, l3, l4⟩ :=
    hp.lift_convex hΩ (kr_convex w H) hg hm (m _ (sub hh)) (b3 _ hh).1 (b3 _ hh).2
  refine ⟨L, l1, l2, l3, b2.congr' ?_⟩
  have :=
    lift_eq (q := p) (isPreconnected_Ioo (a := (0 : ℝ)) (b := δ)) b1
      ((l1.comp cc m).mono sub) (fun u hu => hp.inj_near (b3 u hu).1)
      (fun u hu => by rw [(b3 u hu).2]; exact (l3 _ (m u (sub hu))).symm) hh l4.symm
  filter_upwards [Ioo_mem_nhdsGT d0] with u hu using this u hu

lemma Shl.near (hp : Univ Ω p) {L : ℂ → ℂ} (h : Shl p g w H L) :
    ∀ z ∈ Kr w H, ∃ V, IsOpen V ∧ L z ∈ V ∧ InjOn p V := fun z hz => hp.inj_near (h.lt z hz)

theorem Shl.uniq (hp : Univ Ω p) (hw : 0 < w) (hH : 0 < H) {L L' : ℂ → ℂ}
    (h : Shl p g w H L) (h' : Shl p g w H L') : ∀ z ∈ Kr w H, L z = L' z :=
  lift_uq (kr_convex w H).isPreconnected h.cont h'.cont (h.near hp)
    (fun z hz => by rw [h.eq z hz, h'.eq z hz]) (hp.inj_near (by simp)) (c := fun u : ℝ =>
    (0 : ℝ) + u * I) (kr_ev ⟨le_rfl, hw⟩ hH) h.base h'.base

/--
**the lift of the inverse branch carries lifts to lifts.** `σ` = the map of the disk to the plane,
`F` = the dynamics, `g₁` = the sheet one step before `g₂`
-/
theorem Shl.step (hp : Univ Ω p) (hw : 0 < w) (hH : 0 < H) (p0 : p 0 = 0) {v : ℂ}
    {ι G pr σ F g₁ g₂ L : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) (hF : Differentiable ℂ F)
    (hσ : DifferentiableOn ℂ σ (ball 0 1)) (hσ' : ∀ x ∈ ball (0 : ℂ) 1, deriv σ x ≠ 0)
    (hΩ : Ω ⊆ ball 0 1) (semi : ∀ x, ‖x‖ < 1 → σ (gg v x) = F (σ (ι x)))
    (hg : ContinuousOn g₁ (Kr w H)) (hm : MapsTo g₁ (Kr w H) (ball 0 1))
    (hb : Tendsto (fun u : ℝ => g₁ ((0 : ℝ) + u * I)) (𝓝[>] 0) (𝓝 0))
    (he : ∀ z ∈ Kr w H, σ (g₂ z) = F (σ (g₁ z))) (hd : ∀ z ∈ Kr w H, deriv F (σ (g₁ z)) ≠ 0)
    (hd0 : deriv F (σ 0) ≠ 0) (hL : Shl p g₂ w H L) : Shl p g₁ w H (fun z => G (L z)) :=
  by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have kp := (kr_convex w H).isPreconnected
  have lb : MapsTo L (Kr w H) (ball 0 1) := fun z hz => mem_ball1.2 (hL.lt z hz)
  have ev := kr_ev (w := w) (x := 0) ⟨le_rfl, hw⟩ hH
  have gc : ContinuousOn (fun z => G (L z)) (Kr w H) := g1.1.continuousOn.comp hL.cont lb
  have gm : MapsTo (fun z => G (L z)) (Kr w H) (ball 0 1) := fun z hz => g1.2 (lb hz)
  have gt : Tendsto (fun u : ℝ => G (L ((0 : ℝ) + u * I))) (𝓝[>] 0) (𝓝 0) :=
    by
    have := (g1.1.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp hL.base
    rwa [g0] at this
  have pm : MapsTo p (ball 0 1) (ball 0 1) := fun x hx => hΩ (hp.maps hx)
  have pt : Tendsto (fun u : ℝ => p (G (L ((0 : ℝ) + u * I)))) (𝓝[>] 0) (𝓝 0) :=
    by
    have := (hp.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp gt
    rwa [p0] at this
  have st := hσ.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)
  have pc : ContinuousOn (fun z => p (G (L z))) (Kr w H) := hp.diff.continuousOn.comp gc gm
  have pb : MapsTo (fun z => p (G (L z))) (Kr w H) (ball 0 1) := fun z hz => pm (gm hz)
  have Fi : ∀ x, deriv F x ≠ 0 → ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn F V := fun x hx =>
    by
    have h1 := ((hF.analyticAt x).hasStrictDerivAt).hasStrictFDerivAt_equiv hx
    exact
      ⟨_, (h1.toOpenPartialHomeomorph F).open_source, h1.mem_toOpenPartialHomeomorph_source,
        (h1.toOpenPartialHomeomorph F).injOn⟩
  have k1 : ∀ z ∈ Kr w H, σ (g₁ z) = σ (p (G (L z))) :=
    lift_uq kp (hσ.continuousOn.comp hg hm) (hσ.continuousOn.comp pc pb)
      (fun z hz => Fi _ (hd z hz))
      (fun z hz => by
        have l := hL.lt z hz
        rw [(h3 _ l).2, ← semi _ (h1.lt l), (h3 _ l).1, hL.eq z hz, he z hz])
      (Fi _ hd0) ev (st.tendsto.comp hb) (st.tendsto.comp pt)
  have k2 :=
    lift_uq kp pc hg (fun z hz => inj_of_deriv hσ (mem_ball1.1 (pb hz)) (hσ' _ (pb hz)))
      (fun z hz => (k1 z hz).symm) (inj_of_deriv hσ (x := 0) (by simp) (hσ' 0 b0)) ev pt hb
  exact ⟨gc, fun z hz => mem_ball1.1 (gm hz), k2, gt⟩
end

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ}
variable (B : Wd K X Y h P h₀ P₀ p hX R v a k ι e) (T : Ptl X Y v k ι Q)
include B T

/-- **the lift ends in the strips of the hole** -/
theorem Shl.ends {w H : ℝ} {g L : ℂ → ℂ} (hH : 0 < H) (hL : Shl p g w H L) {j : ZMod q}
    {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W)
    (h2 : W ⊆ Uo Y j) (hg : MapsTo g (Kr w H) W) {x : ℝ} (hx : x ∈ Ico 0 w)
    (hY : ∀ O, IsOpen O → Y j ⊆ O → ∀ᶠ u : ℝ in 𝓝[>] 0, g (x + u * I) ∈ O) :
    ∀ ε > 0, ∀ᶠ u : ℝ in 𝓝[>] 0, L (x + u * I) ∈ l '' (S (h j) ∩ {z | z.im < ε}) :=
  fun ε hε =>
  by
  set X₁ : ℝ → ℝ := fun s => x * max 0 (min 1 (3 * s - 1)) with hX₁
  set U₁ : ℝ → ℝ := fun s => H / 2 * min s (1 - s) with hU₁
  set c : ℝ → ℂ := fun s => X₁ s + U₁ s * I with hc
  have cc : Continuous c := by fun_prop
  have hr : ∀ s, max 0 (min 1 (3 * s - 1)) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cm : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ Kr w H := fun s hs =>
    by
    have h3 : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
    have h4 : min s (1 - s) ≤ s := min_le_left _ _
    exact
      kr_mem
        ⟨mul_nonneg hx.1 (hr s).1, (mul_le_of_le_one_right hx.1 (hr s).2).trans_lt hx.2⟩
        ⟨by positivity, by simp only [U₁]; nlinarith [hs.2]⟩
  have t1 : Tendsto (fun s => L (c s)) (𝓝[>] 0) (𝓝 0) :=
    by
    have h3 : Tendsto (fun s : ℝ => H / 2 * s) (𝓝[>] 0) (𝓝[>] 0) :=
      by
      have := tends_div (k := (H / 2)⁻¹) (by positivity)
      exact this.congr fun s => by rw [div_inv_eq_mul, mul_comm]
    refine (hL.base.comp h3).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
    have e1 : max 0 (min 1 (3 * s - 1)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith [hs.2]))
    have e2 : min s (1 - s) = s := min_eq_left (by linarith [hs.2])
    simp only [Function.comp, c, X₁, U₁, e1, e2, mul_zero]
  have ce : ∀ s, 2 / 3 ≤ s → c s = x + (H / 2 * (1 - s) : ℝ) * I := fun s hs =>
    by
    have e1 : max 0 (min 1 (3 * s - 1)) = 1 := by rw [min_eq_left (by linarith)]; norm_num
    have e2 : min s (1 - s) = 1 - s := min_eq_right (by linarith)
    simp only [c, X₁, U₁, e1, e2, mul_one]
  have g1 : ContinuousOn (fun s => L (c s)) (Ioo 0 1) := hL.cont.comp cc.continuousOn cm
  have g2 := ext_zero g1 t1
  have b0 : p 0 ∈ W := by rw [B.base]; exact h1 (T.zero j)
  obtain ⟨t₀, a1, a2⟩ :=
    cl_arc B T hl hW h1 h2 g2 (by simp)
      (fun s hs => by
        rcases hs.1.eq_or_lt with rfl | h3
        · simpa using b0
        · rw [ite_eq_right h3.ne']; exact ⟨hL.lt _ (cm s ⟨h3, hs.2⟩), by
              rw [hL.eq _ (cm s ⟨h3, hs.2⟩)]
              exact hg (cm s ⟨h3, hs.2⟩)⟩)
      (fun O o1 o2 => by
        obtain ⟨δ, d0, -, hδ⟩ := ev_Ioo (hY O o1 o2) one_pos
        refine
          ⟨max (2 / 3) (1 - δ / H),
            max_lt (by norm_num) (by linarith [show 0 < δ / H by positivity]), fun s hs =>
            ?_⟩
        have s1 : 2 / 3 ≤ s := (le_max_left _ _).trans hs.1
        have s2 : 1 - δ / H ≤ s := (le_max_right _ _).trans hs.1
        have s3 : H * (1 - s) ≤ δ :=
          by
          have := mul_le_mul_of_nonneg_left (show 1 - s ≤ δ / H by linarith) hH.le
          rwa [mul_div_cancel₀ _ hH.ne'] at this
        have s4 : 0 < H * (1 - s) := mul_pos hH (by linarith [hs.2])
        have s5 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hs.2⟩
        rw [ite_eq_right s5.1.ne', hL.eq _ (cm s s5), ce s s1]
        exact hδ _ ⟨by linarith, by linarith⟩)
      ε hε
  have hm : max t₀ (2 / 3) < 1 := max_lt a1.2 (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT
      (show 0 < H / 2 * (1 - max t₀ (2 / 3)) from
        mul_pos (by positivity) (by linarith))] with
    u hu
  set s := 1 - u / (H / 2) with hs
  have s1 : max t₀ (2 / 3) ≤ s :=
    by
    have : u / (H / 2) < 1 - max t₀ (2 / 3) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hu.2]
    linarith
  have s2 : s < 1 := by linarith [show 0 < u / (H / 2) from div_pos hu.1 (by positivity)]
  have s3 : 2 / 3 ≤ s := (le_max_right _ _).trans s1
  have := a2 s ⟨(le_max_left _ _).trans s1, s2⟩
  beta_reduce  at this
  rwa [ite_eq_right (by linarith : s ≠ 0), ce s s3,
    show H / 2 * (1 - s) = u by rw [hs]; field_simp; ring] at this
end

end MLC.Bus
