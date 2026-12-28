/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuO
public import LeanPool.MandelbrotLocalConnectivity.BuL

/-! # True arcs, VIII: lifts and germs for both sides of the sector

`BuM` and the first part of `BuN` for the sheets `shd c τ e` of `BuO`. -/

public section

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

section chain
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
  (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
variable {K : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ} {ι ee : ℂ → ℂ}
  (B :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) 1 (cu c (n (N + 1)) (y (N + 1)) 1) q X' σ E hX PX
      h P h₀ P₀ u v a ι ee)
variable {τ e : ℝ} (d : Dir (t (N + 1)) (t' (N + 1)) τ e) {g : ℂ → ℂ} (Γ : Gl c n N t y X' σ g)
include C hq B d Γ

/--
**the lifts of the sheets**; they follow each other under the lift `G` of the inverse branch
-/
theorem exists_lifts' {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr)
    (h3 : ∀ x, ‖x‖ < 1 → gg v (pr x) = u x ∧ u (G x) = ι (pr x)) :
    ∃ L : ℕ → ℂ → ℂ,
      (∀ j ≤ q,
          Shl u (fun z => g ((f c)^[n N * j] (shd c τ e z))) (w₁ n N t t') (H₁ n N) (L j)) ∧
        ∀ j < q, ∀ z ∈ Kr (w₁ n N t t') (H₁ n N), L j z = G (L (j + 1) z) :=
  by
  have hp := B.wd.bd.univ
  have ho :
    IsOpen
      (ball (0 : ℂ) 1 \ ⋃ i, Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ (i : ZMod q)) :=
    isOpen_ball.sdiff (isCompact_iUnion fun i => (B.wd.bd.ycont i).cpt).isClosed
  have w0 := w₁_pos C
  have H0 : 0 < H₁ n N := H₁_pos
  have ex :
    ∀ j,
      ∃ L,
        j ≤ q →
          Shl u (fun z => g ((f c)^[n N * j] (shd c τ e z))) (w₁ n N t t') (H₁ n N) L :=
    fun j => by
    by_cases hj : j ≤ q
    · have F := gs_facts' C d hq B Γ hj
      obtain ⟨L, hL⟩ :=
        exists_shl hp ho w0 H0 F.cont F.maps (by rw [B.wd.base]; exact F.base)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose L hL using ex
  refine ⟨L, hL, fun j hj => ?_⟩
  have F := gs_facts' C d hq B Γ hj.le
  have F' := gs_facts' C d hq B Γ (Nat.succ_le_of_lt hj)
  refine
    (hL j hj.le).uniq hp w0 H0
      (Shl.step hp w0 H0 B.wd.base g1 g0 h1 h3 (Pseudo.f_iter_diff c (n N)) B.fill.holo
        B.fill.imm sdiff_subset (fun x hx => (B.comm x hx).symm) F.cont
        (fun z hz => (F.maps hz).1) F.base (fun z hz => ?_) (fun z hz => ?_) ?_
        (hL (j + 1) hj))
  · rw [F.eq z hz, F'.eq z hz, ← Function.iterate_add_apply,
      show n N * (j + 1) = n N + n N * j by ring]
  · rw [F.eq z hz]; exact Pb.d_out (c_mem C) (sh_w' C d hq hj.le hz).2 _
  · rw [B.cusp]; exact cu_deriv C 1 _

/-- **the sheet over the whole sector** -/
theorem full_sheet' {L : ℕ → ℂ → ℂ}
    (hL :
      ∀ j ≤ q,
        Shl u (fun z => g ((f c)^[n N * j] (shd c τ e z))) (w₁ n N t t') (H₁ n N) (L j)) :
    ∃ M,
      Shl u (fun z => g (shd c τ e z)) (t' (N + 1) - t (N + 1)) 1 M ∧
        (∀ z ∈ Kr (w₁ n N t t') (H₁ n N), M z = L 0 z) ∧
          (∀ z ∈ Kr (w₁ n N t t') (H₁ n N), M (2 ^ n (N + 1) * z) = L q z) ∧
            ∀ z ∈ Kr (t' (N + 1) - t (N + 1)) 1, σ (g (shd c τ e z)) = shd c τ e z :=
  by
  have hp := B.wd.bd.univ
  have w0 := w₁_pos C
  have H0 : 0 < H₁ n N := H₁_pos
  have p0 : (0 : ℝ) < 2 ^ n (N + 1) := by positivity
  have p1 : (1 : ℝ) ≤ 2 ^ n (N + 1) := one_le_pow₀ one_le_two
  have pc : (2 : ℂ) ^ n (N + 1) = ((2 ^ n (N + 1) : ℝ) : ℂ) := by push_cast; rfl
  have pc0 : (2 : ℂ) ^ n (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have sc :
    ∀ z ∈ Kr (t' (N + 1) - t (N + 1)) 1, z / 2 ^ n (N + 1) ∈ Kr (w₁ n N t t') (H₁ n N) :=
    fun z hz =>
    by
    have e1 :
      (z / 2 ^ n (N + 1)).re = z.re / 2 ^ n (N + 1) ∧
        (z / 2 ^ n (N + 1)).im = z.im / 2 ^ n (N + 1) :=
      by rw [pc]; exact ⟨div_ofReal_re _ _, div_ofReal_im _ _⟩
    refine ⟨?_, ?_⟩
    · rw [e1.1]; exact ⟨div_nonneg hz.1.1 p0.le, div_lt_div_of_pos_right hz.1.2 p0⟩
    · rw [e1.2]; exact ⟨div_pos hz.2.1 p0, div_lt_div_of_pos_right hz.2.2 p0⟩
  have cn : ∀ z : ℂ, 2 ^ n (N + 1) * (z / 2 ^ n (N + 1)) = z := fun z =>
    mul_div_cancel₀ _ pc0
  have Lq := hL q le_rfl
  have F := gs_facts' C d hq B Γ le_rfl
  have M1 :
    Shl u (fun z => g (shd c τ e z)) (t' (N + 1) - t (N + 1)) 1
      (fun z => L q (z / 2 ^ n (N + 1))) :=
    by
    refine
      ⟨Lq.cont.comp (by fun_prop) sc, fun z hz => Lq.lt _ (sc z hz), fun z hz => ?_, ?_⟩
    · rw [Lq.eq _ (sc z hz), gs_last' C d hq (sc z hz), cn]
    · refine (Lq.base.comp (tends_div p0)).congr fun s => ?_
      simp only [Function.comp]; congr 1; push_cast; ring
  have sub : Kr (w₁ n N t t') (H₁ n N) ⊆ Kr (t' (N + 1) - t (N + 1)) 1 := fun z hz =>
    by
    obtain ⟨y', K, S⟩ := exists_nst C
    have L := S.lv (N + 1) (by omega) (by omega)
    exact
      ⟨⟨hz.1.1, hz.1.2.trans_le (div_le_self (sub_pos.2 L.A.C.lt).le p1)⟩, hz.2.1,
        hz.2.2.trans_le (by rw [H₁]; exact div_le_self zero_le_one p1)⟩
  refine
    ⟨_, M1, ?_, fun z hz => by rw [mul_div_cancel_left₀ _ pc0], fun z hz => ?_⟩
  · refine
      Shl.uniq (g := fun z => g (shd c τ e z)) hp w0 H0
        ⟨M1.cont.mono sub, fun z hz => M1.lt z (sub hz), fun z hz => M1.eq z (sub hz),
          M1.base⟩
        ?_
    have := hL 0 (Nat.zero_le _)
    simpa only [mul_zero, Function.iterate_zero, id] using this
  · have := F.eq _ (sc z hz)
    rwa [gs_last' C d hq (sc z hz), cn] at this

end chain

section germs
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
  (C : Chain c (N + 3) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q) {τ e : ℝ}
  (d : Dir (t (N + 1)) (t' (N + 1)) τ e)
include C hq d

omit d in
/-- **the germs of the arcs in the disks of the holes** -/
theorem exists_germs' {K : ℝ} {D : ZMod q → Dsk K} {σ' G' : ZMod q → ℂ → ℂ}
    (H : ∀ j, Dk (D j) (σ' j) (cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 j)))
    (ps : ∀ j, PStep (D (j + 1)) (D j) (G' j))
    (semi' :
      ∀ j w, ‖w‖ < 1 → (f c)^[n N] (σ' j ((D j).p (G' j w))) = σ' (j + 1) ((D (j + 1)).p w))
    {x : ℝ} (hx : x ∈ Ico 0 (w₁ n N t t'))
    (hl : Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2)))) :
    ∃ β : ℕ → ℝ → ℂ,
      (∀ j ≤ q,
          ∃ δ > 0,
            ContinuousOn (β j) (Ioo 0 δ) ∧
              Tendsto (β j) (𝓝[>] 0) (𝓝 0) ∧
                ∀ s ∈ Ioo 0 δ,
                  ‖β j s‖ < 1 ∧
                    σ' (j : ZMod q) ((D (j : ZMod q)).p (β j s)) =
                      (f c)^[n N * j] (shd c τ e (x + s * I))) ∧
        ∀ j < q, ∀ᶠ s in 𝓝[>] (0 : ℝ), β j s = G' (j : ZMod q) (β (j + 1) s) :=
  by
  have C' : Chain c (N + 2) n t t' ρ y := pred' C (by omega)
  have H0 : 0 < H₁ n N := H₁_pos
  have ex :
    ∀ j : ℕ,
      ∃ β : ℝ → ℂ,
        j ≤ q →
          ∃ δ > 0,
            ContinuousOn β (Ioo 0 δ) ∧
              Tendsto β (𝓝[>] 0) (𝓝 0) ∧
                ∀ s ∈ Ioo 0 δ,
                  ‖β s‖ < 1 ∧
                    σ' (j : ZMod q) ((D (j : ZMod q)).p (β s)) =
                      (f c)^[n N * j] (shd c τ e (x + s * I)) :=
    fun j => by
    by_cases hj : j ≤ q
    · obtain ⟨c1, c2, c3⟩ := (H (j : ZMod q)).comp
      obtain ⟨b, δ, d0, -, b1, b2, b3⟩ :=
        lift_germ' c1 c2 (c := fun s : ℝ => (f c)^[n N * j] (shd c τ e (x + s * I))) H0
          ((sh_cont' C' j).comp (by fun_prop) fun s hs => kr_mem hx hs)
          (by rw [c3]; exact sh_end' C' hq hj hl)
      exact ⟨b, fun _ => ⟨δ, d0, b1, b2, b3⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose β hβ using ex
  refine ⟨β, hβ, fun j hj => ?_⟩
  obtain ⟨δ, d0, -, b2, b3⟩ := hβ j hj.le
  obtain ⟨δ', d0', -, b2', b3'⟩ := hβ (j + 1) hj
  obtain ⟨c1, c2, c3⟩ := (H (j : ZMod q)).comp
  have P := ps (j : ZMod q)
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have Fd := Pseudo.f_iter_diff c (n N)
  refine
    germ_eq (Φ := fun w => (f c)^[n N] (σ' (j : ZMod q) ((D (j : ZMod q)).p w)))
      (Fd.comp_differentiableOn c1) (z₀ := 0) (by simp) ?_ b2 ?_ ?_
  · have h1 :=
      (Fd (σ' (j : ZMod q) ((D (j : ZMod q)).p 0))).hasDerivAt.comp 0
        (c1.differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
    rw [show deriv (fun w => (f c)^[n N] (σ' (j : ZMod q) ((D (j : ZMod q)).p w))) 0 = _
        from h1.deriv,
      c3]
    exact mul_ne_zero (cu_deriv (N := N + 1) C _ _) c2
  · have := (P.self.1.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp b2'
    rwa [P.zero] at this
  · filter_upwards [Ioo_mem_nhdsGT d0, Ioo_mem_nhdsGT d0'] with s hs hs'
    have e1 := (b3' s hs').2
    rw [Nat.cast_succ] at e1
    rw [(b3 s hs).2, semi' _ _ (b3' s hs').1, e1, ← Function.iterate_add_apply,
      show n N * (j + 1) = n N + n N * j by ring]

end germs

section chain
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
variable (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
variable {K : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ} {ι ee : ℂ → ℂ}
  (B :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) 1 (cu c (n (N + 1)) (y (N + 1)) 1) q X' σ E hX PX
      h P h₀ P₀ u v a ι ee)
variable {τ e : ℝ} (d : Dir (t (N + 1)) (t' (N + 1)) τ e) {g : ℂ → ℂ} (Γ : Gl c n N t y X' σ g)
include C hq B d Γ

/-- **the sheets end in the strips** -/
theorem sheet_ends' {L : ℕ → ℂ → ℂ}
    (hL :
      ∀ j ≤ q,
        Shl u (fun z => g ((f c)^[n N * j] (shd c τ e z))) (w₁ n N t t') (H₁ n N) (L j))
    {x : ℝ} (hx : x ∈ Ico 0 (w₁ n N t t'))
    (hl : Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2)))) {j : ℕ} (hj : j ≤ q)
    {A : ℂ → ℂ}
    (hA :
      CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (Qtr c (n N) (n (N + 1)) 1 X' σ) h P u
        (j : ZMod q) A) :
    ∀ ε > 0,
      ∀ᶠ s : ℝ in 𝓝[>] 0, L j (x + s * I) ∈ A '' (S (h (j : ZMod q)) ∩ {z | z.im < ε}) :=
  by
  have F := gs_facts' C d hq B Γ hj
  exact Shl.ends B.wd B.ptl H₁_pos (hL j hj) hA F.nd F.petal F.uo F.mem hx (F.ends x hl)

/--
**the last arc**: the sheet of the sector in the strip `A₀`, and the lift that belongs to the
access at its end
-/
theorem last_arc' {L : ℕ → ℂ → ℂ}
    (hL :
      ∀ j ≤ q,
        Shl u (fun z => g ((f c)^[n N * j] (shd c τ e z))) (w₁ n N t t') (H₁ n N) (L j))
    {x : ℝ} (hx : 0 < x) (hx' : x < w₁ n N t t')
    (hl : Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2)))) {A₀ : ℂ → ℂ}
    (hA :
      CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (Qtr c (n N) (n (N + 1)) 1 X' σ) h P u
        (0 : ZMod q) A₀)
    {K' : ℝ} {D : Dsk K'} {σ' ξ : ℂ → ℂ} {vv : ℂ} (H : Dk D σ' vv)
    (lk : Link σ (P 0) (h 0) D σ' ξ)
    (low : ∀ ε > 0, ∃ δ > 0, ∀ w ∈ S (h 0), w.im < δ → D.hX - ε < (ξ w).im)
    {l₀ l₁ : ZMod D.r} (hκ₁ : RayG c σ' (τ + e * x) (D.κ l₁))
    (hκ : RayG c σ' (τ + e * (2 ^ n (N + 1) * x)) (D.κ l₀)) :
    ∃ (W lam lam₁ : ℂ → ℂ),
      ContinuousOn W (Kr (t' (N + 1) - t (N + 1)) 1) ∧
        MapsTo W (Kr (t' (N + 1) - t (N + 1)) 1) (S (h 0)) ∧
          (∀ z ∈ Kr (t' (N + 1) - t (N + 1)) 1, σ' (D.R (ξ (W z))) = shd c τ e z) ∧
            (∀ z ∈ Kr (w₁ n N t t') (H₁ n N),
                A₀ (W z) = L 0 z ∧ A₀ (W (2 ^ n (N + 1) * z)) = L q z) ∧
              (∀ ε > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, D.hX - ε < (ξ (W (x + s * I))).im) ∧
                (∀ ε > 0,
                    ∀ᶠ s : ℝ in 𝓝[>] 0,
                      D.hX - ε < (ξ (W ((2 ^ n (N + 1) * x : ℝ) + s * I))).im) ∧
                  Acs D.p D.R D.hX (D.κ l₁) lam₁ ∧
                    Tendsto (fun s : ℝ => lam₁ (ξ (W (x + s * I)))) (𝓝[>] 0) (𝓝 0) ∧
                      Acs D.p D.R D.hX (D.κ l₀) lam ∧
                        Tendsto (fun s : ℝ => lam (ξ (W ((2 ^ n (N + 1) * x : ℝ) + s * I))))
                          (𝓝[>] 0) (𝓝 0) :=
  by
  have hS := hA.lf.1
  have hP := hA.lf.2
  obtain ⟨ti, -, t2, t3, t4, t5⟩ := Fl.exists_inv (isOpen_S _) hS.1 hS.2.1
  rw [hS.2.2] at t2 t3 t4
  obtain ⟨Mm, M1, M2, M3, M4⟩ := full_sheet' C hq B d Γ hL
  have p0 : (0 : ℝ) < 2 ^ n (N + 1) := by positivity
  have mb : MapsTo Mm (Kr (t' (N + 1) - t (N + 1)) 1) (ball 0 1) := fun z hz =>
    mem_ball1.2 (M1.lt z hz)
  have hxw : 2 ^ n (N + 1) * x < t' (N + 1) - t (N + 1) :=
    by
    have := (lt_div_iff₀ p0).1 hx'
    linarith
  have scl :
    ∀ z ∈ Kr (w₁ n N t t') (H₁ n N),
      2 ^ n (N + 1) * z ∈ Kr (t' (N + 1) - t (N + 1)) 1 ∧
        z ∈ Kr (t' (N + 1) - t (N + 1)) 1 :=
    fun z hz => by
    have p1 : (1 : ℝ) ≤ 2 ^ n (N + 1) := one_le_pow₀ one_le_two
    have e1 :
      ((2 : ℂ) ^ n (N + 1) * z).re = 2 ^ n (N + 1) * z.re ∧
        ((2 : ℂ) ^ n (N + 1) * z).im = 2 ^ n (N + 1) * z.im :=
      by
      rw [show (2 : ℂ) ^ n (N + 1) = ((2 ^ n (N + 1) : ℝ) : ℂ) by push_cast; rfl]
      exact ⟨re_ofReal_mul _ _, im_ofReal_mul _ _⟩
    have a1 := (lt_div_iff₀ p0).1 hz.1.2
    have a2 := (lt_div_iff₀ p0).1 hz.2.2
    have a3 := hz.1.1; have a4 := hz.2.1
    refine
      ⟨⟨by rw [e1.1]; exact ⟨by positivity, by linarith⟩, by
          rw [e1.2]
          exact ⟨by positivity, by linarith⟩⟩,
        ⟨a3, by nlinarith⟩, a4, by nlinarith⟩
  have wS : MapsTo (fun z => ti (Mm z)) (Kr (t' (N + 1) - t (N + 1)) 1) (S (h 0)) :=
    fun z hz => t3 (mb hz)
  have eqR : ∀ z ∈ Kr (t' (N + 1) - t (N + 1)) 1, σ' (D.R (ξ (ti (Mm z)))) = shd c τ e z :=
    fun z hz => by
    rw [← lk.proj _ (wS hz), ← hP _ (wS hz), t4 _ (mb hz), M1.eq z hz, M4 z hz]
  have wc : ContinuousOn (fun z => ti (Mm z)) (Kr (t' (N + 1) - t (N + 1)) 1) :=
    t2.continuousOn.comp M1.cont mb
  have hI : x ∈ Ico 0 (w₁ n N t t') := ⟨hx.le, hx'⟩
  have A0 :
    CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (Qtr c (n N) (n (N + 1)) 1 X' σ) h P u
      ((0 : ℕ) : ZMod q) A₀ :=
    by rw [Nat.cast_zero]; exact hA
  have Aq :
    CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (Qtr c (n N) (n (N + 1)) 1 X' σ) h P u
      (q : ZMod q) A₀ :=
    by rw [ZMod.natCast_self]; exact hA
  have low1 : ∀ ε > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, D.hX - ε < (ξ (ti (Mm (x + s * I)))).im :=
    fun ε hε => by
    obtain ⟨δ, d0, hd⟩ := low ε hε
    have h1 := sheet_ends' C hq B d Γ hL hI hl (Nat.zero_le _) A0 δ d0
    rw [Nat.cast_zero] at h1
    filter_upwards [h1, kr_ev hI H₁_pos] with s ⟨w, ⟨w1, w2⟩, w3⟩ hs
    rw [M2 _ hs, ← w3, t5 w w1]; exact hd w w1 w2
  have low2 :
    ∀ ε > 0,
      ∀ᶠ s : ℝ in 𝓝[>] 0, D.hX - ε < (ξ (ti (Mm ((2 ^ n (N + 1) * x : ℝ) + s * I)))).im :=
    fun ε hε => by
    obtain ⟨δ, d0, hd⟩ := low ε hε
    have h1 := sheet_ends' C hq B d Γ hL hI hl le_rfl Aq δ d0
    rw [ZMod.natCast_self] at h1
    have h2 := (tends_div p0).eventually (h1.and (kr_ev hI (H₁_pos (n := n) (N := N))))
    filter_upwards [h2] with s ⟨⟨w, ⟨w1, w2⟩, w3⟩, hs⟩
    have e1 :
      ((2 ^ n (N + 1) * x : ℝ) + s * I : ℂ) =
        2 ^ n (N + 1) * (x + (s / 2 ^ n (N + 1) : ℝ) * I) :=
      by
      have : (2 : ℂ) ^ n (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      push_cast; field_simp
    rw [e1, M3 _ hs, ← w3, t5 w w1]; exact hd w w1 w2
  have hJ : 2 ^ n (N + 1) * x ∈ Ico 0 (t' (N + 1) - t (N + 1)) := ⟨by positivity, hxw⟩
  obtain ⟨lam, l1, l2⟩ :=
    H.acs hκ (V := fun s : ℝ => ξ (ti (Mm ((2 ^ n (N + 1) * x : ℝ) + s * I)))) one_pos
      (lk.holo.continuousOn.comp
        (wc.comp (f := fun s : ℝ => (((2 ^ n (N + 1) * x : ℝ) : ℂ) + s * I)) (by fun_prop)
          fun s hs => kr_mem hJ hs)
        fun s hs => wS (kr_mem hJ hs))
      (fun s hs => lk.maps (wS (kr_mem hJ hs)))
      (fun s hs => by rw [eqR _ (kr_mem hJ hs), shd_at]) low2
  have hJ' : x ∈ Ico 0 (t' (N + 1) - t (N + 1)) :=
    ⟨hx.le, by
      have p1 : (1 : ℝ) ≤ 2 ^ n (N + 1) := one_le_pow₀ one_le_two
      nlinarith⟩
  obtain ⟨lam₁, k1, k2⟩ :=
    H.acs hκ₁ (V := fun s : ℝ => ξ (ti (Mm (x + s * I)))) one_pos
      (lk.holo.continuousOn.comp
        (wc.comp (f := fun s : ℝ => ((x : ℂ) + s * I)) (by fun_prop) fun s hs =>
          kr_mem hJ' hs)
        fun s hs => wS (kr_mem hJ' hs))
      (fun s hs => lk.maps (wS (kr_mem hJ' hs)))
      (fun s hs => by rw [eqR _ (kr_mem hJ' hs), shd_at]) low1
  exact
    ⟨fun z => ti (Mm z), lam, lam₁, wc, wS, eqR, fun z hz =>
      ⟨by beta_reduce; rw [t4 _ (mb (scl z hz).2), M2 z hz], by
        beta_reduce
        rw [t4 _ (mb (scl z hz).1), M3 z hz]⟩,
      low1, low2, k1, k2, l1, l2⟩

end chain

end MLC.Bus
