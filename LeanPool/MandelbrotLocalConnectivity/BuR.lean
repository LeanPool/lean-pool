/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuQ
public import LeanPool.MandelbrotLocalConnectivity.PtZD
public import LeanPool.MandelbrotLocalConnectivity.PtZF

/-! # True arcs, X: **the marks for every bush, every hole and every access**

* `Mk.pull`: the lifts of the inverse branch of `f^k` between two bushes carry marks to marks,
  with the same constant;
* `acc_split`: every access of a hole is `f^(κ-1)` of an access in the first or in the last part
  of the sector;
* `all_marks`: together. -/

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

lemma inj_iter {c : ℂ} (k : ℕ) {z : ℂ} (h : deriv (f c)^[k] z ≠ 0) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn (f c)^[k] V :=
  by
  have h1 :=
    (((Pseudo.f_iter_diff c k).analyticAt z).hasStrictDerivAt).hasStrictFDerivAt_equiv h
  exact
    ⟨_, (h1.toOpenPartialHomeomorph _).open_source, h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph _).injOn⟩

/-- **pull-back of a mark.** `T`, `T'` = the lifts of the inverse branch of `f^k` on both sides.
`hs`: the sheet is not in the filled set; `hn`: the maps have no critical point over the strips -/
theorem Mk.pull {C₀ : ℝ} {c : ℂ} (hc : c ∈ M) {a k : ℕ} {τ e w H x : ℝ} (hw : 0 < w) (hH : 0 < H)
    (hx : x ∈ Ico 0 w) {σ₁ u₁ σ₂ u₂ σ₁' σ₂' G G' : ℂ → ℂ} {K : ℝ} {D₁ D₂ : Dsk K} {α v : ℂ}
    (T1 : Self G) (T2 : G 0 = 0) (T3 : ∀ x, ‖x‖ < 1 → (f c)^[k] (σ₂ (u₂ (G x))) = σ₁ (u₁ x))
        (T1' : Self G') (T2' : G' 0 = 0) (T3' : ∀ x, ‖x‖ < 1 → (f c)^[k] (σ₂' (D₂.p (G' x))) =
        σ₁' (D₁.p x))
    (c2 : DifferentiableOn ℂ (fun x => σ₂ (u₂ x)) (ball 0 1)) (α2 : σ₂ (u₂ 0) = α)
        (k2 : Dk D₂ σ₂' v) (dα : deriv (f c)^[k] α ≠ 0) (dv : deriv (f c)^[k] v ≠ 0)
    (sc : ContinuousOn (fun z => (f c)^[a] (shd c τ e z)) (Kr w H)) (hs : ∀ z ∈ Kr w H, (f c)^[a]
        (shd c τ e z) ∉ fill c) (sb : Tendsto (fun s : ℝ => (f c)^[a] (shd c τ e ((0 : ℝ)
        + s * I))) (𝓝[>] 0) (𝓝 α)) (sv : Tendsto (fun s : ℝ => (f c)^[a] (shd c τ e (x + s * I)))
        (𝓝[>] 0) (𝓝 v))
    (hn : ∀ x, ‖x‖ < 1 → deriv (f c)^[k] (σ₂ (u₂ (G x))) ≠ 0) (h : Mk C₀ c (k + a)
        τ e w H x σ₁ u₁ D₁ σ₁') : Mk C₀ c a τ e w H x σ₂ u₂ D₂ σ₂' := by
  obtain ⟨L, β, L1, L2, L3, ⟨δ, d0, b1, b2, b3⟩, ev⟩ := h
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have lb : MapsTo L (Kr w H) (ball 0 1) := fun z hz => mem_ball1.2 (L2 z hz).1
  have Gc : ∀ {G₀ : ℂ → ℂ}, Self G₀ → G₀ 0 = 0 → ∀ {γ : ℝ → ℂ}, Tendsto γ (𝓝[>] 0) (𝓝 0)
      → Tendsto (fun s => G₀ (γ s)) (𝓝[>] 0) (𝓝 0) := fun {G₀} h h0 {γ} hγ => by
    have := (h.1.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp hγ
    rwa [h0] at this
  have lc : ContinuousOn (fun z => G (L z)) (Kr w H) := T1.1.continuousOn.comp L1 lb
  have lt := Gc T1 T2 L3
  have st : Tendsto (fun s : ℝ => σ₂ (u₂ (G (L ((0 : ℝ) + s * I))))) (𝓝[>] 0) (𝓝 α) := by
    have := (c2.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp lt
    rwa [α2] at this
  have key : ∀ z ∈ Kr w H, (f c)^[a] (shd c τ e z) = σ₂ (u₂ (G (L z))) := lift_uq (Φ := (f c)^[k])
      (kr_convex w H).isPreconnected sc (c2.continuousOn.comp lc fun z hz => T1.2 (lb hz))
      (fun z hz => inj_iter k (Pb.d_out hc (hs z hz) k))
    (fun z hz => by rw [T3 _ (L2 z hz).1, (L2 z hz).2, Function.iterate_add_apply])
        (inj_iter k dα) (kr_ev ⟨le_rfl, hw⟩ hH) sb st
  -- the germ
  obtain ⟨p1, p2, p3⟩ := k2.comp
  have bt := Gc T1' T2' b2
  have bs : Tendsto (fun s => σ₂' (D₂.p (G' (β s)))) (𝓝[>] 0) (𝓝 v) := by
    have := (p1.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp bt
    rwa [p3] at this
  obtain ⟨V, v1, v2, v3⟩ := inj_iter k dv
  obtain ⟨δ', d0', d1, hd⟩ := ev_Ioo ((sv.eventually (v1.mem_nhds v2)).and (bs.eventually
      (v1.mem_nhds v2))) d0
  have sub : Ioo 0 δ' ⊆ Ioo 0 δ := Ioo_subset_Ioo_right d1
  have kb : ∀ s ∈ Ioo 0 δ', σ₂' (D₂.p (G' (β s))) = (f c)^[a] (shd c τ e (x + s * I)) :=
      fun s hs => v3 (hd s hs).2 (hd s hs).1 (by rw [T3' _ (b3 s (sub hs)).1, (b3 s (sub hs)).2,
      Function.iterate_add_apply])
  refine ⟨fun z => G (L z), fun s => G' (β s), lc, fun z hz => ⟨T1.lt (L2 z hz).1,
      (key z hz).symm⟩, lt, ⟨δ', d0', T1'.1.continuousOn.comp (b1.mono sub) fun s hs =>
      mem_ball1.2 (b3 s (sub hs)).1, bt, fun s hs => ⟨T1'.lt (b3 s (sub hs)).1, kb s hs⟩⟩, ?_⟩
  filter_upwards [ev, Ioo_mem_nhdsGT d0', kr_ev hx hH] with s ⟨h, h0, A, B, a1, a2, a3, a4, a5,
      ⟨w', w1, w2, w3⟩, z, z1, z2, z3⟩ hs hs'
  have ab : ∀ z ∈ S h, ‖A z‖ < 1 ∧ ‖B z‖ < 1 := fun z hz => ⟨mem_ball1.1 (a2 hz),
      mem_ball1.1 (a4 hz)⟩
  have gA : MapsTo (fun z => G (A z)) (S h) (ball 0 1) := fun z hz => T1.2 (a2 hz)
  have gB : MapsTo (fun z => G' (B z)) (S h) (ball 0 1) := fun z hz => T1'.2 (a4 hz)
  have dA : DifferentiableOn ℂ (fun z => G (A z)) (S h) := T1.1.comp a1 a2
  have dB : DifferentiableOn ℂ (fun z => G' (B z)) (S h) := T1'.1.comp a3 a4
  have eq := lift_eq (q := (f c)^[k]) (convex_S h).isPreconnected (f := fun z => σ₂ (u₂ (G (A
      z)))) (g := fun z => σ₂' (D₂.p (G' (B z)))) (c2.continuousOn.comp dA.continuousOn gA)
      (p1.continuousOn.comp dB.continuousOn gB) (fun z hz => inj_iter k (hn _ (ab z hz).1))
    (fun z hz => by rw [T3 _ (ab z hz).1, T3' _ (ab z hz).2, a5 z hz]) w1 (by rw [w2, w3,
        ← key _ hs', kb s hs])
  refine ⟨h, h0, _, _, dA, gA, dB, gB, eq, ⟨w', w1, by rw [w2], by rw [w3]⟩, z, z1, ?_, ?_⟩
  · have := T1.dd (u := 0) (v := A z) (by simp) (ab z z1).1
    rw [T2] at this; exact this.trans z2
  · have := T1'.dd (u := 0) (v := B z) (by simp) (ab z z1).2
    rw [T2'] at this; exact this.trans z3

/--
**every access of the hole `κ` comes from an access in the first or in the last part of the sector**
-/
theorem acc_split {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (C : Chain c (N + 3) n t t' ρ y) {q₂ κ : ℕ} (hκ : 1 ≤ κ) (l : ZMod q₂) :
    ∃ (τ e x : ℝ) (k z : ℤ),
      Dir (t (N + 1)) (t' (N + 1)) τ e ∧
        0 < x ∧
          x < w₁ n N t t' ∧
            2 ^ (n (N + 1) * l.val) * t (N + 2) + k = τ + e * x ∧
              ang (t (N + 2)) (n (N + 1)) (n (N + 2)) κ l = 2 ^ (κ - 1) * (τ + e * x) + z :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  have L₂ := S.lv (N + 2) (by omega) (by omega)
  have h0 : 1 ≤ n (N + 2) := L₂.hn
  obtain ⟨z', hz'⟩ :=
    pow_ang (t_per (N := N + 1) C) (a := n (N + 1) * l.val + n (N + 2)) (b :=
      n (N + 1) * l.val) Nat.add_modEq_right
  obtain ⟨k, hk⟩ := (L.isDeep L₂ (S.lt (N + 1) (by omega))).arc l.val
  have fin :
    ∀ {θ : ℝ},
      2 ^ (n (N + 1) * l.val) * t (N + 2) + k = θ →
        ang (t (N + 2)) (n (N + 1)) (n (N + 2)) κ l =
          2 ^ (κ - 1) * θ + (2 ^ (κ - 1) * (z' - k) : ℤ) :=
    fun {θ} h =>
    by
    rw [ang, kap,
      show
        κ + n (N + 1) * l.val + (n (N + 2) - 1) = (κ - 1) + (n (N + 1) * l.val + n (N + 2))
        by omega,
      pow_add, mul_assoc, hz', ← h]
    push_cast; ring
  rcases hk with hk | hk
  · have e1 :
      2 ^ (n (N + 1) * l.val) * t (N + 2) + k =
        t (N + 1) + 1 * (2 ^ (n (N + 1) * l.val) * t (N + 2) + k - t (N + 1)) :=
      by ring
    exact ⟨t (N + 1), 1, _, k, _, Or.inl ⟨rfl, rfl⟩, by linarith [hk.1], by
      rw [w₁]
      linarith [hk.2], e1, fin e1⟩
  · have e1 :
      2 ^ (n (N + 1) * l.val) * t (N + 2) + k =
        t' (N + 1) + -1 * (t' (N + 1) - (2 ^ (n (N + 1) * l.val) * t (N + 2) + k)) :=
      by ring
    exact
      ⟨t' (N + 1), -1, _, k, _, Or.inr ⟨rfl, rfl⟩, by linarith [hk.2], by
        rw [w₁]
        linarith [hk.1], e1, fin e1⟩

/-- **The marks for every bush, every hole and every access**, for a sequence of satellite levels
with bounded widths and bounded relative periods, with one constant. `i` = the bush of level `N`,
`κ = i + p j` = the number of the hole, `l` = the access (all rays at the base point of the hole).
The arc of the access is `f^(κ-1)` of: up the boundary ray `τ` of the sector at `y (N + 1)`, along
an equipotential to `τ + e x`, down -/
theorem all_marks (c : ℂ) (n : ℕ → ℕ) (b : ℕ) {K : ℝ} (K0 : 0 < K) (hW : ∀ N, Wb c n K N)
    (hb : ∀ k, n (k + 1) ≤ b * n k) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) (C : ∀ N, 1 ≤ N → Chain c N n t
    t' ρ y) :
    ∃ K' C₀ : ℝ, 0 < K' ∧ ∀ (N i : ℕ), 1 ≤ i → i ≤ n N → ∀ (q q₂ : ℕ) [NeZero q] [NeZero q₂],
        n (N + 1) = n N * q → n (N + 2) = n (N + 1) * q₂ →
      ∃ X' σ E hX PX h P h₀ P₀ u v a ι e, Bush K' c (n N) (n (N + 1)) (n (N + 2))
          i (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E hX PX h P h₀ P₀ u v a ι e ∧
        ∃ (D : ZMod q → Dsk K') (σ' ξ : ZMod q → ℂ → ℂ), (∀ j, IsDsk c (n (N + 1)) (n (N + 2))
            (n (N + 3)) (kap (n N) i j) (y (N + 2)) (t (N + 2)) q₂ (σ' j) (D j)) ∧ (∀ j,
            (D j).q ≤ b) ∧
          (∀ j, Link σ (P j) (h j) (D j) (σ' j) (ξ j) ∧ ∀ ε > 0, ∃ δ > 0, ∀ w ∈ S (h j),
              w.im < δ → (D j).hX - ε < (ξ j w).im) ∧
          ∀ (j : ZMod q) (l : ZMod q₂), ∃ (τ e x : ℝ) (z : ℤ), Dir (t (N + 1)) (t' (N + 1))
              τ e ∧ 0 < x ∧ x < w₁ n N t t' ∧ ang (t (N + 2)) (n (N + 1)) (n (N + 2)) (kap (n N)
              i j) l = 2 ^ (kap (n N) i j - 1) * (τ + e * x) + z ∧
            Mk C₀ c (kap (n N) i j - 1) τ e (w₁ n N t t') (H₁ n N) x σ u (D j) (σ' j) := by
  obtain ⟨K', h1, h2⟩ := exists_bush_at c n b K0 hW hb t t' ρ y C
  obtain ⟨C₀, h3⟩ := arcs_mk K' b h1
  refine ⟨K', C₀, h1, fun N i i1 i2 q q₂ _ _ hq hq₂ => ?_⟩
  have C3 := C (N + 3) (by omega)
  have C2 := C (N + 2) (by omega)
  have C1 := C (N + 1) (by omega)
  have hc := c_mem C2
  have hp : 0 < n N := p_pos C1
  have hm : 0 < n (N + 1) := p_pos C2
  have qb : ∀ {r M : ℕ}, 0 < n M → n (M + 1) = n M * r → r ≤ b := fun {r M} h e => by
    have := hb M; rw [e, mul_comm b] at this; exact Nat.le_of_mul_le_mul_left this h
  have hB := fun l l1 l2 => h2 N l l1 l2 q hq
  have hB₂ := fun l l1 l2 => h2 (N + 1) l l1 l2 q₂ hq₂
  -- the bush `1`
  obtain ⟨X₁, σ₁, E₁, hX₁, PX₁, h₁, P₁, g₁, R₁, u₁, v₁, a₁, ι₁, e₁, B₁⟩ := hB 1 le_rfl hp
  obtain ⟨D₁, σ₁', G₁', ξ₁, d1, d3, d4, d5⟩ := exists_disks_link_low C3 hq hq₂ hB₂ le_rfl hp B₁
  have mk := h3 c n N t t' ρ y C3 q q₂ hq hq₂ (qb hp hq) X₁ σ₁ E₁ hX₁ PX₁ h₁ P₁ g₁ R₁ u₁ v₁ a₁ ι₁
      e₁ B₁ D₁ σ₁' G₁' ξ₁ d1 (fun j => (d1 j).q_eq.1.trans_le (qb hm hq₂)) d3 d4 d5
  rcases i1.eq_or_lt with rfl | i3
  · refine ⟨X₁, σ₁, E₁, hX₁, PX₁, h₁, P₁, g₁, R₁, u₁, v₁, a₁, ι₁, e₁, B₁, D₁, σ₁', ξ₁, d1,
      fun j => (d1 j).q_eq.1.trans_le (qb hm hq₂), d5, fun j l => ?_⟩
    obtain ⟨τ, e, x, k, z, d, x0, x1, hk, ha⟩ := acc_split C3 (κ := kap (n N) 1 j)
        (Nat.le_add_right _ _) l
    have := mk τ e x l.val k d x0 x1 hk j.val j.val_lt.le
    rw [ZMod.natCast_zmod_val] at this
    exact ⟨τ, e, x, z, d, x0, x1, ha, by rwa [show kap (n N) 1 j - 1 = n N * j.val by simp [kap]]⟩
  -- the other bushes
  obtain ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e', B⟩ := hB i i1 i2
  obtain ⟨D, σ', G', ξ, c1, c3, c4, c5⟩ := exists_disks_link_low C3 hq hq₂ hB₂ i1 i2 B
  refine ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e', B, D, σ', ξ, c1, fun j => (c1
      j).q_eq.1.trans_le (qb hm hq₂), c5, fun j l => ?_⟩
  have hκ : 1 ≤ kap (n N) i j := i1.trans (Nat.le_add_right _ _)
  have kle : ∀ {i' : ℕ} (j' : ZMod q), i' ≤ n N → kap (n N) i' j' ≤ n (N + 1) := fun {i'} j' h => by
    have h3 : j'.val + 1 ≤ q := j'.val_lt
    calc kap (n N) i' j' ≤ n N + n N * j'.val := Nat.add_le_add_right h _
      _ = n N * (j'.val + 1) := by ring
      _ ≤ n (N + 1) := hq ▸ Nat.mul_le_mul_left _ h3
  obtain ⟨τ, e, x, k, z, d, x0, x1, hk, ha⟩ := acc_split C3 hκ l
  refine ⟨τ, e, x, z, d, x0, x1, ha, ?_⟩
  set κ := kap (n N) i j with hκ'
  have hjq : j.val + 1 ≤ q := j.val_lt
  set r := n N + 1 - i with hr
  have hra : r + (κ - 1) = n N * (j.val + 1) := by rw [hr, hκ', kap, mul_add, mul_one]; omega
  have mk' := mk τ e x l.val k d x0 x1 hk (j.val + 1) hjq
  rw [← hra] at mk'
  obtain ⟨G, T⟩ := exists_tr C2 hq B B₁ hB i1 i2 (k := r) (by omega) le_rfl hp (by rw [show i + r
      = 1 + n N by omega, Nat.add_mod_right])
  obtain ⟨G₂, T', T''⟩ := IsDsk.pstep (N := N + 1) C3 hq₂ hB₂ (c1 j) (d1 ((j.val + 1 : ℕ)
      : ZMod q)) hκ (kle j i2) (k := r) (by omega) (Nat.le_add_right _ _) (kle _ hp) (by
    have e1 : kap (n N) i j + r = 1 + n N * (j.val + 1) := by rw [← hra]; omega
    rw [e1]
    rcases hjq.eq_or_lt with h | h
    · rw [h, ← hq, kap, ZMod.natCast_self, ZMod.val_zero, mul_zero, add_zero, Nat.add_mod_right]
    · rw [kap, ZMod.val_natCast, Nat.mod_eq_of_lt h])
  have w0 := w₁_pos C2
  have X := (slt₁ C2).X
  have cL : c ∈ Lit c (n (N + 2)) := by
    have h5 : v₁ ∈ X₁ ∩ σ₁ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) 1 ((-1 : ZMod q) + 1) :=
        B₁.wd.crit
    have h6 := B₁.value
    simp only [Nat.sub_self, Function.iterate_zero, id] at h6
    have := yp_lit C2 _ h5.2
    rwa [h6] at this
  have shf : ∀ z ∈ Kr (w₁ n N t t') (H₁ n N), (f c)^[κ - 1] (shd c τ e z) ∉ fill c := fun z hz => by
    rw [shd, X.step_iter _ _ _ hz.2.1]; exact X.esc _ _ (mul_pos (by positivity) hz.2.1)
  have shc : ContinuousOn (fun z => (f c)^[κ - 1] (shd c τ e z)) (Kr (w₁ n N t t') (H₁ n N)) :=
    (Pseudo.f_iter_diff c _).continuous.comp_continuousOn (X.cont.comp (f := fun z : ℂ => (τ + e *
        z.re, z.im)) (by fun_prop) fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have ub : MapsTo u (ball 0 1) (ball 0 1) := fun x hx => (B.wd.bd.univ.maps hx).1
  have eα : (f c)^[κ - 1] (y (N + 1)) = cu c (n (N + 1)) (y (N + 1)) i := by
    have := cu_iter (c := c) (n (N + 1)) (y (N + 1)) 1 (κ - 1)
    rw [(cu_one C2).1] at this
    rw [this, show 1 + (κ - 1) = κ by omega]; exact cu_eq C1 (kap_mod j)
  have ev : (f c)^[κ - 1] (y (N + 2)) = cu c (n (N + 2)) (y (N + 2)) κ := by
    have := cu_iter (c := c) (n (N + 2)) (y (N + 2)) 1 (κ - 1)
    rw [(cu_one C2).2] at this
    rw [this, show 1 + (κ - 1) = κ by omega]
  refine Mk.pull hc w0 H₁_pos ⟨x0.le, x1⟩ T.self T.zero T.semi T'.self T'.zero T''
      (B.fill.holo.comp B.wd.bd.univ.diff ub) (by rw [B.wd.base, B.cusp]) (dk_of (c1 j)).1
      (cu_deriv C2 i r) (cu_deriv (N := N + 1) C3 _ r) shc shf ?_ ?_ (fun x' hx' => ?_) mk'
  · have h4 := ((Pseudo.f_iter_diff c (κ - 1)).continuous.tendsto _).comp (d.land C2)
    rw [eα] at h4
    exact h4.congr fun s => by simp [shd]
  · have h4 := ((Pseudo.f_iter_diff c (κ - 1)).continuous.tendsto _).comp (acc_land C2 hk)
    rw [ev] at h4
    exact h4.congr fun s => by simp [shd]
  · refine Pseudo.deriv_iter_ne c _ _ fun i' hi' h0 => ?_
    have h5 := T.semi x' hx'
    have h6 : (f c)^[i' + 1] (σ (u (G x'))) = c :=
      by rw [Function.iterate_succ_apply', h0]; simp [f]
    have h7 := lit_inv C2 (r - (i' + 1)) cL
    have h8 : (f c)^[r - (i' + 1)] c = (f c)^[r] (σ (u (G x'))) := by
      have := Function.iterate_add_apply (f c) (r - (i' + 1)) (i' + 1) (σ (u (G x')))
      rw [show r - (i' + 1) + (i' + 1) = r by omega, h6] at this; exact this.symm
    rw [h8, h5] at h7
    exact (B₁.off (B₁.wd.bd.univ.maps (mem_ball1.2 hx'))).2 h7

end MLC.Bus
