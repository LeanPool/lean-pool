/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuP
public import LeanPool.MandelbrotLocalConnectivity.BuH
public import LeanPool.MandelbrotLocalConnectivity.BuN
public import LeanPool.MandelbrotLocalConnectivity.PtZE

/-! # True arcs, IX: the marks for every access of the first hole, from both sides of the sector

* `turn_dir`: `Pt.turn_rays` in the coordinates of the sheets `shd c τ e`, for both directions;
* `Mk`: the common mark of two disks for one access;
* `arcs_mk`: **the marks for every access and every arc of the bush at the critical value**. -/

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

lemma inj_exp (x : ℂ) : ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn exp V :=
  by
  have h1 := (Complex.hasStrictDerivAt_exp x).hasStrictFDerivAt_equiv (exp_ne_zero x)
  exact
    ⟨_, (h1.toOpenPartialHomeomorph exp).open_source, h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph exp).injOn⟩

/-- two logarithms of one function differ by a constant -/
lemma log_const {Z : Set ℂ} (hZ : IsPreconnected Z) {f g : ℂ → ℂ} (hf : ContinuousOn f Z)
    (hg : ContinuousOn g Z) (h : ∀ z ∈ Z, exp (f z) = exp (g z)) {z w : ℂ} (hz : z ∈ Z)
    (hw : w ∈ Z) : f z - g z = f w - g w :=
  by
  have :=
    lift_eq (q := exp) hZ hf (g := fun z => g z + (f w - g w)) (hg.add continuousOn_const)
      (fun z _ => inj_exp _)
      (fun z hz => by
        rw [exp_add, exp_sub, h w hw, div_self (exp_ne_zero _), mul_one, h z hz])
      hw (by ring) z hz
  rw [this]; ring

/-- **the turn between two accesses in one sheet**, for both directions -/
theorem turn_dir {K : ℝ} {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (C : Chain c (N + 2) n t t' ρ y) {i q : ℕ} [NeZero q] {σ : ℂ → ℂ} {D : Dsk K}
    (H : IsDsk c (n N) (n (N + 1)) (n (N + 2)) i (y (N + 1)) (t (N + 1)) q σ D) :
    ∃ y₀ ∈ ⋃ j, D.Y j,
      ∃ Lg : ℂ → ℂ,
        DifferentiableOn ℂ Lg (ball 0 1) ∧
          (∀ u ∈ ball (0 : ℂ) 1, exp (Lg u) = D.p u - y₀) ∧
            ∀ (τ e w x x' : ℝ),
              (e = 1 ∨ e = -1) →
                w < 1 →
                  0 < x →
                    x < x' →
                      x' < w →
                        ∀ V : ℂ → ℂ,
                          ContinuousOn V (Kr w 1) →
                            MapsTo V (Kr w 1) (S D.hX) →
                              (∀ z ∈ Kr w 1, σ (D.R (V z)) = shd c τ e z) →
                                (∀ ε > 0,
                                    ∀ᶠ s : ℝ in 𝓝[>] 0, D.hX - ε < (V (x + s * I)).im) →
                                  (∀ ε > 0,
                                      ∀ᶠ s : ℝ in 𝓝[>] 0, D.hX - ε < (V (x' + s * I)).im) →
                                    ∀ (κ κ₁ : ℝ → ℂ) (lam lam₁ : ℂ → ℂ),
                                      Acs D.p D.R D.hX κ lam →
                                        Tendsto (fun s : ℝ => lam (V (x' + s * I))) (𝓝[>] 0)
                                            (𝓝 0) →
                                          Acs D.p D.R D.hX κ₁ lam₁ →
                                            Tendsto (fun s : ℝ => lam₁ (V (x + s * I)))
                                                (𝓝[>] 0) (𝓝 0) →
                                              ∀ (β : ℝ → ℂ) (δ : ℝ),
                                                0 < δ →
                                                  ContinuousOn β (Ioo 0 δ) →
                                                    Tendsto β (𝓝[>] 0) (𝓝 0) →
                                                      (∀ s ∈ Ioo 0 δ,
                                                          ‖β s‖ < 1 ∧
                                                            σ (D.p (β s)) =
                                                              shd c τ e (x + s * I)) →
                                                        ∀ᶠ s : ℝ in 𝓝[>] 0,
                                                          ‖Lg (β s) -
                                                                Lg (lam (V (x + s * I)))‖ ≤
                                                            2 * π :=
  by
  obtain ⟨y₀, hy, Lg, g1, g2, turn⟩ := turn_rays C H
  refine
    ⟨y₀, hy, Lg, g1, g2,
      fun τ e w x x' he hw hx hxx hx' V V1 V2 V3 lo lo' κ κ₁ lam lam₁ l1 l2 k1 k2 β δ hδ b1
        b2 b3 =>
      ?_⟩
  have I₁ : x ∈ Ico 0 w := ⟨hx.le, hxx.trans hx'⟩
  have I₂ : x' ∈ Ico 0 w := ⟨(hx.trans hxx).le, hx'⟩
  have lim :
    ∀ {a : ℝ},
      a ∈ Ico 0 w →
        (∀ ε > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, D.hX - ε < (V (a + s * I)).im) →
          Tendsto (fun s : ℝ => (V (a + s * I)).im) (𝓝[>] 0) (𝓝 D.hX) :=
    fun {a} ha hl =>
    by
    have up : ∀ᶠ s : ℝ in 𝓝[>] 0, (V (a + s * I)).im < D.hX := by
      filter_upwards [kr_ev ha one_pos] with s hs using (V2 hs).2
    exact
      tendsto_order.2
        ⟨fun r hr => (hl (D.hX - r) (sub_pos.2 hr)).mono fun s hs => by linarith,
          fun r hr => up.mono fun s hs => hs.trans hr⟩
  rcases he with rfl | rfl
  · have box :
      ∀ w' ∈ Icc (τ + x) (τ + x') ×ˢ Ioo (0 : ℝ) 1,
        (((w'.1 - τ : ℝ) : ℂ) + w'.2 * I) ∈ Kr w 1 :=
      fun w' h => kr_mem ⟨by linarith [h.1.1], by linarith [h.1.2]⟩ h.2
    have T :=
      turn (τ + x) (τ + x') (by linarith) (by linarith)
        (fun w' => V (((w'.1 - τ : ℝ) : ℂ) + w'.2 * I)) (V1.comp (by fun_prop) box)
        (fun w' h => V2 (box w' h))
        (fun w' h => by rw [V3 _ (box w' h), shd_at, one_mul, add_sub_cancel])
        (by simpa only [add_sub_cancel_left] using lim I₁ lo) κ lam l1
        (by simpa only [add_sub_cancel_left] using l2) β δ hδ b1
        (fun s hs => mem_ball1.2 (b3 s hs).1) b2
        (fun s hs => by rw [(b3 s hs).2, shd_at, one_mul])
    simpa only [add_sub_cancel_left] using T
  · have box :
      ∀ w' ∈ Icc (τ - x') (τ - x) ×ˢ Ioo (0 : ℝ) 1,
        (((τ - w'.1 : ℝ) : ℂ) + w'.2 * I) ∈ Kr w 1 :=
      fun w' h => kr_mem ⟨by linarith [h.1.2], by linarith [h.1.1]⟩ h.2
    have cv : ContinuousOn (fun s : ℝ => V (x' + s * I)) (Ioo 0 1) :=
      V1.comp (f := fun s : ℝ => ((x' : ℂ) + s * I)) (by fun_prop) fun s hs => kr_mem I₂ hs
    have T :=
      turn (τ - x') (τ - x) (by linarith) (by linarith)
        (fun w' => V (((τ - w'.1 : ℝ) : ℂ) + w'.2 * I)) (V1.comp (by fun_prop) box)
        (fun w' h => V2 (box w' h))
        (fun w' h => by rw [V3 _ (box w' h), shd_at]; congr 1; ring)
        (by simpa only [sub_sub_cancel] using lim I₂ lo') κ₁ lam₁ k1
        (by simpa only [sub_sub_cancel] using k2) (fun s => lam (V (x' + s * I))) 1 one_pos
        (l1.holo.continuousOn.comp cv fun s hs => V2 (kr_mem I₂ hs))
        (fun s hs => mem_ball1.2 (l1.maps _ (V2 (kr_mem I₂ hs)))) l2
        (fun s hs => by rw [l1.eq _ (V2 (kr_mem I₂ hs)),
          V3 _ (kr_mem I₂ hs), shd_at]; congr 1; ring)
    simp only [sub_sub_cancel] at T
    obtain ⟨s₀, t1, t2⟩ := (T.and (kr_ev I₂ one_pos)).exists
    have m0 :
      ∀ {l : ℂ → ℂ} {κ' : ℝ → ℂ}, Acs D.p D.R D.hX κ' l → MapsTo l (S D.hX) (ball 0 1) :=
      fun h z hz => mem_ball1.2 (h.maps z hz)
    have dk := (dk_of H).1.comp
    have ge :=
      germ_eq dk.1 (by simp) dk.2.1 b2 k2
        (by
          filter_upwards [Ioo_mem_nhdsGT hδ, kr_ev I₁ one_pos] with s hs hs'
          rw [(b3 s hs).2, k1.eq _ (V2 hs'), V3 _ hs'])
    filter_upwards [ge, kr_ev I₁ one_pos] with s hs hs'
    have :=
      log_const (convex_S D.hX).isPreconnected (f := fun z => Lg (lam₁ z)) (g := fun z =>
        Lg (lam z)) (g1.continuousOn.comp k1.holo.continuousOn (m0 k1))
        (g1.continuousOn.comp l1.holo.continuousOn (m0 l1))
        (fun z hz => by rw [g2 _ (m0 k1 hz), g2 _ (m0 l1 hz), k1.eq z hz, l1.eq z hz])
        (V2 hs') (V2 t2)
    beta_reduce  at this
    rw [hs, this, norm_sub_rev]; exact t1

/--
**the common mark of two disks for one access.** `σ ∘ u`, `σ' ∘ D.p` = the maps of the two
universal coverings to the plane. The arc is `f^a` of: up the ray `τ`, along an equipotential to
`τ + e x`, down. `L` = its lift on the side of `σ` (a lift of all rays of the sheet), `β` = the
germ of its end on the side of `D`;
`A`, `B` = a strip on both sides, over the same points of the plane, that contains the end of the
arc; `z` = the mark
-/
def Mk (C₀ : ℝ) (c : ℂ) (a : ℕ) (τ e w H x : ℝ) (σ u : ℂ → ℂ) {K : ℝ} (D : Dsk K)
    (σ' : ℂ → ℂ) : Prop :=
  ∃ (L : ℂ → ℂ) (β : ℝ → ℂ),
    ContinuousOn L (Kr w H) ∧
      (∀ z ∈ Kr w H, ‖L z‖ < 1 ∧ σ (u (L z)) = (f c)^[a] (shd c τ e z)) ∧
        Tendsto (fun s : ℝ => L ((0 : ℝ) + s * I)) (𝓝[>] 0) (𝓝 0) ∧
          (∃ δ > 0,
              ContinuousOn β (Ioo 0 δ) ∧
                Tendsto β (𝓝[>] 0) (𝓝 0) ∧
                  ∀ s ∈ Ioo 0 δ,
                    ‖β s‖ < 1 ∧ σ' (D.p (β s)) = (f c)^[a] (shd c τ e (x + s * I))) ∧
            ∀ᶠ s : ℝ in 𝓝[>] 0,
              ∃ h > 0,
                ∃ A B : ℂ → ℂ,
                  DifferentiableOn ℂ A (S h) ∧
                    MapsTo A (S h) (ball 0 1) ∧
                      DifferentiableOn ℂ B (S h) ∧
                        MapsTo B (S h) (ball 0 1) ∧
                          (∀ z ∈ S h, σ (u (A z)) = σ' (D.p (B z))) ∧
                            (∃ w ∈ S h, A w = L (x + s * I) ∧ B w = β s) ∧
                              ∃ z ∈ S h, dd 0 (A z) ≤ C₀ ∧ dd 0 (B z) ≤ C₀

section
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the angle of the access number `r` of the hole `0` -/
lemma acc_idx (C : Chain c (N + 3) n t t' ρ y) (q : ℕ) {q₂ : ℕ}
    (hq₂ : n (N + 2) = n (N + 1) * q₂) (r : ℕ) :
    ∃ z : ℤ,
      ang (t (N + 2)) (n (N + 1)) (n (N + 2)) (kap (n N) 1 (0 : ZMod q)) (r : ZMod q₂) =
        2 ^ (n (N + 1) * r) * t (N + 2) + z :=
  pow_ang (t_per (N := N + 1) C)
    (by
      obtain ⟨y', K, S⟩ := exists_nst C
      have h0 : 1 ≤ n (N + 2) := (S.lv (N + 2) (by omega) (by omega)).hn
      have h1 : kap (n N) 1 (0 : ZMod q) = 1 := by simp [kap]
      rw [h1, kap, ZMod.val_natCast,
        show 1 + n (N + 1) * (r % q₂) + (n (N + 2) - 1) = n (N + 1) * (r % q₂) + n (N + 2)
          by omega]
      have h2 : n (N + 1) * (r % q₂) ≡ n (N + 1) * r [MOD n (N + 1) * q₂] :=
        Nat.ModEq.mul_left' _ (Nat.mod_modEq _ _)
      rw [← hq₂] at h2
      exact (Nat.add_modEq_right).trans h2)

/-- the access number `r` lands -/
lemma acc_land (C : Chain c (N + 2) n t t' ρ y) {r : ℕ} {k : ℤ} {θ : ℝ}
    (h : 2 ^ (n (N + 1) * r) * t (N + 2) + k = θ) :
    Tendsto (Rb c θ) (𝓝[>] 0) (𝓝 (y (N + 2))) :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L₂ := S.lv (N + 2) (by omega) le_rfl
  have h1 := L₂.dyn.ld_add k (L₂.dyn.ld_iter L₂.A.C.land (n (N + 1) * r))
  rw [iter_v C, h] at h1
  exact h1
end

/--
**The marks of all arcs `F^j δ`, `0 ≤ j ≤ q`, for every access `τ + e x` of the hole `0` in the
first or last part of the sector**
-/
theorem arcs_mk (K : ℝ) (b : ℕ) (hK : 0 < K) :
    ∃ C₀ : ℝ,
      ∀ (c : ℂ) (n : ℕ → ℕ) (N : ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
        Chain c (N + 3) n t t' ρ y →
          ∀ (q q₂ : ℕ) [NeZero q] [NeZero q₂],
            n (N + 1) = n N * q →
              n (N + 2) = n (N + 1) * q₂ →
                q ≤ b →
                  ∀ (X' : Set ℂ) (σ E : ℂ → ℂ) (hX : ℝ) (PX : ℂ → ℂ) (h : ZMod q → ℝ)
                    (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ u : ℂ → ℂ) (v a : ℂ) (ι ee : ℂ → ℂ),
                    Bush K c (n N) (n (N + 1)) (n (N + 2)) 1
                        (cu c (n (N + 1)) (y (N + 1)) 1) q X' σ E hX PX h P h₀ P₀ u v a ι
                        ee →
                      ∀ (D : ZMod q → Dsk K) (σ' G' ξ : ZMod q → ℂ → ℂ),
                        (∀ j,
                            IsDsk c (n (N + 1)) (n (N + 2)) (n (N + 3)) (kap (n N) 1 j)
                              (y (N + 2)) (t (N + 2)) q₂ (σ' j) (D j)) →
                          (∀ j, (D j).q ≤ b) →
                            (∀ j, PStep (D (j + 1)) (D j) (G' j)) →
                              (∀ j w,
                                  ‖w‖ < 1 →
                                    (f c)^[n N] (σ' j ((D j).p (G' j w))) =
                                      σ' (j + 1) ((D (j + 1)).p w)) →
                                (∀ j,
                                    Link σ (P j) (h j) (D j) (σ' j) (ξ j) ∧
                                      ∀ ε > 0,
                                        ∃ δ > 0,
                                          ∀ w ∈ S (h j),
                                            w.im < δ → (D j).hX - ε < (ξ j w).im) →
                                  ∀ (τ e x : ℝ) (r : ℕ) (k : ℤ),
                                    Dir (t (N + 1)) (t' (N + 1)) τ e →
                                      0 < x →
                                        x < w₁ n N t t' →
                                          2 ^ (n (N + 1) * r) * t (N + 2) + k = τ + e * x →
                                            ∀ j ≤ q,
                                              Mk C₀ c (n N * j) τ e (w₁ n N t t') (H₁ n N) x
                                                σ u (D (j : ZMod q)) (σ' (j : ZMod q)) :=
  by
  obtain ⟨C₀, hC₀⟩ := Rnds.mark K b 1 hK zero_le_one
  obtain ⟨_, _, -, -, -, hG⟩ := oneBush b K hK
  refine
    ⟨C₀,
      fun c n N t t' ρ y C q q₂ _ _ hq hq₂ hqb X' σ E hX PX h P h₀ P₀ u v a ι ee B D σ' G' ξ
        hD hDb ps semi' lk τ e x r k d x0 x1 hr =>
      ?_⟩
  have C' : Chain c (N + 2) n t t' ρ y := pred' C (by omega)
  obtain ⟨-, -, -, -, G, pr, g1, g0, p1, p0, gp, -⟩ :=
    hG q X' _ h P h₀ P₀ u hX _ v a (-1) ι ee hqb B.wd
  obtain ⟨g, Γ⟩ := exists_g C' B
  have hl := acc_land C' hr
  have hI : x ∈ Ico 0 (w₁ n N t t') := ⟨x0.le, x1⟩
  have pw : (0 : ℝ) < 2 ^ n (N + 1) := by positivity
  have dk := fun j => dk_of (hD j)
  have hc := c_mem C'
  obtain ⟨zτ, hzτ⟩ := d.per C'
  obtain ⟨z₀, hz₀⟩ := acc_idx C q hq₂ (r + 1)
  obtain ⟨z₁', hz₁⟩ := acc_idx C q hq₂ r
  have hz₀' :
    ang (t (N + 2)) (n (N + 1)) (n (N + 2)) (kap (n N) 1 (0 : ZMod q))
        ((r + 1 : ℕ) : ZMod q₂) =
      τ + e * (2 ^ n (N + 1) * x) + (zτ - 2 ^ n (N + 1) * k + z₀ : ℤ) :=
    by
    rw [hz₀, mul_add (n (N + 1)), mul_one, pow_add]
    push_cast
    linear_combination (2 : ℝ) ^ n (N + 1) * hr + hzτ
  have hz₁' :
    ang (t (N + 2)) (n (N + 1)) (n (N + 2)) (kap (n N) 1 (0 : ZMod q)) (r : ZMod q₂) =
      τ + e * x + (z₁' - k : ℤ) :=
    by rw [hz₁]; push_cast; linear_combination hr
  obtain ⟨L, hL, hstep⟩ := exists_lifts' C' hq B d Γ g1 g0 p1 gp
  obtain ⟨β, hβ, βstep⟩ := exists_germs' C hq (fun j => (dk j).1) ps semi' hI hl
  obtain ⟨A₀, hA₀⟩ := exists_cl B.wd B.ptl 0
  obtain ⟨l₀, hl₀⟩ := (dk 0).2 ((r + 1 : ℕ) : ZMod q₂)
  obtain ⟨l₁, hl₁⟩ := (dk 0).2 (r : ZMod q₂)
  obtain ⟨W, lam, lam₁, W1, W2, W3, W4, W5, W6, ac₁, lt₁, ac, lt⟩ :=
    last_arc' C' hq B d Γ hL x0 x1 hl hA₀ (dk 0).1 (lk 0).1 (lk 0).2
      (rayG_shift hc hl₁ hz₁') (rayG_shift hc hl₀ hz₀')
  obtain ⟨y₀, hy₀, Lg, L1, L2, turn⟩ :=
    turn_dir (N := N + 1) C
      (hD 0)
        -- the two rays of the turn
  have hxw : 2 ^ n (N + 1) * x < t' (N + 1) - t (N + 1) :=
    by have := (lt_div_iff₀ pw).1 x1; linarith
  have hx2 : x < 2 ^ n (N + 1) * x :=
    by
    obtain ⟨y', K, S⟩ := exists_nst C'
    have : (1 : ℝ) < 2 ^ n (N + 1) :=
      one_lt_pow₀ one_lt_two (S.lv (N + 1) (by omega) (by omega)).hn.ne'
    nlinarith
  have ht1 : t' (N + 1) - t (N + 1) < 1 :=
    by
    obtain ⟨y', K, S⟩ := exists_nst C'
    have L := (S.lv (N + 1) (by omega) (by omega)).A.C
    linarith [L.pos, L.lt_one]
  obtain ⟨δ₀, d0, q1, q2, q3⟩ := hβ 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at q3
  have T :=
    turn τ e (t' (N + 1) - t (N + 1)) x (2 ^ n (N + 1) * x)
      (by rcases d with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]) ht1 x0 hx2 hxw (fun z => ξ 0 (W z))
      ((lk 0).1.holo.continuousOn.comp W1 W2) (fun z hz => (lk 0).1.maps (W2 hz)) W3 W5 W6 _
      _ lam lam₁ ac lt ac₁ lt₁ (β 0) δ₀ d0 q1 q2
      (fun s hs => ⟨(q3 s hs).1, by rw [(q3 s hs).2]; simp⟩)
        -- the start
  obtain ⟨δq, dq, r1, r2, r3⟩ := hβ q le_rfl
  rw [ZMod.natCast_self] at r3
  obtain ⟨c1, c2, c3⟩ := (dk 0).1.comp
  have start :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), lam (ξ 0 (W (2 ^ n (N + 1) * (x + s * I)))) = β q s :=
    by
    have e1 :
      ∀ s : ℝ,
        (2 ^ n (N + 1) * (x + s * I) : ℂ) =
          ((2 ^ n (N + 1) * x : ℝ) : ℂ) + (s / (2 ^ n (N + 1) : ℝ)⁻¹ : ℝ) * I :=
      fun s => by push_cast; field_simp
    refine germ_eq c1 (by simp) c2 ?_ r2 ?_
    · refine (lt.comp (tends_div (inv_pos.2 pw))).congr fun s => ?_
      simp only [Function.comp]; rw [e1]
    · filter_upwards [Ioo_mem_nhdsGT dq, kr_ev hI (H₁_pos (n := n) (N := N))] with s hs hs'
      have k1 : (2 ^ n (N + 1) * (x + s * I) : ℂ) ∈ Kr (t' (N + 1) - t (N + 1)) 1 :=
        by
        have h2 := hs'.2.2
        have h3 : ((x : ℂ) + s * I).im = s := by simp
        rw [h3, H₁, lt_div_iff₀ pw] at h2
        rw [e1]; refine kr_mem ⟨by positivity, hxw⟩ ⟨div_pos hs.1 (inv_pos.2 pw), ?_⟩
        rw [div_inv_eq_mul]; exact h2
      rw [ac.eq _ ((lk 0).1.maps (W2 k1)), W3 _ k1, (r3 s hs).2, gs_last' C' d hq hs']
        -- both sides are over the same points
  have syn :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ j ∈ Finset.range (q + 1),
        ∃ A,
          CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (Qtr c (n N) (n (N + 1)) 1 X' σ) h
              P u (j : ZMod q) A ∧
            ∃ w ∈ S (h (j : ZMod q)),
              A w = L j (x + s * I) ∧
                (D (j : ZMod q)).R (ξ (j : ZMod q) w) = (D (j : ZMod q)).p (β j s) :=
    by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    have hj : j ≤ q := by have := Finset.mem_range.1 hj; omega
    obtain ⟨A, hA⟩ := exists_cl B.wd B.ptl (j : ZMod q)
    obtain ⟨δ, dj, s1, s2, s3⟩ := hβ j hj
    have F := gs_facts' C' d hq B Γ hj
    have :=
      (dk (j : ZMod q)).1.syn (lk (j : ZMod q)).1 (lk (j : ZMod q)).2 (u := u) hA.lf.2 (γ :=
        fun s => L j (x + s * I)) (r := fun s => (f c)^[n N * j] (shd c τ e (x + s * I)))
        (β := fun s => (D (j : ZMod q)).p (β j s)) (sheet_ends' C' hq B d Γ hL hI hl hj hA)
        (by filter_upwards [kr_ev hI (H₁_pos (n := n) (N := N))] with s hs; rw [(hL j hj).eq _ hs,
          F.eq _ hs])
        (Dk.p_tends (D := D (j : ZMod q)) s2)
        (by filter_upwards [Ioo_mem_nhdsGT dj] with s hs using (s3 s hs).2)
    exact this.mono fun s hs => ⟨A, hA, hs⟩
  have βs :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range q, β j s = G' (j : ZMod q) (β (j + 1) s) :=
    (Filter.eventually_all_finset _).2 fun j hj => βstep j (Finset.mem_range.1 hj)
  intro j hj
  have F := gs_facts' C' d hq B Γ hj
  refine
    ⟨L j, β j, (hL j hj).cont, fun z hz =>
      ⟨(hL j hj).lt z hz, by rw [(hL j hj).eq z hz, F.eq z hz]⟩, (hL j hj).base, hβ j hj,
      ?_⟩
  filter_upwards [syn, βs, start, T, kr_ev hI (H₁_pos (n := n) (N := N))] with s a1 a2 a3 a4
    a5
  have k5 :
    (x + s * I : ℂ) ∈ Kr (t' (N + 1) - t (N + 1)) 1 ∧
      (2 ^ n (N + 1) * (x + s * I) : ℂ) ∈ Kr (t' (N + 1) - t (N + 1)) 1 :=
    by
    have h3 : ((x : ℂ) + s * I).im = s := by simp
    have h1 := a5.2.1; have h2 := a5.2.2
    rw [h3] at h1; rw [h3, H₁, lt_div_iff₀ pw] at h2
    have p1 : (1 : ℝ) ≤ 2 ^ n (N + 1) := one_le_pow₀ one_le_two
    have e1 :
      (2 ^ n (N + 1) * (x + s * I) : ℂ) =
        ((2 ^ n (N + 1) * x : ℝ) : ℂ) + (2 ^ n (N + 1) * s : ℝ) * I :=
      by push_cast; ring
    exact
      ⟨kr_mem ⟨x0.le, hx2.trans hxw⟩ ⟨h1, by nlinarith⟩, by
        rw [e1]
        exact kr_mem ⟨by positivity, hxw⟩ ⟨by positivity, by linarith⟩⟩
  let R : Rnds K b 1 :=
    { q := q, X := X', Y := Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ,
      Q := Qtr c (n N) (n (N + 1)) 1 X' σ, h := h, P := P, h₀ := h₀, P₀ := P₀, p := u,
      hX := hX, R := _, v := v, a := a, ι := ι, e := ee
      hq := hqb, wd := B.wd, ptl := B.ptl, G := G, pr := pr, G_self := g1, G_zero := g0,
      pr_self := p1, pr_zero := p0, G_eq := gp
      D := D, D_le := hDb, ρX := σ, ρ := σ', F := (f c)^[n N],
      F_diff := Pseudo.f_iter_diff c _, ρ_diff := fun j => ⟨(dk j).1.holo, (dk j).1.imm⟩,
      semi := fun x hx => (B.comm x hx).symm
      ξ := ξ, link := fun j => (lk j).1, G' := G', pstep := ps, semi' := semi'
      γ := fun i => L (q - i) (x + s * I), β := fun i => β (q - i) s
      γ_step := fun i hi =>
        by
        have := hstep (q - (i + 1)) (by omega) _ a5
        rwa [show q - (i + 1) + 1 = q - i by omega] at this
      β_step := fun i hi =>
        by
        have := a2 (q - (i + 1)) (Finset.mem_range.2 (by omega))
        rw [show q - (i + 1) + 1 = q - i by omega] at this
        rw [neg_cast (show i + 1 ≤ q by omega)]; exact this
      syn := fun i hi => by
        rw [neg_cast hi]
        exact a1 (q - i) (Finset.mem_range.2 (by omega))
      A₀ := A₀, B₀ := fun w => lam (ξ 0 w), A₀_cl := hA₀,
      B₀_side := ⟨l₀, lam, ac, fun _ _ => rfl⟩
      start := ⟨W (2 ^ n (N + 1) * (x + s * I)), W2 k5.2, (W4 _ a5).2, a3⟩
      turn :=
        ⟨W (x + s * I), W2 k5.1, by rw [(W4 _ a5).1, Nat.sub_self], y₀, hy₀, Lg, L1, L2, by
          rw [Nat.sub_self, mul_one]; exact a4⟩ }
  have := hC₀ R (q - j) (Nat.sub_le _ _)
  have e2 : -((q - j : ℕ) : ZMod q) = (j : ZMod q) := by
    rw [neg_cast (Nat.sub_le _ _), Nat.sub_sub_self hj]
  change
    ∃ A B',
      CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) 1 X' σ) (Qtr c (n N) (n (N + 1)) 1 X' σ) h P u
          (-((q - j : ℕ) : ZMod q)) A ∧
        Side (D (-((q - j : ℕ) : ZMod q))) (h (-((q - j : ℕ) : ZMod q)))
            (ξ (-((q - j : ℕ) : ZMod q))) B' ∧
          (∃ w ∈ S (h (-((q - j : ℕ) : ZMod q))),
              A w = L (q - (q - j)) (x + s * I) ∧ B' w = β (q - (q - j)) s) ∧
            ∃ z : ℂ,
              z.im = h (-((q - j : ℕ) : ZMod q)) / 2 ∧
                dd 0 (A z) ≤ C₀ ∧ dd 0 (B' z) ≤ C₀ at this
  rw [e2, Nat.sub_sub_self hj] at this
  obtain ⟨A, B', hA, ⟨i₁, lm, h1, h2⟩, hw, z, z1, z2, z3⟩ := this
  have hh : 0 < h (j : ZMod q) :=
    lt_of_lt_of_le (by have := B.wd.Kpos; positivity) (B.wd.high (j : ZMod q))
  have lj := (lk (j : ZMod q)).1
  have mb : ∀ z ∈ S (h (j : ZMod q)), lm (ξ (j : ZMod q) z) ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball1.2 (h1.maps _ (lj.maps hz))
  refine
    ⟨_, hh, A, B', hA.lf.1.1, fun z hz => hA.lf.1.2.2 ▸ mem_image_of_mem A hz,
      (h1.holo.comp lj.holo lj.maps).congr fun z hz => h2 z hz, fun z hz => by
        rw [h2 z hz]
        exact mb z hz, fun z hz => ?_, hw, z, ⟨by rw [z1]; positivity, by rw [z1]; linarith⟩,
      z2, z3⟩
  rw [hA.lf.2 z hz, h2 z hz, h1.eq _ (lj.maps hz), lj.proj z hz]

end MLC.Bus
