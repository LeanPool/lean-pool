/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtE

/-! # One bush: the return map in normal form, and the sizes of the holes

Package B4 of `notes-review/PartB-blueprint.md`, 7.6. The degree 2 map is `g x = mob v (x ^ 2)`:
every proper map of degree 2 between disks has this form in a Riemann coordinate. `v` is the
critical value, `0` the critical
point, `ι` the lift of the inclusion.

* `Wd`: the data; `Wd.pre_cont`: the preimages `ι⁻¹(Y j)` are full continua;
* `sizes`: `diam (Y j) ≥ c`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/-- the double map with critical value `v` -/
def gg (v x : ℂ) : ℂ := mob v (x ^ 2)
/-- the preimage of `X` under the double map -/
def Xt (v : ℂ) (X : Set ℂ) : Set ℂ := {x | ‖x‖ < 1 ∧ gg v x ∈ X}
/-- the preimage of a hole under `ι` -/
def Yt (ι : ℂ → ℂ) (Z : Set ℂ) : Set ℂ := {x | ‖x‖ < 1 ∧ ι x ∈ Z}

/--
**One bush in normal form**: a bush `X ∋ 0` in the disk with the bushes `Y j ⊆ X` of the next
level, their annular covers, the double map `gg v` and the inclusion `ι`; all rings have height `≥
1 / K`.
-/
structure Wd (K : ℝ) {q : ℕ} [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ)
    (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q)
    (ι e : ℂ → ℂ) : Prop where
  Kpos : 0 < K
  bd : Bd Y h P h₀ P₀ p
  base : p 0 = 0
  cont : Cont X
  sub : X ⊆ ball 0 1
  zero : (0 : ℂ) ∈ X
  holes : ∀ j, Y j ⊆ X
  ring : OuterCover (ball 0 1) X hX R
  ringh : 1 / K ≤ hX
  big : 1 / K ≤ diam X
  high : ∀ j, 1 / K ≤ h j
  crit : v ∈ Y (k + 1)
  ι_holo : DifferentiableOn ℂ ι (ball 0 1)
  ι_maps : MapsTo ι (ball 0 1) (ball 0 1)
  ι_sub : ∀ x, ‖x‖ < 1 → ι x ∈ X → gg v x ∈ X
  ι_img : X ⊆ ι '' ball 0 1
  ι_crit : ι 0 ∈ Y k
  a_lt : ‖a‖ < 1
  a_zero : ι a = 0
  a_sq : a ^ 2 = -v
  step : ∀ j, gg v '' Yt ι (Y j) = Y (j + 1)
  collar : Collar (Xt v X) e (1 / K)
  e_holo : DifferentiableOn ℂ e (S (1 / K))
  e_maps : MapsTo e (S (1 / K)) (ball 0 1)
  ι_inj : InjOn ι (Xt v X ∪ e '' S (1 / K))

namespace Wd
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ} (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

lemma v_lt : ‖v‖ < 1 := mem_ball1.1 (H.sub (H.holes _ H.crit))
omit H in
lemma sq_lt {x : ℂ} (hx : ‖x‖ < 1) : ‖x ^ 2‖ < 1 :=
  by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
lemma gg_holo : DifferentiableOn ℂ (gg v) (ball 0 1) :=
  (differentiableOn_mob H.v_lt).comp (f := fun x : ℂ => x ^ 2) (by fun_prop) fun x hx =>
    mem_ball1.2 (sq_lt (mem_ball1.1 hx))
omit H in
lemma gg_zero : gg v 0 = v := by simp [gg, mob_zero]
lemma gg_a : gg v a = 0 := by rw [gg, H.a_sq]; simp [mob]
lemma gg_eq {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : gg v x = gg v y) : x = y ∨ x = -y := by
  have := congrArg (mob (-v)) h
  rw [gg, gg, mob_mob_neg H.v_lt (sq_lt hx), mob_mob_neg H.v_lt (sq_lt hy)] at this
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this
omit H in
lemma gg_neg (x : ℂ) : gg v (-x) = gg v x := by simp [gg]
omit H in
lemma Xt_sub : Xt v X ⊆ ball 0 1 := fun _ hx => mem_ball1.2 hx.1

/-- the domain where `ι` is injective -/
lemma N_open : IsOpen (Xt v X ∪ e '' S (1 / K)) :=
  by
  have hK : 0 < 1 / K := one_div_pos.2 H.Kpos
  have h1 :=
    (H.collar.nhd (1 / K / 2) (by linarith) (by linarith)).union
      (H.collar.opn _ Subset.rfl (isOpen_S _))
  rwa [union_assoc, union_eq_right.2 (image_mono (S_mono (by linarith)))] at h1

lemma N_sub : Xt v X ∪ e '' S (1 / K) ⊆ ball 0 1 :=
  union_subset Xt_sub (by rintro _ ⟨z, hz, rfl⟩; exact H.e_maps hz)

lemma pre_sub {x : ℂ} (hx : ‖x‖ < 1) (h : ι x ∈ X) : x ∈ Xt v X := ⟨hx, H.ι_sub x hx h⟩
lemma Yt_sub (j : ZMod q) : Yt ι (Y j) ⊆ Xt v X := fun _ hx => H.pre_sub hx.1 (H.holes j hx.2)
lemma inj_X {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : ι x ∈ X) (he : ι x = ι y) :
    x = y :=
  H.ι_inj (.inl (H.pre_sub hx h)) (.inl (H.pre_sub hy (he ▸ h))) he
lemma gg_Yt {j : ZMod q} {x : ℂ} (hx : x ∈ Yt ι (Y j)) : gg v x ∈ Y (j + 1) :=
  H.step j ▸ mem_image_of_mem _ hx
lemma crit_mem : (0 : ℂ) ∈ Yt ι (Y k) := ⟨by simp, H.ι_crit⟩

/-- the images: `ι` maps `Yt` onto `Y` -/
lemma ι_Yt (j : ZMod q) : ι '' Yt ι (Y j) = Y j := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := H.ι_img (H.holes j hy)
  exact ⟨x, ⟨mem_ball1.1 hx, hy⟩, rfl⟩

lemma compl_Xt : IsPreconnected (Xt v X)ᶜ :=
  by
  have hK : 0 < 1 / K := one_div_pos.2 H.Kpos
  have ht : ∀ n : ℕ, 0 < 1 / K / (n + 2) ∧ 1 / K / (n + 2) < 1 / K := fun n =>
    ⟨by positivity, div_lt_self hK (by have := Nat.cast_nonneg (α := ℝ) n; linarith)⟩
  have e1 : (Xt v X)ᶜ = ⋃ n : ℕ, (D (Xt v X) e (1 / K / (n + 2)))ᶜ :=
    by
    refine
      Subset.antisymm (fun x hx => ?_)
        (iUnion_subset fun n => compl_subset_compl.2 subset_union_left)
    obtain ⟨ε, hε, h1⟩ :=
      H.collar.low { x }ᶜ isOpen_compl_singleton fun y hy h => hx (h ▸ hy)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / K / ε)
    refine mem_iUnion.2 ⟨n, ?_⟩
    rintro (h | ⟨z, hz, h⟩)
    · exact hx h
    · refine h1 z (S_mono (ht n).2.le hz) (hz.2.trans_le ?_) h
      rw [div_lt_iff₀ hε] at hn
      rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [e1]
  refine
    isPreconnected_iUnion ⟨2, mem_iInter.2 fun n h => ?_⟩ fun n =>
      H.collar.isPreconnected_compl (ht n).1 (ht n).2
  have : (2 : ℂ) ∈ ball (0 : ℂ) 1 :=
    H.N_sub (union_subset_union_right _ (image_mono (S_mono (ht n).2.le)) h)
  rw [mem_ball1] at this; norm_num at this

/-- the inverse of `ι` near `X` -/
lemma inv_eq {x : ℂ} (hx : x ∈ Xt v X ∪ e '' S (1 / K)) :
    Function.invFunOn ι (Xt v X ∪ e '' S (1 / K)) (ι x) = x :=
  H.ι_inj.leftInvOn_invFunOn hx

/-- the preimages of the holes are full continua -/
lemma pre_cont (j : ZMod q) : Cont (Yt ι (Y j)) :=
  by
  set N := Xt v X ∪ e '' S (1 / K) with hN
  have ιN := H.ι_holo.mono H.N_sub
  have hψ := inv_holo ιN H.ι_inj H.N_open
  set ψ := Function.invFunOn ι N with hψd
  have iq : ∀ {x}, x ∈ N → ψ (ι x) = x := fun hx => H.inv_eq hx
  have hYN : Y j ⊆ ι '' N := by rw [← H.ι_Yt j]; exact image_mono ((H.Yt_sub j).trans
      subset_union_left)
  have e1 : ψ '' Y j = Yt ι (Y j) :=
    by
    refine Subset.antisymm ?_ fun x hx => ⟨ι x, hx.2, iq (.inl (H.Yt_sub j hx))⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← H.ι_Yt j] at hy; obtain ⟨x, hx, rfl⟩ := hy
    rwa [iq (.inl (H.Yt_sub j hx))]
  have ψi : InjOn ψ (ι '' N) :=
    by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [iq hx, iq hy] at h; rw [h]
  have hc := H.bd.ycont j
  rw [← e1]
  refine
    ⟨hc.cpt.image_of_continuousOn (hψ.continuousOn.mono hYN),
      hc.conn.image _ (hψ.continuousOn.mono hYN), ?_, hc.ntr.image_of_injOn (ψi.mono hYN)⟩
  refine
    full_image (inj_open ιN H.ι_inj H.N_open) hψ ψi hc.cpt hYN hc.full (Z := Xt v X)
      (by rw [e1]; exact H.Yt_sub j)
      (fun x hx => ⟨ι x, mem_image_of_mem _ (.inl hx), iq (.inl hx)⟩) H.compl_Xt
      H.collar.compact.isBounded

/-! ## Sizes -/

lemma aX (hR : Annul.ExtRiemann) : AF (ball 0 1 \ X) (outF (ball 0 1)) R hX :=
  by
  obtain ⟨φ, Θ, E⟩ := hR _ H.cont.cpt H.cont.conn H.cont.full H.cont.ntr
  exact
    AF.of_outer H.ring (isOpen_ball.sdiff H.cont.cpt.isClosed)
      (conn_sdiff E H.cont.cpt.isClosed isOpen_ball (convex_ball _ _).isPreconnected H.sub)

/-- the bush is in a smaller disk -/
lemma X_far (hR : Annul.ExtRiemann) {x : ℂ} (hx : x ∈ X) :
    ‖x‖ ≤ 1 / (1 + Real.exp (-(2 * π / (1 / (4 * K))))) :=
  by
  have hK := H.Kpos
  have h3 : 1 / (4 * K) = 1 / K / 4 := by field_simp
  have h4 : 0 < 1 / K := by positivity
  have hh := H.ring.pos
  exact
    outer_dist (H.aX hR) H.ring.inj H.cont.cpt H.sub H.zero (by positivity)
      (by have := H.ringh; linarith) (mem_ball1.1 (H.sub hx)) fun ⟨z, hz, e⟩ =>
      ((H.aX hR).maps (S_mono (by have := H.ringh; linarith) hz)).2 (e ▸ hx)

/-- `ι⁻¹` is Lipschitz on `X` -/
lemma inv_lip {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxX : ι x ∈ X) (hyX : ι y ∈ X) :
    ‖x - y‖ ≤ 2 / (1 / 2 * Real.exp (-(2 * π / (1 / (2 * K)))) * (1 / K)) * ‖ι x - ι y‖ :=
  by
  have hK := H.Kpos
  set r := 1 / 2 * Real.exp (-(2 * π / (1 / (2 * K)))) * (1 / K) with hr
  have r0 : 0 < r := by positivity
  have h3 : 1 / (2 * K) = 1 / K / 2 := by field_simp
  have h4 : 0 < 1 / K := by positivity
  set N := Xt v X ∪ e '' S (1 / K) with hN
  have ιN := H.ι_holo.mono H.N_sub
  have hψ := inv_holo ιN H.ι_inj H.N_open
  set ψ := Function.invFunOn ι N with hψd
  have iq : ∀ {x}, x ∈ N → ψ (ι x) = x := fun hx => H.inv_eq hx
  have m2 : ‖x - y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  by_cases hlt : ‖ι x - ι y‖ < r
  · have C :=
      collar_map H.collar H.N_open subset_union_left
        (fun z hz => .inr (mem_image_of_mem _ hz)) ιN H.ι_inj
    have hdX : 1 / K ≤ diam (ι '' Xt v X) :=
      H.big.trans
        (Metric.diam_mono
          (fun w hw => by
            obtain ⟨u, hu, rfl⟩ := H.ι_img hw
            exact mem_image_of_mem _ (H.pre_sub (mem_ball1.1 hu) hw))
          C.compact.isBounded)
    have hb : ball (ι y) r ⊆ ι '' N := fun w hw =>
      by
      by_contra hno
      have h5 :=
        collar_dist C (ιN.comp H.e_holo fun z hz => .inr (mem_image_of_mem _ hz)) (t :=
          1 / (2 * K)) (by positivity) (by linarith) (x := ι y) (y := w)
          (mem_image_of_mem _ (H.pre_sub hy hyX))
          (by
            rintro (h | ⟨z, hz, h⟩)
            · exact hno (image_mono subset_union_left h)
            · exact hno ⟨_, .inr (mem_image_of_mem _ (S_mono (by linarith) hz)), h⟩)
      rw [mem_ball, dist_eq_norm] at hw
      exact
        absurd (hw.trans_le ((mul_le_mul_of_nonneg_left hdX (by positivity)).trans h5))
          (lt_irrefl _)
    have h6 :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := ψ) (c := ι y) (R₁ := r) (R₂ := 2)
        (z := ι x) (hψ.mono hb)
        (fun w hw => by
          obtain ⟨u, hu, rfl⟩ := hb hw
          rw [iq hu, iq (.inl (H.pre_sub hy hyX)), mem_closedBall, dist_eq_norm]
          exact (norm_sub_le _ _).trans (by have := mem_ball1.1 (H.N_sub hu); linarith))
        (by rw [mem_ball, dist_eq_norm]; exact hlt)
    rwa [iq (.inl (H.pre_sub hy hyX)), iq (.inl (H.pre_sub hx hxX)), dist_eq_norm,
      dist_eq_norm] at h6
  · push Not at hlt
    calc
      _ ≤ 2 / r * r := by rw [div_mul_cancel₀ _ r0.ne']; exact m2
      _ ≤ _ := by gcongr

end Wd

lemma mob_lip {v z w : ℂ} {ρ : ℝ} (hv : ‖v‖ ≤ ρ) (hρ : ρ < 1) (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) : ‖mob v z - mob v w‖ ≤ 1 / (1 - ρ) ^ 2 * ‖z - w‖ :=
  by
  have hv1 : ‖v‖ < 1 := by linarith
  have n1 : ∀ {z : ℂ}, ‖z‖ < 1 → 1 - ρ ≤ ‖1 + conj v * z‖ := fun {z} hz =>
    by
    have h1 := norm_sub_le (1 + conj v * z) (conj v * z)
    rw [add_sub_cancel_right, norm_one, norm_mul, RCLike.norm_conj] at h1
    have h2 : ‖v‖ * ‖z‖ ≤ ρ * 1 := by gcongr; exact (norm_nonneg _).trans hv
    linarith
  have e :
    mob v z - mob v w =
      (z - w) * ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) / ((1 + conj v * z) * (1 + conj v * w)) :=
    by
    rw [mob, mob, div_sub_div _ _ (mob_den hv1 hz) (mob_den hv1 hw)]
    congr 1
    have : ((‖v‖ ^ 2 : ℝ) : ℂ) = v * conj v := by rw [Complex.sq_norm]; exact (mul_conj v).symm
    push_cast at this ⊢; rw [this]; ring
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real,
    div_le_iff₀ (mul_pos (by linarith [n1 hz]) (by linarith [n1 hw]))]
  have h1 : ‖(1 - ‖v‖ ^ 2 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by nlinarith [norm_nonneg v])]; nlinarith [norm_nonneg v]
  have h2 : (1 - ρ) ^ 2 ≤ ‖1 + conj v * z‖ * ‖1 + conj v * w‖ := by
    rw [sq]
    exact mul_le_mul (n1 hz) (n1 hw) (by linarith) (norm_nonneg _)
  calc
    ‖z - w‖ * _ ≤ ‖z - w‖ * 1 := by gcongr
    _ = 1 / (1 - ρ) ^ 2 * ‖z - w‖ * (1 - ρ) ^ 2 :=
      by
      have : (1 - ρ) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp
    _ ≤ _ := by gcongr

/-- the loop of inequalities -/
lemma cyc_ineq {q : ℕ} [NeZero q] {d : ZMod q → ℝ} {A : ℝ} (hA : 1 ≤ A) (h0 : ∀ j, 0 < d j)
    (h1 : ∀ j, d (j + 1) ≤ A * d j) {k : ZMod q} (h2 : d (k + 1) ≤ A * d k ^ 2)
    (j : ZMod q) : 1 ≤ A ^ (2 * q) * d j := by
  have key : ∀ (n : ℕ) (j : ZMod q), d (j + n) ≤ A ^ n * d j := fun n j => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc d (j + (n + 1 : ℕ)) = d (j + n + 1) := by push_cast; rw [add_assoc]
        _ ≤ A * d (j + n) := h1 _
        _ ≤ A * (A ^ n * d j) := by gcongr
        _ = _ := by ring
  have hq : 1 ≤ q := NeZero.one_le
  have a1 : 1 ≤ A ^ q * d k := by
    have h3 := key (q - 1) (k + 1)
    rw [show k + 1 + ((q - 1 : ℕ) : ZMod q) = k by rw [Nat.cast_sub hq]; simp] at h3
    have h4 : d k * 1 ≤ d k * (A ^ q * d k) := by
      calc d k * 1 ≤ A ^ (q - 1) * d (k + 1) := by rw [mul_one]; exact h3
        _ ≤ A ^ (q - 1) * (A * d k ^ 2) := by gcongr
        _ = A ^ (q - 1 + 1) * d k ^ 2 := by ring
        _ = _ := by rw [Nat.sub_add_cancel hq]; ring
    exact le_of_mul_le_mul_left h4 (h0 k)
  have h3 := key (k - j).val j
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h3
  have h4 : A ^ (k - j).val ≤ A ^ q := pow_le_pow_right₀ hA (ZMod.val_lt _).le
  calc 1 ≤ A ^ q * d k := a1
    _ ≤ A ^ q * (A ^ q * d j) := by gcongr; exact h3.trans (mul_le_mul_of_nonneg_right h4 (h0 j).le)
    _ = _ := by ring

/-- **[Blueprint, 7.6]** the sizes of the holes -/
theorem sizes (b : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ δ > 0,
      ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ)
        (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ)
        (k : ZMod q) (ι e : ℂ → ℂ),
        Annul.ExtRiemann →
          q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → ∀ j, δ ≤ diam (Y j) :=
  by
  set ρ := 1 / (1 + Real.exp (-(2 * π / (1 / (4 * K))))) with hρ
  have e0 := Real.exp_pos (-(2 * π / (1 / (4 * K))))
  have ρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  set L := 2 / (1 / 2 * Real.exp (-(2 * π / (1 / (2 * K)))) * (1 / K)) with hL
  have L0 : 0 < L := by positivity
  set M := 1 / (1 - ρ) ^ 2 with hM
  have M0 : 0 < M := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set A := 1 + 2 * M * L + 2 * M * L ^ 2 with hA
  have A1 : 1 ≤ A := by
    have : 0 < 2 * M * L := by positivity
    have : 0 < 2 * M * L ^ 2 := by positivity
    linarith
  refine
    ⟨(A ^ (2 * b))⁻¹, by positivity, fun q _ X Y h P h₀ P₀ p hX R v a k ι e hR hqb H j =>
      ?_⟩
  have hb : ∀ j, Bornology.IsBounded (Y j) := fun j => (H.bd.holes.compact j).isBounded
  have d0 : ∀ j, 0 < diam (Y j) := fun j => Metric.diam_pos (H.bd.holes.nontriv j) (hb j)
  have hv := H.X_far hR (H.holes _ H.crit)
  have m1 : ∀ {j x y}, x ∈ Yt ι (Y j) → y ∈ Yt ι (Y j) → ‖x - y‖ ≤ L * diam (Y j) :=
    fun {j x y} hx hy =>
    (H.inv_lip hx.1 hy.1 (H.holes j hx.2) (H.holes j hy.2)).trans
      (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem (hb j) hx.2 hy.2) L0.le)
  have c1 : ∀ j, diam (Y (j + 1)) ≤ A * diam (Y j) := fun j =>
    by
    refine
      Metric.diam_le_of_forall_dist_le (by have := d0 j; positivity) fun w hw w' hw' => ?_
    rw [← H.step j] at hw hw'
    obtain ⟨x, hx, rfl⟩ := hw; obtain ⟨y, hy, rfl⟩ := hw'
    rw [dist_eq_norm]
    have h2 : ‖x ^ 2 - y ^ 2‖ ≤ 2 * ‖x - y‖ := by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, norm_mul]; gcongr;
      exact (norm_add_le _ _).trans (by linarith [hx.1, hy.1])
    calc
      _ ≤ M * ‖x ^ 2 - y ^ 2‖ := mob_lip hv ρ1 (Wd.sq_lt hx.1) (Wd.sq_lt hy.1)
      _ ≤ M * (2 * (L * diam (Y j))) := by gcongr; exact h2.trans (by gcongr; exact m1 hx hy)
      _ = 2 * M * L * diam (Y j) := by ring
      _ ≤ _ := by
        have := d0 j; gcongr; have : 0 < 2 * M * L ^ 2 := by positivity
        linarith
  have c2 : diam (Y (k + 1)) ≤ A * diam (Y k) ^ 2 :=
    by
    refine
      Metric.diam_le_of_forall_dist_le (by have := d0 k; positivity) fun w hw w' hw' => ?_
    rw [← H.step k] at hw hw'
    obtain ⟨x, hx, rfl⟩ := hw; obtain ⟨y, hy, rfl⟩ := hw'
    rw [dist_eq_norm]
    have h3 : ∀ {x}, x ∈ Yt ι (Y k) → ‖x ^ 2‖ ≤ (L * diam (Y k)) ^ 2 := fun {x} hx => by
      have := m1 hx H.crit_mem; rw [sub_zero] at this; rw [norm_pow]; gcongr
    calc
      _ ≤ M * ‖x ^ 2 - y ^ 2‖ := mob_lip hv ρ1 (Wd.sq_lt hx.1) (Wd.sq_lt hy.1)
      _ ≤ M * ((L * diam (Y k)) ^ 2 + (L * diam (Y k)) ^ 2) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (h3 hx) (h3 hy))
      _ = 2 * M * L ^ 2 * diam (Y k) ^ 2 := by ring
      _ ≤ _ := by
        have := d0 k; gcongr; have : 0 < 2 * M * L := by positivity
        linarith
  have h5 := cyc_ineq A1 d0 c1 c2 j
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc
    1 ≤ A ^ (2 * q) * diam (Y j) := h5
    _ ≤ A ^ (2 * b) * diam (Y j) := by have := d0 j; gcongr
    _ = _ := mul_comm _ _

end MLC.Pt
