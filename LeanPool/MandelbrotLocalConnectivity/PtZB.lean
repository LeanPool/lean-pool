/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZA
public import LeanPool.MandelbrotLocalConnectivity.BuG

/-! # Accesses of the bushes: the rays at the cusp, lifted to the filled covers

Package B5 of `notes-review/PartB-blueprint.md`: the hypotheses `Dsk` and `PStep` of
`Bus.rounds_arc` for the bushes of `z² + c`.

* `lift_germ`, `germ_eq`: germs of curves are lifted through locally injective maps, in one way;
* `ang`: the angles of the rays at the cusp of the bush `i`: `2^(κ + m - 1) t`, `κ = kap p i j`,
  `j` mod `q`; `ray_land`;
* `RayG c σ θ κ`: `κ` is the germ at `0` of the lift of the ray `θ`, with the potential as
  parameter; `exists_rayG`;
* `Bush.dsk`: **a bush with these accesses is a `Bus.Dsk`** (`ray_out`, `ray_step`);
* `Tr`: the lift of an inverse branch of `f^k` between two bushes; `tr_one`, `tr_two`, `Tr.comp`,
  `exists_tr`; `Tr.pstep`: **it is a `Bus.PStep`**.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Delay (Om)
open MLC.Rg (Bsh lvl_facts)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.Btt (Rb)
open MLC.FinOrb (differentiable_f)

noncomputable section
namespace MLC.Pt

/-! ## 1. Germs of curves -/

/-- a germ of a curve is lifted through a locally injective map -/
lemma lift_germ {φ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hd : DifferentiableOn ℂ φ O)
    (hi : InjOn φ O) {z₀ : ℂ} (h0 : z₀ ∈ O) {c : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn c (Ico 0 ε)) (c0 : c 0 = φ z₀) :
    ∃ δ > 0,
      δ ≤ ε ∧
        ∃ x : ℝ → ℂ,
          ContinuousOn x (Ico 0 δ) ∧ x 0 = z₀ ∧ ∀ s ∈ Ico 0 δ, x s ∈ O ∧ φ (x s) = c s :=
  by
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := exists_inv hO hd hi
  have h1 : c ⁻¹' (φ '' O) ∈ 𝓝[Ico 0 ε] (0 : ℝ) :=
    (hc 0 ⟨le_rfl, hε⟩).preimage_mem_nhdsWithin (t1.mem_nhds (c0 ▸ mem_image_of_mem φ h0))
  rw [nhdsWithin_Ico_eq_nhdsGE hε] at h1
  obtain ⟨u, u0 : 0 < u, hu⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h1
  have hs : ∀ s ∈ Ico 0 (min u ε), c s ∈ φ '' O := fun s hs =>
    hu ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  refine
    ⟨min u ε, lt_min u0 hε, min_le_right _ _, fun s => τ (c s),
      t2.continuousOn.comp (hc.mono fun s hs => ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
        hs,
      by simp only [c0, t5 _ h0], fun s h => ⟨t3 (hs s h), t4 _ (hs s h)⟩⟩

/-- two germs over the same curve are equal -/
lemma germ_eq {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) {z₀ : ℂ} (hz : ‖z₀‖ < 1)
    (hd : deriv Φ z₀ ≠ 0) {x x' : ℝ → ℂ} (h : Tendsto x (𝓝[>] 0) (𝓝 z₀))
    (h' : Tendsto x' (𝓝[>] 0) (𝓝 z₀)) (he : ∀ᶠ s in 𝓝[>] (0 : ℝ), Φ (x s) = Φ (x' s)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x s = x' s :=
  by
  obtain ⟨V, v1, v2, v3⟩ := Bus.inj_of_deriv hΦ hz hd
  filter_upwards [h (v1.mem_nhds v2), h' (v1.mem_nhds v2), he] with s h1 h2 h3 using
    v3 h1 h2 h3

lemma tends_of {x : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hx : ContinuousOn x (Ico 0 δ)) :
    Tendsto x (𝓝[>] 0) (𝓝 (x 0)) :=
  by
  have := (hx 0 ⟨le_rfl, hδ⟩).mono (Ioo_subset_Ico_self (a := (0 : ℝ)))
  rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hδ] at this

lemma tends_div {k : ℝ} (hk : 0 < k) : Tendsto (fun s : ℝ => s / k) (𝓝[>] 0) (𝓝[>] 0) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨?_, by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact div_pos hs hk⟩
  have : Tendsto (fun s : ℝ => s / k) (𝓝 0) (𝓝 (0 / k)) :=
    (continuous_id.div_const _).tendsto 0
  rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds

/-- from an eventual fact to an interval -/
lemma ev_Ioo {q : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), q s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ s ∈ Ioo 0 δ, q s :=
  by
  obtain ⟨u, u0 : 0 < u, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  exact
    ⟨min u ε, lt_min u0 hε, min_le_right _ _, fun s hs =>
      hu ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩⟩

/-! ## 2. The rays at a cusp -/

/--
the angle of the access `j` of the bush `i`; `t` = the first angle of the level, of period `m`
-/
def ang (t : ℝ) (p m i : ℕ) {q : ℕ} (j : ZMod q) : ℝ :=
  2 ^ (kap p i j + (m - 1)) * t

/-- `κ` is the germ of a lift of the ray `θ` through `σ`, from `0` -/
def RayG (c : ℂ) (σ : ℂ → ℂ) (θ : ℝ) (κ : ℝ → ℂ) : Prop :=
  κ 0 = 0 ∧
    ∃ ε > 0, ContinuousOn κ (Ico 0 ε) ∧ ∀ s ∈ Ioo 0 ε, ‖κ s‖ < 1 ∧ σ (κ s) = Rb c θ s

lemma pow_ang {m : ℕ} {t : ℝ} (ht : ∃ z : ℤ, 2 ^ m * t = t + z) {a b : ℕ}
    (h : a ≡ b [MOD m]) : ∃ z : ℤ, 2 ^ a * t = 2 ^ b * t + z :=
  by
  obtain ⟨z, hz⟩ := ht
  have key : ∀ k a : ℕ, ∃ w : ℤ, 2 ^ (a + m * k) * t = 2 ^ a * t + w := fun k a => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨2 ^ (a + m * k) * z + w, ?_⟩
      rw [mul_add, mul_one, ← add_assoc, pow_add, mul_assoc, hz, mul_add, hw]; push_cast;
      ring
  rcases le_total a b with hab | hab
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).1 h
    obtain ⟨w, hw⟩ := key k a
    rw [← hk, Nat.add_sub_cancel' hab] at hw
    exact ⟨-w, by rw [hw]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).1 h.symm
    obtain ⟨w, hw⟩ := key k b
    rw [← hk, Nat.add_sub_cancel' hab] at hw
    exact ⟨w, hw⟩

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

section chain
variable (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
include C

omit [NeZero q] in
lemma c_mem : c ∈ M := Btt.mem_M_of_Gr (zero_gr C)

omit [NeZero q] in
lemma t_per : ∃ z : ℤ, 2 ^ n (N + 1) * t (N + 1) = t (N + 1) + z := (C.po N (by omega)).per

omit [NeZero q] in
/-- the rays land at the cusp -/
lemma ray_land (i : ℕ) (j : ZMod q) :
    Tendsto (Rb c (ang (t (N + 1)) (n N) (n (N + 1)) i j)) (𝓝[>] 0)
      (𝓝 (cu c (n (N + 1)) (y (N + 1)) i)) :=
  by
  have hc := c_mem C
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  set e := kap (n N) i j + (n (N + 1) - 1) with he
  have h1 :
    Tendsto (fun s : ℝ => (f c)^[e] (Rb c (t (N + 1)) (s / 2 ^ e))) (𝓝[>] 0)
      (𝓝 ((f c)^[e] (y (N + 1)))) :=
    ((Pseudo.f_iter_diff c e).continuous.tendsto _).comp
      ((show Tendsto (Rb c (t (N + 1))) (𝓝[>] 0) (𝓝 (y (N + 1))) from
            (C.land N (by omega)).1).comp
        (tends_div (by positivity)))
  have h2 : (f c)^[e] (y (N + 1)) = cu c (n (N + 1)) (y (N + 1)) i := by
    rw [he, Function.iterate_add_apply]; exact cu_eq C' (kap_mod j)
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Btt.fam.iter hc _ (by positivity), mul_div_cancel₀ _ (by positivity)]; rfl

omit [NeZero q] in
/-- the angle after `k` steps -/
lemma ang_step {i i' k : ℕ} {j j' : ZMod q}
    (h : kap (n N) i j + k ≡ kap (n N) i' j' [MOD n (N + 1)]) :
    ∃ z : ℤ,
      2 ^ k * ang (t (N + 1)) (n N) (n (N + 1)) i j =
        ang (t (N + 1)) (n N) (n (N + 1)) i' j' + z :=
  by
  obtain ⟨z, hz⟩ :=
    pow_ang (t_per C) (a := kap (n N) i j + (n (N + 1) - 1) + k) (b :=
      kap (n N) i' j' + (n (N + 1) - 1)) (by rw [add_right_comm]; exact h.add_right _)
  exact ⟨z, by rw [ang, ang, ← hz, pow_add _ _ k]; ring⟩

omit [NeZero q] in
/-- `f^k` on the rays -/
lemma ray_iter {θ θ' : ℝ} {k : ℕ} (h : ∃ z : ℤ, 2 ^ k * θ = θ' + z) {s : ℝ} (hs : 0 < s) :
    (f c)^[k] (Rb c θ (s / 2 ^ k)) = Rb c θ' s :=
  by
  obtain ⟨z, hz⟩ := h
  rw [Btt.fam.iter (c_mem C) _ (by positivity), mul_div_cancel₀ _ (by positivity), hz,
    Btt.fam.add_int (c_mem C) _ hs]

omit [NeZero q] in
lemma cu_ne (i : ℕ) : cu c (n (N + 1)) (y (N + 1)) i ≠ 0 := by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  rw [cu, ← Function.iterate_add_apply]; exact (lvl_facts C').2.2.2.2.2.1 _

omit [NeZero q] in
/-- the iterates are locally injective at the cusps -/
lemma cu_deriv (i k : ℕ) : deriv (f c)^[k] (cu c (n (N + 1)) (y (N + 1)) i) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k
    ih =>
    rw [Function.iterate_succ',
      deriv_comp _ (differentiable_f c _) (Pseudo.f_iter_diff c k _), cu_iter]
    refine mul_ne_zero ?_ ih
    have :
      deriv (f c) (cu c (n (N + 1)) (y (N + 1)) (i + k)) =
        2 * cu c (n (N + 1)) (y (N + 1)) (i + k) :=
      by
      have h :
        HasDerivAt (f c) (2 * cu c (n (N + 1)) (y (N + 1)) (i + k))
          (cu c (n (N + 1)) (y (N + 1)) (i + k)) :=
        by
        have h :
          HasDerivAt (fun z : ℂ => z ^ 2) (2 * cu c (n (N + 1)) (y (N + 1)) (i + k))
            (cu c (n (N + 1)) (y (N + 1)) (i + k)) :=
          by simpa using hasDerivAt_pow 2 (cu c (n (N + 1)) (y (N + 1)) (i + k))
        exact h.add_const c
      exact h.deriv
    rw [this]; exact mul_ne_zero two_ne_zero (cu_ne C _)

/-! ## 3. The accesses of a bush -/

section bush
variable {K : ℝ} {i : ℕ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ} {ι e : ℂ → ℂ}
  (B :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E hX PX
      h P h₀ P₀ u v a ι e)
include B

/-- `f^k ∘ σ` is locally injective at `0` -/
lemma comp_deriv (k : ℕ) :
    DifferentiableOn ℂ (fun x => (f c)^[k] (σ x)) (ball 0 1) ∧
      deriv (fun x => (f c)^[k] (σ x)) 0 ≠ 0 :=
  by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨(Pseudo.f_iter_diff c k).comp_differentiableOn B.fill.holo, ?_⟩
  have h1 :=
    (Pseudo.f_iter_diff c k (σ 0)).hasDerivAt.comp 0
      (B.fill.holo.differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
  rw [show deriv (fun x => (f c)^[k] (σ x)) 0 = _ from h1.deriv, B.cusp]
  exact mul_ne_zero (cu_deriv C i k) (B.fill.imm 0 b0)

/-- the rays at the cusp have lifts -/
theorem exists_rayG (j : ZMod q) :
    ∃ κ, RayG c σ (ang (t (N + 1)) (n N) (n (N + 1)) i j) κ :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := B.fill.near
  set r := Rb c (ang (t (N + 1)) (n N) (n (N + 1)) i j) with hr
  have rc : ContinuousOn r (Ioo 0 1) :=
    Btt.Rb_cont.comp (f := fun s : ℝ => (c, ang (t (N + 1)) (n N) (n (N + 1)) i j, s))
      (by fun_prop) fun s hs => ⟨c_mem C, trivial, hs.1⟩
  have h1 : ContinuousOn (fun s : ℝ => if s = 0 then 0 else r s - σ 0) (Ico 0 1) :=
    Bus.ext_zero (rc.sub continuousOn_const)
      (by have := (ray_land C i j).sub_const (σ 0); rwa [← B.cusp, sub_self] at this)
  obtain ⟨δ, d0, -, x, x1, x2, x3⟩ :=
    lift_germ o1 (B.fill.holo.mono o3) o4 (o2 B.wd.zero) one_pos
      (h1.add (continuousOn_const (c := σ 0))) (by simp)
  refine ⟨x, x2, δ, d0, x1, fun s hs => ⟨mem_ball1.1 (o3 (x3 s ⟨hs.1.le, hs.2⟩).1), ?_⟩⟩
  have := (x3 s ⟨hs.1.le, hs.2⟩).2
  simpa [hs.1.ne'] using this

/-- **the accesses are outside the bush** -/
lemma ray_out {θ : ℝ} {κ : ℝ → ℂ} (R : RayG c σ θ κ) : ∃ ε > 0, Bus.Out X' κ ε :=
  by
  obtain ⟨r0, ε, e0, r1, r2⟩ := R
  refine ⟨ε, e0, r1, r0, fun s hs => ⟨(r2 s hs).1, fun h => ?_⟩⟩
  have h2 : σ (κ s) ∈ Lit c (n (N + 1)) :=
    bsh_lit (pred' C (by omega) : Chain c (N + 1) n t t' ρ y) i
      (B.fill.img ▸ mem_image_of_mem σ h)
  have h3 := lit_gr (pred' C (by omega) : Chain c (N + 1) n t t' ρ y) h2
  rw [(r2 s hs).2, Btt.Rb_gr (c_mem C) _ hs.1] at h3
  exact hs.1.ne' h3

include hq in
/-- **the return map takes the access `j + 1` to the access `j`** -/
theorem ray_step {κ : ZMod q → ℝ → ℂ}
    (R : ∀ j, RayG c σ (ang (t (N + 1)) (n N) (n (N + 1)) i j) (κ j)) (j : ZMod q) :
    Bus.AStep v a ι (κ (j + 1)) (κ j) :=
  by
  have H := B.wd
  obtain ⟨r0, ε, e0, r1, r2⟩ := R (j + 1)
  obtain ⟨s0, ε', e0', s1, s2⟩ := R j
  have hv : v ≠ 0 := fun h0 => H.zero_Y (mem_iUnion.2 ⟨_, h0 ▸ H.crit⟩)
  have ha : a ≠ 0 := fun h0 => hv (by
        have := H.a_sq
        rw [h0, zero_pow two_ne_zero] at this
        exact neg_eq_zero.1 this.symm)
  obtain ⟨V, v1, v2, v3⟩ := Bus.gg_near H H.a_lt ha
  obtain ⟨δ, d0, d1, x, x1, x2, x3⟩ :=
    lift_germ (v1.inter isOpen_ball) (H.gg_holo.mono inter_subset_right)
      (v3.mono inter_subset_left) ⟨v2, mem_ball1.2 H.a_lt⟩ e0 r1 (by rw [r0, H.gg_a])
  have hp : (0 : ℝ) < 2 ^ n N := by positivity
  obtain ⟨Φ1, Φ2⟩ := comp_deriv C B (n N)
  have lx : Tendsto (fun s => ι (x s)) (𝓝[>] 0) (𝓝 0) :=
    by
    have h1 :=
      (H.ι_holo.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball1.2 H.a_lt))).continuousAt.tendsto
    rw [H.a_zero] at h1
    have h2 := tends_of d0 x1
    rw [x2] at h2; exact h1.comp h2
  have lk : Tendsto (fun s => κ j (s / 2 ^ n N)) (𝓝[>] 0) (𝓝 0) :=
    by
    have h2 := tends_of e0' s1
    rw [s0] at h2
    exact h2.comp (tends_div hp)
  have hz :=
    ang_step C (i := i) (i' := i) (k := n N) (j := j) (j' := j + 1)
      (by have := kap_succ (p := n N) (i := i) j; rw [← hq] at this; exact this.symm)
  have ev :=
    germ_eq Φ1 (by simp) Φ2 lx lk
      (by
        filter_upwards [Ioo_mem_nhdsGT (lt_min d0 (mul_pos e0' hp))] with s hs
        have hs1 : s < δ := hs.2.trans_le (min_le_left _ _)
        have hs2 : s / 2 ^ n N ∈ Ioo 0 ε' :=
          ⟨div_pos hs.1 hp, (div_lt_iff₀ hp).2 (hs.2.trans_le (min_le_right _ _))⟩
        have h1 := x3 s ⟨hs.1.le, hs1⟩
        rw [(s2 _ hs2).2, ray_iter C hz hs.1, B.comm _ (mem_ball1.1 h1.1.2), h1.2,
          (r2 s ⟨hs.1, hs1.trans_le d1⟩).2])
  obtain ⟨δ', d0', d1', hδ⟩ := ev_Ioo ev d0
  refine
    ⟨δ', d0', x, fun s => s / 2 ^ n N, x1.mono fun s hs => ⟨hs.1, hs.2.trans_le d1'⟩, x2, by
      fun_prop, by simp, fun s hs => ⟨div_pos hs.1 hp, ?_⟩⟩
  have h1 := x3 s ⟨hs.1.le, hs.2.trans_le d1'⟩
  exact ⟨mem_ball1.1 h1.1.2, h1.2, hδ s hs⟩

end bush
end chain

/-- **a bush with the rays at its cusp as accesses** -/
def Bush.dsk {K : ℝ} {p m m' i q : ℕ} {α : ℂ} [NeZero q] {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ}
    {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ}
    {ι e : ℂ → ℂ} (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e)
    (κ : ZMod q → ℝ → ℂ) (h1 : ∀ j, ∃ ε > 0, Bus.Out X' (κ j) ε)
    (h2 : ∀ j, Bus.AStep v a ι (κ (j + 1)) (κ j)) : Bus.Dsk K
    where
  q := q
  X := X'
  Y := Ytr c p m m' i X' σ
  h := h
  P := P
  h₀ := h₀
  P₀ := P₀
  p := u
  hX := hX
  R := fun z => E (hX * I - z)
  v := v
  a := a
  k := -1
  ι := ι
  e := e
  wd := B.wd
  r := q
  κ := κ
  out := h1
  step := h2

/-! ## 4. Inverse branches between bushes -/

/--
`G`, from the universal covering for `(σ₀, X₀)` to that for `(σ₁, X₁)`, is the lift of an inverse
branch of `f^k`
-/
structure Tr (c : ℂ) (k : ℕ) (σ₀ u₀ σ₁ u₁ : ℂ → ℂ) (X₀ X₁ : Set ℂ) (G : ℂ → ℂ) : Prop where
  self : Self G
  zero : G 0 = 0
  pull : ∀ w, ‖w‖ < 1 → u₁ (G w) ∈ X₁ → u₀ w ∈ X₀
  semi : ∀ w, ‖w‖ < 1 → (f c)^[k] (σ₁ (u₁ (G w))) = σ₀ (u₀ w)

lemma Tr.comp {k k' : ℕ} {σ₀ u₀ σ₁ u₁ σ₂ u₂ G G' : ℂ → ℂ} {X₀ X₁ X₂ : Set ℂ}
    (h : Tr c k σ₀ u₀ σ₁ u₁ X₀ X₁ G) (h' : Tr c k' σ₁ u₁ σ₂ u₂ X₁ X₂ G') :
    Tr c (k + k') σ₀ u₀ σ₂ u₂ X₀ X₂ fun w => G' (G w)
    where
  self := h'.self.comp h.self
  zero := by rw [h.zero, h'.zero]
  pull w hw hx := h.pull w hw (h'.pull _ (h.self.lt hw) hx)
  semi w hw := by rw [Function.iterate_add_apply, h'.semi _ (h.self.lt hw), h.semi w hw]

section two
variable (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
variable {K : ℝ} {i i₂ : ℕ} {X₁ X₂ : Set ℂ} {σ₁ E₁ σ₂ E₂ : ℂ → ℂ} {hX₁ hX₂ : ℝ}
  {PX₁ PX₂ : ℂ → ℂ} {h₁ h₂ : ZMod q → ℝ} {P₁ P₂ : ZMod q → ℂ → ℂ} {g₁ g₂ : ℝ}
  {R₁ R₂ u₁ u₂ : ℂ → ℂ} {v₁ v₂ a₁ a₂ : ℂ} {ι₁ e₁ ι₂ e₂ : ℂ → ℂ}
  (B₁ :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X₁ σ₁ E₁ hX₁
      PX₁ h₁ P₁ g₁ R₁ u₁ v₁ a₁ ι₁ e₁)
  (B₂ :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) i₂ (cu c (n (N + 1)) (y (N + 1)) i₂) q X₂ σ₂ E₂
      hX₂ PX₂ h₂ P₂ g₂ R₂ u₂ v₂ a₂ ι₂ e₂)

include B₁ B₂ in
/-- `f^k` of a point of the bush is in the next bush only -/
lemma pull_of {k : ℕ} {x x' : ℂ} (hx' : ‖x'‖ < 1)
    (hf : (f c)^[k] '' Bsh c (n N) (n (N + 1)) i ⊆ Bsh c (n N) (n (N + 1)) i₂)
    (hL : Bsh c (n N) (n (N + 1)) i₂ ⊆ Lit c (n (N + 1))) (hx : x ∈ X₁)
    (e : (f c)^[k] (σ₁ x) = σ₂ x') : x' ∈ X₂ :=
  by
  rw [← B₂.fill.pre]
  exact ⟨mem_ball1.2 hx', hL (hf ⟨_, B₁.fill.img ▸ mem_image_of_mem σ₁ hx, e⟩)⟩

include C B₁ B₂

/-- the step between two consecutive bushes -/
theorem tr_one (h1 : 1 ≤ i) (hi : i < n N) (e : i₂ = i + 1) :
    ∃ G, Tr c 1 σ₂ u₂ σ₁ u₁ X₂ X₁ G := by
  subst e
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨ι, G, s1, s2, s3, -, -, g1, g2, g3, -⟩ :=
    bush_one C (by rw [Nat.mod_eq_of_lt hi]; omega) B₁ B₂
  have ul : ∀ w, ‖w‖ < 1 → ‖u₂ w‖ < 1 := fun w hw =>
    mem_ball1.1 (B₂.wd.bd.univ.maps (mem_ball1.2 hw)).1
  have se : ∀ w, ‖w‖ < 1 → (f c)^[1] (σ₁ (u₁ (G w))) = σ₂ (u₂ w) := fun w hw => by
    rw [g3 w hw]; exact s3 _ (ul w hw)
  exact
    ⟨G, g1, g2, fun w hw hx =>
      pull_of B₁ B₂ (ul w hw) (bsh_iter C' i 1).le (bsh_lit C' _) hx (se w hw), se⟩

include hq in
/-- the step from the bush of `0` to the bush `1` -/
theorem tr_two (e : i = n N) (e' : i₂ = 1) : ∃ G, Tr c 1 σ₂ u₂ σ₁ u₁ X₂ X₁ G :=
  by
  subst e e'
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨a, ι, G, pr, s1, -, -, s3, -, g1, g2, q1, -, g3, -⟩ := bush_two C hq B₁ B₂
  have ul : ∀ w, ‖w‖ < 1 → ‖u₂ w‖ < 1 := fun w hw =>
    mem_ball1.1 (B₂.wd.bd.univ.maps (mem_ball1.2 hw)).1
  have se : ∀ w, ‖w‖ < 1 → (f c)^[1] (σ₁ (u₁ (G w))) = σ₂ (u₂ w) := fun w hw => by
    rw [(g3 w hw).2, ← (g3 w hw).1]; exact s3 _ (q1.lt hw)
  exact
    ⟨G, g1, g2, fun w hw hx =>
      pull_of B₁ B₂ (ul w hw)
        ((bsh_iter C' (n N) 1).trans (bsh_congr (Nat.add_mod_left _ _))).le (bsh_lit C' _)
        hx (se w hw),
      se⟩

include hq in
/-- **the lift of the inverse branch takes accesses to accesses** -/
theorem Tr.pstep {k : ℕ} {G : ℂ → ℂ} (T : Tr c k σ₂ u₂ σ₁ u₁ X₂ X₁ G) (hi : (i + k) % n N =
    i₂ % n N) {κ₁ κ₂ : ZMod q → ℝ → ℂ} (r₁ : ∀ j, RayG c σ₁ (ang (t (N + 1)) (n N) (n (N + 1))
    i j) (κ₁ j)) (r₂ : ∀ j, RayG c σ₂ (ang (t (N + 1)) (n N) (n (N + 1)) i₂ j) (κ₂ j))
    (o₁ : ∀ j, ∃ ε > 0, Bus.Out X₁ (κ₁ j) ε) (s₁ : ∀ j, Bus.AStep v₁ a₁ ι₁ (κ₁ (j + 1)) (κ₁ j))
        (o₂ : ∀ j, ∃ ε > 0, Bus.Out X₂ (κ₂ j) ε) (s₂ : ∀ j, Bus.AStep v₂ a₂ ι₂ (κ₂ (j + 1))
        (κ₂ j)) :
    Bus.PStep (B₂.dsk κ₂ o₂ s₂) (B₁.dsk κ₁ o₁ s₁) G where
  self := T.self
  zero := T.zero
  pull := T.pull
  acc := fun j => by
    change ZMod q at j
    have hp : 0 < n N := p_pos (pred' C (by omega) : Chain c (N + 1) n t t' ρ y)
    -- the number of the access
    obtain ⟨j', hj'⟩ : ∃ j' : ZMod q, kap (n N) i j' + k ≡ kap (n N) i₂ j [MOD n (N + 1)] := by
      have hm : 1 ≤ n N * q := Nat.mul_pos hp (NeZero.pos q)
      have hk : k ≤ n N * q * k := Nat.le_mul_of_pos_left k hm
      have e1 : kap (n N) i₂ j + (n N * q * k - k) + k = kap (n N) i₂ j + n N * q * k := by omega
      obtain ⟨j', h1⟩ := kap_surj (q := q) (i := i) hp (l := kap (n N) i₂ j + (n N * q * k - k)) (by
        refine Nat.ModEq.add_right_cancel' k ?_
        rw [e1]
        have h2 : kap (n N) i₂ j + n N * q * k ≡ kap (n N) i₂ j + 0 [MOD n N] :=
            Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 ⟨q * k, by ring⟩)
        exact h2.trans ((show kap (n N) i₂ j + 0 ≡ i₂ [MOD n N] from kap_mod j).trans hi.symm))
      refine ⟨j', ?_⟩
      rw [hq]
      refine (h1.add_right k).trans ?_
      rw [e1]
      exact Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 ⟨k, rfl⟩)
    obtain ⟨r0, ε, e0, r1, r2⟩ := r₂ j
    obtain ⟨s0, ε', e0', s1, s2⟩ := r₁ j'
    obtain ⟨ε₂, e2, O⟩ := o₂ j
    have H₂ := B₂.wd
    -- the lift of the access
    set r := min ε ε₂ with hr
    have r0' : 0 < r := lt_min e0 e2
    obtain ⟨g, g1, g2, g3⟩ := Bus.curve_univ H₂.bd.univ H₂.bd.holes.isOpen (convex_Ico 0 r) (γ :=
        κ₂ j) (r1.mono fun s hs => ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (fun s hs => Bus.out_om H₂ O ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩) (t₀ := 0) ⟨le_rfl,
          r0'⟩ (u := 0) (by simp) (by rw [H₂.base, r0])
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    obtain ⟨Φ1, Φ2⟩ := comp_deriv C B₁ k
    have H₁ := B₁.wd
    have lx : Tendsto (fun s => u₁ (G (g s))) (𝓝[>] 0) (𝓝 0) := by
      have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h1 := (H₁.bd.univ.diff.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt.tendsto
      rw [H₁.base] at h1
      have h2 := (T.self.at (u := 0) (by simp)).continuousAt.tendsto
      rw [T.zero] at h2
      have h3 := tends_of r0' g1
      rw [g3] at h3; exact h1.comp (h2.comp h3)
    have lk : Tendsto (fun s => κ₁ j' (s / 2 ^ k)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := tends_of e0' s1
      rw [s0] at h2
      exact h2.comp (tends_div hk)
    have ev := germ_eq Φ1 (by simp) Φ2 lx lk (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min r0' (mul_pos e0' hk))] with s hs
      have hs1 : s < r := hs.2.trans_le (min_le_left _ _)
      have hs2 : s / 2 ^ k ∈ Ioo 0 ε' := ⟨div_pos hs.1 hk, (div_lt_iff₀ hk).2 (hs.2.trans_le
          (min_le_right _ _))⟩
      have h1 := g2 s ⟨hs.1.le, hs1⟩
      rw [(s2 _ hs2).2, ray_iter C (ang_step C hj') hs.1, T.semi _ h1.1, h1.2, (r2 s ⟨hs.1,
          hs1.trans_le (min_le_left _ _)⟩).2])
    obtain ⟨δ, d0, d1, hδ⟩ := ev_Ioo ev r0'
    exact ⟨j', δ, d0, g, fun s => s / 2 ^ k, g1.mono fun s hs => ⟨hs.1, hs.2.trans_le d1⟩, g3,
        by fun_prop, by simp, fun s hs =>
      ⟨div_pos hs.1 hk, (g2 s ⟨hs.1.le, hs.2.trans_le d1⟩).1, (g2 s ⟨hs.1.le, hs.2.trans_le
          d1⟩).2, hδ s hs⟩⟩

include hq in
/-- **the lift of the inverse branch of `f^k`**, `k ≥ 1`, through the bushes between -/
theorem exists_tr
    (hB :
      ∀ i,
        1 ≤ i →
          i ≤ n N →
            ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
              Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X'
                σ E hX PX h P h₀ P₀ u v a ι e)
    (h1 : 1 ≤ i) (hi : i ≤ n N) {k : ℕ} (hk : 1 ≤ k) (h2 : 1 ≤ i₂) (hi₂ : i₂ ≤ n N)
    (e : (i + k) % n N = i₂ % n N) : ∃ G, Tr c k σ₂ u₂ σ₁ u₁ X₂ X₁ G :=
  by
  have hp : 0 < n N :=
    p_pos
      (pred' C (by omega) : Chain c (N + 1) n t t' ρ y)
        -- representatives
  have rep : ∀ {a b : ℕ}, 1 ≤ a → a ≤ n N → 1 ≤ b → b ≤ n N → a % n N = b % n N → a = b :=
    fun {a b} a1 a2 b1 b2 h =>
    by
    rcases a2.lt_or_eq with a3 | a3 <;> rcases b2.lt_or_eq with b3 | b3
    · rwa [Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt b3] at h
    · rw [Nat.mod_eq_of_lt a3, b3, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt b3, a3, Nat.mod_self] at h; omega
    · rw [a3, b3]
  induction k, hk using Nat.le_induction generalizing i₂ X₂ σ₂ E₂ hX₂ PX₂ h₂ P₂ g₂ R₂ u₂ v₂
    a₂ ι₂ e₂ with
  | base =>
    rcases hi.lt_or_eq with h3 | h3
    · exact tr_one C B₁ B₂ h1 h3 (rep h2 hi₂ (by omega) h3 e.symm)
    · exact tr_two C hq B₁ B₂ h3 (rep h2 hi₂ le_rfl hp (by rw [← e, h3, Nat.add_mod_left]))
  | succ k hk ih =>
    -- the bush before the last one
    obtain ⟨i', a1, a2, a3⟩ : ∃ i', 1 ≤ i' ∧ i' ≤ n N ∧ (i + k) % n N = i' % n N :=
      by
      rcases Nat.eq_zero_or_pos ((i + k) % n N) with h0 | h0
      · exact ⟨n N, hp, le_rfl, by rw [h0, Nat.mod_self]⟩
      · exact ⟨_, h0, (Nat.mod_lt _ hp).le, (Nat.mod_mod _ _).symm⟩
    obtain ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e', B'⟩ := hB i' a1 a2
    obtain ⟨G, T⟩ := ih B' a1 a2 a3
    have a4 : (i' + 1) % n N = i₂ % n N := by rw [← e, ← add_assoc]; exact (Nat.ModEq.add_right 1
        a3).symm
    obtain ⟨G', T'⟩ : ∃ G, Tr c 1 σ₂ u₂ σ u X₂ X' G :=
      by
      rcases a2.lt_or_eq with h3 | h3
      · exact tr_one C B' B₂ a1 h3 (rep h2 hi₂ (by omega) h3 a4.symm)
      · exact
          tr_two C hq B' B₂ h3 (rep h2 hi₂ le_rfl hp (by rw [← a4, h3, Nat.add_mod_left]))
    exact ⟨_, add_comm 1 k ▸ T'.comp T⟩

end two

end MLC.Pt
