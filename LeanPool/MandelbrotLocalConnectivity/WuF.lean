/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuE
public import LeanPool.MandelbrotLocalConnectivity.WuD
public import LeanPool.MandelbrotLocalConnectivity.WvS
public import LeanPool.MandelbrotLocalConnectivity.WvT

/-!
# `GapEx`, part 2: the step at the time `s`, and the construction at time 0

`notes-review/GapEx.md`, sections 3 and 4. `Ws i j` is the outer side of the rays `e1`, `e2` at
the place `j`.

* **`Stg.step`** (T): a curve that starts on a lift of one of the two rays and is over the outer
  side; if its lift at the time `s p` has one point on the outer side, then it is there, and the
  lift of the ray is the ray at the place `s + 1` (`ray_back`);
* `Stg.nb`: the petal of the other end of the arc is on the outer side at all places (from
  `Wave.meet`);
* **`Stg.zero`**: the last crossing of the two rays by a curve of `Wave.near` (`NearS`), and the
  short curves from the second ray to the first one.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg

/-- the two sides of a pair of rays are disjoint -/
theorem _root_.MLC.StarRot.Dyn.sec_disj {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ}
    (X : Dyn r K P g) (hJ : Fib.Janiszewski) {y : ℂ} {A B : ℝ} (hy : y ∈ K) (h0 : A < B)
    (h1 : B < A + 1) (hA : Ld r A y) (hB : Ld r B y) :
    Disjoint (Sec r y A B) (Sec r y B (A + 1)) :=
  disjoint_left.2 fun w hw hw' =>
    by
    have e : ry r y (A + 1) = ry r y A := by have := X.ry_add (y := y) A 1; push_cast at this; exact
      this
    have h2 :=
      X.mem_sec hy h1 (by linarith) (θ := (B + (A + 1)) / 2) (u := 1)
        ⟨by linarith, by linarith⟩ one_pos
    have h3 : r ((B + (A + 1)) / 2) 1 ∈ Sec r y A B :=
      by
      unfold Sec at hw hw' h2 ⊢
      rw [e, union_comm (ry r y B)] at hw' h2
      rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']; exact h2
    obtain ⟨k, hk⟩ := X.angle_sec hJ hy h0 h1 hA hB one_pos h3
    exact int_no (k := k) (by linarith [hk.1]) (by linarith [hk.2])

section stage3
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the outer side of the rays `e1`, `e2` at the place `j` -/
noncomputable def Ws (c : ℂ) (l : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (x : ℕ → ℂ) (i j : ℕ) :
    Set ℂ :=
  Sec (Rb c) ((f c)^[i] (x j)) (e2 l n t t' i j) (e1 l n t t' i j + 1)

/-- the angles of the two rays, and their end -/
lemma Stg.ang (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (j : ℕ) :
    (f c)^[i] (x j) ∈ fill c ∧
      Ld (Rb c) (e1 l n t t' i j) ((f c)^[i] (x j)) ∧
        Ld (Rb c) (e2 l n t t' i j) ((f c)^[i] (x j)) ∧
          e1 l n t t' i j < e2 l n t t' i j ∧ e2 l n t t' i j < e1 l n t t' i j + 1 :=
  by
  obtain ⟨κ, k0, -, k1, k2, k3, k4, k5, k6⟩ := H.cx.gi_ang H.i_lt j
  obtain ⟨h0, h1, h2⟩ := H.cx.gi_ld i j
  refine ⟨h0, h1, h2, ?_, ?_⟩ <;> unfold e1 e2 <;> rw [k0] <;> linarith

lemma Stg.gw (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (j : ℕ) : Disjoint (Gs c l n t t' x i j) (closure (Ws c l n t t' x i j)) :=
  by
  obtain ⟨h0, h1, h2, h3, h4⟩ := H.ang j
  exact
    ((dynM H.lvs.mem).sec_disj Tn.hyps.jan h0 h3 h4 h1 h2).closure_right (H.cx.op_Gi i j)

/-- the angles are mapped to the angles at the place 1 -/
lemma Stg.tw (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (d : Bool) (s : ℕ) :
    ∃ k : ℤ,
      2 ^ (s * n l) * (if d then e2 l n t t' i (s + 1) else e1 l n t t' i (s + 1)) =
        (if d then e2 l n t t' i 1 else e1 l n t t' i 1) + k :=
  by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨A, hA⟩ := en_int H.cx.L d
    have key :
      ∃ j : ℤ,
        (2 : ℝ) ^ n l *
            (if d then e2 l n t t' i (s + 1 + 1) else e1 l n t t' i (s + 1 + 1)) =
          (if d then e2 l n t t' i (s + 1) else e1 l n t t' i (s + 1)) + j :=
      by
      have e :
        ∀ v,
          2 ^ n l * hh (en (t l) (t' l) d) (n l * (s + 1 + 1 + 1)) v =
            hh (en (t l) (t' l) d) (n l * (s + 1 + 1)) v + A :=
        fun v => by rw [← hA, hh_hh]; congr 2; ring
      cases d
      · refine ⟨2 ^ i * A, ?_⟩
        have := e (t' (l + 1))
        simp only [en, Bool.false_eq_true, ite_false] at this ⊢
        unfold e1; push_cast; linear_combination (2 : ℝ) ^ i * this
      · have := e (t (l + 1))
        simp only [en, ite_true] at this ⊢
        unfold e2
        set u :=
          ⌊2 ^ i * hh (t' l) (n l * (s + 1 + 1 + 1)) (t (l + 1)) -
              2 ^ i * hh (t l) (n l * (s + 1 + 1 + 1)) (t' (l + 1))⌋
        set v :=
          ⌊2 ^ i * hh (t' l) (n l * (s + 1 + 1)) (t (l + 1)) -
              2 ^ i * hh (t l) (n l * (s + 1 + 1)) (t' (l + 1))⌋
        exact
          ⟨2 ^ i * A - 2 ^ n l * u + v, by push_cast; linear_combination (2 : ℝ) ^ i * this⟩
    obtain ⟨j, hj⟩ := key
    refine ⟨k + 2 ^ (s * n l) * j, ?_⟩
    rw [Nat.succ_mul, pow_add, mul_assoc, hj, mul_add, hk]
    push_cast
    ring

lemma Stg.xw (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (s : ℕ) : (f c)^[s * n l] ((f c)^[i] (x (s + 1))) = (f c)^[i] (x 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, Rg.iter_add (n l), Nat.add_comm (n l), ←
      Rg.iter_add i, H.cx.step, ih]

/-- a point on one of the two rays at the place `s + 1` is mapped to the rays at the place 1
-/
lemma Stg.off (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (d : Bool) {s : ℕ} {z : ℂ} (hz : (f c)^[s * n l] z ∈ Ws c l n t t' x i 1) :
    z ∉
      ry (Rb c) ((f c)^[i] (x (s + 1)))
        (if d then e2 l n t t' i (s + 1) else e1 l n t t' i (s + 1)) :=
  fun h1 => by
  have D := dynM H.lvs.mem
  obtain ⟨k, hk⟩ := H.tw d s
  have h2 := D.map_ry (s * n l) h1
  rw [H.xw, hk, D.ry_add] at h2
  refine connectedComponentIn_subset _ _ hz ?_
  cases d
  · right; have := D.ry_add (y := (f c)^[i] (x 1)) (e1 l n t t' i 1) 1; push_cast at this;
    rw [this]; exact h2
  · exact .inl h2

/-- a connected set over the outer side that meets the outer side is in it -/
lemma Stg.stay (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {A : Set ℂ} (hA : IsPreconnected A)
    (h1 : ∀ z ∈ A, (f c)^[s * n l] z ∈ Ws c l n t t' x i 1)
    (h2 : (A ∩ Ws c l n t t' x i (s + 1)).Nonempty) : A ⊆ Ws c l n t t' x i (s + 1) :=
  by
  obtain ⟨w, hw, hw'⟩ := h2
  refine
    sub_sec hA hw hw' (disjoint_left.2 fun z hz h3 => H.off true (h1 z hz) h3)
      (disjoint_left.2 fun z hz h3 => H.off false (h1 z hz) ?_)
  have := (dynM H.lvs.mem).ry_add (y := (f c)^[i] (x (s + 1))) (e1 l n t t' i (s + 1)) 1;
  push_cast at this; rwa [this] at h3

/--
**(T)**: a curve that starts on a lift of the ray `e1` or `e2` and is over the outer side: if its
lift at the time `s p` has a point on the outer side, then it is there, and the lift of the ray is
the ray at the place `s + 1`.
-/
theorem Stg.step (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) (d : Bool) {ε ξ : ℝ}
    {β : ℝ → ℂ} (hβ : ContinuousOn β (Ioo 0 ε))
    (hm :
      ∀ u ∈ Ioo 0 ε,
        β u ∈ S (h a.e) ∧
          pr 0 (P a.e (β u)) = Rb c (if d then e2 l n t t' i 1 else e1 l n t t' i 1) u)
    (hl : Tendsto β (𝓝[>] 0) (𝓝 (ξ : ℂ))) {γ : ℝ → ℂ} (gc : ContinuousOn γ (Ico 0 1))
    (gm : ∀ v ∈ Ico (0 : ℝ) 1, γ v ∈ S (h a.e)) {u : ℝ} (hu : u ∈ Ioo 0 ε) (g0 : γ 0 = β u)
    (gW : ∀ v ∈ Ioo (0 : ℝ) 1, pr 0 (P a.e (γ v)) ∈ Ws c l n t t' x i 1)
    (gs : ∃ v ∈ Ioo (0 : ℝ) 1, pr (s * p) (Pt (γ v)) ∈ Ws c l n t t' x i (s + 1)) :
    (∀ u ∈ Ioo 0 ε,
        pr (s * p) (Pt (β u)) =
          Rb c (if d then e2 l n t t' i (s + 1) else e1 l n t t' i (s + 1))
            (u / 2 ^ (s * n l))) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, pr (s * p) (Pt (γ v)) ∈ Ws c l n t t' x i (s + 1) :=
  by
  have Z := H.stage
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  have zc : ContinuousOn (fun v => pr (s * p) (Pt (γ v))) (Ico 0 1) :=
    V₁.holo.continuousOn.comp (HP.hol.continuousOn.comp gc gm) fun v hv =>
      (HP.maps (gm v hv)).1
  have key : ∀ w ∈ S (h a.e), (f c)^[s * n l] (pr (s * p) (Pt w)) = pr 0 (P a.e w) :=
    fun w hw => by rw [H.turn s (HP.maps hw).1, HP.comp w hw]
  have sub : (fun v => pr (s * p) (Pt (γ v))) '' Ioo 0 1 ⊆ Ws c l n t t' x i (s + 1) :=
    by
    refine H.stay (isPreconnected_Ioo.image _ (zc.mono Ioo_subset_Ico_self)) ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩; simp only; rw [key _ (gm v ⟨hv.1.le, hv.2⟩)]; exact gW v hv
    · obtain ⟨v, hv, h1⟩ := gs; exact ⟨_, mem_image_of_mem _ hv, h1⟩
  refine ⟨?_, fun v hv => sub (mem_image_of_mem _ hv)⟩
  obtain ⟨h0, h1, h2, -⟩ := H.ang 1
  obtain ⟨θ', ⟨k, hk⟩, e, z, hz, lz⟩ :=
    H.ray HP (hu.1.trans hu.2) hβ hm hl (q := (f c)^[i] (x 1)) (by cases d; exacts [h1, h2])
  rcases
    ray_back (nst_cut H.nst (by omega) (by omega)) Z.one_le H.chn H.i_lt s hz lz d hk with
    ⟨j, hj⟩ | ⟨-, hj⟩
  · intro v hv
    rw [e v hv, hj]; exact (dynM H.lvs.mem).add _ _ (div_pos hv.1 (by positivity))
  · exfalso
    refine
      disjoint_left.1 (H.gw (s + 1)) (hj (u / 2 ^ (s * n l)) (div_pos hu.1 (by positivity)))
        ?_
    rw [← e u hu, ← g0]
    refine
      closure_mono sub
        (mem_closure_of_tendsto (f := fun v => pr (s * p) (Pt (γ v))) (b := 𝓝[>] 0) ?_
          (by
            filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv using mem_image_of_mem _ hv))
    exact
      ((zc 0 ⟨le_rfl, one_pos⟩).mono Ioo_subset_Ico_self).tendsto.mono_left
        (by rw [nhdsWithin_Ioo_eq_nhdsGT one_pos])
end stage3

/-- two curves one after the other, the second one without its end -/
lemma glue_ico {f₁ f₂ : ℝ → ℂ} (h₁ : ContinuousOn f₁ (Icc 0 1))
    (h₂ : ContinuousOn f₂ (Ico 0 1)) (e : f₁ 1 = f₂ 0) :
    ∃ κ : ℝ → ℂ,
      ContinuousOn κ (Ico 0 1) ∧
        (∀ u ≤ (1 / 2 : ℝ), κ u = f₁ (2 * u)) ∧ ∀ u ≥ (1 / 2 : ℝ), κ u = f₂ (2 * u - 1) :=
  by
  refine
    ⟨fun u => if u ≤ 1 / 2 then f₁ (2 * u) else f₂ (2 * u - 1), ?_, fun u hu => by
      simp only [ite_eq_left hu], fun u hu => ?_⟩
  · refine
      ContinuousOn.if (fun u hu => ?_) (h₁.comp (by fun_prop) fun u hu => ?_)
        (h₂.comp (by fun_prop) fun u hu => ?_)
    · have : u = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const hu.2
      rw [this]; norm_num; exact e
    · have h : u ≤ 1 / 2 := closure_minimal (fun _ h => h) isClosed_Iic hu.2
      exact ⟨by linarith [hu.1.1], by linarith⟩
    · have h : 1 / 2 ≤ u := closure_minimal (fun v h => (not_le.1 h).le) isClosed_Ici hu.2
      exact ⟨by linarith, by linarith [hu.1.2]⟩
  · rcases (show (1 / 2 : ℝ) ≤ u from hu).eq_or_lt with h | h
    · simp only [← h, le_refl, ite_true]; norm_num; exact e
    · simp only [ite_eq_right (not_le.2 h)]

/-- an increasing affine change of the parameter at the end 1 -/
lemma to_one {k d : ℝ} (hk : 0 < k) (h : k + d = 1) :
    Tendsto (fun v : ℝ => k * v + d) (𝓝[<] 1) (𝓝[<] 1) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous fun v : ℝ => k * v + d).tendsto' _ _
              (by rw [mul_one, h])).mono_left
          nhdsWithin_le_nhds,
        ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv : v < 1 := hv
  change k * v + d < 1
  nlinarith

section stage4
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

lemma Stg.op_ws (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (j : ℕ) : IsOpen (Ws c l n t t' x i j) :=
  by
  have D := dynM H.lvs.mem
  obtain ⟨h0, h1, h2, -⟩ := H.ang j
  have h1' : Ld (Rb c) (e1 l n t t' i j + 1) ((f c)^[i] (x j)) := by
    have := D.ld_add 1 h1; push_cast at this; exact this
  exact ((D.ry_closed h2).union (D.ry_closed h1')).isOpen_compl.connectedComponentIn

/-- **the petal of the other end** is on the outer side at all places -/
lemma Stg.nb (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    ∃ i' < n l,
      (i' + 1) % n l = n (J - 1) * a.f.val ∧ ∀ j, (f c)^[i'] '' K l ⊆ Ws c l n t t' x i j :=
  by
  have Z := H.stage
  have hn : 0 < n l := (Nat.zero_le _).trans_lt H.i_lt
  have nf := H.num a.f
  have ne := H.num a.e
  have he := H.i_eq
  rw [Nat.mod_eq_of_lt ne] at he
  set m := n (J - 1) * a.f.val with hm
  obtain ⟨i', h1, h2⟩ : ∃ i' < n l, (i' + 1) % n l = m :=
    by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨n l - 1, by omega, by rw [Nat.sub_add_cancel hn, Nat.mod_self, h0]⟩
    · exact ⟨m - 1, by omega, by rw [Nat.sub_add_cancel h0, Nat.mod_eq_of_lt nf]⟩
  refine
    ⟨i', h1, h2, fun j =>
      outer (nst_cut H.nst (by omega) (by omega)) Z.one_le H.chn (H.lvs.ch l Z.one_le)
        H.i_lt h1 (fun h => ?_) ?_ j⟩
  · rw [← h, he, hm] at h2
    have h3 : 0 < n (J - 1) :=
      Nat.pos_of_ne_zero fun h => by have := Z.per; rw [h, mul_zero] at this; omega
    exact H.wave.ne (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left h3 h2))
  · obtain ⟨w, w1, w2⟩ := H.wave.meet
    rw [Z.li, mem_inter_iff, mem_preimage, kn_img H.cx.L ne H.i_lt he] at w1
    rw [Z.li, mem_inter_iff, mem_preimage, kn_img H.cx.L nf h1 h2] at w2
    exact ⟨_, w1.2, w2.2⟩

private lemma matching_strip_height {β : ℝ → ℂ} {ε height ξ : ℝ}
    (hε : 0 < ε) (hheight : 0 < height)
    (hβ : ContinuousOn β (Ioo 0 ε)) (hlim : Tendsto β (𝓝[>] 0) (𝓝 (ξ : ℂ)))
    (hupper : height ≤ (β (ε / 2)).im) :
    ∃ u ∈ Ioo 0 ε, (β u).im = height := by
  have him : Tendsto (fun u => (β u).im) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_im.tendsto _).comp hlim
  have hnear : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 (ε / 2) :=
    Ioo_mem_nhdsGT (half_pos hε)
  obtain ⟨u, hu, huheight⟩ := (hnear.and (him.eventually (gt_mem_nhds hheight))).exists
  have hc : ContinuousOn (fun s => (β s).im) (Icc u (ε / 2)) :=
    continuous_im.comp_continuousOn
      (hβ.mono fun s hs => ⟨hu.1.trans_le hs.1, hs.2.trans_lt (half_lt_self hε)⟩)
  obtain ⟨s, hs, hsheight⟩ := intermediate_value_Icc hu.2.le hc ⟨huheight.le, hupper⟩
  exact ⟨s, ⟨hu.1.trans_le hs.1, hs.2.trans_lt (half_lt_self hε)⟩, hsheight⟩

private lemma glue_collar_passage {g : ℝ → ℂ} {P : ℂ → ℂ} {y h : ℝ} {z : ℂ}
    {O O' : Set ℂ} (hy : y ∈ Ioo 0 (1 / 2)) (hgc : ContinuousOn g (Ioo 0 1))
    (hgS : ∀ u ∈ Ioo 0 1, g u ∈ S h)
    (hgO : ∀ u ∈ Ioc 0 (1 / 2), P (g u) ∈ O)
    (hgO' : ∀ u ∈ Ico (1 / 2) 1, P (g u) ∈ O')
    (hz : z.im = (g y).im) (hbase : ∀ w ∈ S h, w.im = (g y).im → P w ∈ O) :
    ∃ (g' : ℝ → ℂ) (τ : ℝ), ContinuousOn g' (Ico 0 1) ∧ τ ∈ Ioo 0 1 ∧ g' 0 = z ∧
      (∀ v ∈ Icc 0 τ, g' v ∈ S h ∧ P (g' v) ∈ O) ∧
      (∀ v ∈ Ico τ 1, g' v ∈ S h ∧ P (g' v) ∈ O') ∧
      ∀ v ≥ (1 / 2 : ℝ), g' v = g (y + (1 - y) * (2 * v - 1)) := by
  obtain ⟨g', hc, hfirst, hsecond⟩ :=
    glue_ico (f₁ := fun v : ℝ => (1 - v : ℂ) * z + v * g y)
      (f₂ := fun v => g (y + (1 - y) * v)) (by fun_prop)
      (hgc.comp (by fun_prop) fun v hv =>
        ⟨by nlinarith [hv.1, hy.1, hy.2], by nlinarith [hv.2, hy.1, hy.2]⟩) (by simp)
  let τ : ℝ := (1 + (1 / 2 - y) / (1 - y)) / 2
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have r0 : 0 < (1 / 2 - y) / (1 - y) := div_pos (by linarith [hy.2]) hy1
  have r1 : (1 / 2 - y) / (1 - y) < 1 := (div_lt_one hy1).2 (by linarith)
  have r2 : y + (1 - y) * (2 * τ - 1) = 1 / 2 := by
    dsimp [τ]
    field_simp
    ring
  refine ⟨g', τ, hc, ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩,
    by rw [hfirst 0 (by norm_num)]; simp, ?_, ?_, hsecond⟩
  · intro v hv
    rcases le_total v (1 / 2) with h5 | h5
    · rw [hfirst v h5]
      have him : ((1 - (2 * v : ℝ) : ℂ) * z + (2 * v : ℝ) * g y).im = (g y).im := by
        have he : (1 - ((2 * v : ℝ) : ℂ)) = ((1 - 2 * v : ℝ) : ℂ) := by push_cast; ring
        rw [he, add_im, im_ofReal_mul, im_ofReal_mul, hz]
        ring
      have hs : ((1 - (2 * v : ℝ) : ℂ) * z + (2 * v : ℝ) * g y) ∈ S h := by
        change _ < _ ∧ _ < _
        rw [him]
        exact hgS y ⟨hy.1, by linarith [hy.2]⟩
      exact ⟨hs, hbase _ hs him⟩
    · rw [hsecond v h5]
      have hmem : y + (1 - y) * (2 * v - 1) ∈ Ioc (0 : ℝ) (1 / 2) :=
        ⟨by nlinarith [hy.1], by rw [← r2]; nlinarith [hv.2]⟩
      exact ⟨hgS _ ⟨hmem.1, by linarith [hmem.2]⟩, hgO _ hmem⟩
  · intro v hv
    have h5 : 1 / 2 ≤ v := by
      have hv₀ := hv.1
      dsimp [τ] at hv₀
      linarith
    rw [hsecond v h5]
    have hmem : y + (1 - y) * (2 * v - 1) ∈ Ico (1 / 2 : ℝ) 1 :=
      ⟨by rw [← r2]; nlinarith [hv.1], by nlinarith [hv.2]⟩
    exact ⟨hgS _ ⟨by linarith [hmem.1], hmem.2⟩, hgO' _ hmem⟩

private lemma last_collar_crossing {G : ℝ → ℂ} {E O : Set ℂ} {τ : ℝ}
    (hτ : τ ∈ Ioo 0 1) (hc : ContinuousOn G (Ico 0 1)) (hE : IsClosed E)
    (h0 : G 0 ∈ E) (hO : MapsTo G (Ico τ 1) O) (hoff : Disjoint O E) :
    ∃ u ∈ Icc 0 τ, u < τ ∧ G u ∈ E ∧ ∀ v ∈ Ioo u 1, G v ∉ E := by
  have hc' : ContinuousOn G (Icc 0 τ) :=
    hc.mono fun v hv => ⟨hv.1, hv.2.trans_lt hτ.2⟩
  have hclosed := hc'.preimage_isClosed_of_isClosed isClosed_Icc hE
  have hcompact : IsCompact (Icc 0 τ ∩ G ⁻¹' E) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨u, ⟨hu, huE⟩, hmax⟩ := hcompact.exists_isGreatest ⟨0, ⟨le_rfl, hτ.1.le⟩, h0⟩
  have hut : u < τ := lt_of_le_of_ne hu.2 fun he =>
    disjoint_left.1 hoff (hO ⟨le_rfl, hτ.2⟩) (he ▸ huE)
  refine ⟨u, hu, hut, huE, fun v hv hvE => ?_⟩
  rcases le_total v τ with hvt | hvt
  · exact (not_le.2 hv.1) (hmax ⟨⟨hu.1.trans hv.1.le, hvt⟩, hvE⟩)
  · exact disjoint_left.1 hoff (hO ⟨hvt, hv.2⟩) hvE

private lemma ray_union_parameter {r : ℝ → ℝ → ℂ} {G : ℂ → ℝ}
    {w q : ℂ} {θ₀ θ₁ ε : ℝ} (hG : ∀ θ u, 0 < u → G (r θ u) = u)
    (hw : w ∈ ry r q θ₀ ∪ ry r q θ₁) (hne : w ≠ q) (hε : G w < ε) :
    ∃ (d : Bool) (u : ℝ), u ∈ Ioo 0 ε ∧ w = r (if d then θ₁ else θ₀) u := by
  have hinterval (θ u : ℝ) (hu : 0 < u) (he : r θ u = w) : u ∈ Ioo 0 ε := by
    rw [← he, hG θ u hu] at hε
    exact ⟨hu, hε⟩
  rcases hw with (he | ⟨u, hu, he⟩) | (he | ⟨u, hu, he⟩)
  · exact absurd he hne
  · exact ⟨false, u, hinterval θ₀ u hu he, by simpa using he.symm⟩
  · exact absurd he hne
  · exact ⟨true, u, hinterval θ₁ u hu he, by simpa using he.symm⟩

private lemma collar_end_limit {f g : ℝ → ℂ} {G : ℂ → ℝ} {y : ℝ} (hy : y < 1)
    (hlim : Tendsto (fun v => G (f v)) (𝓝[<] 1) (𝓝 0))
    (he : ∀ v ≥ (1 / 2 : ℝ), g v = f (y + (1 - y) * (2 * v - 1))) :
    Tendsto (fun v => G (g v)) (𝓝[<] 1) (𝓝 0) := by
  refine (hlim.comp (to_one (k := 2 * (1 - y)) (d := y - (1 - y)) (by linarith)
    (by ring))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with v hv
  simp only [Function.comp]
  rw [he v hv.1.le]
  exact congrArg (fun s => G (f s)) (by ring)

private lemma reverse_unit_curve {g : ℝ → ℂ} {S : Set ℂ} {x y : ℂ}
    {good : ℂ → Prop} (hc : ContinuousOn g (Icc 0 1))
    (hg : ∀ v ∈ Icc 0 1, g v ∈ S) (hx : g 0 = x) (hy : g 1 = y)
    (hgood : ∀ v ∈ Ioo 0 1, good (g v)) :
    ∃ κ : ℝ → ℂ, ContinuousOn κ (Icc 0 1) ∧ (∀ v ∈ Icc 0 1, κ v ∈ S) ∧
      κ 0 = y ∧ κ 1 = x ∧ ∀ v ∈ Ioo 0 1, good (κ v) := by
  have maps : MapsTo (fun v : ℝ => 1 - v) (Icc 0 1) (Icc 0 1) :=
    fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  refine ⟨fun v => g (1 - v), hc.comp (by fun_prop) maps, fun v hv => hg _ (maps hv),
    by simpa only [sub_zero] using hy, by simpa only [sub_self] using hx, fun v hv => ?_⟩
  exact hgood _ ⟨by linarith [hv.2], by linarith [hv.1]⟩

/-- the end of a curve over `N` that starts in the collar `V` is in `V` -/
private lemma end_mem_of_collar {V T N : Set ℂ} {Q : ℂ → ℂ} {g : ℝ → ℂ} {u : ℝ}
    (hV : ∀ X ⊆ T, IsPreconnected X → MapsTo Q X N → (X ∩ V).Nonempty → X ⊆ V) (hu : 0 ≤ u)
    (hc : ContinuousOn g (Icc 0 u)) (hT : ∀ v ∈ Icc 0 u, g v ∈ T)
    (hN : ∀ v ∈ Icc 0 u, Q (g v) ∈ N) (h0 : g 0 ∈ V) : g u ∈ V := by
  refine hV (g '' Icc 0 u) ?_ (isPreconnected_Icc.image _ hc) ?_
    ⟨_, ⟨0, ⟨le_rfl, hu⟩, rfl⟩, h0⟩ ⟨u, ⟨hu, le_rfl⟩, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩; exact hT v hv
  · rintro _ ⟨v, hv, rfl⟩; exact hN v hv

/-- **The construction at time 0** (`GapEx.md`, section 3): lifts `β d` of the ends of the two
rays; a curve of the class `a` that starts on one of them and is over the outer side; and the
short curves from the second ray to the first one. -/
theorem Stg.zero (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) : ∃ (β :
    Bool → ℝ → ℂ) (ξ : Bool → ℝ) (ε : ℝ), 0 < ε ∧ (∀ d, ContinuousOn (β d) (Ioo 0 ε) ∧ (∀ u ∈ Ioo
    0 ε, β d u ∈ S (h a.e) ∧ pr 0 (P a.e (β d u)) = Rb c (if d then e2 l n t t' i 1 else e1 l n t
    t' i 1) u) ∧ Tendsto (β d) (𝓝[>] 0) (𝓝 (ξ d : ℂ))) ∧ (∃ (d : Bool) (m : ℤ) (γ : ℝ → ℂ),
    ContinuousOn γ (Ico 0 1) ∧ (∀ v ∈ Ico (0 : ℝ) 1, γ v ∈ S (h a.e)) ∧ (∃ u ∈ Ioo 0 ε, γ 0 = β d
    u + m) ∧ (∀ v ∈ Ioo (0 : ℝ) 1, pr 0 (P a.e (γ v)) ∈ Ws c l n t t' x i 1) ∧ Tendsto (fun v =>
    (a.T (γ v)).im) (𝓝[<] 1) (𝓝 0)) ∧ ∀ m : ℤ, ∃ σ ∈ Ioo 0 ε, ∃ (m' : ℤ) (κ : ℝ → ℂ), ContinuousOn
    κ (Icc 0 1) ∧ (∀ v ∈ Icc (0 : ℝ) 1, κ v ∈ S (h a.e)) ∧ κ 0 = β false σ + m' ∧ κ 1 = β true σ +
    m ∧ ∀ v ∈ Ioo (0 : ℝ) 1, pr 0 (P a.e (κ v)) ∈ Ws c l n t t' x i 1 := by
  have Z := H.stage
  have T := Z.tower
  have D := dynM H.lvs.mem
  have Hx := H.cx
  have hq : n (l + 1) = n l * (n (l + 1) / n l) := (Nat.mul_div_cancel' (H.nst.dvd l (by
      omega))).symm
  obtain ⟨_, _, _, V₀⟩ := Z.proj.cover 0
  have A := Sd.ac_of (T.holes 0) H.cov a.e
  obtain ⟨h0, h1, h2, h3, h4⟩ := H.ang 1
  set q := (f c)^[i] (x 1) with hqd
  set e := a.e with he
  have hqB' : q ∈ Bsh c (n l) (n (l + 1)) (n (J - 1) * e.val) := by
    rw [← Pt.bsh_congr H.i_eq, Hx.bsh_fr hq H.i_lt]
    exact mem_image_of_mem _ (Hx.x_one hq)
  have hrd : ∀ d : Bool, Ld (Rb c) (if d then e2 l n t t' i 1 else e1 l n t t' i 1) q :=
      fun d => by cases d; exacts [h1, h2]
  -- the neighborhood of the little set
  obtain ⟨O₁, o1, o2, o3, o4⟩ := V₀.near
  have LY : ∀ j, L 0 j ⊆ Y 0 := fun j => by rw [Z.li]; exact inter_subset_left
  have Cc : IsClosed (⋃ j ∈ {j : ZMod p | j ≠ e}, C 0 j) := (toFinite _).isClosed_biUnion fun j _
      => ((T.holes 0).compact j).isClosed
  obtain ⟨N, n1, n2, n3, V, vS, ε₀, ε0, v1, v2, v3⟩ := A.collar_int (A := L 0 e) (O := O₁ \ ⋃ j ∈
    {j : ZMod p | j ≠ e}, C 0 j) (disjoint_left.2 fun z hz hz' => hz'.2 (mem_iUnion.2 ⟨_, hz⟩))
    ((T.holes 0).compact e) ((T.holes 0).conn e) ((T.holes 0).full e) ((T.holes 0).nontriv e)
    (Z.little.cpt 0 e) (Z.little.conn 0 e) (Z.little.full 0 e) (Z.little.sub 0 e) (o1.sdiff Cc)
    (fun z hz => ⟨o2 (LY e hz), fun h => by
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (Z.little.off 0 j e hj) h hz⟩)
    (fun z hz => ⟨o3 hz.1.1, fun h => by
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      by_cases hj : j = e
      · subst hj; exact hz.2 h
      · exact hz.1.2 (mem_iUnion₂.2 ⟨j, hj, h⟩)⟩)
  have NO : ∀ z ∈ N, z ∈ O₁ := fun z hz => (n3 hz).1
  have NU : ∀ z ∈ N, z ∈ U 0 := fun z hz => o3 (NO z hz)
  have CN : C 0 e ⊆ N := (Z.little.sub 0 e).trans n2
  -- the two rays
  have hray : ∀ d : Bool, ∃ (β : ℝ → ℂ) (ξ ε : ℝ), 0 < ε ∧ ContinuousOn β (Ioo 0 ε)
      ∧ (∀ u ∈ Ioo 0 ε, β u ∈ S (h e) ∧ pr 0 (P e (β u)) = Rb c (if d then e2 l n t t' i 1 else e1
      l n t t' i 1) u) ∧ Tendsto β (𝓝[>] 0) (𝓝 (ξ : ℂ)) ∧
      ∀ u ∈ Ioo 0 ε, P e (β u) ∈ N ∧ (β u).im < ε₀ := fun d => by
    obtain ⟨ξ, -, w, hw, -, ε, e0, β, b1, b2, b3, b4⟩ := ray_mark H.lvs Z H.cov e hqB' (hrd d)
    have him : Tendsto (fun s => (β s).im) (𝓝[>] 0) (𝓝 0) := by simpa
        [Function.comp_def] using (continuous_im.tendsto _).comp b3
    obtain ⟨ε', e1, e2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((b4.eventually_mem (n1.mem_nhds (CN
        hw))).and (him.eventually (gt_mem_nhds ε0)))
    refine ⟨β, ξ, min ε ε', lt_min e0 e1, b1.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
        fun u hu => b2 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, b3, fun u hu => e2 ⟨hu.1,
        hu.2.trans_le (min_le_right _ _)⟩⟩
  choose β ξ ε' e0 b1 b2 b3 b4 using hray
  set ε := min (ε' false) (ε' true) with hε
  have ε0' : 0 < ε := lt_min (e0 _) (e0 _)
  have εle : ∀ d, ε ≤ ε' d := fun d => by cases d; exacts [min_le_left _ _, min_le_right _ _]
  have hu' : ∀ d, ∀ u ∈ Ioo 0 ε, u ∈ Ioo 0 (ε' d) := fun d u hu => ⟨hu.1, hu.2.trans_le (εle d)⟩
  obtain ⟨w₀, hw₀, ew₀⟩ : ∃ w₀ ∈ C 0 e, pr 0 w₀ = q := by
    obtain ⟨-, -, w, hw, hw', -⟩ := ray_mark H.lvs Z H.cov e hqB' (hrd false); exact ⟨w, hw, hw'⟩
  have βV : ∀ d, ∀ u ∈ Ioo 0 ε, ∀ m : ℤ, β d u + m ∈ V := fun d u hu m => v1 _ (CanonProof.add_mem
      (b2 d u (hu' d u hu)).1 m) (by simpa using (b4 d u (hu' d u hu)).2)
  -- a point of `V` over a ray is on its lift
  have onβ : ∀ d, ∀ z ∈ V, P e z ∈ N → ∀ u ∈ Ioo 0 ε, pr 0 (P e z) = Rb c (if d then e2 l n t t' i
      1 else e1 l n t t' i 1) u → ∃ m : ℤ, z = β d u + m := fun d z hz hzN u hu hzu => by
    have h5 := b2 d u (hu' d u hu)
    have h6 : P e (β d u) = P e z := o4 (NO _ (b4 d u (hu' d u hu)).1) (NO _ hzN)
        (h5.2.trans hzu.symm)
    exact v3 _ (by simpa using βV d u hu 0) _ hz h6
  have wsR : ∀ z ∈ Ws c l n t t' x i 1, ∀ d : Bool, z ∉ ry (Rb c) q (if d then e2 l n t t' i 1
      else e1 l n t t' i 1) := fun z hz d => H.off (s := 0) d (by simpa using hz)
  refine ⟨β, ξ, ε, ε0', fun d => ⟨(b1 d).mono fun u hu => hu' d u hu, fun u hu => b2 d u (hu' d u
      hu), b3 d⟩, ?_, fun m => ?_⟩
  · -- the last crossing
    set O : Set ℂ := N ∩ (U 0 ∩ pr 0 ⁻¹' {w | MLC.FinOrb.Gr c w < ε}) with hO
    set O' : Set ℂ := U 0 ∩ pr 0 ⁻¹' Ws c l n t t' x i 1 with hO'
    have Oo : IsOpen O := n1.inter (V₀.holo.continuousOn.isOpen_inter_preimage (T.opn 0)
        (isOpen_lt D.gc continuous_const))
    have Oo' : IsOpen O' := V₀.holo.continuousOn.isOpen_inter_preimage (T.opn 0) (H.op_ws 1)
    obtain ⟨i', i1, i2, i3⟩ := H.nb
    have LO : L 0 e ⊆ O := fun z hz => ⟨n2 hz, Z.little.sub' 0 e hz, by
      have h5 := hz; have he' := H.i_eq; rw [Nat.mod_eq_of_lt (H.num e)] at he'
      rw [Z.li, mem_inter_iff, mem_preimage, kn_img Hx.L (H.num e) H.i_lt he'] at h5
      obtain ⟨v, hv, hv'⟩ := h5.2
      change MLC.FinOrb.Gr c (pr 0 z) < ε
      rw [← hv', D.gK _ (D.mem_iter (Hx.L.I.sub hv) i)]; exact ε0'⟩
    have LO' : L 0 a.f ⊆ O' := fun z hz => ⟨Z.little.sub' 0 _ hz, by
      rw [Z.li, mem_inter_iff, mem_preimage, kn_img Hx.L (H.num a.f) i1 i2] at hz; exact i3 1 hz.2⟩
    obtain ⟨g, ⟨g1, g2, g3, g4⟩, g5, g6⟩ := H.wave.near O O' Oo Oo' LO LO'
    obtain ⟨ε₃, e3, e3'⟩ := A.low O Oo ((Z.little.sub 0 e).trans LO)
    have hε2 : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
    have im2 : 0 < (β false (ε / 2)).im := (b2 false _ (hu' _ _ hε2)).1.1
    obtain ⟨y₁, y1, y2, y3⟩ := ((show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) (1 / 2)
        from Ioo_mem_nhdsGT (by norm_num)).and ((g3.eventually (gt_mem_nhds e3)).and
        (g3.eventually (gt_mem_nhds im2)))).exists
    have g2' := g2 y₁ ⟨y1.1, by linarith [y1.2]⟩
    -- Match the height of the first ray to the beginning of the collar passage.
    obtain ⟨u₁, u1, u2⟩ := matching_strip_height ε0' g2'.1
      ((b1 false).mono fun u hu => hu' false u hu) (b3 false) y3.le
    obtain ⟨g', τ₁, k1, ht, g'0, p1, p2, k3⟩ :=
      glue_collar_passage y1 g1 g2 g5 g6 u2 fun w hw he =>
        e3' w hw (by rw [he]; exact y2)
    have t1 := ht.2
    have gS : ∀ v ∈ Ico (0 : ℝ) 1, g' v ∈ S (h e) ∧ P e (g' v) ∈ U 0 := fun v hv => by
      rcases le_total v τ₁ with h5 | h5
      · exact ⟨(p1 v ⟨hv.1, h5⟩).1, (p1 v ⟨hv.1, h5⟩).2.2.1⟩
      · exact ⟨(p2 v ⟨h5, hv.2⟩).1, (p2 v ⟨h5, hv.2⟩).2.1⟩
    have Gc : ContinuousOn (fun v => pr 0 (P e (g' v))) (Ico 0 1) := V₀.holo.continuousOn.comp
        (A.diff.continuousOn.comp k1 fun v hv => (gS v hv).1) fun v hv => (gS v hv).2
    set E := ry (Rb c) q (e1 l n t t' i 1) ∪ ry (Rb c) q (e2 l n t t' i 1) with hE
    have Ec : IsClosed E := (D.ry_closed h1).union (D.ry_closed h2)
    have hstart : pr 0 (P e (g' 0)) ∈ E := by
      rw [g'0, (b2 false u₁ (hu' _ _ u1)).2]
      exact .inl (.inr ⟨u₁, u1.1, by simp⟩)
    have hoff : Disjoint (Ws c l n t t' x i 1) E := disjoint_left.2 fun z hz hz' =>
      hz'.elim (fun h => wsR z hz false (by simpa using h))
        (fun h => wsR z hz true (by simpa using h))
    obtain ⟨u', hu1, ut, hu2, hdis⟩ := last_collar_crossing ht Gc Ec hstart
      (fun v hv => (p2 v hv).2.2) hoff
    have sub : (fun v => pr 0 (P e (g' v))) '' Ioo u' 1 ⊆ Ws c l n t t' x i 1 := by
      refine sub_sec (isPreconnected_Ioo.image _ (Gc.mono fun v hv => ⟨hu1.1.trans hv.1.le,
          hv.2⟩)) ⟨τ₁, ⟨ut, t1⟩, rfl⟩ (show pr 0 (P e (g' τ₁)) ∈ Sec (Rb c) q (e2 l n t t' i 1)
          (e1 l n t t' i 1 + 1) from (p2 τ₁ ⟨le_rfl, t1⟩).2.2) (disjoint_left.2 ?_)
          (disjoint_left.2 ?_)
      · rintro _ ⟨v, hv, rfl⟩ h5; exact hdis v hv (.inr h5)
      · rintro _ ⟨v, hv, rfl⟩ h5
        have := D.ry_add (y := q) (e1 l n t t' i 1) 1; push_cast at this; rw [this] at h5
        exact hdis v hv (.inl h5)
    have hP := (p1 u' hu1).2
    have hV : g' u' ∈ V :=
      end_mem_of_collar v2 hu1.1
        (k1.mono fun v hv => ⟨hv.1, hv.2.trans_lt (ut.trans t1)⟩)
        (fun v hv => (p1 v ⟨hv.1, hv.2.trans hu1.2⟩).1)
        (fun v hv => (p1 v ⟨hv.1, hv.2.trans hu1.2⟩).2.1)
        (by rw [g'0]; simpa using βV false u₁ u1 0)
    have hno : pr 0 (P e (g' u')) ≠ q := fun h5 => by
      have h6 : P e (g' u') = w₀ := o4 (NO _ hP.1) (NO _ (CN hw₀)) (h5.trans ew₀.symm)
      exact (A.maps (p1 u' hu1).1).2 (h6 ▸ mem_iUnion.2 ⟨e, hw₀⟩)
    obtain ⟨d, u, hu, hdu⟩ := ray_union_parameter D.gr hu2 hno hP.2.2
    obtain ⟨m, hm⟩ := onβ d _ hV hP.1 u hu hdu
    refine ⟨d, m, fun v => g' ((1 - u') * v + u'), k1.comp (by fun_prop) fun v hv => ⟨by nlinarith
        [hv.1, hu1.1], by nlinarith [hv.2]⟩, fun v hv => (gS _ ⟨by nlinarith [hv.1, hu1.1],
        by nlinarith [hv.2]⟩).1, ⟨u, hu, by simpa using hm⟩,
      fun v hv => sub ⟨_, ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩, rfl⟩, ?_⟩
    exact (collar_end_limit (y := y₁) (G := fun w => (a.T w).im)
      (y1.2.trans (by norm_num)) g4 k3).comp (to_one (sub_pos.2 (ut.trans t1)) (by ring))
  · -- the short curve
    obtain ⟨s, s1, s2, s3, s4, s5⟩ := exists_inv n1 (V₀.holo.mono NU) (o4.mono NO)
    obtain ⟨ρ', r0, hr⟩ := Metric.isOpen_iff.1 s1 q ⟨w₀, CN hw₀, ew₀⟩
    obtain ⟨σ, hσ, κ, c1, c2, c3, c4, c5⟩ := D.short_path h0 h3 h4 h1 h2 r0 ε0'
    have inN : ∀ v ∈ Icc (0 : ℝ) 1, s (κ v) ∈ N := fun v hv => s3 (hr (c4 v hv))
    have prs : ∀ v ∈ Icc (0 : ℝ) 1, pr 0 (s (κ v)) = κ v := fun v hv => s4 _ (hr (c4 v hv))
    have noK : ∀ v ∈ Icc (0 : ℝ) 1, κ v ∉ Bsh c (n l) (n (l + 1)) (i + 1) := fun v hv h5 => by
      have ray : ∀ θ, κ v ≠ Rb c θ σ := fun θ h6 => D.esc θ σ hσ.1 (h6 ▸ bsh_sub_fill Hx.L₂ _ _ h5)
      rcases hv.1.eq_or_lt with h6 | h6
      · exact ray _ (h6 ▸ c2)
      rcases hv.2.eq_or_lt with h7 | h7
      · exact ray _ (h7 ▸ c3)
      rw [Hx.bsh_fr hq H.i_lt] at h5
      obtain ⟨w, hw, hw'⟩ := h5
      obtain ⟨j, hj, w', hw1, rfl⟩ := mem_iUnion₂.1 hw
      rw [Rg.iter_add] at hw'
      have h8 : κ v ∈ closure (Gs c l n t t' x i 1) := hw' ▸ Hx.flower H.i_lt hq
          (Finset.mem_range.1 hj) (mem_image_of_mem _ hw1)
      exact disjoint_left.1 (((D.sec_disj Tn.hyps.jan h0 h3 h4 h1 h2)).closure_left (H.op_ws 1))
          h8 (c5 v ⟨h6, h7⟩)
    have off : ∀ v ∈ Icc (0 : ℝ) 1, s (κ v) ∈ U 0 \ ⋃ j, C 0 j := fun v hv => ⟨NU _ (inN v hv),
        fun h5 => by
      obtain ⟨j, h5⟩ := mem_iUnion.1 h5
      by_cases hj : j = e
      · subst hj; exact noK v hv (prs v hv ▸ (H.fl (NU _ (inN v hv))).1 h5)
      · exact (n3 (inN v hv)).2 (mem_iUnion₂.2 ⟨j, hj, h5⟩)⟩
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hb := b2 true σ (hu' _ _ hσ)
    have hst : P e (β true σ + m) = s (κ 0) := by
      rw [Pw.per_int A.period m _ hb.1]
      refine o4 (NO _ (b4 true σ (hu' _ _ hσ)).1) (NO _ (inN 0 z0)) ?_
      rw [hb.2, prs 0 z0, c2]; simp
    obtain ⟨G, G1, G2, G3, G4⟩ := A.lift {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} ((convex_Icc (0 : ℝ)
        1).linear_preimage reLm) (fun z => s (κ z.re))
      (s2.continuousOn.comp (c1.comp continuous_re.continuousOn fun z hz => hz) fun z hz => hr (c4
          _ hz)) (fun z hz => off _ hz) 0 (by simp) _ (CanonProof.add_mem hb.1 m)
          (by simpa using hst)
    have mem : ∀ v ∈ Icc (0 : ℝ) 1, (v : ℂ) ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} := fun v hv => by
        simpa using hv
    have GP : ∀ v ∈ Icc (0 : ℝ) 1, P e (G v) = s (κ v) := fun v hv => by simpa using G3 _ (mem v hv)
    have Gc : ContinuousOn (fun v : ℝ => G v) (Icc 0 1) := G1.comp continuous_ofReal.continuousOn
        mem
    have GV : G ((1 : ℝ) : ℂ) ∈ V :=
      end_mem_of_collar (g := fun v : ℝ => G v) v2 zero_le_one Gc (fun v hv => G2 (mem v hv))
        (fun v hv => by simp only; rw [GP v hv]; exact inN v hv)
        (by simp only [ofReal_zero]; rw [G4]; exact βV true σ hσ m)
    obtain ⟨m', hm'⟩ := onβ false _ GV (by rw [GP 1 z1]; exact inN 1 z1)
        σ hσ (by rw [GP 1 z1, prs 1 z1, c3]; simp)
    refine ⟨σ, hσ, m', reverse_unit_curve (good := fun z => pr 0 (P e z) ∈ Ws c l n t t' x i 1)
      Gc (fun v hv => G2 (mem v hv)) (by simpa only [ofReal_zero] using G4) hm' (fun v hv => ?_)⟩
    rw [GP v (Ioo_subset_Icc_self hv), prs v (Ioo_subset_Icc_self hv)]; exact c5 v hv
end stage4

end MLC.Wv
