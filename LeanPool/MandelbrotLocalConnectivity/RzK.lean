/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BvC
public import LeanPool.MandelbrotLocalConnectivity.WuA

/-! # The classes at the points of the critical orbit

* `Ep S x p h`: a path in `S` from `x` to `p` that is not at `p` before its end;
* `two_in`: **two paths in the disk of one bush, that go on in the ring around the bush to its
  marked point, have one class** in the plane less the points of the level;
* `y_tail`: the path `f^(k-1) ∘ y₁` has the class of a path in a thin collar of the bush `k`;
* `tail_cls`: the class of a path of the disk of the level `N` that ends in the marked point of
  the bush `κ` of the level `N + 1`;
* `pex : PEx`, and **`arms_ex : Rz.ArmsEx`**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Rg (Bsh Sp Lv)
open MLC.Btt (Rb)
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

/-! ## 1. Paths whose end is not in the set -/

section
variable {P : Set ℂ} {α α' β γ γ' : ℝ → ℂ} {x z w d : ℂ}

/-- a path in `S` from `x` to `p`, not at `p` before the end -/
def Ep (S : Set ℂ) (x p : ℂ) (h : ℝ → ℂ) : Prop := Pth S x p h ∧ ∀ v ∈ Ico (0 : ℝ) 1, h v ≠ p

lemma Ep.mono {S S' : Set ℂ} {x p : ℂ} {h : ℝ → ℂ} (e : Ep S x p h) (hS : S ⊆ S') :
    Ep S' x p h :=
  ⟨Rz.pth_mono e.1 hS, e.2⟩

/-- a path in `P` before its end -/
def Hf' (P : Set ℂ) (d : ℂ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ (∀ v ∈ Ico (0 : ℝ) 1, γ v ∈ P) ∧ γ 0 = d

lemma hf_cat (h1 : Pth P x z α) (h2 : Hf' P z β) : Hf' P x (cat α β) :=
  ⟨Re.catOn h1.1 h2.1 (h1.2.2.2.trans h2.2.2.symm), Re.cat_mem' h1.2.1 h2.2.1,
    Re.cat0.trans h1.2.2.1⟩
lemma h_refl (h : Hf' P d γ) : Lnd P γ γ := Re.lnd_refl h.1 h.2.1
lemma h_as (h1 : Pth P x z α) (h2 : Pth P z d β) (h3 : Hf' P d γ) :
    Lnd P (cat (cat α β) γ) (cat α (cat β γ)) :=
  Re.assoc h1.1 h2.1 h3.1 (h1.2.2.2.trans h2.2.2.1.symm) (h2.2.2.2.trans h3.2.2.symm) h1.2.1
    h2.2.1 h3.2.1
lemma h_l (h1 : Pth P x d α) (h3 : Hf' P d γ) (h : Lnd P α α') :
    Lnd P (cat α γ) (cat α' γ) :=
  h.cat (h_refl h3) (h1.2.2.2.trans h3.2.2.symm) (h1.2.1 i1)
lemma h_r (h1 : Pth P x d α) (h3 : Hf' P d γ) (h : Lnd P γ γ') :
    Lnd P (cat α γ) (cat α γ') :=
  (Rz.p_refl h1).cat h (h1.2.2.2.trans h3.2.2.symm) (h1.2.1 i1)

/-- a map that is continuous on a set with the end of the paths -/
lemma lnd_on {V V' : Set ℂ} {T : ℂ → ℂ} (hT : ContinuousOn T V') (hV : V ⊆ V')
    (h1 : α 1 ∈ V') (hm : MapsTo T V P) (h : Lnd V α β) : Lnd P (T ∘ α) (T ∘ β) :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  refine
    ⟨T ∘ k, hT.comp k1 fun q hq => ?_, fun t ht =>
      ⟨congrArg T (k2 t ht).1, congrArg T (k2 t ht).2⟩, fun s hs =>
      ⟨congrArg T (k3 s hs).1, congrArg T (k3 s hs).2⟩, fun s hs t ht => hm (k4 s hs t ht)⟩
  obtain ⟨s, r⟩ := q
  rcases hq.2.2.lt_or_eq with h | h
  · exact hV (k4 s hq.1 r ⟨hq.2.1, h⟩)
  · change r = 1 at h; rw [h, (k3 s hq.1).2]; exact h1
end

/-! ## 2. Two paths in one disk -/

section
variable {K : ℝ} {c : ℂ} {p m m' i : ℕ} {α : ℂ} {q : ℕ} [NeZero q] {X' : Set ℂ}
  {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ}
  {P₀ u : ℂ → ℂ} {v a : ℂ} {ι e : ℂ → ℂ}

/-- a path in the ring lifts to the ring in the disk -/
lemma ring_lift (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e) {s : ℝ}
    (hs : s ≤ hX / 2) {x : ℂ} (hx : x ∈ D X' E (hX / 2)) {g : ℝ → ℂ}
    (hg : Ep (D (Bsh c p m i) PX s) (σ x) (σ v) g) :
    ∃ g', Ep (ball 0 1) x v g' ∧ EqOn (σ ∘ g') g (Icc 0 1) :=
  by
  have hh := B.fill.ac.h_pos
  obtain ⟨o1, o2⟩ := ring_opn B
  have im : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ σ '' D X' E (hX / 2) := fun t ht =>
    by
    rcases hg.1.2.1 ht with h2 | ⟨w, hw, h2⟩
    · rw [← B.fill.img] at h2; obtain ⟨x, hx, h3⟩ := h2
      exact ⟨x, .inl hx, h3⟩
    · exact
        ⟨E w, .inr ⟨w, S_mono hs hw, rfl⟩, by
          rw [B.fill.e_lift _ (S_mono (by linarith) hw), h2]⟩
  have g1 :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Function.invFunOn σ (D X' E (hX / 2)) (g t) ∈ D X' E (hX / 2) ∧
        σ (Function.invFunOn σ (D X' E (hX / 2)) (g t)) = g t :=
    fun t ht => ⟨Function.invFunOn_mem (im t ht), Function.invFunOn_eq (im t ht)⟩
  have hv : v ∈ D X' E (hX / 2) := .inl (B.wd.holes _ B.wd.crit)
  refine
    ⟨fun t => Function.invFunOn σ (D X' E (hX / 2)) (g t),
      ⟨⟨(inv_holo (B.fill.holo.mono o2) B.inj o1).continuousOn.comp hg.1.1 im, fun t ht =>
          o2 (g1 t ht).1, B.inj (g1 0 i0).1 hx ((g1 0 i0).2.trans hg.1.2.2.1),
          B.inj (g1 1 i1).1 hv ((g1 1 i1).2.trans hg.1.2.2.2)⟩,
        fun t ht e => ?_⟩,
      fun t ht => (g1 t ht).2⟩
  have := (g1 t (Ico_subset_Icc_self ht)).2
  beta_reduce  at e
  rw [e] at this; exact hg.2 t ht this.symm

/-- two paths in the disk that end in the marked point -/
theorem two_bush (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e) {O : Set ℂ}
    (hO : MapsTo σ (ball 0 1 \ { v }) O) (hu : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ v) {s : ℝ}
    (hs : s ≤ hX / 2) {x x' : ℂ} {γ γ' g g' : ℝ → ℂ} (hγ : Pth (ball 0 1) 0 x γ)
    (hγ' : Pth (ball 0 1) 0 x' γ') (hx : u x ∈ D X' E (hX / 2))
    (hx' : u x' ∈ D X' E (hX / 2)) (hg : Ep (D (Bsh c p m i) PX s) (σ (u x)) (σ v) g)
    (hg' : Ep (D (Bsh c p m i) PX s) (σ (u x')) (σ v) g') :
    Lnd O (cat ((fun z => σ (u z)) ∘ γ) g) (cat ((fun z => σ (u z)) ∘ γ') g') :=
  by
  obtain ⟨d, d1, d2⟩ := ring_lift B hs hx hg
  obtain ⟨d', d1', d2'⟩ := ring_lift B hs hx' hg'
  have ub : MapsTo u (ball 0 1) (ball 0 1) := fun z hz => (B.wd.bd.univ.maps hz).1
  have uc := B.wd.bd.univ.diff.continuousOn
  have key :
    ∀ {x : ℂ} {γ d : ℝ → ℂ},
      Pth (ball 0 1) 0 x γ →
        Ep (ball 0 1) (u x) v d → Ep (ball 0 1) (u 0) v (cat (u ∘ γ) d) :=
    fun {x γ d} hγ hd =>
    by
    refine ⟨Rz.pth_cat (pth_map uc ub hγ) hd.1, ?_⟩
    exact Re.cat_mem' (P := { v }ᶜ) (fun t ht => hu _ (hγ.2.1 ht)) hd.2
  have k1 := key hγ d1
  have k2 := key hγ' d1'
  have n1 : (ball (0 : ℂ) 1) ≠ univ := fun h => by
    have : (1 : ℂ) ∈ ball (0 : ℂ) 1 := h ▸ mem_univ _; simp at this
  have sc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩
  have r :=
    lnd_sc isOpen_ball sc n1 k1.1.1 k2.1.1 k1.1.2.1 k2.1.2.1
      (by rw [k1.1.2.2.2]; exact k1.2) (by rw [k1.1.2.2.2]; exact k2.2)
      (k1.1.2.2.1.trans k2.1.2.2.1.symm) (k2.1.2.2.2.trans k1.1.2.2.2.symm)
  rw [k1.1.2.2.2] at r
  have r2 := lnd_on B.fill.holo.continuousOn sdiff_subset (k1.1.2.1 i1) hO r
  rw [comp_cat, comp_cat] at r2
  have ce :
    ∀ {δ d g : ℝ → ℂ},
      EqOn (σ ∘ d) g (Icc 0 1) → EqOn (cat δ (σ ∘ d)) (cat δ g) (Icc 0 1) :=
    fun {δ d g} h t ht => by
    simp only [PBw.cat]; split_ifs with h0
    · rfl
    · exact h ⟨by linarith, by linarith [ht.2]⟩
  exact r2.congr (ce d2) (ce d2')
end

lemma ptl_self {m κ : ℕ} (h : κ ∈ Icc 1 m) : Rz.ptl m κ = κ := by
  have := h.1; have := h.2
  rw [Rz.ptl, Nat.mod_eq_of_lt (by omega)]; omega
section
variable {K θ C C₀ : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} {φ Θ : ℕ → ℕ → ℂ → ℂ}
  (F : Fam K b c n t t' ρ y)

lemma ring_s (F : Fam K b c n t t' ρ y) (W : Tw K θ C c n y pr a φ) {N κ : ℕ}
    (hκ : κ ∈ Icc 1 (n N)) : IsRing c n N κ (W.PX N κ) := by
  have := W.ring F N hκ.1; rwa [ptl_self hκ] at this

include F

/-- a path in the ring around a bush meets no other point of the level -/
lemma ep_off {N κ : ℕ} (hκ : κ ∈ Icc 1 (n N)) {PX : ℂ → ℂ} (hA : IsRing c n N κ PX) {s : ℝ}
    (hs : s ≤ 1 / (2 * K)) {x : ℂ} {h : ℝ → ℂ}
    (e : Ep (D (Bs c n N κ) PX s) x (Re.pt c κ) h) : Hf' (Pts c (n N))ᶜ x h :=
  ⟨e.1.1, fun v hv h' =>
    e.2 v hv (F.disk_pts hs hκ hA (e.1.2.1 (Ico_subset_Icc_self hv)) h'), e.1.2.2.1⟩

/--
**two paths in the disk of a bush**, that go on in the ring around the bush to its marked point
-/
theorem two_in (W : Tw K θ C c n y pr a φ) {N κ : ℕ} (hκ : κ ∈ Icc 1 (n N)) {s : ℝ}
    (hs : s ≤ 1 / (2 * K)) {x x' : ℂ} {γ γ' h h' : ℝ → ℂ} (hγ : Pth (ball 0 1) 0 x γ)
    (hγ' : Pth (ball 0 1) 0 x' γ') (m : W.OnR N κ x) (m' : W.OnR N κ x')
    (e : Ep (D (Bs c n N κ) (W.PX N κ) s) (W.pj N κ x) (Re.pt c κ) h)
    (e' : Ep (D (Bs c n N κ) (W.PX N κ) s) (W.pj N κ x') (Re.pt c κ) h') :
    Lnd (Pts c (n N))ᶜ (cat (W.pj N κ ∘ γ) h) (cat (W.pj N κ ∘ γ') h') :=
  by
  have ep : W.pj N κ = fun z => W.σ N κ (W.u N κ z) := by funext z; rw [Tw.pj, ptl_self hκ]
  rw [Tw.OnR, ptl_self hκ] at m m'
  have M := (W.nf N κ hκ).maps F
  obtain ⟨q, _, hh, P, h₀, P₀, v, a, ι, e₀, hq, B⟩ := W.nf N κ hκ
  have hv : W.σ N κ v = Re.pt c κ :=
    by
    obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by have := hκ.1; omega⟩
    rw [B.value, Re.pt, Function.iterate_succ_apply, show f c 0 = c by simp [f],
      Nat.add_sub_cancel]
  have hvX : v ∈ W.X N κ := B.wd.holes _ B.wd.crit
  rw [ep] at e e' ⊢
  rw [← hv] at e e'
  have hsX : s ≤ W.hX N κ / 2 := by
    have := B.wd.ringh
    have h2 : 1 / (2 * K) = 1 / K / 2 := by have := F.Kpos; field_simp
    rw [h2] at hs; linarith
  refine
    two_bush (O := (Pts c (n N))ᶜ) B (fun z hz h => hz.2 ?_)
      (fun z hz h => M.2 hz (by beta_reduce; rw [h, hv]; exact ⟨κ, hκ.1, rfl⟩)) hsX hγ hγ' m
      m' e e'
  obtain ⟨j, hj, h⟩ := h
  have hL : W.σ N κ z ∈ Lit c (n (N + 1)) := by rw [← h]; exact F.lit N j (F.orb N j)
  have hzX : z ∈ W.X N κ := by rw [← B.fill.pre]; exact ⟨hz.1, hL⟩
  have hB : W.σ N κ z ∈ Bs c n N κ := by have := mem_image_of_mem (W.σ N κ) hzX; rwa [B.fill.img]
      at this
  have hjκ : j = κ := by
    by_contra hne
    exact icc_mod hj hκ hne ((F.mem (F.orb N j)).1 (by rw [← h] at hB; exact hB))
  exact B.inj (.inl hzX) (.inl hvX) (by rw [hv, ← h, hjκ])

/-! ## 3. The path in the sector -/

/-- **the path `f^(k-1) ∘ β` has the class of a path in a thin collar of the bush** -/
theorem y_tail (L : Lvs c n t t' ρ y y' Kf) {M : ℕ} (hM : 1 ≤ M) {k : ℕ}
    (hk : k ∈ Icc 1 (n M)) {PX : ℂ → ℂ} (hA : IsRing c n M k PX) {s : ℝ} (s0 : 0 < s)
    (hs : s < 1 / (2 * K)) {β : ℝ → ℂ}
    (b1 : Ep (Sec' (Rb c) (n M) (y M) (y' M) (t M) (t' M)) (y (M + 1)) c β) :
    ∃ h,
      Ep (D (Bs c n M k) PX s) ((f c)^[k - 1] (y (M + 1))) (Re.pt c k) h ∧
        Lnd (Pts c (n M))ᶜ ((f c)^[k - 1] ∘ β) h :=
  by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have C1 := F.chain (N + 1) (by omega)
  have C2 := F.chain (N + 2) (by omega)
  have LM := L.lv (N + 1) hM
  obtain ⟨a1, a2, a3⟩ := sec_facts LM
  have hk1 := hk.1
  have fc := (Pseudo.f_iter_diff c (k - 1)).continuous
  have pk : (f c)^[k - 1] c = Re.pt c k :=
    by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Re.pt, Function.iterate_succ_apply, show f c 0 = c by simp [f], Nat.add_sub_cancel]
  have cB : c ∈ Bs c n (N + 1) 1 := by have := F.orb (N + 1) 1; rwa [Function.iterate_one,
      show f c 0 = c by simp [f]] at this
  have yB : y (N + 2) ∈ Bs c n (N + 1) 1 :=
    by
    have := cu_mem C2 1
    rwa [(cu_one C2).2] at this
  have sB :
    Bs c n (N + 1) 1 ⊆
      Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1)) (t' (N + 1)) :=
    by
    have :=
      MLC.Wv.in_strip LM (A := Bs c n (N + 1) 1) (i := 0)
        (F.cont (N + 1) 1).conn.isPreconnected
        (fun z hz => lit_fill C2 (F.lit (N + 1) 1 hz)) (fun w hw k' j e => ?_)
        ⟨c, cB, c, LM.I.cmem, rfl⟩
    · rwa [Sp, Function.iterate_zero, image_id] at this
    · have h1 := lit_inv C2 k' (F.lit (N + 1) 1 hw)
      have h2 := cu_iter (c := c) (n (N + 1)) (y (N + 1)) 1 j
      rw [(cu_one C2).1] at h2
      rw [e, h2] at h1
      exact cu_off C2 (by omega) (1 + j) h1
  obtain ⟨o1, -, -⟩ := F.disk_sc s0 hs hA
  have im : MapsTo (f c)^[k - 1] (Bs c n (N + 1) 1) (Bs c n (N + 1) k) := fun z hz =>
    by
    have := mem_image_of_mem (f c)^[k - 1] hz
    have e := bsh_iter C2 1 (k - 1)
    rw [Nat.add_sub_cancel' hk1] at e
    exact e.subset this
  obtain ⟨V, v1, v2, v3⟩ :=
    exists_nd (F.cont (N + 1) 1) (a1.inter (o1.preimage fc))
      (subset_inter sB fun z hz => .inl (im hz))
  have h1 := (L.lv (N + 2) (by omega)).sub (L.val (by omega))
  obtain ⟨g, g1, g2, g3, g4, g5⟩ :=
    to_pt v1.opn v1.sc (fun h => a3 (univ_subset_iff.1 (h ▸ fun z hz => (v3 hz).1))) (v2 cB)
      (v2 yB) fun e =>
      Lv.y_not
        (by rw [← e] at h1; exact h1)
          -- the points of the level in the image of the sector
  have key :
    MapsTo (f c)^[k - 1]
      (Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1)) (t' (N + 1)) \ { c })
      (Pts c (n (N + 1)))ᶜ :=
    by
    rintro z ⟨hz, hzc⟩ ⟨j, hj, h⟩
    have hj1 := hj.1
    have pj : (f c)^[j - 1] c = Re.pt c j :=
      by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Re.pt, Function.iterate_succ_apply, show f c 0 = c by simp [f],
        Nat.add_sub_cancel]
    have cS := L.val (m := N + 1) hM
    by_cases hjk : j = k
    · obtain ⟨Φ, b, ε, Nn, Z⟩ := LM.X
      refine
        hzc
          (Z.inj_i (i := k - 1) (by have := hk.2; omega) (subset_closure hz)
            (subset_closure cS) ?_)
      rw [← h, hjk, pk]
    · refine
        disjoint_left.1
          (LM.strip_disj (i := k - 1) (j := j - 1) (by omega) (by have := hk.2; omega)
            (by have := hj.2; omega))
          ⟨z, hz, rfl⟩ ⟨c, cS, ?_⟩
      rw [pj, h]
  have r :=
    lnd_sc a1 a2 a3 b1.1.1 g1 b1.1.2.1 (fun v hv => (v3 (g4 v hv)).1)
      (by rw [b1.1.2.2.2]; exact b1.2) (by rw [b1.1.2.2.2]; exact g5)
      (b1.1.2.2.1.trans g2.symm) (g3.trans b1.1.2.2.2.symm)
  rw [b1.1.2.2.2] at r
  refine
    ⟨(f c)^[k - 1] ∘ g,
      ⟨⟨fc.comp_continuousOn g1, fun v hv => (v3 (g4 v hv)).2, congrArg _ g2,
          (congrArg _ g3).trans pk⟩,
        fun v hv h => ?_⟩,
      r.map fc key⟩
  exact
    key ⟨(v3 (g4 v (Ico_subset_Icc_self hv))).1, g5 v hv⟩
      (by change ((f c)^[k - 1] ∘ g) v ∈ _; rw [h]; exact ⟨k, hk, rfl⟩)

/-! ## 4. The class of a path to the marked point of a bush of the next level -/

omit F in
/-- **the class at the marked point of the bush `κ` of the level `N + 1`** -/
theorem tail_cls (F : Fam K b c n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf)
    (A : Rz.Acc n t t' pr τ e x a) (hθ : 0 < θ) (W : Tw K θ C c n y pr a φ) {B₀ : ℕ → ℂ → ℂ}
    (Z : W.Zr B₀ C₀) (gd : W.Good) (zo : W.ZOn B₀) {N κ lam : ℕ}
    (hκ : κ ∈ Icc 1 (n (N + 1))) (hl : lam ∈ Icc 1 (n (N + 2)))
    (el : Rz.ptl (n (N + 1)) lam = κ) {z : ℂ} (hz : z ∈ S θ) {γ : ℝ → ℂ}
    (hγ : Pth (ball 0 1) 0 (W.T N κ z) γ) {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K))
    {h : ℝ → ℂ}
    (eh : Ep (D (Bs c n (N + 1) κ) (W.PX (N + 1) κ) s) (Px (φ (N + 1) κ) z) (Re.pt c κ) h)
    {β : ℝ → ℂ}
    (b1 :
      Ep (Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1)) (t' (N + 1)))
        (y (N + 2)) c β) :
    Lnd (Pts c (n (N + 1)))ᶜ (cat (W.pj N κ ∘ γ) h)
      (cat (Rz.dd' c n y pr a N lam) ((f c)^[κ - 1] ∘ β)) :=
  by
  have hR := ring_s F W hκ
  obtain ⟨h₂, q1, q2⟩ := y_tail F L (by omega) hκ hR s0 hs b1
  have hO : (Orb c)ᶜ ⊆ (Pts c (n (N + 1)))ᶜ := compl_subset_compl.2 (pts_sub c _)
  have c1 := W.cls_one Z hθ F hl hz (γ := γ) (by rw [el]; exact hγ)
  rw [← W.pj_ptl F N hl.1, el] at c1
  have ej : W.pj (N + 1) lam = W.pj (N + 1) κ :=
    W.pj_congr hl.1 hκ.1 (by rw [← el, Rz.ptl_mod hl.1])
  obtain ⟨-, k2, k3, -⟩ := W.bk_ok F Z hθ (N + 1) lam hl
  have on := W.bk_on F gd zo (N + 1) lam hl z hz
  rw [Tw.OnR, el] at on
  have on' : W.OnR (N + 1) κ (W.bk B₀ (N + 1) lam z) := by rw [Tw.OnR, ptl_self hκ]; exact on
  have o0 : W.OnR (N + 1) κ 0 := by
    rw [Tw.OnR, ptl_self hκ]
    obtain ⟨q, _, hh, P, h₀, P₀, v, a, ι, e₀, hq, B⟩ := W.nf (N + 1) κ hκ
    rw [B.wd.base]; exact .inl B.wd.zero
  have h3 := k3 z hz
  rw [ej, el] at h3
  have p0 : W.pj (N + 1) κ 0 = (f c)^[κ - 1] (y (N + 2)) :=
    by
    have := Rz.al_y F.chain N 0 κ hκ.1
    rw [Nat.mul_zero] at this
    exact (W.pj_zero F _ _ hκ.1).trans this.symm
  have pc : Pth (ball (0 : ℂ) 1) 0 0 fun _ => (0 : ℂ) :=
    ⟨continuousOn_const, fun _ _ => mem_ball_self one_pos, rfl, rfl⟩
  have r1 :=
    two_in F W hκ hs.le (sg_pth (x := 0) (by simp) (mem_ball1.1 (k2 hz))) pc on' o0
      (by rw [h3]; exact eh) (by rw [p0]; exact q1)
  have of1 := ep_off F hκ hR hs.le eh
  have of2 := ep_off F hκ hR hs.le q1
  have r2 := Rz.const_cat of2.1 of2.2.1
  rw [of2.2.2, ← p0] at r2
  have r3 : Lnd (Pts c (n (N + 1)))ᶜ (cat (W.up B₀ (N + 1) lam z) h) ((f c)^[κ - 1] ∘ β) :=
    by rw [Tw.up, ej]; exact (r1.trans r2).trans q2.symm
  have pu := Rz.pth_mono (W.up_pth F Z hθ hl hz) hO
  rw [el] at pu
  have pd := Rz.pth_mono (Rz.dd_fac F.chain L A (N := N) hl) hO
  have pγ : Pth (Pts c (n (N + 1)))ᶜ _ _ (W.pj N κ ∘ γ) :=
    Rz.pth_mono (pth_map (W.pj_maps F N (κ := κ)).1.continuousOn (W.pj_maps F N).2 hγ) hO
  have e1 : W.pj N κ (W.T N κ z) = Px (φ (N + 1) κ) z :=
    by
    have := (W.tt_ok F hl).2.2.1 z hz
    rwa [el, ← W.pj_ptl F N hl.1, el] at this
  rw [e1] at pγ
  exact
    ((h_l pγ of1 (Pt.lnd_mono c1 hO)).trans (h_as pd pu of1)).trans
      (h_r pd (hf_cat pu of1) r3)

/-! ## 5. The radial path -/

omit F in
/-- the radial path to the marked point is in the ring around the bush -/
lemma rad_ep {l : ℕ} {s Λ R δ₀ : ℝ} (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ)
    (F : Fam K b c n t t' ρ y) (X : Exs c n φ Θ) (s0 : 0 < s) (eθ : yh (1 + 2 * s) < θ)
    {T : Set ℂ} {j i : ℕ} (hi : i < n (l * j))
    (low :
      D (Bs c n (l * j) (Re.mk (n (l * j)) i)) (Px (φ (l * j) (Re.mk (n (l * j)) i))) θ ⊆ T)
    (m₀ : ℤ) :
    Ep T (Px (φ (l * j) (Re.mk (n (l * j)) i)) (yh (1 + 2 * s) * I + m₀))
      (Re.pt c (Re.mk (n (l * j)) i)) (rad (S'.χ j i)) :=
  by
  obtain ⟨m1, m2⟩ := mk_facts hi
  have r1 : (1 + s) / (1 + s / 2) ≤ 1 + 2 * s :=
    (div_le_self (by linarith) (by linarith)).trans (by linarith)
  have hE : 1 + 2 * s < Real.exp (2 * π * θ) :=
    by
    rw [← yh_exp (w := 1 + 2 * s) (by linarith)]
    exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left eθ (by positivity))
  refine
    ⟨⟨(S'.χ j i).symm.continuous.comp_continuousOn (by fun_prop), fun v hv => low ?_, ?_,
        ?_⟩,
      fun v hv h => ?_⟩
  · refine (mem_ext (X.ext _ _)).2 fun hz => ?_
    by_contra h
    rw [not_lt] at h
    have E := X.ext (l * j) (Re.mk (n (l * j)) i)
    rw [X.per (l * j) _ i (by rw [m2, Nat.mod_eq_of_lt hi])] at E
    have h2 := S'.chi_eq hi E s0 hz (r1.trans (hE.le.trans h))
    rw [PBw.rad, Homeomorph.apply_symm_apply, norm_real,
      Real.norm_of_nonneg (by linarith [hv.2]), eq_div_iff (by linarith)] at h2
    rw [PBw.rad] at h
    nlinarith [hv.1]
  · have h1 := chi_symm S' X F.pos s0 j (Re.mk (n (l * j)) i) rfl (w := 1 + 2 * s) r1
    rw [m2, div_self (by linarith)] at h1
    rw [px_yh _ (by linarith), ← h1, PBw.rad, sub_zero]
  · rw [PBw.rad, sub_self, Homeomorph.symm_apply_eq, S'.zero j i hi, ofReal_zero]
  · rw [PBw.rad, Homeomorph.symm_apply_eq, S'.zero j i hi, ofReal_eq_zero] at h
    linarith [hv.2]
end

/-! ## 6. `PEx` -/

theorem pex : PEx :=
  by
  intro K b c n t t' ρ y y' Kf pr τ e x a fs xs hn F L A hf θ C C₀ hθ
  have K0 := F.Kpos
  refine
    ⟨min 1 (θ / 4), lt_min one_pos (by linarith),
      fun s s0 hs y₂ s₀ hy₂ s00 hs₀ φ Θ X W B₀ Z gd zo low l Λ R δ₀ c₁ S hl hΛ c10 hρ k e₁ σ
        he hσ =>
      ?_⟩
  have eθ : yh (1 + 2 * s) ∈ Ioo 0 θ :=
    ⟨yh_pos (by linarith),
      (yh_le (by linarith)).trans_lt (by have := hs.trans (min_le_right _ _); linarith)⟩
  have aθ : yh (1 + s) ∈ Ioo 0 θ :=
    ⟨yh_pos (by linarith), (yh_lt (by linarith) (by linarith)).trans eθ.2⟩
  obtain ⟨y₁, hy⟩ := L.exists_y₁ l
  have hy' :
    ∀ j,
      Ep
        (Sec' (Rb c) (n (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1)) (t (l * j + 1))
          (t' (l * j + 1)))
        (y (l * j + 2)) c (y₁ j) :=
    fun j => ⟨⟨(hy j).1, (hy j).2.2.2.1, (hy j).2.1, (hy j).2.2.1⟩, (hy j).2.2.2.2⟩
  refine ⟨y₁, hy, fun j κ hκ => ?_, fun j i hi => ?_⟩
  · -- `P₁`
    obtain ⟨-, hlam⟩ := hf (l * j)
    obtain ⟨l1, l2, -⟩ := hlam κ hκ
    obtain ⟨γ, g', g1, g2, g3, g4⟩ := hσ j κ hκ
    have hO : (Orb c)ᶜ ⊆ (Pts c (n (l * j + 1)))ᶜ := compl_subset_compl.2 (pts_sub c _)
    have hR := ring_s F W hκ
    have hr := S.ρ_pos j κ hκ
    have leg :
      Ep (D (Bs c n (l * j + 1) κ) (W.PX (l * j + 1) κ) s₀) (Re.pt c κ + S.ρ j κ)
        (Re.pt c κ) fun v => Re.pt c κ + (1 - v : ℝ) * S.ρ j κ :=
      by
      refine ⟨⟨by fun_prop, fun v hv => g3 v hv, by simp, by simp⟩, fun v hv h => ?_⟩
      rw [add_eq_left, ← ofReal_mul, ofReal_eq_zero] at h
      exact (mul_pos (sub_pos.2 hv.2) hr).ne' h
    have T0 :
      Ep (D (Bs c n (l * j + 1) κ) (W.PX (l * j + 1) κ) s₀) (Px (φ (l * j + 1) κ) (y₂ * I))
        (Re.pt c κ) (cat g' fun v => Re.pt c κ + (1 - v : ℝ) * S.ρ j κ) :=
      ⟨Rz.pth_cat (Rz.pth_mono g2 sdiff_subset) leg.1,
        Re.cat_mem' (P := {Re.pt c κ}ᶜ) (fun v hv => (g2.2.1 hv).2) leg.2⟩
    have of0 := ep_off F hκ hR hs₀.le T0
    have ofl := ep_off F hκ hR hs₀.le leg
    have pg :
      Pth (Pts c (n (l * j + 1)))ᶜ (Px (φ (l * j + 1) κ) (y₂ * I)) (Re.pt c κ + S.ρ j κ)
        g' :=
      Rz.pth_mono g2 fun z hz h => hz.2 (F.disk_pts hs₀.le hκ hR hz.1 h)
    obtain ⟨u1, u2⟩ := W.up_rg F S X s0 hΛ hθ eθ Z j hκ rfl (k j κ)
    have M := W.pj_maps F (l * j) (κ := κ)
    obtain ⟨-, k2, k3, -⟩ := W.bk_ok F Z hθ (l * j) κ hκ
    have mz := yh_mem aθ (k j κ)
    have pG := Rz.pth_mono (pth_map M.1.continuousOn M.2 g1) hO
    have eT : W.pj (l * j) κ (W.T (l * j) κ (y₂ * I)) = Px (φ (l * j + 1) κ) (y₂ * I) :=
      by
      have := (W.tt_ok F l1).2.2.1 _ (im_mem hy₂)
      rwa [l2, ← W.pj_ptl F _ l1.1, l2] at this
    rw [k3 _ mz, eT] at pG
    have pe := W.up_pth F Z hθ hκ (yh_mem eθ (k j κ))
    have pe₁ := Rz.pth_mono (Rz.p_end pe (he j κ hκ).symm) hO
    have pu := Rz.pth_mono (W.up_pth F Z hθ hκ mz) hO
    have u1' := Rz.pth_mono u1 hO
    have gT := hf_cat pG of0
    rw [g4]
    have a1 :=
      h_r pe₁ (hf_cat u1' (hf_cat (Rz.pth_cat pG pg) ofl))
        (h_r u1' (hf_cat (Rz.pth_cat pG pg) ofl) (h_as pG pg ofl))
    have a2 := (h_as pe₁ u1' gT).symm
    have a3 :=
      h_l (Rz.pth_cat pe₁ u1') gT
        ((h_l pe₁ ⟨u1'.1, Rz.ico u1'.2.1, u1'.2.2.1⟩ (Pt.lnd_mono (he j κ hκ) hO)).trans
          (Pt.lnd_mono u2 hO))
    have a4 := (h_as pu pG of0).symm
    have ps := sg_pth (x := 0) (by simp) (mem_ball1.1 (k2 mz))
    have a5 :=
      tail_cls F L A hθ W Z gd zo hκ l1 l2 (im_mem hy₂) (Rz.pth_cat ps g1) s00 hs₀ T0
        (hy' j)
    rw [comp_cat] at a5
    exact (((a1.trans a2).trans a3).trans a4).trans a5
  · -- `P₂`
    obtain ⟨m1, m2⟩ := mk_facts hi
    generalize hκ' : Re.mk (n (l * j)) i = κ at m1 m2 ⊢
    have hle : n (l * j) ≤ n (l * j + 1) := Nat.le_of_dvd (F.pos _) (F.dvd _)
    have hκ : κ ∈ Icc 1 (n (l * j + 1)) := ⟨m1.1, m1.2.trans hle⟩
    obtain ⟨-, hlam⟩ := hf (l * j)
    obtain ⟨l1, l2, -⟩ := hlam κ hκ
    have hR := ring_s F W hκ
    have hR0 := ring_s F W m1
    have q0 : 0 < 1 / (4 * K) := by positivity
    have q1 : 1 / (4 * K) < 1 / (2 * K) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    obtain ⟨s', s0', d1⟩ := dn_of_dt F hθ
    have r0 : 0 < min s' (1 / (4 * K)) := lt_min s0' q0
    have r1 : min s' (1 / (4 * K)) < 1 / (2 * K) := (min_le_right _ _).trans_lt q1
    obtain ⟨a', a0', d2⟩ := dt_of_dn F r0 r1
    obtain ⟨h₁, hh⟩ : ∃ h₁ : ℝ, h₁ ∈ Ioo 0 θ ∧ h₁ < a' :=
      ⟨min a' θ / 2, ⟨half_pos (lt_min a0' hθ), by have := min_le_right a' θ; linarith⟩, by
        have := min_le_left a' θ; have := lt_min a0' hθ; linarith⟩
    have mz := im_mem hh.1
    have zD :
      Px (φ (l * j + 1) κ) (h₁ * I) ∈
        D (Bs c n (l * j + 1) κ) (W.PX (l * j + 1) κ) (min s' (1 / (4 * K))) :=
      d2 φ Θ X _ _ _ hR
        ((px_mem (X.ext _ _) (by simpa using hh.1.1)).2 (by simpa using hh.2))
    obtain ⟨w1, w2, w3⟩ := F.disk_sc r0 r1 hR
    have cB : Re.pt c κ ∈ Bs c n (l * j + 1) κ := F.orb _ _
    obtain ⟨h, p1, p2, p3, p4, p5⟩ :=
      to_pt w1 w2 w3 (.inl cB) zD fun e =>
        (X.ext (l * j + 1) κ).φ_notMem _
          (ex_one.2 (show 0 < ((h₁ : ℂ) * I).im by simpa using hh.1.1))
          (by change Px (φ (l * j + 1) κ) (h₁ * I) ∈ _; rw [e]; exact cB)
    have eh : Ep _ _ _ h := ⟨⟨p1, p4, p2, p3⟩, p5⟩
    obtain ⟨-, k2, k3, -⟩ := W.bk_ok F Z hθ (l * j) κ hκ
    have mw := yh_mem eθ (k j κ)
    have tt := W.tt_ok F l1
    rw [l2, ← W.pj_ptl F _ l1.1, l2] at tt
    have pT := sg_pth (x := 0) (by simp) (mem_ball1.1 (tt.2.1 mz))
    have a5 := tail_cls F L A hθ W Z gd zo hκ l1 l2 mz pT r0 r1 eh (hy' j)
    have sub :
      D (Bs c n (l * j + 1) κ) (W.PX (l * j + 1) κ) (min s' (1 / (4 * K))) ⊆
        D (Bs c n (l * j) κ) (W.PX (l * j) κ) (1 / (4 * K)) :=
      (((D_mono (min_le_left _ _)).trans (d1 φ Θ X _ _ _ hR)).trans
            (dn_sub F X (l * j) 1 rfl θ)).trans
        (low _ _ m1)
    have rE :=
      rad_ep (T :=
        D (Bs c n (l * j) (Re.mk (n (l * j)) i)) (W.PX (l * j) (Re.mk (n (l * j)) i))
          (1 / (4 * K)))
        S F X s0 eθ.2 hi (by rw [hκ']; exact low _ _ m1) (k j κ)
    rw [hκ'] at rE
    have k3' := k3 _ mw
    rw [ptl_self m1] at k3'
    have a4 :=
      two_in F W m1 q1.le (sg_pth (x := 0) (by simp) (mem_ball1.1 (k2 mw))) pT
        (W.bk_on F gd zo _ κ hκ _ mw) (gd.hole F _ hκ _ mz) (by rw [k3']; exact rE)
        (by rw [tt.2.2.1 _ mz]; exact eh.mono sub)
    have hO : (Orb c)ᶜ ⊆ (Pts c (n (l * j)))ᶜ := compl_subset_compl.2 (pts_sub c _)
    have pe := Rz.pth_mono (W.up_pth F Z hθ hκ mw) hO
    rw [ptl_self m1] at pe
    have a3 :=
      h_l (Rz.p_end pe (Pt.lnd_mono (he j κ hκ) hO).symm) (ep_off F m1 hR0 q1.le rE)
        (Pt.lnd_mono (he j κ hκ) hO)
    refine
      Pt.lnd_mono
        ((a3.trans a4).trans (Pt.lnd_mono a5 (compl_subset_compl.2 (pts_mono c hle))))
        (compl_subset_compl.2 ?_)
    rintro _ ⟨i', hi', rfl⟩
    exact ⟨_, (mk_facts hi').1, rfl⟩

/-- **the paths of all depths exist** -/
theorem arms_ex : Rz.ArmsEx := arms_ex_of pex

end MLC.Bus
