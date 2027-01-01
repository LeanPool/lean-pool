/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdA
public import LeanPool.MandelbrotLocalConnectivity.BuB
public import LeanPool.MandelbrotLocalConnectivity.RgI
public import LeanPool.MandelbrotLocalConnectivity.RgH
public import LeanPool.MandelbrotLocalConnectivity.RayLG

/-!
# The local widths of one level: `w_n / 2 ≤ W_i(V) ≤ w_n`

`notes-review/Bounds-blueprint.md`, 2.2; `Middle-check.md`, 3.1; `DL-bridge.md`, 1 (Correction).
No hypothesis on lifts or degrees is left (compare `Wd.width_le_two`).

* `turn_lift`: **a ring that turns once around the island `K`, and is close to `K` at its lower
  end, lifts to the annular cover at `K` with degree one.** Close: in a simply connected
  neighbourhood `W` of `K` that
  meets no other island. The degree is a winding number (`FunnelFacts.AC_turn`), `W ∖ K` is an
  annulus (`Fl.ann`). `turn_le`: so its height is at most that of the cover.
* `Cyc c V B`: the bushes of one level of `f_c`: disjoint full continua in `V`, permuted
  cyclically, `0 ∈ B 0`.
* `Cyc.half`: `w_n ≤ 2 W_1`. The ring is `√(P₁ (2z) - c)`: its square turns twice around `c`, so
  it turns once around `0`. No classification of double covers.
* `Cyc.mono`: `W_i ≤ W_{i+1}` for `i ≠ 0`: `f_c` is injective near `B i` (a branch of the square
  root near `B (i+1)`).
* `width_level`: **`w_n / 2 ≤ W_i(V) ≤ w_n`**; `width_level_filled`: `w_n / 2 ≤ W_i(𝕍)`;
  `width_bush`: for the bushes `Rg.Bsh` of a chain of satellite levels.
* `cyc_example`: an instance of `Cyc` with two islands, `cover_example`: with its covers;
  `filled_example`: for the hypotheses of `width_level_filled`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Wd
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts
open MLC.Pt (Cont)

/-! ## 1. A ring around an island -/

/-- an island and the image of its annular cover form an open set -/
lemma img_open {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) : IsOpen (K ∪ P '' S h) :=
  by
  obtain ⟨O, o1, o2, o3⟩ := A.onto h A.h_pos
  have e : K ∪ P '' S h = O ∪ P '' S h :=
    by
    refine
      Subset.antisymm (union_subset_union_left _ o2)
        (union_subset (fun u hu => ?_) subset_union_right)
    by_cases h1 : u ∈ K
    · exact .inl h1
    · obtain ⟨z, hz, -, e⟩ := o3 u hu h1; exact .inr ⟨z, hz, e⟩
  rw [e]; exact o1.union ((FunnelFacts.TM.of_AC A).opn _ Subset.rfl (isOpen_S h))

/-- **A ring that turns once around `K` lifts to the annular cover at `K`, with degree one.** -/
theorem turn_lift {U 𝒦 K W : Set ℂ} {h m : ℝ} {P E G : ℂ → ℂ} {q : ℂ} (A : Height.AnnularCover U 𝒦
    K h P) (hK : Cont K) (hK𝒦 : K ⊆ 𝒦) (hW : Bus.Nd W) (hKW : K ⊆ W) (hWU : W \ K ⊆ U \ 𝒦)
    (hm : 0 < m) (hE : DifferentiableOn ℂ E (S m)) (hEm : MapsTo E (S m) (U \ 𝒦))
        (hEp : ∀ z ∈ S m, E (z + 1) = E z) (hEl : ∃ ε > 0, ∀ z ∈ S m, z.im < ε → E z ∈ W)
    (hq : q ∈ K) (g1 : ContinuousOn G (S m)) (g2 : ∀ z ∈ S m, ex (G z) = E z - q) (g3 : ∀ z ∈ S m,
        G (z + 1) = G z + 1) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (S m) ∧ MapsTo T (S m) (S h) ∧ (∀ z ∈ S m, P (T z) = E z)
        ∧ ∀ z ∈ S m, T (z + 1) = T z + 1 := by
  have Y := ac_img A
  obtain ⟨hmP, -⟩ := A.cover
  have hdisj : Disjoint K (P '' S h) := disjoint_left.2 fun x hx ⟨w, hw, e⟩ => (hmP hw).2 (e ▸ hK𝒦
      hx)
  have hadd : ∀ {m : ℝ} {z : ℂ}, z ∈ S m → z + 1 ∈ S m := fun hz => Fl.add_one_mem hz
  -- the annular cover of the ring `W ∖ K`
  obtain ⟨k, M, -, B⟩ := Pw.exists_annular_family hW.opn hW.conn hW.bdd (ι := Unit) (K :=
      fun _ => K) (fun _ => hK.cpt) (fun _ => hK.conn) (fun _ => hK.full) (fun _ => hK.ntr)
      (fun i j hij => absurd rfl hij)
    (fun _ => hKW) ()
  rw [iUnion_const] at B
  have hinj := Fl.ann hW.opn hW.conn hW.bdd hW.hull hKW hK.cpt hK.conn hK.full hK.ntr B
  obtain ⟨φ, Θ, X⟩ := Pt.hER K hK.cpt hK.conn hK.full hK.ntr
  obtain ⟨F, f1, f2, f3⟩ := FunnelFacts.AC_turn B X disjoint_sdiff_right (by
      rw [union_sdiff_cancel hKW]; exact hW.opn) hq
  have hkh := B.h_pos
  -- it lifts to the cover at `K`
  have into : MapsTo id (W \ K) (P '' S h) := by
    have e1 : M '' S k = W \ K := Subset.antisymm (image_subset_iff.2 B.maps) fun y hy => by
        obtain ⟨z, hz, e⟩ := B.surj y hy; exact ⟨z, hz, e⟩
    have hc : IsPreconnected (W \ K) := e1 ▸ (convex_S k).isPreconnected.image _ B.diff.continuousOn
    refine subset_img A hc hWU ?_
    obtain ⟨O, o1, o2, o3⟩ := Y.onto 1 one_pos
    obtain ⟨ε, hε, l⟩ := B.low O o1 o2
    have hz₀ : ((min ε k / 2 : ℝ) : ℂ) * I ∈ S (min ε k) := mid_mem (lt_min hε hkh)
    have hz₁ := S_mono (min_le_right _ _) hz₀
    obtain ⟨w, hw, -, e⟩ := o3 _ (l _ hz₁ (hz₀.2.trans_le (min_le_left _ _))) (B.maps hz₁).2
    exact ⟨_, B.maps hz₁, w, hw, e⟩
  obtain ⟨J, b, hJ, j1⟩ := lift_near B Y hdisj differentiableOn_id into hW.opn hKW (injOn_id W)
      differentiableOn_id (fun z _ => by simp) (image_id K)
  have j2 : ∀ z ∈ S k, P (J z) = M z := j1
  -- the low part of `E` lifts to the ring
  obtain ⟨ε, hε, l⟩ := hEl
  set μ := min ε m
  have hμ : 0 < μ := lt_min hε hm
  have hsub : S μ ⊆ S m := S_mono (min_le_right _ _)
  have hEW : MapsTo E (S μ) (W \ K) := fun z hz => ⟨l z (hsub hz) (hz.2.trans_le (min_le_left _
      _)), fun h => (hEm (hsub hz)).2 (hK𝒦 h)⟩
  set z₁ : ℂ := ((μ / 2 : ℝ) : ℂ) * I
  have hz₁ : z₁ ∈ S μ := mid_mem hμ
  obtain ⟨a, ha, ha'⟩ := B.surj _ (hEW hz₁)
  obtain ⟨T, t1, t2, t3, -⟩ := B.lift _ (convex_S μ) E (hE.continuousOn.mono hsub)
      hEW z₁ hz₁ a ha ha'
  -- its degree is one
  have t4 : T (z₁ + 1) = T z₁ + 1 := by
    obtain ⟨n, hn⟩ := hinj _ (t2 hz₁) _ (t2 (hadd hz₁)) (by rw [t3 _ hz₁, t3 _ (hadd hz₁),
        hEp _ (hsub hz₁)])
    obtain ⟨N, hN⟩ := int_diff (convex_S μ).isPreconnected (f := fun z => F (T z)) (g := G)
        (f1.comp t1 t2) (g1.mono hsub) (fun z hz => by rw [f2 _ (t2 hz), t3 z hz, g2 z (hsub hz)])
        ⟨_, hz₁⟩
    have h1 := hN _ (hadd hz₁)
    have h2 := hN _ hz₁
    have h3 := per_int (f := F) (c := 1) f3 (t2 hz₁) n
    rw [hn, h3, g3 _ (hsub hz₁)] at h1
    rw [hn]; linear_combination h1 - h2
  -- the lift of all of `E`
  have hEP : MapsTo E (S m) (P '' S h) := fun z hz =>
    subset_img A ((convex_S m).isPreconnected.image _ hE.continuousOn)
        (by rintro _ ⟨w, hw, rfl⟩; exact hEm hw) ⟨_, ⟨z₁, hsub hz₁, rfl⟩,
        into (hEW hz₁)⟩ ⟨z, hz, rfl⟩
  have hb : P (J (T z₁)) = E z₁ := by rw [j2 _ (t2 hz₁), t3 _ hz₁]
  obtain ⟨T', s1, s2, s3, s4⟩ := Y.lift _ (convex_S m) E hE.continuousOn hEP z₁ (hsub hz₁)
      _ (hJ.hol.maps _ (t2 hz₁)) hb
  have s5 := Y.uniq (convex_S μ).isPreconnected (f := T') (g := fun z => J (T z)) (s1.mono hsub)
      (hJ.hol.diff.continuousOn.comp t1 t2) (fun z hz => s2 (hsub hz))
    (fun z hz => by rw [s3 z (hsub hz), j2 _ (t2 hz), t3 z hz]) hz₁ s4 _ (hadd hz₁)
  refine ⟨T', Y.lift_diff (isOpen_S m) hE s1 s2 s3, s2, s3, ?_⟩
  refine Y.uniq (convex_S m).isPreconnected (s1.comp (by fun_prop) fun z hz => hadd hz)
      (s1.add continuousOn_const) (fun z hz => s2 (hadd hz)) (fun z hz => ?_) (hsub hz₁) ?_
  · rw [s3 _ (hadd hz), hEp z hz, Y.period _ (s2 hz), s3 z hz]
  · rw [s5, t4, hJ.hol.period _ (t2 hz₁), s4]

/-- the height of a ring around `K` is at most that of the annular cover at `K` -/
theorem turn_le {U 𝒦 K W : Set ℂ} {h m : ℝ} {P E G : ℂ → ℂ} {q : ℂ}
    (A : Height.AnnularCover U 𝒦 K h P) (hK : Cont K) (hK𝒦 : K ⊆ 𝒦) (hW : Bus.Nd W)
    (hKW : K ⊆ W) (hWU : W \ K ⊆ U \ 𝒦) (hm : 0 < m) (hE : DifferentiableOn ℂ E (S m))
    (hEm : MapsTo E (S m) (U \ 𝒦)) (hEp : ∀ z ∈ S m, E (z + 1) = E z)
    (hEl : ∃ ε > 0, ∀ z ∈ S m, z.im < ε → E z ∈ W) (hq : q ∈ K) (g1 : ContinuousOn G (S m))
    (g2 : ∀ z ∈ S m, ex (G z) = E z - q) (g3 : ∀ z ∈ S m, G (z + 1) = G z + 1) : m ≤ h :=
  by
  obtain ⟨T, t1, t2, -, t3⟩ := turn_lift A hK hK𝒦 hW hKW hWU hm hE hEm hEp hEl hq g1 g2 g3
  exact schwarzAnn m h T hm A.pos t1 t2 t3

/-! ## 2. The bushes of one level -/

/--
**The bushes `B i`, `i ∈ ℤ/p`, of one level of `f_c` in `V`** (`V = {G_c < 1}`): disjoint full
continua, permuted cyclically, the critical point is in `B 0`.
-/
structure Cyc (c : ℂ) (V : Set ℂ) {p : ℕ} (B : ZMod p → Set ℂ) : Prop where
  opn : IsOpen V
  conn : IsConnected V
  bdd : Bornology.IsBounded V
  pull : f c ⁻¹' V ⊆ V
  cont : ∀ i, Cont (B i)
  disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  sub : ∀ i, B i ⊆ V
  cyc : ∀ i, f c '' B i = B (i + 1)
  crit : (0 : ℂ) ∈ B 0

namespace Cyc
variable {c : ℂ} {V : Set ℂ} {p : ℕ} [NeZero p] {B : ZMod p → Set ℂ} (H : Cyc c V B)
include H

omit [NeZero p] in
lemma f_mem {i : ZMod p} {z : ℂ} (hz : z ∈ B i) : f c z ∈ B (i + 1) :=
  H.cyc i ▸ mem_image_of_mem _ hz

omit [NeZero p] in
lemma c_mem : c ∈ B 1 := by
  have := H.f_mem H.crit
  rwa [zero_add, show f c 0 = c by simp [f]] at this
omit [NeZero p] in
lemma eq_of_mem {i j : ZMod p} {z : ℂ} (hi : z ∈ B i) (hj : z ∈ B j) : i = j := by
  by_contra h; exact disjoint_left.1 (H.disj i j h) hi hj

omit [NeZero p] in
/-- points that are mapped off the bushes are off the bushes -/
lemma back {z : ℂ} (hz : f c z ∈ V \ ⋃ i, B i) : z ∈ V \ ⋃ i, B i :=
  ⟨H.pull hz.1, fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hz.2 (mem_iUnion.2 ⟨_, H.f_mem hi⟩)⟩

/-- a neighbourhood of `Q` in `V` that meets no bush except perhaps `B i` -/
lemma nd {Q : Set ℂ} {i : ZMod p} (hQ : Cont Q) (hQV : Q ⊆ V)
    (h : ∀ j ≠ i, Disjoint Q (B j)) :
    ∃ W, Bus.Nd W ∧ Q ⊆ W ∧ W ⊆ V ∧ ∀ j ≠ i, Disjoint W (B j) :=
  by
  have hc : IsCompact (⋃ j : { j // j ≠ i }, B j) :=
    isCompact_iUnion fun j => (H.cont j).cpt
  obtain ⟨W, w1, w2, w3⟩ :=
    Bus.exists_nd hQ (H.opn.sdiff hc.isClosed) fun x hx =>
      ⟨hQV hx, fun h1 => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h1
        exact disjoint_left.1 (h j j.property) hx hj⟩
  exact
    ⟨W, w1, w2, w3.trans sdiff_subset, fun j hj =>
      disjoint_left.2 fun x hx hx' => (w3 hx).2 (mem_iUnion.2 ⟨⟨j, hj⟩, hx'⟩)⟩

omit [NeZero p] in
/-- `f⁻¹(B 1)` is a full continuum: it is `B̂` of `Middle-check.md`, 3.1 -/
lemma pre_cont : Cont (f c ⁻¹' B 1) :=
  by
  have h1 := H.cont 1
  refine
    ⟨(Height.isProperMap_f c).isCompact_preimage h1.cpt,
      ⟨⟨0, by simpa [f] using H.c_mem⟩, Rg.pre_conn h1.conn.isPreconnected H.c_mem⟩, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := h1.cpt.isBounded.exists_norm_le
    exact
      PlanarPairs.isPreconnected_preimage h1.cpt.isClosed.isOpen_compl h1.full (ρ := R + 1)
        fun z hz hz' => by linarith [hR z hz']
  · exact (H.cont 0).ntr.mono fun z hz => by have := H.f_mem hz; rwa [zero_add] at this

/-- **`w_n ≤ 2 W_1`** ([MC 3.1] for `k = 1`) -/
theorem half {h₀ h₁ : ℝ} {P₀ P₁ : ℂ → ℂ} (A₀ : Height.AnnularCover V (⋃ i, B i) (B 0) h₀ P₀)
    (A₁ : Height.AnnularCover V (⋃ i, B i) (B 1) h₁ P₁) : h₁ / 2 ≤ h₀ := by
  have Y := ac_img A₁
  obtain ⟨hm, -⟩ := A₁.cover
  have hsub : ∀ i, B i ⊆ ⋃ i, B i := fun i => subset_iUnion B i
  obtain ⟨φ, Θ, X⟩ := Pt.hER (B 1) (H.cont 1).cpt (H.cont 1).conn (H.cont 1).full (H.cont 1).ntr
  obtain ⟨F, f1, f2, f3⟩ := FunnelFacts.AC_turn Y X (disjoint_left.2 fun x hx ⟨w, hw, e⟩
      => (hm hw).2 (e ▸ hsub 1 hx)) (img_open Y) H.c_mem
  -- the square root of `P₁ (2 z) - c`
  set E : ℂ → ℂ := fun z => ex (F (2 * z) / 2) with hE
  have hsq (w : ℂ) : ex (w / 2) ^ 2 = ex w := by
    unfold ex
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hfE : ∀ z ∈ S (h₁ / 2), f c (E z) = P₁ (2 * z) :=
    fun z hz => by simp only [f, hE]; rw [hsq, f2 _ (two_mem hz)]; ring
  have g1 : ContinuousOn (fun z => F (2 * z) / 2) (S (h₁ / 2)) := (f1.comp (by fun_prop)
      fun z hz => two_mem hz).div_const 2
  have g3 : ∀ z ∈ S (h₁ / 2), F (2 * (z + 1)) / 2 = F (2 * z) / 2 + 1 := fun z hz => by
    rw [show 2 * (z + 1) = 2 * z + 1 + 1 by ring, f3 _ (Fl.add_one_mem (two_mem hz)),
        f3 _ (two_mem hz)]; ring
  have hEc : ContinuousOn E (S (h₁ / 2)) := ex_diff.continuous.comp_continuousOn g1
  have hEd : DifferentiableOn ℂ E (S (h₁ / 2)) := Harnack.differentiableOn_of_lift (p := f c)
      (isOpen_S _) (A₁.holo.comp (g := P₁) (f := fun z => 2 * z) (by fun_prop) fun z hz => two_mem
      hz) hEc hfE
    fun z _ => ⟨2 * E z, mul_ne_zero two_ne_zero (ex_ne _), by
      have := (((FinOrb.differentiable_f c).analyticAt (E z)).hasStrictDerivAt); rwa
          [(FinOrb.hasDerivAt_f c (E z)).deriv] at this⟩
  have hEm : MapsTo E (S (h₁ / 2)) (V \ ⋃ i, B i) := fun z hz => H.back (by
    rw [hfE z hz]; exact hm (two_mem hz))
  -- the neighbourhood of `f⁻¹(B 1)`
  obtain ⟨W, w1, w2, w3, w4⟩ := H.nd (i := 0) H.pre_cont (fun z hz => H.pull (H.sub 1 hz))
      fun j hj => disjoint_left.2 fun x hx hx' => hj (by simpa using H.eq_of_mem (H.f_mem hx') hx)
  refine turn_le (q := 0) A₀ (H.cont 0) (hsub 0) w1 (fun z hz => w2 (by have := H.f_mem hz; rwa
      [zero_add] at this)) (fun x hx => ⟨w3 hx.1, fun h => ?_⟩) (half_pos A₁.pos) hEd hEm
    (fun z hz => by simp only [hE]; rw [g3 z hz, ex_add_one]) ?_ H.crit g1 (fun z hz => by rw
        [sub_zero]) g3
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases h0 : j = 0
    · exact hx.2 (h0 ▸ hj)
    · exact disjoint_left.1 (w4 j h0) hx.1 hj
  · obtain ⟨ε, hε, l⟩ := Y.low (f c '' Wᶜ)ᶜ (RayL.f_closed c _ w1.opn.isClosed_compl).isOpen_compl
      fun x hx ⟨y, hy, e⟩ => hy (w2 (by rw [mem_preimage, e]; exact hx))
    refine ⟨ε / 2, half_pos hε, fun z hz hz' => ?_⟩
    by_contra h1
    exact l _ (two_mem hz) (by simp; linarith) ⟨E z, h1, hfE z hz⟩

omit [NeZero p] in
/-- `f_c` is injective near `B i` for `i ≠ 0` -/
lemma inj_near {i : ZMod p} (hi : i ≠ 0) :
    ∃ O, IsOpen O ∧ B i ⊆ O ∧ O ⊆ f c ⁻¹' V ∧ InjOn (f c) O :=
  by
  have h1 : c ∉ B (i + 1) := fun h => hi (by simpa using H.eq_of_mem h H.c_mem)
  have hcp : IsOpen (V \ { c }) := H.opn.sdiff isClosed_singleton
  obtain ⟨W, w1, w2, w3⟩ :=
    Bus.exists_nd (H.cont (i + 1)) hcp fun x hx => ⟨H.sub _ hx, fun h => h1 (h ▸ hx)⟩
  obtain ⟨l, l1, l2⟩ :=
    w1.exists_log (g := fun w => w - c) (by fun_prop) fun z hz => sub_ne_zero.2 (w3 hz).2
  have hfc := (FinOrb.differentiable_f c).continuous
  have hWo : IsOpen (f c ⁻¹' W) := w1.opn.preimage hfc
  set s : ℂ → ℂ := fun z => exp (l (f c z) / 2) with hs
  have s1 : ContinuousOn s (f c ⁻¹' W) :=
    ((l1.comp hfc.continuousOn fun z hz => hz).div_const 2).cexp
  have s2 : ∀ z ∈ f c ⁻¹' W, (z - s z) * (z + s z) = 0 := fun z hz =>
    by
    have e : s z ^ 2 = z ^ 2 := by simp only [hs]; rw [← exp_natCast_mul]; push_cast; rw
        [mul_div_cancel₀ _ (two_ne_zero' ℂ), l2 _ hz]; simp [f]
    linear_combination -e
  have s0 : ∀ z, s z ≠ 0 := fun z =>
    exp_ne_zero
      _
        -- the two branches
  have key :
    ∀ σ : ℂ,
      σ ^ 2 = 1 →
        B i ⊆ f c ⁻¹' W ∩ (fun z => z + σ * s z) ⁻¹' {0}ᶜ →
          ∃ O, IsOpen O ∧ B i ⊆ O ∧ O ⊆ f c ⁻¹' V ∧ InjOn (f c) O :=
    fun σ hσ hB =>
    by
    have e : ∀ z ∈ f c ⁻¹' W ∩ (fun z => z + σ * s z) ⁻¹' {0}ᶜ, z = σ * s z := fun z hz =>
      by
      refine
        sub_eq_zero.1
          ((mul_eq_zero.1 (?_ : (z - σ * s z) * (z + σ * s z) = 0)).resolve_right hz.2)
      linear_combination s2 z hz.1 - s z ^ 2 * hσ
    exact
      ⟨_,
        (continuousOn_id.add (continuousOn_const.mul s1)).isOpen_inter_preimage hWo
          isOpen_compl_singleton,
        hB, fun z hz => (w3 hz.1).1, fun x hx y hy h => by
          rw [e x hx, e y hy]
          simp only [hs, h]⟩
  have hBW : B i ⊆ f c ⁻¹' W := fun z hz => w2 (H.f_mem hz)
  have o1 : IsOpen (f c ⁻¹' W ∩ (fun z => z + 1 * s z) ⁻¹' {0}ᶜ) :=
    (continuousOn_id.add (continuousOn_const.mul s1)).isOpen_inter_preimage hWo
      isOpen_compl_singleton
  have o2 : IsOpen (f c ⁻¹' W ∩ (fun z => z + -1 * s z) ⁻¹' {0}ᶜ) :=
    (continuousOn_id.add (continuousOn_const.mul s1)).isOpen_inter_preimage hWo
      isOpen_compl_singleton
  have hd :
    Disjoint (f c ⁻¹' W ∩ (fun z => z + 1 * s z) ⁻¹' {0}ᶜ)
      (f c ⁻¹' W ∩ (fun z => z + -1 * s z) ⁻¹' {0}ᶜ) :=
    disjoint_left.2 fun z hz hz' =>
      by
      rcases mul_eq_zero.1 (s2 z hz.1) with h | h
      · exact hz'.2 (by change z + -1 * s z = 0; linear_combination h)
      · exact hz.2 (by change z + 1 * s z = 0; linear_combination h)
  have hu :
    B i ⊆
      (f c ⁻¹' W ∩ (fun z => z + 1 * s z) ⁻¹' {0}ᶜ) ∪
        (f c ⁻¹' W ∩ (fun z => z + -1 * s z) ⁻¹' {0}ᶜ) :=
    fun z hz => by
    by_cases h : z + 1 * s z = 0
    · exact
        .inr
          ⟨hBW hz, fun h' =>
            s0 z (by have h' : z + -1 * s z = 0 := h'; linear_combination (h - h') / 2)⟩
    · exact .inl ⟨hBW hz, h⟩
  rcases (H.cont i).conn.isPreconnected.subset_or_subset o1 o2 hd hu with h | h
  · exact key 1 (by norm_num) h
  · exact key (-1) (by norm_num) h

omit [NeZero p] in
/-- **`W_i ≤ W_{i+1}` for `i ≠ 0`** ([Br 1, Correction], one step) -/
theorem mono {i : ZMod p} (hi : i ≠ 0) {h h' : ℝ} {P P' : ℂ → ℂ}
    (A : Height.AnnularCover V (⋃ i, B i) (B i) h P)
    (A' : Height.AnnularCover V (⋃ i, B i) (B (i + 1)) h' P') : h' ≤ h :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := H.inj_near hi
  have hsub : ∀ i, B i ⊆ ⋃ i, B i := fun i => subset_iUnion B i
  have hd := FinOrb.differentiable_f c
  refine
    width_le_of_cover (H.opn.preimage hd.continuous) H.pull (fun z hz => ?_)
      hd.differentiableOn (fun z hz h0 => ?_) ?_ (hsub i) o1 o2 o3 o4 (H.cyc i) A' A
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz.2; exact hsub _ (H.f_mem hj)
  · rw [(FinOrb.hasDerivAt_f c z).deriv] at h0
    have : z = 0 := by simpa using h0
    exact hz.2 (by rw [this]; exact hsub _ (H.f_mem H.crit))
  · rw [show f c ⁻¹' V \ f c ⁻¹' (⋃ i, B i) = f c ⁻¹' (V \ ⋃ i, B i) from rfl]
    exact
      ⟨mapsTo_preimage _ _,
        ((FinOrb.isCoveringMapOn_f c).mono
            (show V \ ⋃ i, B i ⊆ { c }ᶜ from fun z hz h =>
              hz.2 (h ▸ hsub 1 H.c_mem))).isCoveringMap_restrictPreimage⟩

/-- all the covers exist -/
lemma covers (i : ZMod p) : ∃ h P, Height.AnnularCover V (⋃ i, B i) (B i) h P :=
  by
  obtain ⟨h, P, A, -⟩ :=
    Pw.exists_annular_family H.opn H.conn H.bdd (fun i => (H.cont i).cpt)
      (fun i => (H.cont i).conn) (fun i => (H.cont i).full) (fun i => (H.cont i).ntr) H.disj
      H.sub i
  exact ⟨h, P, A⟩

/-- **2.2: `w_n / 2 ≤ W_i(V) ≤ w_n`.** `1 / h₀ = w_n` is the width of the annular cover of `V ∖
𝔅^n` at the bush `B 0` of the critical point, `1 / h = W_i(V)` that at `B i`. -/
theorem width_level {i : ZMod p} {h₀ h : ℝ} {P₀ P : ℂ → ℂ} (A₀ : Height.AnnularCover V (⋃ i, B i)
    (B 0) h₀ P₀) (A : Height.AnnularCover V (⋃ i, B i) (B i) h P) :
    1 / h₀ / 2 ≤ 1 / h ∧ 1 / h ≤ 1 / h₀ := by
  choose k Q C using H.covers
  -- the heights depend only on the island
  have huniq : ∀ {i : ZMod p} {a b : ℝ} {R R' : ℂ → ℂ}, Height.AnnularCover V (⋃ i, B i) (B i)
      a R → Height.AnnularCover V (⋃ i, B i) (B i) b R' → a ≤ b := fun {i a b R R'} D D' => by
    have Y := ac_img D
    obtain ⟨hm, -⟩ := D.cover
    exact collar_le D' (subset_iUnion B i) D.pos D.holo hm D.period Y.low Y.inj Y.onto
  have hstep : ∀ n : ℕ, 1 ≤ n → n < p → k ((n + 1 : ℕ) : ZMod p) ≤ k (n : ZMod p) :=
      fun n h1 h2 => by
    have h0 : (n : ZMod p) ≠ 0 := fun h => absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff n
        p).1 h)) (not_le.2 h2)
    have := C ((n + 1 : ℕ) : ZMod p)
    rw [show ((n + 1 : ℕ) : ZMod p) = (n : ZMod p) + 1 by push_cast; rfl] at this ⊢
    exact H.mono h0 (C _) this
  have hanti : ∀ m n : ℕ, 1 ≤ m → m ≤ n → n ≤ p → k (n : ZMod p) ≤ k (m : ZMod p) :=
      fun m n h1 h2 => by
    induction n, h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hn ih => exact fun h3 => (hstep n (h1.trans hn) (by omega)).trans (ih (by omega))
  have hp : 1 ≤ p := NeZero.one_le
  have hhalf : k 1 / 2 ≤ k 0 := H.half (C 0) (C 1)
  obtain ⟨n, n1, n2, n3⟩ : ∃ n : ℕ, 1 ≤ n ∧ n ≤ p ∧ (n : ZMod p) = i := by
    by_cases h0 : i.val = 0
    · exact ⟨p, hp, le_rfl, by rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero i).1 h0).symm⟩
    · exact ⟨i.val, by omega, (ZMod.val_lt i).le, ZMod.natCast_zmod_val i⟩
  have a1 : k 0 ≤ k i := by have := hanti n p n1 n2 le_rfl; rwa [ZMod.natCast_self, n3] at this
  have a2 : k i ≤ k 1 := by have := hanti 1 n le_rfl n1 n2; rwa [Nat.cast_one, n3] at this
  have e0 : h₀ = k 0 := le_antisymm (huniq A₀ (C 0)) (huniq (C 0) A₀)
  have e1 : h = k i := le_antisymm (huniq A (C i)) (huniq (C i) A)
  have p0 := A₀.pos
  have p1 := A.pos
  subst e0 e1
  exact ⟨by rw [div_div]; exact one_div_le_one_div_of_le p1 (by linarith),
      one_div_le_one_div_of_le p0 a1⟩

/--
**(AL) (i), lower half: `w_n / 2 ≤ W_i(𝕍)`**, `𝕍 = D` the filled annular cover at a bush `B'` of a
coarser level that contains `B i`
-/
theorem width_level_filled {𝔅 L : Set ℂ} {g : ℝ} {Q : ℂ → ℂ} {D L' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Fl.Filled V 𝔅 L g Q D L' ρ E) (hB : ⋃ i, B i ⊆ 𝔅) {i : ZMod p} (hi : B i ⊆ L)
    {h₀ h : ℝ} {P₀ P : ℂ → ℂ} (A₀ : Height.AnnularCover V (⋃ i, B i) (B 0) h₀ P₀)
    (A : Height.AnnularCover D (L' ∩ ρ ⁻¹' ⋃ i, B i) (L' ∩ ρ ⁻¹' B i) h P) :
    1 / h₀ / 2 ≤ 1 / h := by
  obtain ⟨h₂, P₂, C⟩ := H.covers i
  have h1 :=
    widthLow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hB (subset_inter (subset_iUnion B i) hi) A C
  exact (H.width_level A₀ C).1.trans (one_div_le_one_div_of_le A.pos h1)

end Cyc

/-! ## 3. The bushes of `z² + c` -/

open FinOrb (Gr)

/-- a cycle of islands of `f_c` is a `Cyc` in `V = {G_c < 1}` -/
theorem cyc_of {c : ℂ} {p : ℕ} [NeZero p] {B : ZMod p → Set ℂ} (h1 : ∀ i, Cont (B i))
    (h2 : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (h3 : ∀ i, f c '' B i = B (i + 1))
    (h4 : (0 : ℂ) ∈ B 0) : Cyc c {z | Gr c z < 1} B :=
  by
  have hG : ∀ i, ∀ z ∈ B i, Gr c z = 0 := fun i z hz =>
    ArmWire.Gr_zero_of_inv one_pos (isCompact_iUnion fun i => (h1 i).cpt)
      (by
        rintro w hw
        obtain ⟨j, hj⟩ := mem_iUnion.1 hw
        exact mem_iUnion.2 ⟨j + 1, h3 j ▸ mem_image_of_mem _ hj⟩)
      z (mem_iUnion.2 ⟨i, hz⟩)
  have h0 := hG 0 0 h4
  have e : {z | Gr c z < 1} = Delay.Om c 0 := by simp [Delay.Om]
  refine
    ⟨e ▸ Delay.isOpen_Om c 0, ⟨⟨0, by simp [h0]⟩, e ▸ CoverFacts.Om_conn h0 0⟩,
      e ▸ CoverFacts.Om_bdd c 0, fun z hz => ?_, h1, h2, fun i z hz => by simp [hG i z hz],
      h3, h4⟩
  have h5 : Gr c (f c z) < 1 := hz
  rw [FinOrb.Gr_f] at h5
  have h6 := FinOrb.Gr_nonneg c z
  change Gr c z < 1
  linarith

section
open Rg
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the bushes of the level `N` of a chain of satellite levels -/
theorem cyc_bush (C : Nc.Chain c N n t t' ρ y) [NeZero (n (N - 1))] :
    Cyc c {z | Gr c z < 1} fun i : ZMod (n (N - 1)) => Bsh c (n (N - 1)) (n N) i.val :=
  by
  refine cyc_of (fun i => ?_) (fun i j hij => bsh_disj C ?_) (fun i => ?_) ?_
  · obtain ⟨a, b, d, e⟩ := bsh_cont C i.val; exact ⟨a, b, d, e⟩
  · rw [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)];
    exact fun h => hij (ZMod.val_injective _ h)
  · have e : i + 1 = ((i.val + 1 : ℕ) : ZMod (n (N - 1))) := by push_cast; rw
      [ZMod.natCast_zmod_val]
    rw [bsh_img C, e, ZMod.val_natCast, bsh_mod]
  · exact (bsh_zero C _).2 (by simp)

/--
**`w_n / 2 ≤ W_i(V) ≤ w_n` for the bushes of a chain of satellite levels**: `V = {G_c < 1}`, `𝔅^n
= Lit c (n N)`, `Bu` the bush of `0`, `Bsh … i` the `i`-th bush.
-/
theorem width_bush (C : Nc.Chain c N n t t' ρ y) (i : ℕ) {h₀ h : ℝ} {P₀ P : ℂ → ℂ}
    (A₀ : Height.AnnularCover {z | Gr c z < 1} (PBw.Lit c (n N)) (PBw.Bu c (n N)) h₀ P₀)
    (A :
      Height.AnnularCover {z | Gr c z < 1} (PBw.Lit c (n N)) (Bsh c (n (N - 1)) (n N) i) h
        P) :
    1 / h₀ / 2 ≤ 1 / h ∧ 1 / h ≤ 1 / h₀ :=
  by
  obtain ⟨hp, -⟩ := lvl_facts C
  have : NeZero (n (N - 1)) := ⟨hp.ne'⟩
  have e : PBw.Lit c (n N) = ⋃ i : ZMod (n (N - 1)), Bsh c (n (N - 1)) (n N) i.val :=
    by
    rw [lit_eq C]; ext z; simp only [mem_iUnion, Finset.mem_range, exists_prop]
    exact
      ⟨fun ⟨k, hk, hz⟩ => ⟨(k : ZMod _), by rwa [ZMod.val_natCast, bsh_mod]⟩, fun ⟨k, hz⟩ =>
        ⟨k.val, ZMod.val_lt k, hz⟩⟩
  rw [e, bu_eq C] at A₀
  rw [e, ← bsh_mod, ← ZMod.val_natCast] at A
  exact
    (cyc_bush C).width_level (i := ((i : ℕ) : ZMod (n (N - 1)))) (by rwa [ZMod.val_zero]) A
end

/-! ## 4. An example -/

end MLC.Wd
