/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnO
public import LeanPool.MandelbrotLocalConnectivity.CtJ
public import LeanPool.MandelbrotLocalConnectivity.FlS
public import LeanPool.MandelbrotLocalConnectivity.PnI
public import LeanPool.MandelbrotLocalConnectivity.PnL
public import LeanPool.MandelbrotLocalConnectivity.PnN

/-!
# The markings of a tower

`notes-review/AL-blueprint-B.md`, T14, part 4.

* `marks`: from one marking of `U 0`, that is a conjugacy near the base, the markings of all `U
  t`, by `ho_lift`.
* `Marks`, `stage_marks`: **T14 for every `Stage`** (also for `J = 0`, with any projections): the
  parameter `d` of the renormalization, its nest, and markings `Θs t` with all that the package
  (AL) takes from them: `Pair` at the levels `0` and `1`, `Mrk`
  and `Tm` for all `t`, and the little sets.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Pn
open MLC.CanonProof MLC.StarRot MLC.Nc MLC.Tw MLC.Fl MLC.Wd MLC.Rg MLC.FinOrb MLC.Delay
open MLC.Prim (fill)
open MLC.Tun (Kn)

/-! ## 1. The lifts -/
section
variable {p : ℕ} [NeZero p] {U Y : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ} {d : ℂ}

/-- a marking of `U k` that is a conjugacy near `Y (k + 1)` -/
structure Lo (d : ℂ) (U Y : ℕ → Set ℂ) (fs is : ℕ → ℂ → ℂ) (k : ℕ) (Θ : ℂ → ℂ) : Prop where
  ho : Ho (U k) Θ
  near : ∃ N, IsOpen N ∧ Y (k + 1) ⊆ N ∧ N ⊆ U (k + 1) ∧ ∀ z ∈ N, f d (Θ (is k z)) = Θ (fs k z)
  crit : ∃ x ∈ Y (k + 1), Θ (is k x) = 0

variable (T : Tower p U C fs is) (yc : ∀ k, IsPreconnected (Y k)) (ys : ∀ k, Y k ⊆ U k)
  (ym : ∀ k, MapsTo (fs k) (Y (k + 1)) (Y k)) (yi : ∀ k, Y k ⊆ is k '' Y (k + 1))
include T yc ys ym yi

/-- one level up -/
theorem lo_step {k : ℕ} {Θ : ℂ → ℂ} (H : Lo d U Y fs is k Θ) :
    ∃ Θ',
      Lo d U Y fs is (k + 1) Θ' ∧
        (∀ z ∈ U (k + 1), f d (Θ' z) = Θ (fs k z)) ∧
          ∃ O, IsOpen O ∧ Y (k + 1) ⊆ O ∧ O ⊆ U (k + 1) ∧ ∀ z ∈ O, Θ' z = Θ (is k z) :=
  by
  obtain ⟨M, ⟨N, n1, n2, n3, n4⟩, x, hx, hx0⟩ := H
  have I := T.i_imm k
  obtain ⟨Θ', O, M', s, o1, o2, o3, o4⟩ :=
    ho_lift (B := fun z => Θ (is k z)) (T.holes (k + 1)).unif M (T.f_holo k).continuousOn
      (T.f_maps k) (tw_open T k) (T.f_two k) (fun A => tw_proper T k) n1 n3 (yc (k + 1)) n2
      ((M.cont.comp I.holo.continuousOn I.maps).mono n3)
      (fun O hO ho =>
        by
        have :=
          M.opn (is k '' O) (by rintro _ ⟨z, hz, rfl⟩; exact I.maps (n3 (hO hz)))
            (Ct.imm_open (T.opn _) I.holo I.imm ho (hO.trans n3))
        rwa [image_image] at this)
      n4 hx hx0
  refine
    ⟨Θ',
      ⟨M',
        ⟨U (k + 2) ∩ fs (k + 1) ⁻¹' O,
          (T.f_holo (k + 1)).continuousOn.isOpen_inter_preimage (T.opn _) o1, fun z hz =>
          ⟨ys _ hz, o2 (ym _ hz)⟩, inter_subset_left, fun z hz => ?_⟩,
        ?_⟩,
      s, O, o1, o2, o3.trans n3, fun z hz => o4 hz⟩
  · rw [s _ ((T.i_imm (k + 1)).maps hz.1), T.comm k z hz.1]; exact (o4 hz.2).symm
  · obtain ⟨x', hx', e⟩ := yi (k + 1) hx
    exact ⟨x', hx', by rw [e, o4 (o2 hx)]; exact hx0⟩

/-- **The markings of all levels** -/
theorem marks {Θ₀ : ℂ → ℂ} (H : Lo d U Y fs is 0 Θ₀) :
    ∃ Θs : ℕ → ℂ → ℂ,
      Θs 0 = Θ₀ ∧
        (∀ k, Ho (U k) (Θs k)) ∧
          (∀ k, ∀ z ∈ U (k + 1), f d (Θs (k + 1) z) = Θs k (fs k z)) ∧
            ∀ k,
              ∃ O,
                IsOpen O ∧
                  Y (k + 1) ⊆ O ∧ O ⊆ U (k + 1) ∧ ∀ z ∈ O, Θs (k + 1) z = Θs k (is k z) :=
  by
  choose! S s1 s2 s3 using fun (k : ℕ) (Θ : ℂ → ℂ) (h : Lo d U Y fs is k Θ) =>
    lo_step T yc ys ym yi h
  let Θs : ℕ → ℂ → ℂ := fun k => Nat.rec Θ₀ (fun k Θ => S k Θ) k
  have h : ∀ k, Lo d U Y fs is k (Θs k) := fun k => by
    induction k with
    | zero => exact H
    | succ k ih => exact s1 k _ ih
  exact ⟨Θs, rfl, fun k => (h k).ho, fun k => s2 k _ (h k), fun k => s3 k _ (h k)⟩
end

/-! ## 2. The statement -/

/--
**What (AL) takes from the markings of a tower.** `d` has the levels `n'`, and `p = n' (N - 1)`,
`q p = n' N`. The nest is the one of `nestEx`; the little sets are `lvl d p i = {G = 0} ∩ f^i
(K_p)`.
-/
structure Marks (b : ℕ) (d : ℂ) (N : ℕ) (n' : ℕ → ℕ) (s s' : ℕ → ℝ) (σ v : ℕ → ℂ) (p q : ℕ)
    [NeZero p] [NeZero q] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ)
    (θ : Pt p q → ℝ) (Θs : ℕ → ℂ → ℂ) : Prop where
  lvs : Lvs b d n' s s' σ v
  two_le : 2 ≤ N
  per : p = n' (N - 1)
  top : q * p = n' N
  q2 : 2 ≤ q
  qb : q ≤ b
  nest :
    Nest d (Btt.Rb d) p q (fun i => (f d)^[i.val] '' Kn d (q * p))
      (fun j => (f d)^[(j - 1).val] (v N)) θ (Cen d N v)
  bdd : ∀ k, Bornology.IsBounded (U k)
  mrk : ∀ t, Mrk (fun i : Pt p q => (f d)^[i.val] '' Kn d (q * p)) (U t) (C t) (Θs t)
  /-- each marking is the lift of the one before -/
  step : ∀ t, ∀ z ∈ U (t + 1), f d (Θs (t + 1) z) = Θs t (fs t z)
  semi : ∀ t, ∀ z ∈ U t, (f d)^[t] (Θs t z) = Θs 0 (ft fs 0 t z)
  /-- near the flowers it is also the pullback by `is` -/
  near : ∀ t j, ∀ z ∈ C (t + 1) j, ∀ᶠ y in 𝓝 z, Θs (t + 1) y = Θs t (is t y)
  pair :
    ∀ t,
      Pair d (Btt.Rb d) (fun i : Pt p q => (f d)^[i.val] '' Kn d (q * p))
        (fun j => (f d)^[(j - 1).val] (v N)) θ (U t) (U (t + 1)) (C t) (C (t + 1)) (Θs t)
        (Θs (t + 1)) (fs t) (is t)
  tm :
    ∀ t,
      Tm d (fun i : Pt p q => (f d)^[i.val] '' Kn d (q * p)) t (U 0) (U t) (C 0) (Θs 0)
        (Θs t) (ft fs 0 t)
  little : ∀ i, Θs 0 '' L 0 i = lvl d p i.val
  fill_sub : ∀ i, Θs 0 '' L 0 i ⊆ fill d
  maps : ∀ i, MapsTo (f d) (Θs 0 '' L 0 i) (Θs 0 '' L 0 (i + 1))
  adj :
    ∀ i (j : ZMod p),
      Gr.Adj (Btt.Rb d) (fun j : ZMod p => (f d)^[(j - 1).val] (v N)) θ (Cen d N v)
          ((f d)^[i] (v (N - 1))) j →
        (f d)^[i] (v (N - 1)) ∈ Θs 0 '' L 0 j

/-- `𝐟^t` is a covering off the flowers -/
theorem cov_ft {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ}
    {fs is : ℕ → ℂ → ℂ} (T : Tower p U C fs is) (t : ℕ) :
    ∃ hm : MapsTo (ft fs 0 t) (U t \ ft fs 0 t ⁻¹' ⋃ j, C 0 j) (U 0 \ ⋃ j, C 0 j),
      IsCoveringMap hm.restrict :=
  by
  have hc : IsClosed (⋃ j, C 0 j) :=
    isClosed_iUnion_of_finite fun i => ((T.holes 0).compact i).isClosed
  have hm : MapsTo (ft fs 0 t) (U t) (U 0) := by have := T.ft_maps 0 t; rwa [zero_add] at this
  have o1 : IsOpen (U t \ ft fs 0 t ⁻¹' ⋃ j, C 0 j) :=
    by
    have := (ftH T t).continuousOn.isOpen_inter_preimage (T.opn t) hc.isOpen_compl
    rwa [preimage_compl, ← sdiff_eq] at this
  refine
    cov_of_proper o1 ((T.opn 0).sdiff hc) ((ftH T t).mono sdiff_subset)
      (fun z hz => ⟨hm hz.1, hz.2⟩) (fun z hz => ftD T hz.1 hz.2) fun M hM hMs => ?_
  have h1 := tw_proper_t T 0 t hM (hMs.trans sdiff_subset)
  rw [zero_add] at h1
  convert h1 using 1
  ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hMs h.2).2⟩, h.2⟩⟩

/-- **T14.** Every `Stage` has markings. -/
theorem stage_marks {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvs b c n t t' ρ
  y) {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ}
  {pr fs is : ℕ → ℂ → ℂ}
    (S : Stage c n J l p U C L Y pr fs is) : ∃ (d : ℂ) (N : ℕ) (n' : ℕ → ℕ) (s s' : ℕ → ℝ)
      (σ v : ℕ → ℂ) (q : ℕ) (_ : NeZero q) (θ : Pt p q → ℝ) (Θs : ℕ → ℂ → ℂ), (∀ k, n (J - 1)
      * n' k = n (J - 1 + k)) ∧ N = l - (J - 1) + 1 ∧
      Marks b d N n' s s' σ v p q U C L fs is θ Θs := by
  obtain ⟨d, n', s, s', σ, v, V, Θ₀, H', hn, hp, D⟩ := stage_down H S
  have X := stage_towerX H S
  have T := S.tower
  have hl := S.one_le
  set N := l - (J - 1) + 1 with hN
  have N2 : 2 ≤ N := by have := S.le; omega
  have hp' : p = n' (N - 1) := by rw [hp]; congr 1
  have Ch := H'.ch N (by omega)
  have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  -- the number of petals
  obtain ⟨q, hq⟩ : p ∣ n' N := by rw [hp']; exact H'.dvd (Nat.sub_le _ _)
  have hq' : q * p = n' N := by rw [hq, mul_comm]
  have q2 : 2 ≤ q := by
    have h1 : n' (N - 1) < n' N := H'.mono (by omega)
    rw [← hp', hq] at h1
    by_contra h
    have : q ≤ 1 := by omega
    nlinarith
  have qb : q ≤ b := by
    have h1 := H'.le (N - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), ← hp', hq, mul_comm] at h1
    exact Nat.le_of_mul_le_mul_right h1 p0
  have : NeZero q := ⟨by omega⟩
  obtain ⟨θ, Ne⟩ := nestEx d N n' s s' σ v Ch p q hp' hq'
  -- the base
  have CY : ∀ k i, C k i ⊆ Y k := fun k i => by rw [S.fl]; exact inter_subset_left
  have LY : ∀ i, L 0 i ⊆ Y 0 := fun i => by rw [S.li]; exact inter_subset_left
  have ym : ∀ k, MapsTo (fs k) (Y (k + 1)) (Y k) := fun k z hz => X.f_img k ▸ mem_image_of_mem _ hz
  have cI : ContinuousOn (is 0) (Y 1) := (T.i_imm 0).holo.continuousOn.mono (X.y_sub 1)
  have YQ : Y 0 ⊆ is 0 '' Y 1 := X.i_img 0
  obtain ⟨Θ, O, M0, o1, o2, o3, o4⟩ := ho_ext (T.holes 0).unif ((X.y_cpt 1).image_of_continuousOn
    cI) ((X.y_conn 1).image _ cI) D.full (((T.holes 0).nontriv 0).mono ((CY 0 0).trans YQ))
    D.opV D.sub D.subU D.cont D.inj D.opn
  have im0 : ∀ A ⊆ Y 0, Θ '' A = Θ₀ '' A := fun A hA => (o4.mono (hA.trans (YQ.trans o2))).image_eq
  have L0 : Lo d U Y fs is 0 Θ := by
    refine ⟨M0, ?_, ?_⟩
    · obtain ⟨W, w1, w2, w3, w4⟩ := D.semi
      have c1 : ContinuousOn (is 0) W := (T.i_imm 0).holo.continuousOn.mono w3
      have c2 : ContinuousOn (fs 0) W := (T.f_holo 0).continuousOn.mono w3
      refine ⟨(W ∩ is 0 ⁻¹' O) ∩ (W ∩ fs 0 ⁻¹' O), (c1.isOpen_inter_preimage w1 o1).inter
        (c2.isOpen_inter_preimage w1 o1), fun z hz => ⟨⟨w2 hz, o2 (mem_image_of_mem _ hz)⟩, w2 hz,
        o2 (YQ (ym 0 hz))⟩, fun z hz => w3 hz.1.1, fun z hz => ?_⟩
      rw [o4 hz.1.2, o4 hz.2.2, (w4 z hz.1.1).2.2]
    · obtain ⟨x, hx, -, e⟩ := D.crit
      exact ⟨x, CY _ _ hx, by rw [o4 (o2 (mem_image_of_mem _ (CY _ _ hx))), e]⟩
  obtain ⟨Θs, e0, h1, h2, h3⟩ := marks T (fun k => (X.y_conn k).isPreconnected) X.y_sub ym X.i_img
    L0
  -- the flowers
  have img : ∀ t j, Θs t '' C t j = Bsh d p (n' N) j.val := fun t => by
    induction t with
    | zero => intro j; rw [e0, im0 _ (CY 0 j)]; exact D.flower j
    | succ t ih =>
      intro j
      obtain ⟨O', -, o2', -, o4'⟩ := h3 t
      have : Θs (t + 1) '' C (t + 1) j = Θs t '' (is t '' C (t + 1) j) :=
        by rw [image_image]; exact image_congr fun z hz => o4' z (o2' (CY _ _ hz))
      rw [this, (T.i_imm t).img, ih]
  have mrk : ∀ t, Mrk (fun i : Pt p q => (f d)^[i.val] '' Kn d (q * p)) (U t) (C t) (Θs t) :=
    fun t =>
    { holes := T.holes t, cont := (h1 t).cont, inj := (h1 t).inj, opn := (h1 t).opn, sur :=
      (h1 t).sur, img := fun j => (img t j).trans (congrFun (flws_bsh hq') j) }
  have semi : ∀ t, ∀ z ∈ U t, (f d)^[t] (Θs t z) = Θs 0 (ft fs 0 t z) := fun t => by
    induction t with
    | zero => intro z _; rfl
    | succ t ih => intro z hz; rw [iterate_succ_apply, h2 t z hz, ih _ (T.f_maps t hz), ft_succ,
      zero_add]
  have near : ∀ t j, ∀ z ∈ C (t + 1) j, ∀ᶠ y in 𝓝 z, Θs (t + 1) y = Θs t (is t y) :=
    fun t j z hz => by
    obtain ⟨O', o1', o2', -, o4'⟩ := h3 t
    filter_upwards [o1'.mem_nhds (o2' (CY _ _ hz))] with y hy using o4' y hy
  have lit : ∀ i, Θs 0 '' L 0 i = lvl d p i.val :=
    fun i => by rw [e0, im0 _ (LY i)]; exact D.petal i
  have fl_ex : ∀ (t : ℕ) (j : ZMod p), ∃ i : Pt p q, fl i = j := fun t j => by
    obtain ⟨u, hu⟩ := ((T.holes t).conn j).nonempty
    obtain ⟨i, hi, -⟩ := (mrk t).petal hu
    exact ⟨i, hi⟩
  have pair : ∀ t, Pair d (Btt.Rb d) (fun i : Pt p q => (f d)^[i.val] '' Kn d (q * p))
    (fun j => (f d)^[(j - 1).val] (v N)) θ (U t) (U (t + 1)) (C t) (C (t + 1)) (Θs t) (Θs (t + 1))
    (fs t) (is t) := fun t =>
    { m := mrk t, m' := mrk (t + 1), semi := h2 t, near := near t
      word := fun γ w hγ hm g0 g1 => by
        obtain ⟨O', o1', o2', o3', o4'⟩ := h3 t
        obtain ⟨_, _, _, F⟩ := S.proj.cover (t + 1)
        have g : ∀ {z}, z ∈ ⋃ j, C (t + 1) j → z ∈ Y (t + 1) :=
          fun hz => by obtain ⟨j, hj⟩ := mem_iUnion.1 hz; exact CY _ _ hj
        refine word_same Ne.toNestP (h1 (t + 1)) (X.y_cpt _) (X.y_conn _) (X.y_full _)
          (((T.holes (t + 1)).nontriv 0).mono (CY _ 0)) o1' o2' o3' ((h1 t).cont.comp (T.i_imm
          t).holo.continuousOn (T.i_imm t).maps) o4' (fun z hz hz' => ?_) (fun j => ?_) hγ hm (g g0)
          (g g1) w
        · obtain ⟨y', hy', e⟩ := hz'
          have hyU := X.y_sub _ hy'
          have e1 := (h1 t).inj ((T.i_imm t).maps hyU) ((T.i_imm t).maps hz) e
          have e2 : pr (t + 1) z = pr (t + 1) y' := by rw [← S.proj.pi t z hz, ← S.proj.pi t y' hyU,
            e1]
          rw [← F.pre] at hy' ⊢
          exact ⟨hz, by rw [mem_preimage, e2]; exact hy'.2⟩
        · obtain ⟨i, rfl⟩ := fl_ex (t + 1) j
          have h4 := Ne.mem i
          have h5 : (f d)^[(fl i - 1).val] (v N) ∈ Θs (t + 1) '' C (t + 1) (fl i) :=
            by rw [(mrk (t + 1)).img]; exact mem_iUnion₂.2 ⟨i, rfl, h4⟩
          exact image_mono (CY _ _) h5 }
  obtain ⟨g, Dy⟩ := Ne.dyn
  refine ⟨d, N, n', s, s', σ, v, q, ‹_›, θ, Θs, hn, rfl,
    { lvs := H', two_le := N2, per := hp', top := hq', q2 := q2, qb := qb, nest := Ne, bdd := X.bdd,
      mrk := mrk, step := h2, semi := semi, near := near, pair := pair
      tm := fun t => { m := mrk 0, opn' := T.opn t, cont := (h1 t).cont, inj := (h1 t).inj, opn :=
            (h1 t).opn, holo := ftH T t, semi := semi t, cov := cov_ft T t }
      little := lit, fill_sub := fun i => by rw [lit]; exact lvl_fill _ _, maps := fun i => ?_,
        adj := fun i j hj => ?_ }⟩
  · rw [lit, lit]
    subst hp'
    exact lvl_maps Ch N2 (fun z hz => Dy.mem_iter hz 1) i
  · rw [lit]
    refine adj_lvl Ch N2 hp' hq' Ne (fun i => ?_) hj
    rw [← lit, ← img 0 i]; exact image_mono (S.little.sub 0 i)

end MLC.Pn
