/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnJ
public import LeanPool.MandelbrotLocalConnectivity.NcT

/-!
# The squeeze: `Sqz` from the stars

`notes-review/AL-blueprint-C.md`, S1-S5.

* `strip_uniq`: a curve through the strip of an arc is determined by its image. `at_uniq`: a piece
  has only one star point.
* `Twr`: a tower with its markings, covers, canonical rectangles; `Gd`: the good leaves and their
  lifts (`exists_gl`, from `Pn.star_metrics`).
* `atZero` (S1): a rectangle with a good leaf joins two flowers and has a star. `arcUniq` (S1):
  the arcs of a star are determined by their ends.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn

/-! ## 1. Curves through a strip -/
section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/--
two curves of the strip from the lower side to the interval `J` of the arc, with the same image,
are equal
-/
theorem strip_uniq (Sy : CanonProof.Sys Y F P h) (e : CanonProof.Arc P h) {g g' : ℝ → ℂ}
    (c : ContinuousOn g (Ioo 0 1)) (c' : ContinuousOn g' (Ioo 0 1))
    (m : MapsTo g (Ioo 0 1) (S (h e.e))) (m' : MapsTo g' (Ioo 0 1) (S (h e.e)))
    (l : Tendsto (fun v => (g v).im) (𝓝[>] 0) (𝓝 0))
    (l' : Tendsto (fun v => (g' v).im) (𝓝[>] 0) (𝓝 0))
    (u : Tendsto (fun v => (e.T (g v)).im) (𝓝[<] 1) (𝓝 0))
    (u' : Tendsto (fun v => (e.T (g' v)).im) (𝓝[<] 1) (𝓝 0))
    (he : ∀ v ∈ Ioo (0 : ℝ) 1, P e.e (g v) = P e.e (g' v)) : EqOn g g' (Ioo 0 1) :=
  by
  have A := Sy.af e.e
  have hf := (Sy.af e.f).h_pos
  obtain ⟨ε, e1, e2⟩ := A.inj
  obtain ⟨v, v1, v2, v3⟩ :=
    ((l.eventually_lt_const e1).and
        ((l'.eventually_lt_const e1).and
          (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 from
            Ioo_mem_nhdsGT one_pos))).exists
  obtain ⟨n, hn⟩ := e2 _ (m v3) _ (m' v3) v1 v2 (he v v3)
  have per : ∀ z ∈ S (h e.e), P e.e (z + n) = P e.e z := (lift_shift A n).c
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, g' t = g t + n :=
    MLC.ArmLoop.lift_eq (q := P e.e) isPreconnected_Ioo c' (c.add continuousOn_const)
      (fun t ht =>
        by
        have h2 :=
          (A.diff.analyticAt
                ((isOpen_S _).mem_nhds (m' ht))).hasStrictDerivAt.hasStrictFDerivAt_equiv
            (A.deriv_ne _ (m' ht))
        exact
          ⟨_, (h2.toOpenPartialHomeomorph _).open_source,
            h2.mem_toOpenPartialHomeomorph_source, (h2.toOpenPartialHomeomorph _).injOn⟩)
      (fun t ht => by rw [per _ (m ht), he t ht]) v3 hn
  obtain ⟨t, t1, t2, t3⟩ :=
    ((u.eventually_lt_const (half_pos hf)).and
        ((u'.eventually_lt_const (half_pos hf)).and
          (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 from
            Ioo_mem_nhdsLT one_pos))).exists
  have k1 : (g t).re ∈ Jv (h e.e) (h e.f) e.T := ⟨g t, m t3, ⟨(e.L.m (m t3)).1, t1⟩, rfl⟩
  have k2 : (g t).re + n ∈ Jv (h e.e) (h e.f) e.T :=
    ⟨g' t, m' t3, ⟨(e.L.m (m' t3)).1, t2⟩, by rw [h1 t t3]; simp⟩
  have h0 := Sy.trans_disj e.L e.N k1 k2
  exact fun t ht => by rw [h1 t ht, h0]; simp
end

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z U U' : Set ℂ} {C : ZMod p → Set ℂ} {Θ Θ' F : ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ}

/-- **A piece has only one star point.** -/
theorem at_uniq (N : Nest c r p q K a θ Z) (T : Tm c K t U U' C Θ Θ' F)
    (hF : ∀ z ∈ U', F z ∈ U \ ⋃ i, C i → deriv F z ≠ 0)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {γ : ℝ → ℂ} {s u : ℝ}
    {e e' : CanonProof.Arc P h} (hef : e.e ≠ e.f) {y y' : ℂ} (hy : Θ (F y) ∈ Z)
    (hy' : Θ (F y') ∈ Z) (H : AtStar r Z U' Θ F γ s u e y)
    (H' : AtStar r Z U' Θ F γ s u e' y') : y = y' :=
  by
  obtain ⟨h₀, P₀, Sy⟩ := Fl.exists_sys T.m.holes hA
  have jn :
    ∀ {e : CanonProof.Arc P h} {y},
      AtStar r Z U' Θ F γ s u e y → e.Joins fun v => F (γ (s + v * (u - s))) :=
    fun {e y} ⟨g, κ, χ, g1, g2, g3, g4, _, L, x1, _⟩ =>
    ⟨g, g1, fun v hv => ⟨g2 hv, by rw [← L.2.2 _ (g2 hv), x1 v hv]⟩, g3, g4⟩
  obtain ⟨g', κ', χ', g1', g2', g3', g4', X', L', x1', x2'⟩ :=
    H'.eqv hA (eqv_of_joins T.m.holes hA (jn H') (jn H))
  obtain ⟨g, κ, χ, g1, g2, g3, g4, X, L, x1, x2⟩ := H
  have h1 : EqOn g g' (Ioo 0 1) :=
    strip_uniq Sy (CanonProof.up P₀ h₀ e) g1 g1' g2 g2' g3 g3' g4 g4' fun v hv =>
      by
      change P e.e (g v) = P e.e (g' v)
      rw [← L.2.2 _ (g2 hv), ← L'.2.2 _ (g2' hv), x1 v hv, x1' v hv]
  have h2 : EqOn χ χ' (S (h e.e)) :=
    liftUnique T.opn' T.holo hF (hA e.e).cover.1 L L' (g2 half_mem)
      (by rw [x1 _ half_mem, h1 half_mem, x1' _ half_mem])
  have h3 := mid_uniq N T.m hA hef hy hy' X X'
  rw [← h3] at X'
  rw [← x2, ← x2', ← starMid N T.m hA hy X X' hef, h2 (X.maps half_mem)]
end

/-! ## 2. The tower and its good leaves -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
  (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z : Set ℂ) (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ)
  (fs is : ℕ → ℂ → ℂ) (Θs : ℕ → ℂ → ℂ) {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

/--
**The tower with its markings and its canonical rectangles.** `A a` is the arc of the rectangle `a`.
-/
structure Twr (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53) (E : D.Quads h P)
    (A : Fin D.m → CanonProof.Arc P h) : Prop where
  q2 : 2 ≤ q
  nest : Nest c r p q K a θ Z
  tower : Tower p U C fs is
  bdd : ∀ k, Bornology.IsBounded (U k)
  pair : Pair c r K a θ (U 0) (U 1) (C 0) (C 1) (Θs 0) (Θs 1) (fs 0) (is 0)
  mrk : ∀ t, Mrk K (U t) (C t) (Θs t)
  tm : ∀ t, Tm c K t (U 0) (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)
  cov : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)
  one : ∀ i, h i ≤ 1
  listed : Listed E
  complete : Complete E
  pos : ∀ a, 0 < D.XH a
  is : ∀ a, Is E (A a) (a, true)
  rect : ∀ a, Rect (A a) (D.XH a) (E.Φ (a, true))

variable {c r K a θ Z U C fs is Θs}
variable {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
  {A : Fin D.m → CanonProof.Arc P h}

lemma Twr.hp (W : Twr c r K a θ Z U C fs is Θs D E A) (i : ZMod p) : 0 < h i := (W.cov i).pos

variable (r Z U C fs is Θs A) in
/-- the pieces of the leaf with the lift `l`, at the time `t`, `t + s = N` -/
def AtT (hp : ∀ i, 0 < h i) (t s : ℕ) (l : ℝ → ℂ) (w : ℝ × ℝ) (y : ℂ) (b : Fin D.m) :
    Prop :=
  At r Z (U t) (C 0) (Θs 0) (ft fs 0 t) A hp (fun v => ft is t s (l v)) w y b

/-- **The good leaves**, with one lift `l ℓ` by `ι^N` for each -/
structure Gd (W : Twr c r K a θ Z U C fs is Θs D E A) (N : ℕ) (G : Set (Fin D.m × ℝ))
    (l : Fin D.m × ℝ → ℝ → ℂ) : Prop where
  sub : G ⊆ Lv D.XH
  crv : ∀ ℓ ∈ G, ∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 N (l ℓ y) = Surf.lp D.qh (ℓ, y)
  leaf :
    ∀ t s,
      t + s = N →
        Lq p q ≤ s →
          ∀ ℓ ∈ G,
            Leaf c r K a θ t (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)
              (fun v => ft is t s (l ℓ v)) (A ℓ.1).e (A ℓ.1).f
  rel :
    ∀ t s,
      t + s = N →
        ∀ ℓ ∈ G,
          ∀ (w : ℝ × ℝ) (y : ℂ),
            PcF (ft fs 0 t) (C 0) (fun v => ft is t s (l ℓ v)) w.1 w.2 →
              Θs 0 (ft fs 0 t y) ∈ Z →
                ∀ e : CanonProof.Arc P h,
                  e.e ≠ e.f →
                    AtStar r Z (U t) (Θs 0) (ft fs 0 t) (fun v => ft is t s (l ℓ v)) w.1 w.2
                        e y →
                      ∃ b, AtT r Z U C fs is Θs A W.hp t s (l ℓ) w y b
  met :
    ∀ t s,
      t + s = N →
        Met r Z (U t) (C 0) (Θs 0) (ft fs 0 t) A W.hp D.XH G (fun ℓ v => ft is t s (l ℓ v))
          0

variable (W : Twr c r K a θ Z U C fs is Θs D E A)

/-- **The good leaves have full mass**, up to a constant (package B7) -/
theorem exists_gl (N : ℕ) :
    ∃ G l,
      Gd W N G l ∧
        lm D.XH (Lv D.XH \ G) ≤
          lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬Ct.Full is N D ℓ} + massS p q N :=
  by
  obtain ⟨G, g1, g2, l, g3, g4⟩ :=
    star_metrics W.q2 W.nest W.tower W.bdd W.pair W.mrk (fun t => (W.tm t).semi) W.cov W.one
      W.hp W.listed W.complete W.pos W.is N
  have rel :
    ∀ t s,
      t + s = N →
        ∀ ℓ ∈ G,
          ∀ (w : ℝ × ℝ) (y : ℂ),
            PcF (ft fs 0 t) (C 0) (fun v => ft is t s (l ℓ v)) w.1 w.2 →
              Θs 0 (ft fs 0 t y) ∈ Z →
                ∀ e : CanonProof.Arc P h,
                  e.e ≠ e.f →
                    AtStar r Z (U t) (Θs 0) (ft fs 0 t) (fun v => ft is t s (l ℓ v)) w.1 w.2
                        e y →
                      ∃ b, AtT r Z U C fs is Θs A W.hp t s (l ℓ) w y b :=
    fun t s hN ℓ hℓ w y hw hy e he X =>
    by
    obtain ⟨b, hb⟩ := (g4 t s hN).1 ℓ hℓ w.1 w.2 e y hw he X
    exact ⟨b, hw, hy, e, he, X, hb⟩
  refine
    ⟨G, l,
      ⟨g1, fun ℓ hℓ => (g3 ℓ hℓ).1, fun t s hN hs ℓ hℓ => ?_, rel, fun t s hN =>
        ⟨∅, by simp, fun ℓ hℓ _ => rel t s hN ℓ hℓ, fun S hS w => ?_⟩⟩,
      g2⟩
  · have h1 := (g3 ℓ hℓ).2.2.2 t s hN hs
    rwa [show D.hs ℓ.1 = (A ℓ.1).e from (W.is ℓ.1).1,
      show D.ht ℓ.1 = (A ℓ.1).f from (W.is ℓ.1).2.1] at h1
  · obtain ⟨L, k1, k2, k3⟩ := (g4 t s hN).2 S w fun k hk => (hS k hk).2
    refine ⟨L, k1, k2, fun ℓ hℓ _ J k hJ => k3 ℓ hℓ J k fun j hj => ?_⟩
    obtain ⟨j1, j2, -, e, j3, j4, j5⟩ := hJ j hj
    exact ⟨j1, j2, e, j3, j5, j4⟩

variable {W}

/-- a piece of a leaf has only one star point -/
lemma AtT.uniq {t s : ℕ} {l : ℝ → ℂ} {w : ℝ × ℝ} {y y' : ℂ} {b b' : Fin D.m}
    (h1 : AtT r Z U C fs is Θs A W.hp t s l w y b)
    (h2 : AtT r Z U C fs is Θs A W.hp t s l w y' b') : y = y' :=
  by
  obtain ⟨-, k1, e, k2, k3, -⟩ := h1
  obtain ⟨-, k1', e', -, k3', -⟩ := h2
  exact at_uniq W.nest (W.tm t) (fun z hz h => ftD W.tower hz h.2) W.cov k2 k1 k1' k3 k3'

include W in
/-- **(S1)**: the ends of an arc of the star `z` determine it, up to the orientation -/
theorem arcUniq {z : ℂ} (hz : z ∈ Z) {b b' : Fin D.m} {κ κ' : ℝ → ℂ}
    (X : StarPath r Z (Θs 0) (A b) z κ) (X' : StarPath r Z (Θs 0) (A b') z κ')
    (he :
      ((A b).e = (A b').e ∧ (A b).f = (A b').f) ∨
        ((A b).e = (A b').f ∧ (A b).f = (A b').e)) :
    b = b' :=
  by
  refine rel_inj (W.mrk 0).holes W.cov W.listed W.complete W.pos W.hp W.is ?_
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (starEqv W.nest (W.mrk 0) W.cov hz X X' h1 h2)
  · exact .inr (starEqv W.nest (W.mrk 0) W.cov hz X (X'.rev W.hp) h1 h2)

variable {N : ℕ} {G : Set (Fin D.m × ℝ)} {l : Fin D.m × ℝ → ℝ → ℂ} (H : Gd W N G l)
include H

/-- **(S1)** a rectangle with a good leaf joins two flowers, and it has a star -/
theorem atZero (hN : Lq p q ≤ N) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ G) :
    (A ℓ.1).e ≠ (A ℓ.1).f ∧ ∃ z ∈ Z, ∃ κ, StarPath r Z (Θs 0) (A ℓ.1) z κ :=
  by
  have L := H.leaf 0 N (zero_add N) hN ℓ hℓ
  have hx : ℓ.2 ∈ Ioo 0 (D.XH ℓ.1) := H.sub hℓ
  set γ : ℝ → ℂ := fun v => ft is 0 N (l ℓ v) with hγ
  have R := W.rect ℓ.1
  have hS : D.hs ℓ.1 = (A ℓ.1).e :=
    (W.is ℓ.1).1
      -- the curve in the strip
  have hJ : (A ℓ.1).Joins γ :=
    by
    have m1 : ∀ y ∈ Ioo (0 : ℝ) 1, (ℓ.2 + y * I : ℂ) ∈ Qd (D.XH ℓ.1) := fun y hy =>
      ⟨by simp; constructor <;> linarith [hx.1, hx.2], by simpa using hy⟩
    refine
      ⟨fun y => E.Φ (ℓ.1, true) (ℓ.2 + y * I), R.hol.continuousOn.comp (by fun_prop) m1,
        fun y hy => ⟨R.bij.mapsTo (m1 y hy), ?_⟩,
        R.bot ℓ.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        R.top ℓ.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    rw [hγ]; dsimp only
    rw [H.crv ℓ hℓ y hy, Surf.lp, ← hS]
    exact
      E.base ℓ.1 _
        ⟨by simpa using hx, by simpa using hy⟩
          -- its class
  have hY : ∀ v ∈ Ioo (0 : ℝ) 1, γ v ∈ U 0 \ ⋃ i, C 0 i := fun v hv =>
    by
    rw [hγ]; dsimp only; rw [H.crv ℓ hℓ v hv]
    exact D.rh.maps _ (bx_pt (H.sub hℓ) hv)
  obtain ⟨k, k', -, -, cr⟩ := L.crv
  have hc : MapsTo γ (Icc 0 1) (U 0) := L.maps
  have hin :
    ∀ {v : ℝ} {k : Pt p q}, v ∈ Icc (0 : ℝ) 1 → Θs 0 (γ v) ∈ K k → ∃ i, γ v ∈ C 0 i :=
    fun {v k} hv hk =>
    by
    have : Θs 0 (γ v) ∈ Θs 0 '' C 0 (fl k) := by rw [(W.mrk 0).img]; exact mem_iUnion₂.2 ⟨k, rfl,
        hk⟩
    obtain ⟨x, hx, e⟩ := this
    exact ⟨_, (W.mrk 0).inj ((W.mrk 0).holes.sub _ hx) (hc hv) e ▸ hx⟩
  obtain ⟨τ, t1, t2⟩ :=
    L.piece 0 1
      ⟨le_rfl, one_pos, le_rfl, hin ⟨le_rfl, zero_le_one⟩ cr.start,
        hin ⟨zero_le_one, le_rfl⟩ cr.stop, fun v hv i hi =>
        (hY v hv).2 (mem_iUnion.2 ⟨i, hi⟩)⟩
  have t3 : InC r K a θ (fun v => Θs 0 (γ v)) τ :=
    by
    have :
      (fun v : ℝ => Θs 0 (ft fs 0 0 (ft is 0 N (l ℓ (0 + v * (1 - 0)))))) = fun v =>
        Θs 0 (γ v) :=
      by funext v; simp [hγ]
    rwa [this] at t1
  have hne := okay_ne (W.mrk 0) W.cov W.nest hJ hc t3 t2
  obtain ⟨z, ⟨z1, z2⟩, -⟩ := starStrip W.nest (W.mrk 0) W.cov hJ hc t3 t2 hne
  exact ⟨hne, z, z1, z2⟩
end
end MLC.Nc
