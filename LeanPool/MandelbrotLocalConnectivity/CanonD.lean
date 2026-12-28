/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonC
public import LeanPool.MandelbrotLocalConnectivity.CanonB

/-!
# Canonical weighted arc diagrams, part D: the canonical rectangles

`notes-canonical-diagram.md`, Lemma 2, Corollary 3, (4.1), and the area inequality behind `inc`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

/--
`Φ : (0, W) × (0, 1) → S h` is the uniformization, with inverse `Ψ`, of the quadrilateral `S h`
with the horizontal sides `ℝ` and `(a, b) + i h`.
-/
structure QU (h a b W : ℝ) (Φ Ψ : ℂ → ℂ) : Prop where
  pos : 0 < W
  d : DifferentiableOn ℂ Φ (Bx W)
  d' : DifferentiableOn ℂ Ψ (S h)
  m : MapsTo Φ (Bx W) (S h)
  m' : MapsTo Ψ (S h) (Bx W)
  l : ∀ w ∈ Bx W, Ψ (Φ w) = w
  r : ∀ z ∈ S h, Φ (Ψ z) = z
  start : ∀ x ∈ Ioo 0 W, ∃ u : ℝ, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) (𝓝 (u : ℂ))
  fin :
    ∀ x ∈ Ioo 0 W,
      ∃ u ∈ Ioo a b, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) (𝓝 ((u : ℂ) + h * I))
  bot : ∀ u : ℝ, Tendsto (fun z => (Ψ z).im) (𝓝[S h] (u : ℂ)) (𝓝 0)
  top : ∀ u ∈ Ioo a b, Tendsto (fun z => (Ψ z).im) (𝓝[S h] ((u : ℂ) + h * I)) (𝓝 1)
  left : ∀ u < a, Tendsto (fun z => (Ψ z).re) (𝓝[S h] ((u : ℂ) + h * I)) (𝓝 0)
  right : ∀ u > b, Tendsto (fun z => (Ψ z).re) (𝓝[S h] ((u : ℂ) + h * I)) (𝓝 W)

/--
PROVED (`QuadMap.quadMap`): **the conformal map of a quadrilateral, with its boundary behavior**
(Riemann mapping theorem and Carathéodory's theorem [Ahlfors, Conformal invariants, 4-1;
Pommerenke,
Boundary behaviour of conformal maps, 2.1]; explicitly an elliptic integral after `z ↦ exp (π z /
h)`). For the strip `S h`, and a bounded interval `(a, b)` on its upper boundary line, there is a
conformal map onto a rectangle `(0, W) × (0, 1)` that takes the lower boundary line to the lower
side, `(a, b) + i h` to the upper side, and the two remaining rays of the upper line to the left
and the right side. No dynamics, no arc diagram. -/
def QuadMap : Prop :=
  ∀ h a b : ℝ, 0 < h → a < b → ∃ W Φ Ψ, QU h a b W Φ Ψ

/-- the canonical quadrilateral of an arc -/
structure Rec {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} (a : Arc P h) where
  /-- The lower endpoint of the ideal interval in the first strip. -/
  lo : ℝ
  /-- The upper endpoint of the ideal interval in the first strip. -/
  hi : ℝ
  /-- The width of the canonical quadrilateral. -/
  W : ℝ
  /-- The map from the canonical rectangle to the first strip. -/
  Φ : ℂ → ℂ
  /-- The inverse map from strip coordinates to the canonical rectangle. -/
  Ψ : ℂ → ℂ
  lt : lo < hi
  J_eq : a.J = Ioo lo hi
  q : QU (h a.e) lo hi W Φ Ψ

lemma pt_ev {A x : ℝ} (hx : x ∈ Ioo 0 A) :
    (∀ᶠ y : ℝ in 𝓝[>] 0, (x + y * I : ℂ) ∈ Bx A) ∧
      ∀ᶠ y : ℝ in 𝓝[<] 1, (x + y * I : ℂ) ∈ Bx A :=
  ⟨by filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using bx_pt hx hy, by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using bx_pt hx hy⟩

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} (H : Sys Y F P h)
include H

lemma exists_rec (hQ : QuadMap) (a : Arc P h) : Nonempty (Rec a) := by
  obtain ⟨lo, hi, h1, h2⟩ := H.Jv_Ioo a.L a.N
  obtain ⟨W, Φ, Ψ, q⟩ := hQ (h a.e) lo hi (H.pos _) h1
  exact ⟨⟨lo, hi, W, Φ, Ψ, h1, h2, q⟩⟩

/-- the two pairs of ideal intervals coincide -/
def Same (a₁ a₂ : Arc P h) (Θ : ℂ → ℂ) : Prop :=
  a₁.e = a₂.e ∧
    a₁.f = a₂.f ∧ ∃ n m : ℤ, ∀ z ∈ S (h a₁.e), Θ z = z + n ∧ a₂.T (Θ z) = a₁.T z + m
/-- the two pairs of ideal intervals coincide with the order reversed -/
def Opp (a₁ a₂ : Arc P h) (Θ : ℂ → ℂ) : Prop :=
  a₁.e = a₂.f ∧
    a₁.f = a₂.e ∧ ∃ n m : ℤ, ∀ z ∈ S (h a₁.e), Θ z = a₁.T z + n ∧ a₂.T (Θ z) = z + m

omit H in
lemma Same.symm {a₁ a₂ : Arc P h} {Θ Θ' : ℂ → ℂ}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ') (s : Same a₁ a₂ Θ) :
    Same a₂ a₁ Θ' := by
  obtain ⟨h1, h2, n, m, h3⟩ := s
  refine ⟨h1.symm, h2.symm, -n, -m, fun w hw => ?_⟩
  obtain ⟨h4, h5⟩ := h3 _ (L.m' hw)
  rw [L.r w hw] at h4 h5
  exact ⟨by push_cast; linear_combination -h4, by push_cast; linear_combination -h5⟩

omit H in
lemma Opp.symm {a₁ a₂ : Arc P h} {Θ Θ' : ℂ → ℂ}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ') (s : Opp a₁ a₂ Θ) : Opp a₂ a₁ Θ' :=
  by
  obtain ⟨h1, h2, n, m, h3⟩ := s
  refine ⟨h2.symm, h1.symm, -m, -n, fun w hw => ?_⟩
  obtain ⟨h4, h5⟩ := h3 _ (L.m' hw)
  rw [L.r w hw] at h4 h5
  exact ⟨by push_cast; linear_combination -h5, by push_cast; linear_combination -h4⟩

lemma near_of {a₁ a₂ : Arc P h} (R₁ : Rec a₁) (R₂ : Rec a₂) {Θ Θ' V V' : ℂ → ℂ} {g : ι}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ')
    (M : Lift (P a₁.e) (P g) (h a₁.e) (h g) V V') (N : Nt (h a₁.e) (h g) V)
    (hd : ∀ x ∈ a₁.J, x ∉ Jv (h a₁.e) (h g) V)
    (hl :
      ∀ s ∈ Ioo 0 R₂.W,
        ∃ l : Filter ℝ,
          l.NeBot ∧
            (∀ᶠ y in l, y ∈ Ioo (0 : ℝ) 1) ∧
              ∃ r : ℝ, Tendsto (fun y : ℝ => V (Θ' (R₂.Φ (s + y * I)))) l (𝓝 (r : ℂ))) :
    ∃ σ, Near R₂.W R₁.W (fun z => R₁.Ψ (Θ' (R₂.Φ z))) σ :=
  by
  obtain ⟨a, b, c, d, C⟩ := H.cf M N
  obtain ⟨lo, hi, h1, h2⟩ := H.Jv_Ioo M N
  have h3 : hi ≤ R₁.lo ∨ R₁.hi ≤ lo := by
    by_contra! hc
    have h4 := R₁.lt
    obtain ⟨x, h5, h6⟩ :=
      exists_between
        (show max lo R₁.lo < min hi R₁.hi from max_lt (lt_min h1 hc.2) (lt_min hc.1 h4))
    rw [max_lt_iff] at h5; rw [lt_min_iff] at h6
    exact
      hd x (by rw [R₁.J_eq]; exact ⟨h5.2, h6.2⟩)
        (by rw [h2]; exact ⟨h5.1, h6.1⟩)
          -- the limits of the leaves
  have key :
    ∀ s ∈ Ioo 0 R₂.W,
      ∃ l : Filter ℝ,
        l.NeBot ∧
          (∀ᶠ y in l, y ∈ Ioo (0 : ℝ) 1) ∧
            ∃ v ∈ Ioo lo hi,
              Tendsto (fun y : ℝ => Θ' (R₂.Φ (s + y * I))) l
                (𝓝[S (h a₁.e)] ((v : ℂ) + h a₁.e * I)) :=
    fun s hs => by
    obtain ⟨l, l1, l2, r, l3⟩ := hl s hs
    obtain ⟨v, hv, h4⟩ := C.lim_low M r
    refine ⟨l, l1, l2, v, by rwa [h2] at hv, ?_⟩
    have h5 : ∀ᶠ y : ℝ in l, Θ' (R₂.Φ (s + y * I)) ∈ S (h a₁.e) :=
      l2.mono fun y hy => L.m' (R₂.q.m (bx_pt hs hy))
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h5⟩
    refine (h4.comp (tendsto_nhdsWithin_iff.2 ⟨l3, h5.mono fun y hy => M.m hy⟩)).congr' ?_
    filter_upwards [h5] with y hy using M.l _ hy
  rcases h3 with h3 | h3
  · refine ⟨true, fun s hs t ht => ?_⟩
    obtain ⟨l, l1, l2, v, hv, h4⟩ := key s hs
    have h5 := (R₁.q.left v (hv.2.trans_le h3)).comp h4
    obtain ⟨y, hy, h6⟩ := (l2.and (h5.eventually_lt_const ht)).exists
    exact ⟨y, hy, by simpa using h6⟩
  · refine ⟨false, fun s hs t ht => ?_⟩
    obtain ⟨l, l1, l2, v, hv, h4⟩ := key s hs
    have h5 := (R₁.q.right v (h3.trans_lt hv.1)).comp h4
    obtain ⟨y, hy, h6⟩ :=
      (l2.and (h5.eventually_const_lt (show R₁.W - t < R₁.W by linarith))).exists
    refine ⟨y, hy, ?_⟩
    simp only [comp_apply] at h6
    simp; linarith

/--
One of the sides of the second quadrilateral lies in a gap of the first one, or the quadrilaterals
coincide.
-/
theorem near_or {a₁ a₂ : Arc P h} (R₁ : Rec a₁) (R₂ : Rec a₂) {Θ Θ' : ℂ → ℂ}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ') :
    (∃ σ, Near R₂.W R₁.W (fun z => R₁.Ψ (Θ' (R₂.Φ z))) σ) ∨ Same a₁ a₂ Θ ∨ Opp a₁ a₂ Θ := by
  -- the far side of the second quadrilateral
  have hV := L.trans a₂.L
  have far :
    Nt (h a₁.e) (h a₂.f) (fun z => a₂.T (Θ z)) →
      (∀ x ∈ a₁.J, x ∉ Jv (h a₁.e) (h a₂.f) (fun z => a₂.T (Θ z))) →
        ∃ σ, Near R₂.W R₁.W (fun z => R₁.Ψ (Θ' (R₂.Φ z))) σ :=
    fun N hd =>
    by
    refine
      near_of H R₁ R₂ L hV N hd fun s hs =>
        ⟨𝓝[<] 1, inferInstance, Ioo_mem_nhdsLT one_pos, ?_⟩
    obtain ⟨u, hu, h1⟩ := R₂.q.fin s hs
    obtain ⟨a, b, c, d, C⟩ := H.cf a₂.L a₂.N
    obtain ⟨r, h2⟩ :=
      C.lim_up a₂.L.m (x := u) (by have := R₂.J_eq; rw [Arc.J] at this; rw [this]; exact hu)
    have h3 : ∀ᶠ y : ℝ in 𝓝[<] 1, R₂.Φ (s + y * I) ∈ S (h a₂.e) :=
      (pt_ev hs).2.mono fun y hy => R₂.q.m hy
    refine ⟨r, (h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, h3⟩)).congr' ?_⟩
    filter_upwards [h3] with y hy
    rw [comp_apply, L.r _ hy]
  rcases H.dich L with N | ⟨h1, n, hn⟩
  · by_cases hm : ∃ x ∈ a₁.J, x ∈ Jv (h a₁.e) (h a₂.e) Θ
    · obtain ⟨x, h1, h2⟩ := hm
      obtain ⟨h3, n, hn⟩ := H.same a₁.L a₁.N L N h1 h2
      rcases H.dich hV with N2 | ⟨h4, m, hm⟩
      · refine .inl (far N2 fun y h4 h5 => ?_)
        obtain ⟨-, m, hm⟩ := H.same a₁.L a₁.N hV N2 h4 h5
        have hh := H.pos a₂.e
        have hw : pt (h a₂.e) 0 (π / 4) ∈ S (h a₂.e / 2) :=
          (th_half hh).2 (by rw [th_pt hh]; constructor <;> linarith [Real.pi_pos])
        have k1 := hm _ (L.m' (half_sub hh hw))
        have k2 := hn _ (L.m' (half_sub hh hw))
        simp only [L.r _ (half_sub hh hw)] at k1 k2
        refine a₂.N _ hw ?_
        have k3 : (a₂.T (pt (h a₂.e) 0 (π / 4))).im = (pt (h a₂.e) 0 (π / 4)).im :=
          by
          rw [k1]; conv_rhs => rw [k2]
          simp
        rw [S, mem_ofPred_eq] at hw ⊢
              -- the ends `e₂` and `f₂` coincide
        have k4 : a₂.e = a₂.f :=
          by
          have := H.same a₁.L a₁.N hV N2 h4 h5
          rw [← h3, this.1]
        rw [k3, ← k4]; exact hw
      · exact .inr (.inr ⟨h4, h3, n, m, fun z hz => ⟨hn z hz, hm z hz⟩⟩)
    · push Not at hm
      refine
        .inl
          (near_of H R₁ R₂ L L N hm fun s hs =>
            ⟨𝓝[>] 0, inferInstance, Ioo_mem_nhdsGT one_pos, ?_⟩)
      obtain ⟨u, h1⟩ := R₂.q.start s hs
      refine ⟨u, h1.congr' ?_⟩
      filter_upwards [(pt_ev hs).1] with y hy
      rw [L.r _ (R₂.q.m hy)]
  · have N2 : Nt (h a₁.e) (h a₂.f) (fun z => a₂.T (Θ z)) := fun z hz =>
      by
      change a₂.T (Θ z) ∉ _
      rw [hn z (half_sub (H.pos _) hz)]
      refine a₂.N _ ?_
      rw [← h1]; exact add_mem hz n
    by_cases hm : ∃ x ∈ a₁.J, x ∈ Jv (h a₁.e) (h a₂.f) (fun z => a₂.T (Θ z))
    · obtain ⟨x, h3, h4⟩ := hm
      obtain ⟨h5, m, hm⟩ := H.same a₁.L a₁.N hV N2 h3 h4
      exact .inr (.inl ⟨h1, h5, n, m, fun z hz => ⟨hn z hz, hm z hz⟩⟩)
    · push Not at hm; exact .inl (far N2 hm)

/--
**Lemma 2.** If the middle parts of the rectangles meet, then the pairs of intervals coincide.
-/
theorem meet {a₁ a₂ : Arc P h} (R₁ : Rec a₁) (R₂ : Rec a₂) {w₁ w₂ : ℂ} (h1 : w₁ ∈ Bx R₁.W)
    (h2 : w₂ ∈ Bx R₂.W) (k1 : w₁.re ∈ Ioo 1 (R₁.W - 1)) (k2 : w₂.re ∈ Ioo 1 (R₂.W - 1))
    (he : P a₁.e (R₁.Φ w₁) = P a₂.e (R₂.Φ w₂)) :
    ∃ Θ Θ',
      Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ' ∧
        Θ (R₁.Φ w₁) = R₂.Φ w₂ ∧ (Same a₁ a₂ Θ ∨ Opp a₁ a₂ Θ) :=
  by
  obtain ⟨Θ, Θ', L, h3⟩ := (H.af a₁.e).exists_lift (H.af a₂.e) (R₁.q.m h1) (R₂.q.m h2) he
  refine ⟨Θ, Θ', L, h3, ?_⟩
  rcases near_or H R₁ R₂ L with ⟨σ, hσ⟩ | h4
  swap; · exact h4
  rcases near_or H R₂ R₁ L.symm with ⟨τ, hτ⟩ | h4 | h4
  swap; · exact .inl (Same.symm L.symm h4)
  swap; · exact .inr (Opp.symm L.symm h4)
  exfalso
  have B : BI R₂.W R₁.W (fun z => R₁.Ψ (Θ' (R₂.Φ z))) (fun z => R₂.Ψ (Θ (R₁.Φ z))) :=
    ⟨R₁.q.d'.comp (L.d'.comp R₂.q.d R₂.q.m) (L.m'.comp R₂.q.m), fun z hz =>
      R₁.q.m' (L.m' (R₂.q.m hz)), R₂.q.d'.comp (L.d.comp R₁.q.d R₁.q.m) (L.m.comp R₁.q.m),
      fun z hz => R₂.q.m' (L.m (R₁.q.m hz)), fun z hz => by
      rw [R₁.q.r _ (L.m' (R₂.q.m hz)), L.r _ (R₂.q.m hz), R₂.q.l z hz], fun z hz => by
      rw [R₂.q.r _ (L.m (R₁.q.m hz)), L.l _ (R₁.q.m hz), R₁.q.l z hz]⟩
  refine B.cross' hσ hτ h2 k2 ?_
  rw [← h3, L.l _ (R₁.q.m h1), R₁.q.l _ h1]; exact k1

theorem meet_rel {a₁ a₂ : Arc P h} (R₁ : Rec a₁) (R₂ : Rec a₂) {w₁ w₂ : ℂ}
    (h1 : w₁ ∈ Bx R₁.W) (h2 : w₂ ∈ Bx R₂.W) (k1 : w₁.re ∈ Ioo 1 (R₁.W - 1))
    (k2 : w₂.re ∈ Ioo 1 (R₂.W - 1)) (he : P a₁.e (R₁.Φ w₁) = P a₂.e (R₂.Φ w₂)) :
    a₁.Rel H.pos a₂ :=
  by
  obtain ⟨Θ, Θ', L, -, ⟨h3, h4, n, m, h5⟩ | ⟨h3, h4, n, m, h5⟩⟩ :=
    meet H R₁ R₂ h1 h2 k1 k2 he
  · exact .inl ⟨h3, h4, n, m, fun z hz => by rw [← (h5 z hz).1]; exact (h5 z hz).2⟩
  · refine .inr ⟨h3, h4, m, n, fun z hz => ?_⟩
    change a₂.T' (z + m) = _
    rw [← (h5 z hz).2, a₂.L.l _ (L.m hz)]; exact (h5 z hz).1

theorem meet_self {a : Arc P h} (R : Rec a) {w₁ w₂ : ℂ} (h1 : w₁ ∈ Bx R.W)
    (h2 : w₂ ∈ Bx R.W) (k1 : w₁.re ∈ Ioo 1 (R.W - 1)) (k2 : w₂.re ∈ Ioo 1 (R.W - 1))
    (he : P a.e (R.Φ w₁) = P a.e (R.Φ w₂)) : w₁ = w₂ :=
  by
  obtain ⟨Θ, Θ', L, h0, ⟨h3, h4, n, m, h5⟩ | ⟨h3, h4, n, m, h5⟩⟩ :=
    meet H R R h1 h2 k1 k2 he
  · obtain ⟨x, hx⟩ := nonempty_Ioo.2 R.lt
    rw [← R.J_eq] at hx
    have h6 : x + n ∈ a.J :=
      (Jv_shift n).1
        (by
          rw [Jv_congr (T := a.T) (n := m) fun z hz => by
            rw [← (h5 z hz).1]
            exact (h5 z hz).2]
          exact hx)
    have h7 := H.trans_disj a.L a.N hx h6
    have h8 := (h5 _ (R.q.m h1)).1
    rw [h0, h7] at h8
    rw [← R.q.l _ h1, ← R.q.l _ h2, h8]; simp
  · refine absurd ⟨h3, h4, m, n, fun z hz => ?_⟩ (a.not_eqv_rev H)
    change a.T' (z + m) = _
    rw [← (h5 z hz).2, a.L.l _ (L.m hz)]; exact (h5 z hz).1
end

/-! ## Widths -/

lemma strip_vol {h : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    volume (A ×ℂ Ioo 0 h) = volume A * ENNReal.ofReal h :=
  by
  have h1 : A ×ℂ Ioo 0 h = Complex.measurableEquivRealProd ⁻¹' (A ×ˢ Ioo 0 h) := by ext z; rfl
  rw [h1,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (hA.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]

/-- **(4.1)** The width of the quadrilateral is at least `|J| / h`. -/
theorem QU.width {h a b W : ℝ} {Φ Ψ : ℂ → ℂ} (q : QU h a b W Φ Ψ) (hh : 0 < h)
    (hab : a < b) : b - a ≤ h * W :=
  by
  have hD : Ioo a b ×ℂ Ioo 0 h ⊆ S h := fun z hz => hz.2
  have hE : MeasurableSet (Ioo a b ×ℂ Ioo 0 h) :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hi : InjOn Ψ (S h) := fun x hx y hy e => by rw [← q.r x hx, e, q.r y hy]
  have hpt : ∀ s : ℝ, ∀ y ∈ Ioo 0 h, (s + y * I : ℂ) ∈ S h := fun s y hy => by
    simpa [S] using hy
  have h1 :=
    vert_len (isOpen_S h) q.d' hE hD imCLM (fun z => by simpa using abs_im_le_norm z) (A :=
      Ioo a b) measurableSet_Ioo (ℓ := ENNReal.ofReal 1) fun s hs =>
      by
      have :
        Ioo 0 1 ⊆
          (fun y : ℝ => imCLM (Ψ (s + y * I))) ''
            {y : ℝ | (s + y * I : ℂ) ∈ Ioo a b ×ℂ Ioo 0 h} :=
        fun t ht =>
        by
        have e1 : Tendsto (fun y : ℝ => (s + y * I : ℂ)) (𝓝[>] 0) (𝓝[S h] (s : ℂ)) :=
          tendsto_nhdsWithin_iff.2
            ⟨by
              simpa using
                ((by fun_prop : Continuous fun y : ℝ => (s + y * I : ℂ)).tendsto
                      0).mono_left
                  nhdsWithin_le_nhds,
              by filter_upwards [Ioo_mem_nhdsGT hh] with y hy using hpt s y hy⟩
        have e2 :
          Tendsto (fun y : ℝ => (s + y * I : ℂ)) (𝓝[<] h) (𝓝[S h] ((s : ℂ) + h * I)) :=
          tendsto_nhdsWithin_iff.2
            ⟨((by fun_prop : Continuous fun y : ℝ => (s + y * I : ℂ)).tendsto h).mono_left
                nhdsWithin_le_nhds,
              by filter_upwards [Ioo_mem_nhdsLT hh] with y hy using hpt s y hy⟩
        obtain ⟨y₁, k1, k2⟩ :=
          ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 h from Ioo_mem_nhdsGT hh).and
              (((q.bot s).comp e1).eventually_lt_const ht.1)).exists
        obtain ⟨y₂, k3, k4⟩ :=
          ((show ∀ᶠ y in 𝓝[<] h, y ∈ Ioo 0 h from Ioo_mem_nhdsLT hh).and
              (((q.top s hs).comp e2).eventually_const_lt ht.2)).exists
        have hc : ContinuousOn (fun y : ℝ => (Ψ (s + y * I)).im) (Ioo 0 h) :=
          continuous_im.comp_continuousOn
            (q.d'.continuousOn.comp (by fun_prop) fun y hy => hpt s y hy)
        obtain ⟨y, hy, h3⟩ :=
          isPreconnected_Ioo.intermediate_value k1 k3 hc ⟨le_of_lt k2, le_of_lt k4⟩
        exact ⟨y, ⟨by simpa using hs, by simpa using hy⟩, h3⟩
      simpa using measure_mono (μ := volume) this
  have h2 := LA (isOpen_S h) q.d' hi hE hD
  have h4 : volume (Ψ '' (Ioo a b ×ℂ Ioo 0 h)) ≤ ENNReal.ofReal W :=
    by
    refine
      (measure_mono (t := Bx W) (by rintro _ ⟨z, hz, rfl⟩; exact q.m' (hD hz))).trans ?_
    rw [Bx, vol_Bx']; simp
  rw [strip_vol measurableSet_Ioo, Real.volume_Ioo] at h2
  rw [ENNReal.ofReal_one, one_mul, Real.volume_Ioo] at h1
  have hab' : 0 < b - a := by linarith
  have h5 : ENNReal.ofReal ((b - a) ^ 2) ≤ ENNReal.ofReal ((b - a) * h * W) :=
    by
    rw [ENNReal.ofReal_pow hab'.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hab'.le]
    exact (pow_le_pow_left' h1 2).trans (h2.trans (mul_le_mul' le_rfl h4))
  have hW := q.pos
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  nlinarith

/-- the area of a rectangle whose vertical lines cross the strip -/
theorem cross_area {W h : ℝ} (hh : 0 < h) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (Bx W))
    (hi : InjOn Φ (Bx W))
    (h0 : ∀ s ∈ Ioo 0 W, ∀ t > 0, ∃ y ∈ Ioo (0 : ℝ) 1, (Φ (s + y * I)).im < t)
    (h1 : ∀ s ∈ Ioo 0 W, ∀ t < h, ∃ y ∈ Ioo (0 : ℝ) 1, t < (Φ (s + y * I)).im) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ W) :
    ENNReal.ofReal ((b - a) * h ^ 2) ≤ volume (Φ '' (Ioo a b ×ℂ Ioo 0 1)) :=
  by
  have hE : MeasurableSet (Ioo a b ×ℂ Ioo 0 1) :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hD : Ioo a b ×ℂ Ioo 0 1 ⊆ Bx W := fun z hz =>
    ⟨⟨ha.trans_lt hz.1.1, hz.1.2.trans_le hb⟩, hz.2⟩
  have h2 :=
    vert_len (isOpen_Bx W) hd hE hD imCLM (fun z => by simpa using abs_im_le_norm z) (A :=
      Ioo a b) measurableSet_Ioo (ℓ := ENNReal.ofReal h) fun s hs =>
      by
      have hs' : s ∈ Ioo 0 W := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
      have :
        Ioo 0 h ⊆
          (fun y : ℝ => imCLM (Φ (s + y * I))) ''
            {y : ℝ | (s + y * I : ℂ) ∈ Ioo a b ×ℂ Ioo 0 1} :=
        fun t ht => by
        obtain ⟨y₁, k1, k2⟩ := h0 s hs' t ht.1
        obtain ⟨y₂, k3, k4⟩ := h1 s hs' t ht.2
        have hc : ContinuousOn (fun y : ℝ => (Φ (s + y * I)).im) (Ioo 0 1) :=
          continuous_im.comp_continuousOn
            (hd.continuousOn.comp (by fun_prop) fun y hy => bx_pt hs' hy)
        obtain ⟨y, hy, h3⟩ := isPreconnected_Ioo.intermediate_value k1 k3 hc ⟨k2.le, k4.le⟩
        exact ⟨y, ⟨by simpa using hs, by simpa using hy⟩, h3⟩
      simpa using measure_mono (μ := volume) this
  have h3 := LA (isOpen_Bx W) hd hi hE hD
  rw [vol_Bx', sub_zero, ENNReal.ofReal_one, mul_one] at h3
  rw [Real.volume_Ioo] at h2
  have hab' : 0 < b - a := by linarith
  have h4 :
    ENNReal.ofReal (b - a) * ENNReal.ofReal ((b - a) * h ^ 2) ≤
      ENNReal.ofReal (b - a) * volume (Φ '' (Ioo a b ×ℂ Ioo 0 1)) :=
    by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_left' h2 2).trans h3)
    rw [← ENNReal.ofReal_mul hab'.le, ← ENNReal.ofReal_mul hh.le, ←
      ENNReal.ofReal_pow (by positivity)];
    congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hab') ENNReal.ofReal_ne_top).1 h4

/-- sets with disjoint integer translates have total area at most that of one period -/
theorem period_area {κ : Type*} [Fintype κ] {h : ℝ} {E : κ → Set ℂ} (hE : ∀ i, MeasurableSet (E
    i)) (hS : ∀ i, E i ⊆ S h)
    (hd : ∀ i j, ∀ z ∈ E i, ∀ n : ℤ, z + n ∈ E j → i = j ∧ n = 0) : ∑ i, volume (E i)
        ≤ ENNReal.ofReal h := by
  let A : κ × ℤ → Set ℂ := fun u => {z | z + u.2 ∈ E u.1} ∩ {z | z.re ∈ Ico 0 1}
  have hR : MeasurableSet {z : ℂ | z.re ∈ Ico 0 1} := measurableSet_Ico.preimage measurable_re
  have hA : ∀ u, MeasurableSet (A u) := fun u => ((hE u.1).preimage (measurable_id.add_const
      _)).inter hR
  have hAd : Pairwise (Disjoint on A) := by
    rintro ⟨i, n⟩ ⟨j, m⟩ hne
    refine disjoint_left.2 fun z h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := hd i j _ h1.1 (m - n) (by push_cast; rw
      [show z + n + (m - n) = z + (m : ℂ) by ring]; exact h2.1)
    simp only [Prod.mk.injEq]; exact ⟨h3, by omega⟩
  have hAv : ∀ i, volume (E i) = ∑' n : ℤ, volume (A (i, n)) := fun i => by
    have h1 : E i = ⋃ n : ℤ, E i ∩ {z | z.re ∈ Ico (n : ℝ) (n + 1)} := by
      ext z; simp only [mem_iUnion, mem_inter_iff, exists_and_left, mem_ofPred_eq, iff_self_and]
      exact fun _ => ⟨⌊z.re⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
    conv_lhs => rw [h1]
    rw [measure_iUnion]
    · refine tsum_congr fun n => ?_
      rw [← measure_preimage_add_right volume (n : ℂ)]
      congr 1; ext z; simp [A, add_comm (n : ℝ) 1]
    · intro n m hnm
      refine disjoint_left.2 fun z h1 h2 => hnm ?_
      have h1 := h1.2; have h2 := h2.2
      simp only [mem_ofPred_eq, mem_Ico] at h1 h2
      have k1 : (n : ℝ) < m + 1 := by linarith
      have k2 : (m : ℝ) < n + 1 := by linarith
      have k3 : n < m + 1 := by exact_mod_cast k1
      have k4 : m < n + 1 := by exact_mod_cast k2
      omega
    · exact fun n => (hE i).inter (measurableSet_Ico.preimage measurable_re)
  calc ∑ i, volume (E i) = ∑' u : κ × ℤ, volume (A u) := by
        rw [tsum_prod', tsum_fintype]; exact Finset.sum_congr rfl fun i _ => hAv i
    _ = volume (⋃ u, A u) := (measure_iUnion hAd hA).symm
    _ ≤ volume (Ico (0 : ℝ) 1 ×ℂ Ioo 0 h) := measure_mono (iUnion_subset fun u z hz => ⟨hz.2,
        by simpa [S] using hS _ hz.1⟩)
    _ = _ := by rw [strip_vol measurableSet_Ico]; simp

end MLC.CanonProof
