/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdA

/-!
# Side classes: their rectangles are disjoint

`notes-review/AL-blueprint-A.md`, section 4 (R1), package B2.

* `Ends`: a domain with annular covers at its ends. (Two ends are allowed.) `Marks`: the marks `x
  e k`, `k ∈ ℤ`, on the lower line of the strip of the end `e`, `q ≥ 2` in one period.
* `SC`: **a side class**: a lift `T` between two strips and an interval on each of the two lines,
  contained in the sides `k` and `k'`. Smaller intervals than the sides are needed for hops only.
* `SC.Same`, `SC.Opp`: two classes are the same, or the same with the opposite orientation, up to
  the deck groups. `SC.Trv`: both sides are the same.
* `Ends.meet`: **if the middle parts of the rectangles of two classes meet, then the classes are
  the same or opposite.** `Ends.inj`: the middle part of one rectangle embeds.
Hops, trivial flower classes and linked classes are not excluded.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf

/-- a domain with the annular covers at its ends -/
structure Ends {ι : Type*} (Y : Set ℂ) (F : ι → Filter ℂ) (P : ι → ℂ → ℂ) (h : ι → ℝ) : Prop where
  af : ∀ e, AF Y (F e) (P e) (h e)
  disj : ∀ e f, e ≠ f → Disjoint (F e) (F f)

/-- the marks at the lower lines, `q` of them in one period -/
structure Marks {ι : Type*} (q : ℕ) (x : ι → ℤ → ℝ) : Prop where
  two_le : 2 ≤ q
  mono : ∀ i, StrictMono (x i)
  per : ∀ i n, x i (n + q) = x i n + 1

/-- the side `k` -/
def sd {ι : Type*} (x : ι → ℤ → ℝ) (e : ι) (k : ℤ) : Set ℝ := Ioo (x e k) (x e (k + 1))

namespace Marks
variable {ι : Type*} {q : ℕ} {x : ι → ℤ → ℝ} (X : Marks q x)
include X

lemma per' (i : ι) (n m : ℤ) : x i (n + m * q) = x i n + m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [show n + (m + 1 : ℤ) * q = n + m * q + q by ring, X.per, ih]; push_cast; ring
  | pred m ih =>
    have := X.per i (n + (-(m : ℤ) - 1) * q)
    rw [show n + (-(m : ℤ) - 1) * q + q = n + -(m : ℤ) * q by ring, ih] at this
    push_cast at this ⊢; linarith

/-- sides that meet are equal -/
lemma eq_of {i : ι} {k k' : ℤ} {y : ℝ} (h : y ∈ sd x i k) (h' : y ∈ sd x i k') : k = k' := by
  have h1 := (X.mono i).lt_iff_lt.1 (h.1.trans h'.2)
  have h2 := (X.mono i).lt_iff_lt.1 (h'.1.trans h.2)
  omega

lemma add {i : ι} {k n : ℤ} {y : ℝ} (h : y ∈ sd x i k) : y + n ∈ sd x i (k + n * q) := by
  refine ⟨by rw [X.per']; linarith [h.1], ?_⟩
  rw [show k + n * q + 1 = k + 1 + n * q by ring, X.per']; linarith [h.2]

/-- marks can be pulled back (`Tw.Bd`) -/
lemma pull (b : ι → ℝ ≃o ℝ) (hb : ∀ i y, b i (y + 1) = b i y + 1) :
    Marks q fun i n => (b i).symm (x i n) :=
  ⟨X.two_le, fun i => (b i).symm.strictMono.comp (X.mono i), fun i n => by
    rw [OrderIso.symm_apply_eq, hb, OrderIso.apply_symm_apply, X.per]⟩
end Marks

/-- a side class; `(s, t)` and `(u, v)` are parts of the sides `k`, `k'` -/
structure SC {ι : Type*} (P : ι → ℂ → ℂ) (h : ι → ℝ) (x : ι → ℤ → ℝ) where
  /-- The index of the first covering strip. -/
  e : ι
  /-- The index of the second covering strip. -/
  f : ι
  /-- The change of strip coordinates from the first side to the second. -/
  T : ℂ → ℂ
  /-- The inverse change of strip coordinates on the second side. -/
  T' : ℂ → ℂ
  L : Lift (P e) (P f) (h e) (h f) T T'
  /-- The index of the side in the first strip. -/
  k : ℤ
  /-- The index of the side in the second strip. -/
  k' : ℤ
  /-- The lower endpoint of the open interval on the first side. -/
  s : ℝ
  /-- The upper endpoint of the open interval on the first side. -/
  t : ℝ
  /-- The lower endpoint of the open interval on the second side. -/
  u : ℝ
  /-- The upper endpoint of the open interval on the second side. -/
  v : ℝ
  hst : s < t
  huv : u < v
  hI : Ioo s t ⊆ sd x e k
  hJ : Ioo u v ⊆ sd x f k'

namespace SC
variable {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} {x : ι → ℤ → ℝ}
/-- both sides are the same -/
def Trv (q : ℕ) (a : SC P h x) : Prop :=
  a.e = a.f ∧ ∃ n : ℤ, (∀ z ∈ S (h a.e), a.T z = z + n) ∧ a.k' = a.k + n * q
/-- the rectangle of the class -/
def Rc (a : SC P h x) (W : ℝ) (Φ Ψ : ℂ → ℂ) : Prop :=
  SRec (h a.e) a.T (Ioo a.s a.t) (Ioo a.u a.v) W Φ Ψ
/-- `Θ` takes the sides of `a₁` to those of `a₂` -/
def Same (q : ℕ) (a₁ a₂ : SC P h x) (Θ : ℂ → ℂ) : Prop :=
  a₁.e = a₂.e ∧
    a₁.f = a₂.f ∧
      ∃ n m : ℤ,
        (∀ z ∈ S (h a₁.e), Θ z = z + n ∧ a₂.T (Θ z) = a₁.T z + m) ∧
          a₂.k = a₁.k + n * q ∧ a₂.k' = a₁.k' + m * q
/-- `Θ` takes the sides of `a₁` to those of `a₂`, with the opposite orientation -/
def Opp (q : ℕ) (a₁ a₂ : SC P h x) (Θ : ℂ → ℂ) : Prop :=
  a₁.e = a₂.f ∧
    a₁.f = a₂.e ∧
      ∃ n m : ℤ,
        (∀ z ∈ S (h a₁.e), Θ z = a₁.T z + n ∧ a₂.T (Θ z) = z + m) ∧
          a₂.k = a₁.k' + n * q ∧ a₂.k' = a₁.k + m * q

/-- the same sides, up to orientation -/
def Rel (q : ℕ) (a₁ a₂ : SC P h x) : Prop :=
  ∃ Θ Θ', Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ' ∧ (Same q a₁ a₂ Θ ∨ Opp q a₁ a₂ Θ)

lemma Same.symm {q : ℕ} {a₁ a₂ : SC P h x} {Θ Θ' : ℂ → ℂ}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ') (s : Same q a₁ a₂ Θ) :
    Same q a₂ a₁ Θ' := by
  obtain ⟨h1, h2, n, m, h3, h4, h5⟩ := s
  refine ⟨h1.symm, h2.symm, -n, -m, fun w hw => ?_, by rw [h4]; ring, by rw [h5]; ring⟩
  obtain ⟨h4, h5⟩ := h3 _ (L.m' hw)
  rw [L.r w hw] at h4 h5
  exact ⟨by push_cast; linear_combination -h4, by push_cast; linear_combination -h5⟩

lemma Opp.symm {q : ℕ} {a₁ a₂ : SC P h x} {Θ Θ' : ℂ → ℂ}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ') (s : Opp q a₁ a₂ Θ) :
    Opp q a₂ a₁ Θ' := by
  obtain ⟨h1, h2, n, m, h3, h4, h5⟩ := s
  refine ⟨h2.symm, h1.symm, -m, -n, fun w hw => ?_, by rw [h5]; ring, by rw [h4]; ring⟩
  obtain ⟨h4, h5⟩ := h3 _ (L.m' hw)
  rw [L.r w hw] at h4 h5
  exact ⟨by push_cast; linear_combination -h5, by push_cast; linear_combination -h4⟩
end SC

namespace Ends
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} (H : Ends Y F P h)
include H

lemma pos (e : ι) : 0 < h e := (H.af e).h_pos

/-- a lift that takes a real point to a real point is a translation -/
theorem triv {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') {I J : Set ℝ}
    (M : Ms (h e) T I J) :
    e = f ∧ ∃ n : ℤ, (∀ z ∈ S (h e), T z = z + n) ∧ ∃ y ∈ I, y + n ∈ J := by
  obtain ⟨y, hy, u, hu, h1⟩ := M
  have := real_neBot (H.pos e) y
  -- points low on both sides
  have low : ∀ ε > 0, ∃ z ∈ S (h e), z.im < ε ∧ (T z).im < ε := fun ε hε => by
    have a1 : ∀ᶠ z in 𝓝[S (h e)] (y : ℂ), z.im < ε :=
      ((continuous_im.tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa
          using hε)
    have a2 : ∀ᶠ z in 𝓝[S (h e)] (y : ℂ), (T z).im < ε := ((continuous_im.tendsto (u : ℂ)).comp
        h1).eventually_lt_const (by simpa using hε)
    obtain ⟨z, h2, h3, h4⟩ := (a1.and (a2.and self_mem_nhdsWithin)).exists
    exact ⟨z, h4, h2, h3⟩
  have hef : e = f := by
    by_contra hne
    obtain ⟨O, hO, O', hO', hd⟩ := Filter.disjoint_iff.1 (H.disj e f hne)
    obtain ⟨ε, hε, h1⟩ := (H.af e).low O hO
    obtain ⟨ε', hε', h2⟩ := (H.af f).low O' hO'
    obtain ⟨z', h3, h4, h5⟩ := low (min ε ε') (lt_min hε hε')
    refine disjoint_left.1 hd (h1 z' h3 (h4.trans_le (min_le_left _ _))) ?_
    rw [← L.c z' h3]; exact h2 _ (L.m h3) (h5.trans_le (min_le_right _ _))
  subst hef
  obtain ⟨ε, hε, h2⟩ := (H.af e).inj
  obtain ⟨z', h3, h4, h5⟩ := low ε hε
  obtain ⟨n, hn⟩ := h2 z' h3 (T z') (L.m h3) h4 h5 (L.c z' h3).symm
  have h6 := (H.af e).lift_add L h3 hn
  refine ⟨rfl, n, h6, y, hy, ?_⟩
  have h7 : Tendsto T (𝓝[S (h e)] (y : ℂ)) (𝓝 ((y : ℂ) + n)) :=
    (((continuous_id.add continuous_const).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with z hz using (h6 z hz).symm)
  have h8 : ((y + n : ℝ) : ℂ) = u := by push_cast; exact tendsto_nhds_unique h7 h1
  rw [ofReal_injective h8]; exact hu

variable {q : ℕ} {x : ι → ℤ → ℝ} (X : Marks q x)
include X

/-- the same for parts of sides -/
lemma triv_sd {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') {I J : Set ℝ}
    {k k' : ℤ} (hI : I ⊆ sd x e k) (hJ : J ⊆ sd x f k') (M : Ms (h e) T I J) :
    e = f ∧ ∃ n : ℤ, (∀ z ∈ S (h e), T z = z + n) ∧ k' = k + n * q :=
  by
  obtain ⟨rfl, n, h1, y, h2, h3⟩ := H.triv L M
  exact ⟨rfl, n, h1, X.eq_of (hJ h3) (X.add (hI h2))⟩

open SC in
/--
One of the two sides of the second rectangle lies in a gap of the first one, or the classes
coincide.
-/
theorem near_or {a₁ a₂ : SC P h x} (t₂ : ¬a₂.Trv q) {W₁ W₂ : ℝ} {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℂ → ℂ}
    (R₁ : a₁.Rc W₁ Φ₁ Ψ₁) (R₂ : a₂.Rc W₂ Φ₂ Ψ₂) {Θ Θ' : ℂ → ℂ}
    (L : Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ') :
    (∃ σ, Near W₂ W₁ (fun z => Ψ₁ (Θ' (Φ₂ z))) σ) ∨ Same q a₁ a₂ Θ ∨ Opp q a₁ a₂ Θ :=
  by
  have hV := L.trans a₂.L
  have mem :
    ∀ {s y : ℝ}, s ∈ Ioo 0 W₂ → y ∈ Ioo (0 : ℝ) 1 → Φ₂ (s + y * I) ∈ S (h a₂.e) :=
    fun hs hy =>
    R₂.ln.m
      (bx_pt hs hy)
        -- the side at the bottom
  have low :
    ¬Ms (h a₁.e) Θ (Ioo a₁.s a₁.t) (Ioo a₂.s a₂.t) →
      ¬Ms (h a₂.e) (fun z => a₁.T (Θ' z)) (Ioo a₂.s a₂.t) (Ioo a₁.u a₁.v) →
        ∃ σ, Near W₂ W₁ (fun z => Ψ₁ (Θ' (Φ₂ z))) σ :=
    fun n1 n2 =>
    by
    obtain ⟨σ, hσ⟩ := R₁.near _ _ _ _ _ _ _ (H.pos _) L a₂.hst n1 n2
    refine ⟨σ, fun s hs t ht => ?_⟩
    obtain ⟨y, hy, h1⟩ := R₂.start hs
    obtain ⟨r, h2, h3⟩ :=
      ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
          (((hσ y hy).comp h1).eventually_lt_const ht)).exists
    exact
      ⟨r, h2, h3⟩
        -- the side at the top
  have top :
    ¬Ms (h a₁.e) (fun z => a₂.T (Θ z)) (Ioo a₁.s a₁.t) (Ioo a₂.u a₂.v) →
      ¬Ms (h a₂.f) (fun z => a₁.T (Θ' (a₂.T' z))) (Ioo a₂.u a₂.v) (Ioo a₁.u a₁.v) →
        ∃ σ, Near W₂ W₁ (fun z => Ψ₁ (Θ' (Φ₂ z))) σ :=
    fun n1 n2 =>
    by
    obtain ⟨σ, hσ⟩ := R₁.near _ _ _ _ _ _ _ (H.pos _) hV a₂.huv n1 n2
    refine ⟨σ, fun s hs t ht => ?_⟩
    obtain ⟨y, hy, h1⟩ := R₂.fin hs
    have h0 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    have h1' :
      Tendsto (fun r : ℝ => a₂.T (Φ₂ (s + r * I))) (𝓝[<] 1) (𝓝[S (h a₂.f)] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, h0.mono fun r hr => a₂.L.m (mem hs hr)⟩
    obtain ⟨r, h2, h3⟩ :=
      (h0.and (((hσ y hy).comp h1').eventually_lt_const ht)).exists
    refine ⟨r, h2, ?_⟩
    simp only [comp_apply, a₂.L.l _ (mem hs h2)] at h3; exact h3
  by_cases A : Ms (h a₁.e) Θ (Ioo a₁.s a₁.t) (Ioo a₂.s a₂.t)
  · obtain ⟨e1, n, h1, h2⟩ := H.triv_sd X L a₁.hI a₂.hI A
    by_cases A' : Ms (h a₁.e) (fun z => a₂.T (Θ z)) (Ioo a₁.s a₁.t) (Ioo a₂.u a₂.v)
    · obtain ⟨e2, m, h3, h4⟩ := H.triv_sd X hV a₁.hI a₂.hJ A'
      refine absurd ⟨e1.symm.trans e2, m - n, fun z hz => ?_, by rw [h4, h2]; ring⟩ t₂
      have h5 := h3 _ (L.m' hz)
      have h6 := h1 _ (L.m' hz)
      rw [L.r z hz] at h5 h6; rw [h5]; push_cast; linear_combination -h6
    by_cases B' :
      Ms (h a₂.f) (fun z => a₁.T (Θ' (a₂.T' z))) (Ioo a₂.u a₂.v) (Ioo a₁.u a₁.v)
    · obtain ⟨e2, m, h3, h4⟩ := H.triv_sd X (hV.symm.trans a₁.L) a₂.hJ a₁.hJ B'
      refine
        .inr
          (.inl ⟨e1, e2.symm, n, -m, fun z hz => ⟨h1 z hz, ?_⟩, h2, by rw [h4]; ring⟩)
      have h5 := h3 _ (hV.m hz)
      rw [a₂.L.l _ (L.m hz), L.l z hz] at h5; rw [h5]; push_cast; ring
    exact .inl (top A' B')
  by_cases B : Ms (h a₂.e) (fun z => a₁.T (Θ' z)) (Ioo a₂.s a₂.t) (Ioo a₁.u a₁.v)
  · obtain ⟨e1, n, h1, h2⟩ := H.triv_sd X (L.symm.trans a₁.L) a₂.hI a₁.hJ B
    have h1' : ∀ z ∈ S (h a₁.e), a₁.T z = Θ z + n := fun z hz => by
      have := h1 _ (L.m hz); rwa [L.l z hz] at this
    by_cases A' : Ms (h a₁.e) (fun z => a₂.T (Θ z)) (Ioo a₁.s a₁.t) (Ioo a₂.u a₂.v)
    · obtain ⟨e2, m, h3, h4⟩ := H.triv_sd X hV a₁.hI a₂.hJ A'
      exact
        .inr
          (.inr
            ⟨e2, e1.symm, -n, m, fun z hz =>
              ⟨by rw [h1' z hz]; push_cast; ring, h3 z hz⟩, by rw [h2]; ring, h4⟩)
    by_cases B' :
      Ms (h a₂.f) (fun z => a₁.T (Θ' (a₂.T' z))) (Ioo a₂.u a₂.v) (Ioo a₁.u a₁.v)
    · obtain ⟨e2, m, h3, h4⟩ := H.triv_sd X (hV.symm.trans a₁.L) a₂.hJ a₁.hJ B'
      refine
        absurd
          ⟨e1.trans e2.symm, n - m, fun z hz => ?_, by linear_combination h2 - h4⟩ t₂
      have h5 := h3 _ (a₂.L.m hz)
      rw [a₂.L.l _ hz, h1 z hz] at h5; push_cast; linear_combination -h5
    exact .inl (top A' B')
  exact .inl (low A B)

/--
**The middle parts of the rectangles of two classes meet only if the classes are the same or
opposite.**
-/
theorem meet {a₁ a₂ : SC P h x} (t₁ : ¬a₁.Trv q) (t₂ : ¬a₂.Trv q) {W₁ W₂ : ℝ}
    {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℂ → ℂ} (R₁ : a₁.Rc W₁ Φ₁ Ψ₁) (R₂ : a₂.Rc W₂ Φ₂ Ψ₂) {w₁ w₂ : ℂ}
    (h1 : w₁ ∈ Bx W₁) (h2 : w₂ ∈ Bx W₂) (k1 : w₁.re ∈ Ioo 1 (W₁ - 1))
    (k2 : w₂.re ∈ Ioo 1 (W₂ - 1)) (he : P a₁.e (Φ₁ w₁) = P a₂.e (Φ₂ w₂)) :
    ∃ Θ Θ',
      Lift (P a₁.e) (P a₂.e) (h a₁.e) (h a₂.e) Θ Θ' ∧
        Θ (Φ₁ w₁) = Φ₂ w₂ ∧ (a₁.Same q a₂ Θ ∨ a₁.Opp q a₂ Θ) :=
  by
  obtain ⟨Θ, Θ', L, h3⟩ := (H.af a₁.e).exists_lift (H.af a₂.e) (R₁.ln.m h1) (R₂.ln.m h2) he
  refine ⟨Θ, Θ', L, h3, ?_⟩
  rcases H.near_or X t₂ R₁ R₂ L with ⟨σ, hσ⟩ | h4
  swap; · exact h4
  rcases H.near_or X t₁ R₂ R₁ L.symm with ⟨τ, hτ⟩ | h4 | h4
  swap; · exact .inl (SC.Same.symm L.symm h4)
  swap; · exact .inr (SC.Opp.symm L.symm h4)
  exfalso
  have B : BI W₂ W₁ (fun z => Ψ₁ (Θ' (Φ₂ z))) (fun z => Ψ₂ (Θ (Φ₁ z))) :=
    ⟨R₁.ht.d.comp (L.d'.comp R₂.ln.d R₂.ln.m) (L.m'.comp R₂.ln.m), fun z hz =>
      R₁.ht.m (L.m' (R₂.ln.m hz)),
      R₂.ht.d.comp (L.d.comp R₁.ln.d R₁.ln.m) (L.m.comp R₁.ln.m), fun z hz =>
      R₂.ht.m (L.m (R₁.ln.m hz)), fun z hz => by
      rw [R₁.r _ (L.m' (R₂.ln.m hz)), L.r _ (R₂.ln.m hz), R₂.l z hz], fun z hz => by
      rw [R₂.r _ (L.m (R₁.ln.m hz)), L.l _ (R₁.ln.m hz), R₁.l z hz]⟩
  refine B.cross' hσ hτ h2 k2 ?_
  rw [← h3, L.l _ (R₁.ln.m h1), R₁.l _ h1]; exact k1

/-- a class is not opposite to itself -/
lemma not_opp {a : SC P h x} (ta : ¬ a.Trv q) {Θ Θ' : ℂ → ℂ} (L : Lift (P a.e) (P a.e) (h a.e)
    (h a.e) Θ Θ') : ¬ a.Opp q a Θ := by
  rintro ⟨e1, -, n, m, h1, h2, h3⟩
  have hh := H.pos a.e
  have hq : (q : ℤ) ≠ 0 := by have := X.two_le; omega
  have hm : m = -n := by
    have : (n + m) * (q : ℤ) = 0 := by linear_combination -h2 - h3
    rcases mul_eq_zero.1 this with h | h
    · omega
    · exact absurd h hq
  have inv : ∀ z ∈ S (h a.e), Θ (Θ z) = z := fun z hz => by
    rw [(h1 _ (L.m hz)).1, (h1 z hz).2, hm]; push_cast; ring
  -- the identity is excluded
  have ne : ∀ z ∈ S (h a.e), Θ z ≠ z := fun z hz h0 => by
    have h4 := (H.af a.e).lift_add L hz (n := 0) (by rw [h0]; simp)
    refine ta ⟨e1, -n, fun w hw => ?_, by rw [h3, hm]⟩
    have h5 := (h1 w hw).1
    rw [h4 w hw] at h5; push_cast at h5 ⊢; linear_combination -h5
  -- so there is a fixed point
  obtain ⟨α, β, γ, δ, M⟩ := exists_mob hh hh L
  have hz := pt_mem hh 0 (θ := π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hγ : γ ≠ 0 := fun h0 => by
    have hdet := M.det
    rw [h0] at hdet
    have e2 : ((α + δ : ℝ) : ℂ) * (exp (π * Θ (pt (h a.e) 0 (π / 2)) / h a.e) - exp (π * pt (h
        a.e) 0 (π / 2) / h a.e)) = 0 := by
      have k1 := M.eq _ hz
      have k2 := M.eq _ (L.m hz)
      rw [inv _ hz] at k2
      push_cast; linear_combination k1 - k2
    have e3 : α + δ = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact_mod_cast h
      · exact absurd (exp_inj hh (L.m hz) hz (sub_eq_zero.1 h)) (ne _ hz)
    have : δ = -α := by linarith
    rw [this] at hdet; nlinarith [sq_nonneg α]
  obtain ⟨z, hz', h5⟩ := M.fix hh hγ L.m inv hz (ne _ hz)
  exact ne z hz' h5

/-- **The middle part of a rectangle embeds.** -/
theorem inj {a : SC P h x} (ta : ¬a.Trv q) {W : ℝ} {Φ Ψ : ℂ → ℂ} (R : a.Rc W Φ Ψ)
    {w₁ w₂ : ℂ} (h1 : w₁ ∈ Bx W) (h2 : w₂ ∈ Bx W) (k1 : w₁.re ∈ Ioo 1 (W - 1))
    (k2 : w₂.re ∈ Ioo 1 (W - 1)) (he : P a.e (Φ w₁) = P a.e (Φ w₂)) : w₁ = w₂ :=
  by
  obtain ⟨Θ, Θ', L, h0, ⟨-, -, n, m, h3, h4, -⟩ | h3⟩ := H.meet X ta ta R R h1 h2 k1 k2 he
  · have hq : (q : ℤ) ≠ 0 := by have := X.two_le; omega
    have hn : n = 0 :=
      by
      have : n * (q : ℤ) = 0 := by linear_combination -h4
      exact (mul_eq_zero.1 this).resolve_right hq
    have h5 := (h3 _ (R.ln.m h1)).1
    rw [h0, hn] at h5
    rw [← R.l _ h1, ← R.l _ h2, h5]; simp
  · exact absurd h3 (H.not_opp X ta L)

/-- **Pairwise disjoint.** -/
theorem disjoint {a₁ a₂ : SC P h x} (t₁ : ¬a₁.Trv q) (t₂ : ¬a₂.Trv q) (hr : ¬a₁.Rel q a₂)
    {W₁ W₂ : ℝ} {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℂ → ℂ} (R₁ : a₁.Rc W₁ Φ₁ Ψ₁) (R₂ : a₂.Rc W₂ Φ₂ Ψ₂) :
    Disjoint ((fun w => P a₁.e (Φ₁ w)) '' (Bx W₁ ∩ {w | w.re ∈ Ioo 1 (W₁ - 1)}))
      ((fun w => P a₂.e (Φ₂ w)) '' (Bx W₂ ∩ {w | w.re ∈ Ioo 1 (W₂ - 1)})) :=
  by
  refine disjoint_left.2 ?_
  rintro _ ⟨w₁, h1, rfl⟩ ⟨w₂, h2, he⟩
  obtain ⟨Θ, Θ', L, -, h3⟩ := H.meet X t₁ t₂ R₁ R₂ h1.1 h2.1 h1.2 h2.2 he.symm
  exact hr ⟨Θ, Θ', L, h3⟩

end Ends
end MLC.Sd
