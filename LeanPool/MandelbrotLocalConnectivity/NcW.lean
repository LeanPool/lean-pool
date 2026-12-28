/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcV
public import LeanPool.MandelbrotLocalConnectivity.NcU

/-!
# The squeeze: `Sqz` from the stars

`notes-review/AL-blueprint-C.md`, S2-S5. The geometric statements that are left, for one tower,
and `sqz_of`: they give `Sqz`.

* `OnePc`, `NoCross`: 9.2, a leaf of an arc between flowers that are not neighbours has two pieces
  at the inner star at the time `t₀`.
* `Tch`, `IslCount`, `FirstOut`: 10.1, the star points next to the islands.
* `NearAt`, `GoodAt`: the clauses of `Fl.Wave`; `GoodAt` is package B9.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn

section
variable {p q : ℕ} [NeZero p] [NeZero q] (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
  (Z I : Set ℂ) (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ)
  (Θs : ℕ → ℂ → ℂ) {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} (E : D.Quads h P)
  (A : Fin D.m → CanonProof.Arc P h) (hp : ∀ i, 0 < h i) (N : ℕ) (G : Set (Fin D.m × ℝ))
  (l : Fin D.m × ℝ → ℝ → ℂ)

/-- `b` is an arc of the star `z` between two flowers -/
def InSt (z : ℂ) (b : Fin D.m) : Prop := (A b).e ≠ (A b).f ∧ ∃ κ, StarPath r Z (Θs 0) (A b) z κ

/--
**9.2, one piece.** If a leaf of an arc of the inner star `z` has only one piece at the star point
`y₀` over `z` at the time `t₀`, then the arc of this piece joins the two flowers turned by one
position.
-/
def OnePc (t₀ : ℕ) : Prop :=
  ∀ s,
    t₀ + s = N →
      Lq p q ≤ s →
        ∀ z ∈ I,
          ∀ ℓ ∈ G,
            InSt r Z U C Θs A z ℓ.1 →
              ∀ y₀ ∈ U t₀,
                Θs t₀ y₀ = z →
                  ∀ w b,
                    AtT r Z U C fs is Θs A hp t₀ s (l ℓ) w y₀ b →
                      (∀ w' b', AtT r Z U C fs is Θs A hp t₀ s (l ℓ) w' y₀ b' → w' = w) →
                        ((A b).e = (A ℓ.1).e + t₀ ∧ (A b).f = (A ℓ.1).f + t₀) ∨
                          ((A b).e = (A ℓ.1).f + t₀ ∧ (A b).f = (A ℓ.1).e + t₀)

/-- **9.2, no crossing.** Two rectangles in one star do not have linked ends. -/
def NoCross : Prop :=
  ∀ z ∈ Z,
    ∀ b b',
      InSt r Z U C Θs A z b →
        InSt r Z U C Θs A z b' →
          ∀ i' j',
            Lnk r a z (A b).e (A b).f i' j' →
              ¬(((A b').e = i' ∧ (A b').f = j') ∨ ((A b').e = j' ∧ (A b').f = i'))

/--
the lift of the strip of the arc `e` with the star point `y` starts, or ends, at the island `i` of
the time `t`
-/
def Tch (t : ℕ) (i : ZMod p) (y : ℂ) (e : CanonProof.Arc P h) : Prop :=
  ∃ (κ : ℝ → ℂ) (χ : ℂ → ℂ),
    StarPath r Z (Θs 0) e (Θs 0 (ft fs 0 t y)) κ ∧
      Lf (ft fs 0 t) (P e.e) (U t) (h e.e) χ ∧
        χ (κ (1 / 2)) = y ∧
          ((∀ O,
              IsOpen O →
                Fl.Isl U C fs t i ⊆ O → ∃ ε > 0, ∀ z ∈ S (h e.e), z.im < ε → χ z ∈ O) ∨
            ∀ O,
              IsOpen O →
                Fl.Isl U C fs t i ⊆ O → ∃ ε > 0, ∀ z ∈ S (h e.e), (e.T z).im < ε → χ z ∈ O)

/--
**(S4)** at the time `s p` at most `2^s` lifts of the arc `b` are at the island `i`; none, if `b`
does not go to `i`.
-/
def IslCount : Prop :=
  ∀ s i b,
    ∃ Y : Finset ℂ,
      Y.card ≤ 2 ^ s ∧
        ((A b).e ≠ i → (A b).f ≠ i → Y = ∅) ∧
          ∀ y,
            SP r Z (U (s * p)) (Θs 0) (ft fs 0 (s * p)) A y b →
              Tch r Z U C fs Θs (s * p) i y (A b) → y ∈ Y

/--
**10.1** if a leaf of the star `z` has at the time `s p` a piece in a star `y ≠ y₀`, then it has
such a piece at the island of a flower next to `z`.
-/
def FirstOut : Prop :=
  ∀ s t',
    1 ≤ s →
      s * p + t' = N →
        Lq p q ≤ t' →
          ∀ z ∈ I,
            ∀ ℓ ∈ G,
              InSt r Z U C Θs A z ℓ.1 →
                ∀ y₀ ∈ U (s * p),
                  Θs (s * p) y₀ = z →
                    ∀ w y b,
                      AtT r Z U C fs is Θs A hp (s * p) t' (l ℓ) w y b →
                        y ≠ y₀ →
                          ∃ w' y' b',
                            AtT r Z U C fs is Θs A hp (s * p) t' (l ℓ) w' y' b' ∧
                              y' ≠ y₀ ∧
                                ∃ i,
                                  Gr.Adj r a θ Z z i ∧ Tch r Z U C fs Θs (s * p) i y' (A b')

/--
the inner star is a common point of the little Julia sets of its flowers, and its arcs have curves
close to them
-/
def NearAt : Prop :=
  ∀ z ∈ I,
    ∀ b,
      InSt r Z U C Θs A z b →
        (L 0 (A b).e ∩ L 0 (A b).f).Nonempty ∧
          NearS (A b) (P (A b).e) (L 0 (A b).e) (L 0 (A b).f)

/--
**B9** the periodic lift of an arc of an inner star, and the leaves whose only piece in a star is
at `y₀`
-/
def GoodAt : Prop :=
  ∀ s t',
    1 ≤ s →
      s * p + t' = N →
        Lq p q ≤ t' →
          ∀ z ∈ I,
            ∀ b,
              InSt r Z U C Θs A z b →
                ∃ Pt,
                  Lifted U C L fs (s * p) (A b) Pt ∧
                    ∀ ℓ ∈ G,
                      ℓ.1 = b →
                        ∀ y₀ ∈ U (s * p),
                          Θs (s * p) y₀ = z →
                            (∀ w y b',
                                AtT r Z U C fs is Θs A hp (s * p) t' (l ℓ) w y b' →
                                  y = y₀) →
                              (∀ w w' b₁ b₂,
                                  AtT r Z U C fs is Θs A hp (s * p) t' (l ℓ) w y₀ b₁ →
                                    AtT r Z U C fs is Θs A hp (s * p) t' (l ℓ) w' y₀ b₂ →
                                      w = w') →
                                ∀ c,
                                  Pw.Leaf (fun w => P (A b).e (E.Φ (b, true) w)) ℓ.2 c →
                                    ∃ g u v, Good U C fs is (s * p) (A b) Pt c g u v
end

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z I : Set ℂ} {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
  {A : Fin D.m → CanonProof.Arc P h} {W : Twr c r K a θ Z U C fs is Θs D E A} {N : ℕ}
  {G : Set (Fin D.m × ℝ)} {l : Fin D.m × ℝ → ℝ → ℂ} {b b₀ q₁ t₀ : ℕ}

omit [NeZero q] in
/-- the inner stars are `p / q₁` many -/
lemma Strs.card (S : Strs c r a θ Z I b q₁ t₀) :
    ∃ J : Finset ℂ, (J : Set ℂ) = I ∧ J.card * q₁ = p := by
  classical
  choose f f1 f2 using S.uni
  have hI : I = range f :=
    by
    refine subset_antisymm (fun z hz => ?_) (by rintro _ ⟨j, rfl⟩; exact (f1 j).1)
    have h1 : {j | Gr.Adj r a θ Z z j}.ncard ≠ 0 := by rw [S.num z hz]; have := S.one; omega
    obtain ⟨j, hj⟩ := nonempty_of_ncard_ne_zero h1
    exact ⟨j, (f2 j z ⟨hz, hj⟩).symm⟩
  refine ⟨Finset.univ.image f, by rw [hI]; simp, ?_⟩
  have h2 := Finset.card_eq_sum_card_image f Finset.univ
  rw [Finset.card_univ, ZMod.card] at h2
  refine Eq.trans (Finset.sum_const_nat fun z hz => ?_).symm h2.symm
  have hz' : z ∈ I := by rw [hI]; simpa using hz
  rw [← S.num z hz', ← ncard_coe_finset]; congr 1; ext j
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  exact ⟨fun e => e ▸ (f1 j).2, fun e => (f2 j z ⟨hz', e⟩).symm⟩

lemma sum_biUnion_le' {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (h : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
    induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => h x
    linarith

/-- the star points at the islands `B`, with their arcs -/
noncomputable def islQ {p m : ℕ} (R : ℂ → Fin m → Prop) (B : Finset (ZMod p))
    (Y : ZMod p → Fin m → Finset ℂ) : Finset (ℂ × Fin m) := by
  classical
    exact
    (B ×ˢ Finset.univ).biUnion fun k =>
      ((Y k.1 k.2).filter fun y => R y k.2).image fun y => (y, k.2)

lemma mem_islQ {p m : ℕ} {R : ℂ → Fin m → Prop} {B : Finset (ZMod p)}
    {Y : ZMod p → Fin m → Finset ℂ} {k : ℂ × Fin m} :
    k ∈ islQ R B Y ↔ R k.1 k.2 ∧ ∃ i ∈ B, k.1 ∈ Y i k.2 := by
  classical
  simp only [islQ, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨i, b, hi, y, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, i, hi, h1⟩
  · rintro ⟨h1, i, hi, h2⟩; exact ⟨i, k.2, hi, k.1, ⟨h2, h1⟩, rfl⟩

/-- their area: each island has `2^s` lifts of the arcs that go to it -/
lemma islQ_le {p m : ℕ} {R : ℂ → Fin m → Prop} {B : Finset (ZMod p)}
    {Y : ZMod p → Fin m → Finset ℂ} {X : Fin m → ℝ} (X0 : ∀ a, 0 ≤ X a)
    {e f : Fin m → ZMod p} {s : ℕ} {k₀ : ℝ} (c1 : ∀ i b, (Y i b).card ≤ 2 ^ s)
    (c2 : ∀ i b, e b ≠ i → f b ≠ i → Y i b = ∅)
    (hk : ∀ j, (∑ a with e a = j, X a) + ∑ a with f a = j, X a ≤ 2 * k₀) :
    ∑ k ∈ islQ R B Y, ENNReal.ofReal (X k.2) ≤
      ENNReal.ofReal (B.card * (2 ^ s * (2 * k₀))) :=
  by
  classical
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => X0 _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 :
    ∀ i b,
      ∑ k ∈ ((Y i b).filter fun y => R y b).image (fun y => (y, b)), X k.2 ≤
        2 ^ s * ((if e b = i then X b else 0) + if f b = i then X b else 0) :=
    fun i b =>
    by
    have h2 :
      ∑ k ∈ ((Y i b).filter fun y => R y b).image (fun y => (y, b)), X k.2 =
        ((Y i b).filter fun y => R y b).card * X b :=
      by
      rw [Finset.sum_image fun y _ y' _ h => (Prod.ext_iff.1 h).1]
      change ∑ _x ∈ _, X b = _
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h2]
    by_cases h3 : e b ≠ i ∧ f b ≠ i
    · rw [c2 i b h3.1 h3.2]; simp [h3.1, h3.2]
    · have h4 : X b ≤ (if e b = i then X b else 0) + if f b = i then X b else 0 :=
        by
        have := X0 b
        by_cases h5 : e b = i
        · rw [ite_eq_left h5]; split_ifs <;> linarith
        · rw [ite_eq_right h5, ite_eq_left (by tauto)]; linarith
      have h5 : (((Y i b).filter fun y => R y b).card : ℝ) ≤ 2 ^ s := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (c1 i b)
      exact mul_le_mul h5 h4 (X0 b) (by positivity)
  have h6 :
    ∑ k ∈ islQ R B Y, X k.2 ≤
      ∑ k ∈ B ×ˢ (Finset.univ : Finset (Fin m)),
        2 ^ s * ((if e k.2 = k.1 then X k.2 else 0) + if f k.2 = k.1 then X k.2 else 0) :=
    (sum_biUnion_le' (f := fun k : ℂ × Fin m => X k.2) fun k => X0 k.2).trans
      (Finset.sum_le_sum fun k _ => h1 k.1 k.2)
  refine h6.trans ?_
  rw [Finset.sum_product, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  exact mul_le_mul_of_nonneg_left (hk i) (by positivity)

/-- **`Sqz` from the stars.** `N` is large enough for the times `t₀`, `150 b p`, `p`, `s₀ p`. -/
theorem sqz_of (S : Strs c r a θ Z I b₀ q₁ t₀) (H : Gd W N G l) {K₀ κ : ℝ} {s₀ : ℕ} (hκ : 0 ≤ κ)
    (hK : 2 ≤ K₀) (hi : ∀ i, 1 / h i ≤ 2 * K₀) (mass : lm D.XH (Lv D.XH \ G) ≤ lm D.XH {ℓ | ℓ ∈ Lv
    D.XH ∧ ¬ Ct.Full is N D ℓ} + ENNReal.ofReal κ)
    (hs : 1 ≤ s₀) (hs' : s₀ ≤ 4 * b₀ + 4) (hN : (150 * b₀ + s₀ + 1) * p + Lq p q ≤ N)
        (k1 : OnePc (q := q) r Z I U C fs is Θs A W.hp N G l t₀) (k2 : NoCross r a Z U C Θs A)
        (k3 : IslCount r Z U C fs Θs A) (k4 : FirstOut r a θ Z I U C fs is Θs A W.hp N G l)
    (k5 : NearAt r Z I U C L Θs A) (k6 : GoodAt (q := q) r Z I U C L fs is Θs E A W.hp N G l)
        : ∃ I' Ax NB O q₁, Sqz U C L fs is D E b₀ s₀ N K₀ κ A I' Ax NB O G q₁ := by
  classical
  obtain ⟨J, hJ, hJc⟩ := S.card
  have mJ : ∀ {z}, z ∈ J ↔ z ∈ I := fun {z} => by rw [← hJ]; simp
  have X0 : ∀ a, 0 ≤ D.XH a := fun a => (W.pos a).le
  have es : ∀ a, D.hs a = (A a).e := fun a => (W.is a).1
  have et : ∀ a, D.ht a = (A a).f := fun a => (W.is a).2.1
  have hk : ∀ j, (∑ a with (A a).e = j, D.XH a) + ∑ a with (A a).f = j, D.XH a ≤ 2 * K₀ :=
      fun j => by
    have h1 := (D.inc j).trans (hi j)
    simp only [es, et] at h1
    have : 0 ≤ ∑ a with D.vs a = j, D.XV a := Finset.sum_nonneg fun a _ => D.rv.nonneg a
    linarith
  set Ax : ℂ → Finset (Fin D.m) := fun z => Finset.univ.filter fun b => InSt r Z U C Θs A z b with
      hAx
  have mAx : ∀ {z b}, b ∈ Ax z ↔ InSt r Z U C Θs A z b := by simp [hAx]
  set NB : ℂ → Finset (Fin D.m) := fun z => (Ax z).filter fun b => (A b).f = (A b).e + t₀ ∨ (A
      b).e = (A b).f + t₀ with hNB
  have hp1 : 1 ≤ p := NeZero.one_le
  have K0 : 0 ≤ K₀ := by linarith
  -- times
  have tm : ∀ s, s ≤ 150 * b₀ + s₀ + 1 → ∃ t', s * p + t' = N ∧ Lq p q ≤ t' := fun s hs => by
    have := Nat.mul_le_mul_right p hs
    exact ⟨N - s * p, by omega, by omega⟩
  -- star points
  have star (t : ℕ) (z : ℂ) : ∃ y ∈ U t, Θs t y = z := by
    have : z ∈ Θs t '' U t := by rw [(W.mrk t).sur]; trivial
    exact this
  have fixp : ∀ z ∈ I, ∀ s, (f c)^[s * p] z = z := fun z hz s => by
    rw [mul_comm, iterate_mul]; exact iterate_fixed (S.fix z hz).2 s
  have hAx' : ∀ z b, b ∈ Ax z ↔ (A b).e ≠ (A b).f ∧ ∃ κ, StarPath r Z (Θs 0) (A b) z κ :=
      fun z b => mAx
  have adj : ∀ {z b}, z ∈ Z → InSt r Z U C Θs A z b → Gr.Adj r a θ Z z (A b).e ∧ Gr.Adj r a θ Z z
      (A b).f := fun {z b} hz h1 => by
    obtain ⟨κ, X⟩ := h1.2; exact adj_of_star W.nest (W.mrk 0) W.cov hz X h1.1
  have N0 : Lq p q ≤ N := by omega
  refine ⟨J, Ax, NB, Finset.univ.filter fun b => ∃ z ∈ Z, z ∉ I ∧ InSt r Z U C Θs A z b, q₁,
      W.rect, H.sub, mass, S.one, S.le, hJc, fun ℓ hℓ => ?_, fun x hx y hy b hb hb' => ?_,
      fun β hβ => ?_, fun x hx => ?_, fun x hx => Finset.filter_subset _ _, fun x hx => ?_,
      fun x hx => ?_,
    fun x hx b hb => ?_, fun x hx b hb s hss => ?_⟩
  · -- every good leaf is in a star
    obtain ⟨n1, z, hz, X⟩ := atZero H N0 hℓ
    by_cases hzI : z ∈ I
    · exact .inl ⟨z, mJ.2 hzI, mAx.2 ⟨n1, X⟩⟩
    · exact .inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hz, hzI, n1, X⟩)
  · obtain ⟨n1, κ1, X1⟩ := mAx.1 hb
    obtain ⟨-, κ2, X2⟩ := mAx.1 hb'
    exact mid_uniq W.nest (W.mrk 0) W.cov n1 (S.sub (mJ.1 hx)) (S.sub (mJ.1 hy)) X1 X2
  · -- outer stars, 8.2
    obtain ⟨z, hz, hzI, n1, X⟩ := (Finset.mem_filter.1 hβ).2
    obtain ⟨t', e1, e2⟩ := tm (150 * b₀) (by omega)
    have h1 := outer_le W.nest (W.tm (150 * b₀ * p)) (W.mrk _).sur W.cov X0 K0 hk S.deg (H.met _ _
        e1) (H.leaf _ _ e1 e2) (fun ℓ _ w y y' b b' h1 h2 => AtT.uniq (W := W) h1 h2)
        rfl hz (S.out z hz hzI) n1 X
    rw [add_zero] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg ?_ hκ))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith [K0, Nat.cast_nonneg (α := ℝ) b₀]
  · -- the weight of a star
    have h1 := star_le W.nest (W.mrk 0) W.cov X0 hk (S.sub (mJ.1 hx)) (S := Ax x)
        fun a ha => mAx.1 ha
    rwa [S.num x (mJ.1 hx)] at h1
  · -- the arcs between neighbours
    have hxZ := S.sub (mJ.1 hx)
    set φ : Fin D.m → ZMod p := fun b => if (A b).f = (A b).e + t₀ then (A b).e else (A b).f with hφ
    have h1 : ((NB x).image φ).card = (NB x).card := Finset.card_image_of_injOn fun b hb b' hb' e
        => by
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      obtain ⟨b3, b4⟩ := Finset.mem_filter.1 hb'
      obtain ⟨-, κ1, X1⟩ := mAx.1 b1
      obtain ⟨-, κ2, X2⟩ := mAx.1 b3
      refine arcUniq (W := W) hxZ X1 X2 ?_
      simp only [hφ] at e
      split_ifs at e with e1 e2 e2
      · exact .inl ⟨e, by rw [e1, e2, e]⟩
      · exact .inr ⟨e, by rw [e1, b4.resolve_left e2, e]⟩
      · exact .inr ⟨by rw [b2.resolve_left e1, e2, e], e⟩
      · exact .inl ⟨by rw [b2.resolve_left e1, b4.resolve_left e2, e], e⟩
    rw [← h1, ← S.num x (mJ.1 hx), ← ncard_coe_finset]
    refine ncard_le_ncard (fun j hj => ?_) (toFinite _)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    have h2 := adj hxZ (mAx.1 (Finset.mem_filter.1 hb).1)
    simp only [hφ, mem_ofPred_eq]; split_ifs; exacts [h2.1, h2.2]
  · -- 9.2
    have hxI := mJ.1 hx
    have hle : t₀ + Lq p q ≤ N := by have := S.t_le; have : 1 * p ≤ (150 * b₀ + s₀
        + 1) * p := Nat.mul_le_mul_right p (by omega); omega
    obtain ⟨y₀, y1, y2⟩ := star t₀ x
    have e1 : t₀ + (N - t₀) = N := by omega
    have e2 : Lq p q ≤ N - t₀ := by omega
    have h1 := inner_le W.nest (W.tm t₀) W.cov X0 (H.met _ _ e1) (H.leaf _ _ e1 e2)
        (fun ℓ _ w y y' b b' h1 h2 => AtT.uniq (W := W) h1 h2) (S.sub hxI) (S.fix x hxI).1 y1 y2
        (hAx' x) ∅ (by simp) 1 (G ∩ {ℓ | ℓ.1 ∈ Ax x \ NB x}) fun ℓ hℓ => ?_
    · simp only [mul_one, one_pow, Finset.sum_empty, mul_zero, add_zero] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hκ))
    · obtain ⟨hG, hℓ⟩ := hℓ
      have hℓ : ℓ.1 ∈ Ax x \ NB x := hℓ
      obtain ⟨m1, m2⟩ := Finset.mem_sdiff.1 hℓ
      have m3 := mAx.1 m1
      refine ⟨hG, m1, .inl ⟨le_rfl, ?_⟩⟩
      obtain ⟨a1, a2⟩ := adj (S.sub hxI) m3
      have hF : Θs 0 (ft fs 0 t₀ y₀) = x := by rw [← (W.tm t₀).semi _ y1, y2, (S.fix x hxI).1]
      obtain ⟨s, u, e, k7, k8, k9⟩ := visit W.nest (W.tm t₀)
        W.cov (H.leaf _ _ e1 e2 ℓ hG) y1 (by rw [hF]; exact S.sub hxI)
        (by rw [y2]; exact sep_of_adj W.nest (S.sub hxI) m3.1 a1 a2)
      obtain ⟨b', hb'⟩ := H.rel _ _ e1 ℓ hG (s, u) y₀ k7 (by rw [hF]; exact S.sub hxI) e k8 k9
      by_contra hno
      -- one piece only: it crosses
      have h3 := k1 _ e1 e2 x hxI ℓ hG m3 y₀ y1 y2 _ b' hb' fun w' b'' h4 => by
        by_contra h5; exact hno ⟨w', (s, u), b'', b', h5, h4, hb'⟩
      have h4 := hb'.sp W.cov
      rw [SP, hF] at h4
      rcases S.turn x hxI _ _ a1 a2 m3.1 with h5 | h5 | h5
      · exact m2 (Finset.mem_filter.2 ⟨m1, .inl h5⟩)
      · exact m2 (Finset.mem_filter.2 ⟨m1, .inr h5⟩)
      · exact k2 x (S.sub hxI) ℓ.1 b' m3 ⟨h4.1, h4.2.2.2⟩ _ _ h5 h3
  · obtain ⟨b1, -⟩ := Finset.mem_filter.1 hb
    exact ⟨(mAx.1 b1).1, k5 x (mJ.1 hx) b (mAx.1 b1)⟩
  · -- 10.1
    have hxI := mJ.1 hx
    have s1 : 1 ≤ s := by rcases hss with rfl | rfl; exacts [le_rfl, hs]
    have s2 : s ≤ s₀ := by rcases hss with rfl | rfl; exacts [hs, le_rfl]
    obtain ⟨t', e1, e2⟩ := tm s (by omega)
    obtain ⟨y₀, y1, y2⟩ := star (s * p) x
    have b1 := mAx.1 (Finset.mem_filter.1 hb).1
    obtain ⟨Pt, p1, p2⟩ := k6 s t' s1 e1 e2 x hxI b b1
    refine ⟨Pt, p1, fun ϑ t0 t1 => ?_⟩
    choose Y c1 c2 c3 using k3 s
    set B : Finset (ZMod p) := Finset.univ.filter fun j => Gr.Adj r a θ Z x j with hB
    set Q := islQ (SP r Z (U (s * p)) (Θs 0) (ft fs 0 (s * p)) A) B Y with hQ
    have h1 := inner_le W.nest (W.tm (s * p)) W.cov X0 (H.met _ _ e1) (H.leaf _ _ e1 e2)
        (fun ℓ _ w y y' b b' h1 h2 => AtT.uniq (W := W) h1 h2) (S.sub hxI) (fixp x hxI s)
        y1 y2 (hAx' x) Q (fun k hk => (mem_islQ.1 hk).1) (ENNReal.ofReal ϑ)
      {ℓ | ℓ ∈ G ∧ ℓ.1 = b ∧ ¬ ∀ c, Pw.Leaf (fun w => P (A b).e (E.Φ (b, true) w))
          ℓ.2 c → ∃ g u v, Good U C fs is (s * p) (A b) Pt c g u v} fun ℓ hℓ => ?_
    · have h2 : ∑ k ∈ Q, ENNReal.ofReal (D.XH k.2) ≤ ENNReal.ofReal (D₀ b₀ * K₀) := by
        refine (islQ_le X0 c1 c2 hk).trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 : B.card ≤ b₀ := by rw [← S.num x hxI, ← ncard_coe_finset] at *; exact (by simp
            [hB] : ((B : Set (ZMod p)).ncard) = _).le.trans (S.deg x (S.sub hxI))
        have h4 : (B.card : ℝ) ≤ b₀ := by exact_mod_cast h3
        have h5 : (2 : ℝ) ^ s ≤ 2 ^ (4 * b₀ + 4) := pow_le_pow_right₀ one_le_two (by omega)
        calc (B.card : ℝ) * (2 ^ s * (2 * K₀)) ≤ b₀ * (2 ^ (4 * b₀ + 4) * (2 * K₀)) := by gcongr
          _ = _ := by rw [D₀]; ring
      rw [mul_zero, add_zero] at h1
      rw [ENNReal.ofReal_mul zero_le_two, show ENNReal.ofReal 2 = 2 by simp]
      refine h1.trans ?_
      have h6 : 0 ≤ D₀ b₀ * K₀ := mul_nonneg (by rw [D₀]; positivity) K0
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun a _ => X0 a) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow t0.le]
      exact add_le_add le_rfl ((mul_le_mul' le_rfl h2).trans le_self_add)
    · obtain ⟨hG, h2, h3⟩ := hℓ
      refine ⟨hG, h2 ▸ (Finset.mem_filter.1 hb).1, ?_⟩
      by_cases h4 : ∀ w y b', AtT r Z U C fs is Θs A W.hp (s * p) t' (l ℓ) w y b' → y = y₀
      · refine .inl ⟨by simpa using t1, ?_⟩
        by_contra h5
        refine h3 (p2 ℓ hG h2 y₀ y1 y2 h4 fun w w' b₁ b₂ h6 h7 => ?_)
        by_contra h8; exact h5 ⟨w, w', b₁, b₂, h8, h6, h7⟩
      · push Not at h4
        obtain ⟨w, y, b', h5, h6⟩ := h4
        obtain ⟨w', y', b'', h7, h8, i, h9, h10⟩ := k4 s t' s1 e1 e2 x hxI ℓ hG (h2 ▸ b1)
            y₀ y1 y2 w y b' h5 h6
        exact .inr ⟨w', y', b'', h7, h8, mem_islQ.2 ⟨h7.sp W.cov, i, Finset.mem_filter.2
            ⟨Finset.mem_univ _, h9⟩, c3 i b'' y' (h7.sp W.cov) h10⟩⟩
end
end MLC.Nc
