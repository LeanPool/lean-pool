/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcT
public import LeanPool.MandelbrotLocalConnectivity.WdH
public import LeanPool.MandelbrotLocalConnectivity.NcS

/-!
# The squeeze: `Sqz ⟹ AL`

`notes-review/AL-blueprint-C.md`, S6; `AL-proof.md`, 9.1-10.1, the numbers. For all `J`.

* `Sqz`: what the stars give for one tower and its canonical rectangles: the inner stars `I` and
  their arcs `Ax`, the arcs `NB` between neighbours, the arcs `O` of the outer stars, the good
  leaves `G`.
* `sum_XH_ge`: the total weight. For `J = 0` the vertical weight is `≤ 2π`, for `J ≥ 1` it is `≤
  K` and `p ≥ 100`.
* `al_of_sqz`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd MLC.CanonProof MLC.Funnel MLC.Surf MLC.Tw MLC.Fl

/-! ## 1. Slices -/
section
variable {m : ℕ} {X : Fin m → ℝ}

/-- the mass of `E` in the arc `a` -/
noncomputable def sl (X : Fin m → ℝ) (E : Set (Fin m × ℝ)) (a : Fin m) : ℝ :=
  (volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a))).toReal

lemma sl_fin (E : Set (Fin m × ℝ)) (a : Fin m) :
    volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt (by simp)).ne

lemma sl_nonneg (E : Set (Fin m × ℝ)) (a : Fin m) : 0 ≤ sl X E a := ENNReal.toReal_nonneg

lemma sl_of (E : Set (Fin m × ℝ)) (a : Fin m) :
    ENNReal.ofReal (sl X E a) = volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) :=
  ENNReal.ofReal_toReal (sl_fin E a)

lemma lm_sl (E : Set (Fin m × ℝ)) : lm X E = ENNReal.ofReal (∑ a, sl X E a) := by
  rw [lm_out, ENNReal.ofReal_sum_of_nonneg fun a _ => sl_nonneg E a]
  exact Finset.sum_congr rfl fun a _ => (sl_of E a).symm

lemma lm_arcs (E : Set (Fin m × ℝ)) (S : Finset (Fin m)) :
    lm X (E ∩ {ℓ | ℓ.1 ∈ S}) = ENNReal.ofReal (∑ a ∈ S, sl X E a) := by
  classical
  rw [lm_sl, ← Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_]
  · congr 1; refine Finset.sum_congr rfl fun a ha => ?_
    rw [sl, sl]; congr 2; ext x; simp [ha]
  · rw [sl, show Prod.mk a ⁻¹' (E ∩ {ℓ : Fin m × ℝ | ℓ.1 ∈ S}) = ∅ by ext x; simp [ha]];
    simp

lemma sl_le (E : Set (Fin m × ℝ)) (a : Fin m) : volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) ≤ lm X E :=
    by
  rw [lm_out]; exact
    Finset.single_le_sum (f := fun a => volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)))
      (fun _ _ => zero_le) (Finset.mem_univ a)

lemma sl_le_X (h : ∀ a, 0 ≤ X a) (E : Set (Fin m × ℝ)) (a : Fin m) : sl X E a ≤ X a := by
  refine ENNReal.toReal_le_of_le_ofReal (h a) ((measure_mono inter_subset_right).trans ?_); simp

lemma X_le_sl (E : Set (Fin m × ℝ)) (a : Fin m) : X a ≤ sl X E a + sl X (Lv X \ E) a :=
  by
  have hcover : Ioo 0 (X a) ⊆
      (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) ∪ (Prod.mk a ⁻¹' (Lv X \ E) ∩ Ioo 0 (X a)) := by
    intro x hx
    by_cases h : (a, x) ∈ E
    · exact .inl ⟨h, hx⟩
    · exact .inr ⟨⟨hx, h⟩, hx⟩
  have h1 := (measure_mono (μ := volume) hcover).trans (measure_union_le _ _)
  rw [Real.volume_Ioo, sub_zero, ← sl_of, ← sl_of, ←
    ENNReal.ofReal_add (sl_nonneg _ _) (sl_nonneg _ _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sl_nonneg _ _) (sl_nonneg _ _))).1 h1
end

/-! ## 2. The statement -/

/--
the number of `AL-proof.md`, 10.1: twice the weight at `≤ b` flowers, times the number `2^s` of
lifts at one island, `s ≤ s₀ ≤ 4 b + 4`
-/
noncomputable def D₀ (b : ℕ) : ℝ :=
  2 * b * 2 ^ (4 * b + 4)

/--
**What the stars give.** `N` is the time of the exceptional set, `s₀` the second time of `Wave`,
`κ` a constant.
-/
structure Sqz {p : ℕ} [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
    (fs is : ℕ → ℂ → ℂ) {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
    (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53) (E : D.Quads h P) (b s₀ N : ℕ) (K κ : ℝ)
    (A : Fin D.m → Arc P h) (I : Finset ℂ) (Ax NB : ℂ → Finset (Fin D.m))
    (O : Finset (Fin D.m)) (G : Set (Fin D.m × ℝ)) (q₁ : ℕ) : Prop where
  rect : ∀ a, Rect (A a) (D.XH a) (E.Φ (a, true))
  sub : G ⊆ Lv D.XH
  mass :
    lm D.XH (Lv D.XH \ G) ≤ lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬Ct.Full is N D ℓ} + ENNReal.ofReal κ
  one : 1 ≤ q₁
  le : q₁ ≤ b
  num : I.card * q₁ = p
  cov : ∀ ℓ ∈ G, (∃ x ∈ I, ℓ.1 ∈ Ax x) ∨ ℓ.1 ∈ O
  dis : ∀ x ∈ I, ∀ y ∈ I, ∀ a, a ∈ Ax x → a ∈ Ax y → x = y
  out : ∀ a ∈ O, lm D.XH (G ∩ {ℓ | ℓ.1 = a}) ≤ ENNReal.ofReal (K / 150 + κ)
  star : ∀ x ∈ I, ∑ a ∈ Ax x, D.XH a ≤ q₁ * K
  nb : ∀ x ∈ I, NB x ⊆ Ax x
  nb_card : ∀ x ∈ I, (NB x).card ≤ q₁
  two :
    ∀ x ∈ I,
      lm D.XH (G ∩ {ℓ | ℓ.1 ∈ Ax x}) + 2 * lm D.XH (G ∩ {ℓ | ℓ.1 ∈ Ax x \ NB x}) ≤
        ENNReal.ofReal (∑ a ∈ Ax x, D.XH a + κ)
  ne :
    ∀ x ∈ I,
      ∀ a ∈ NB x,
        (A a).e ≠ (A a).f ∧
          (L 0 (A a).e ∩ L 0 (A a).f).Nonempty ∧
            NearS (A a) (P (A a).e) (L 0 (A a).e) (L 0 (A a).f)
  lift :
    ∀ x ∈ I,
      ∀ a ∈ NB x,
        ∀ s,
          s = 1 ∨ s = s₀ →
            ∃ Pt,
              Lifted U C L fs (s * p) (A a) Pt ∧
                ∀ ϑ : ℝ,
                  0 < ϑ →
                    ϑ ≤ 1 →
                      lm D.XH (G ∩ {ℓ | ℓ.1 ∈ Ax x}) +
                          ENNReal.ofReal (2 * ϑ) *
                            lm D.XH
                              {ℓ |
                                ℓ ∈ G ∧
                                  ℓ.1 = a ∧
                                    ¬∀ c,
                                        Pw.Leaf (fun w => P (A a).e (E.Φ (a, true) w)) ℓ.2
                                            c →
                                          ∃ g u v,
                                            Good U C fs is (s * p) (A a) Pt c g u v} ≤
                        ENNReal.ofReal (∑ a ∈ Ax x, D.XH a + (ϑ ^ 2 * (D₀ b * K) + 3 * κ))

/--
`AL` for the towers with a base `J` that satisfies `𝒥`; `Wd.AL` is the case `𝒥 = True` (`al_iff`)
-/
def ALon (𝒥 : ℕ → Prop) : Prop :=
  ∀ (b : ℕ) (δ : ℝ),
    0 < δ →
      δ < 1 →
        ∃ (T : ℕ) (δ₁ : ℝ),
          0 < δ₁ ∧
            ∀ m : ℕ,
              ∃ K₀ : ℝ,
                ∀ (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
                  Lvs b c n t t' ρ y →
                    ∀ (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
                      (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ),
                      𝒥 J →
                        Stage c n J l p U C L Y pr fs is →
                          100 ≤ p ∨ J = 0 →
                            p ≤ b ^ m →
                              ∀ (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ)
                                (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53)
                                (E : D.Quads h P) (K : ℝ),
                                K₀ ≤ K →
                                  Ready c n J p U C Y pr is h P D E T δ₁ K →
                                    ∃ (a : Arc P h) (W : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ),
                                      K / 6 ≤ W ∧
                                        Wave U C L fs is a W δ (s0 (n (l + 1) / n l)) Φ X

lemma al_iff : ALon (fun _ => True) ↔ AL := by simp only [ALon, AL, forall_const]

/--
**The star package**: the statement that is left for `AL`. The numbers are chosen in the order
`b`; `T`; `m`; `κ`.
-/
def SqzEx (𝒥 : ℕ → Prop) : Prop :=
  ∀ b : ℕ,
    ∃ T : ℕ,
      ∀ m : ℕ,
        ∃ κ : ℝ,
          0 ≤ κ ∧
            ∀ (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
              Lvs b c n t t' ρ y →
                ∀ (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
                  (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ),
                  𝒥 J →
                    Stage c n J l p U C L Y pr fs is →
                      p ≤ b ^ m →
                        ∀ (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ)
                          (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53) (E : D.Quads h P)
                          (δ₁ K : ℝ),
                          2 ≤ K →
                            Ready c n J p U C Y pr is h P D E T δ₁ K →
                              ∃ A I Ax NB O G q₁,
                                Sqz U C L fs is D E b (s0 (n (l + 1) / n l)) (T * p) K κ A I
                                  Ax NB O G q₁

/-! ## 3. The total weight -/

theorem sum_XH_ge {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (H : Lvs b c n t t' ρ y) {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ}
    {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}
    (Z : Stage c n J l p U C L Y pr fs is) (hp : 100 ≤ p ∨ J = 0) {h : ZMod p → ℝ}
    {P : ZMod p → ℂ → ℂ} {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
    {T : ℕ} {δ₁ K : ℝ} (hK : 0 ≤ K) (R : Ready c n J p U C Y pr is h P D E T δ₁ K) :
    6 / 25 * (p * K) - (27 * p + 4) ≤ ∑ a, D.XH a :=
  by
  have hY : ∀ i, C 0 i ⊆ Y 0 := fun i z hz => by rw [Z.fl] at hz; exact hz.1
  obtain ⟨w, -, hw⟩ := Z.exists_out
  have hv : ∑ a, D.XV a ≤ 1 / 100 * (p * K) + 2 * π :=
    by
    rcases hp with hp | rfl
    · have h1 := R.out w hw
      obtain ⟨g, Q, E', F, rfl⟩ := hw
      have h2 := (sum_XV_le F D hY).trans h1
      have h3 : (100 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith [Real.pi_pos]
    · obtain ⟨g, Q, E', F, rfl⟩ := hw
      have h2 := sum_XV_le F D hY
      have h1 : Yk (f c)^[n (0 - 1)] (Base c n 0) 0 0 = {z | Gr c z = 0} :=
        by
        have := Yk_poly (Btt.Gr_M H.mem) 0
        simpa [Base, H.zero] using this
      have h3 : Uk (f c)^[n (0 - 1)] (Om c 0) 0 = Om c ((0 : ℕ) : ℝ) := by
        rw [Nat.cast_zero]; rfl
      have h4 : Kk (f c)^[n (0 - 1)] (Base c n 0) 0 = {z | Gr c z = 0} := by simp [Kk, Base]
      rw [h1, h3, h4] at F
      have h5 := gr_height H.mem 0 F
      rw [pow_zero, mul_one] at h5
      have : 0 ≤ (p : ℝ) * K := by positivity
      linarith
  have h1 := D.err
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_fiberwise, Finset.sum_fiberwise, Finset.sum_fiberwise] at h1
  have h2 : (p : ℝ) * (K / 2) ≤ ∑ i, 1 / h i :=
    by
    have :=
      Finset.card_nsmul_le_sum Finset.univ (fun i => 1 / h i) (K / 2) fun i _ => R.lo i
    rwa [nsmul_eq_mul, Finset.card_univ, ZMod.card] at this
  have := Real.pi_lt_four
  have : (0 : ℝ) ≤ p := by positivity
  have : 0 ≤ (p : ℝ) * K := by positivity
  linarith

/-! ## 4. The arc -/

/-- **One tower.** `B ≥ b`, `β` is the `δ₁` of `Ready`. -/
theorem sqz_wave {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
    {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53}
    {E : D.Quads h P} {b s₀ N q₁ : ℕ} {K κ c₀ β ϑ δ : ℝ}
    {A : Fin D.m → Arc P h} {I : Finset ℂ} {Ax NB : ℂ → Finset (Fin D.m)} {O : Finset (Fin D.m)}
        {G : Set (Fin D.m × ℝ)} (S : Sqz U C L fs is D E b s₀ N K κ A I Ax NB O G q₁) (X0 : ∀ a,
        0 < D.XH a)
    (hκ : 0 ≤ κ) (hK : 0 < K) (tot : 6 / 25 * (p * K) - c₀ ≤ ∑ a, D.XH a) (hc₀ : 0 ≤ c₀)
        (esc : lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬ Ct.Full is N D ℓ} ≤ ENNReal.ofReal (β * (p * K)))
        (hβ : 0 < β) (hβb : 100 * b * β ≤ 1 / 50)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hδ : 0 < δ) (e1 : 100 * b * β ≤ ϑ * (δ / 96)) (e2 : ϑ * D₀ b ≤ δ /
        96) (hK' : 100 * (c₀ + κ + 3 * p * κ + κ / (100 * β) + κ) ≤ K) (hK'' : 36 * κ ≤ ϑ * δ * K) :
    ∃ (a : Arc P h) (W : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ), K / 6 ≤ W ∧ Wave U C L fs is a W δ s₀ Φ X := by
  classical
  have X0' : ∀ a, 0 ≤ D.XH a := fun a => (X0 a).le
  have hp : 1 ≤ p := NeZero.one_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  set g := sl D.XH G with hg
  set d := sl D.XH (Lv D.XH \ G) with hd
  have g0 : ∀ a, 0 ≤ g a := sl_nonneg G
  have d0 : ∀ a, 0 ≤ d a := sl_nonneg _
  have bad : ∑ a, d a ≤ β * (p * K) + κ := by
    have h1 := S.mass.trans (add_le_add esc le_rfl)
    rw [lm_sl, ← ENNReal.ofReal_add (by positivity) hκ] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have out : ∀ a ∈ O, g a ≤ K / 150 + κ := fun a ha => by
    have h1 := S.out a ha
    have h2 := lm_arcs (X := D.XH) G {a}
    simp only [Finset.mem_singleton, Finset.sum_singleton] at h2
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have cov : ∀ a, 0 < g a → (∃ x ∈ I, a ∈ Ax x) ∨ a ∈ O := fun a ha => by
    by_contra hc
    have h1 : Prod.mk a ⁻¹' G = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hc (S.cov _ hx)
    rw [hg, sl, h1] at ha; simp at ha
  have two : ∀ x ∈ I, ∑ a ∈ Ax x, g a + 2 * ∑ a ∈ Ax x \ NB x, g a ≤ ∑ a ∈ Ax x, D.XH a + κ :=
      fun x hx => by
    have h1 := S.two x hx
    rw [lm_arcs, lm_arcs, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul
        zero_le_two, ← ENNReal.ofReal_add (Finset.sum_nonneg fun a _ => g0 a) (mul_nonneg
        zero_le_two (Finset.sum_nonneg fun a _ => g0 a))] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun a _ => X0' a) hκ)).1 h1
  obtain ⟨x, hx, a, ha, h1, h2, h3⟩ := pick (q₁ := q₁) (b := b) (T := fun x => ∑ a ∈ Ax x \ NB x,
      g a) hp S.one S.le hβ hβb hκ hκ g0 d0 (sl_le_X X0' G) (X_le_sl G) ((O.card_le_univ.trans (by
      simp)).trans D.card) S.num tot bad cov S.dis out S.star S.nb S.nb_card (fun _ _ => le_rfl)
      two hK' hc₀ hK
  -- the arc
  set W := D.XH a with hW
  have hWK : K / 6 ≤ W := h1.trans (sl_le_X X0' G a)
  obtain ⟨n1, n2, n3⟩ := S.ne x hx a ha
  have l1 := S.lift x hx a ha
  choose! Pt l2 l3 using l1
  set F : ℕ → Set (Fin D.m × ℝ) := fun s => {ℓ | ℓ ∈ G ∧ ℓ.1 = a ∧ ¬ ∀ c, Pw.Leaf (fun w => P (A
      a).e (E.Φ (a, true) w)) ℓ.2 c → ∃ g u v, Good U C fs is (s * p) (A a) (Pt s) c g u v} with hF
  -- the bad leaves of one time
  have h4 : ∀ s, s = 1 ∨ s = s₀ → lm D.XH (F s) ≤ ENNReal.ofReal (δ * K / 48 + 3 * κ / (2 * ϑ)) :=
      fun s hs => by
    have k1 := l3 s hs ϑ hϑ hϑ1
    have k0 : ∑ a ∈ Ax x, D.XH a + (ϑ ^ 2 * (D₀ b * K) + 3 * κ) ≤ ∑ a ∈ Ax x, g a + 2 * ϑ * (δ * K
        / 48 + 3 * κ / (2 * ϑ)) := by
      have k2 : 100 * b * β * K ≤ ϑ * (δ / 96) * K := mul_le_mul_of_nonneg_right e1 hK.le
      have k3 : ϑ * (ϑ * D₀ b) * K ≤ ϑ * (δ / 96) * K := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left e2 hϑ.le) hK.le
      have k4 : 2 * ϑ * (3 * κ / (2 * ϑ)) = 3 * κ := by field_simp
      nlinarith
    have k5 := k1.trans (ENNReal.ofReal_le_ofReal k0)
    rw [lm_arcs, ENNReal.ofReal_add (Finset.sum_nonneg fun a _ => g0 a) (by positivity)] at k5
    have k6 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 k5
    rw [ENNReal.ofReal_mul (p := 2 * ϑ) (by positivity)] at k6
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hϑ) ENNReal.ofReal_ne_top).1 k6
  refine ⟨A a, W, E.Φ (a, true), {y | y ∈ Ioo 0 W ∧ (a, y) ∈ G ∧ ∀ s, s = 1 ∨ s = s₀ → (a, y)
      ∉ F s}, hWK, n1, n2, S.rect a, n3, fun y hy => hy.1, ?_, fun s hs => ⟨Pt s, l2 s hs,
      fun y hy c hc => ?_⟩⟩
  · have k1 : Ioo 0 W \ {y | y ∈ Ioo 0 W ∧ (a, y) ∈ G ∧ ∀ s, s = 1 ∨ s = s₀ → (a, y) ∉ F s}
      ⊆ (Prod.mk a ⁻¹' (Lv D.XH \ G) ∩ Ioo 0 W) ∪ ((Prod.mk a ⁻¹' F 1 ∩ Ioo 0 W) ∪ (Prod.mk a ⁻¹'
      F s₀ ∩ Ioo 0 W)) := by
      rintro y ⟨hy, hy'⟩
      by_cases k2 : (a, y) ∈ G
      · by_cases k3 : (a, y) ∈ F 1
        · exact .inr (.inl ⟨k3, hy⟩)
        · by_cases k4 : (a, y) ∈ F s₀
          · exact .inr (.inr ⟨k4, hy⟩)
          · exact absurd ⟨hy, k2, by rintro s (rfl | rfl); exacts [k3, k4]⟩ hy'
      · exact .inl ⟨⟨hy, k2⟩, hy⟩
    have k5 : d a ≤ ϑ * (δ / 96) * K := ((Finset.single_le_sum (f := d) (fun a _ => d0 a)
        (S.nb x hx ha)).trans h2).trans (mul_le_mul_of_nonneg_right e1 hK.le)
    have k6 : ϑ * (δ / 96) * K ≤ δ * K / 96 := by
      have : 0 ≤ δ * K := by positivity
      nlinarith
    have k7 : 3 * κ / (2 * ϑ) ≤ δ * K / 24 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    refine (measure_mono k1).trans ((measure_union_le _ _).trans ((add_le_add (sl_of (X := D.XH)
        _ a).ge ((measure_union_le _ _).trans (add_le_add ((sl_le _ a).trans (h4 1 (.inl rfl)))
        ((sl_le _ a).trans (h4 s₀ (.inr rfl)))))).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (d0 a)
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : δ * (K / 6) ≤ δ * W := mul_le_mul_of_nonneg_left hWK hδ.le
    have hd' : sl D.XH (Lv D.XH \ G) a ≤ δ * K / 96 := k5.trans k6
    linarith
  · by_contra hc'
    exact hy.2.2 s hs ⟨hy.2.1, rfl, fun hh => hc' (hh c hc)⟩

/-- **`AL` from the star package.** -/
theorem al_of_sqz {𝒥 : ℕ → Prop} (H : SqzEx 𝒥) : ALon 𝒥 :=
  by
  intro b δ hδ hδ1
  obtain ⟨T, H⟩ := H b
  have hD : 0 ≤ D₀ b := by rw [D₀]; positivity
  set ϑ : ℝ := min 1 (δ / (96 * (D₀ b + 1))) with hϑ
  have t0 : 0 < ϑ := lt_min one_pos (by positivity)
  have t1 : ϑ ≤ 1 := min_le_left _ _
  have t2 : ϑ * D₀ b ≤ δ / 96 :=
    by
    have : ϑ * (D₀ b + 1) ≤ δ / 96 := by
      calc
        _ ≤ δ / (96 * (D₀ b + 1)) * (D₀ b + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = _ := by field_simp
    nlinarith
  set β : ℝ := min (1 / 50) (ϑ * (δ / 96)) / (100 * (b + 1)) with hβ
  have b0 : 0 < β := div_pos (lt_min (by norm_num) (by positivity)) (by positivity)
  have b1 : 100 * b * β ≤ min (1 / 50) (ϑ * (δ / 96)) :=
    by
    have e : 100 * ((b : ℝ) + 1) * β = min (1 / 50) (ϑ * (δ / 96)) := by rw [hβ]; field_simp
    nlinarith
  refine ⟨T, β, b0, fun m => ?_⟩
  obtain ⟨κ, hκ, H⟩ := H m
  set M : ℝ := (b : ℝ) ^ m with hM
  refine
    ⟨2 + 100 * (27 * M + 4 + κ + 3 * M * κ + κ / (100 * β) + κ) + 36 * κ / (ϑ * δ),
      fun c n t t' ρ y Hl J l p _ U C L Y pr fs is hJ Z hp hpm h P D E K hK R => ?_⟩
  have m0 : 0 ≤ M := by positivity
  have k1 : 0 ≤ κ / (100 * β) := by positivity
  have k2 : 0 ≤ 36 * κ / (ϑ * δ) := by positivity
  have k3 : 0 ≤ M * κ := by positivity
  have hpM : (p : ℝ) ≤ M := by rw [hM]; exact_mod_cast hpm
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have k4 : p * κ ≤ M * κ := mul_le_mul_of_nonneg_right hpM hκ
  have K2 : 2 ≤ K := by linarith
  obtain ⟨A, I, Ax, NB, O, G, q₁, S⟩ :=
    H c n t t' ρ y Hl J l p U C L Y pr fs is hJ Z hpm h P D E β K K2 R
  refine
    sqz_wave (c₀ := 27 * p + 4) (β := β) (ϑ := ϑ) S R.pos hκ (by linarith)
      (sum_XH_ge Hl Z hp (by linarith) R) (by positivity) R.esc b0
      (b1.trans (min_le_left _ _)) t0 t1 hδ (b1.trans (min_le_right _ _)) t2 (by linarith)
      ?_
  have k5 : 36 * κ / (ϑ * δ) ≤ K := by linarith
  rw [div_le_iff₀ (by positivity)] at k5
  linarith
end MLC.Nc
