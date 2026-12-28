/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcX
public import LeanPool.MandelbrotLocalConnectivity.NcY
public import LeanPool.MandelbrotLocalConnectivity.WdH

/-!
# `Wd.AL` from the markings and two statements on stars

`notes-review/AL-blueprint-C.md`, section 3.

* `MarkS 𝒥`: the markings of a tower (T14), for the bases `J` with `𝒥 J`. `markEx`: with
  `strs_chain` they give all hypotheses on the centers.
* `Geo₂`: `NoCross` and `FirstOut`, the statements that are left, for any tower. (`OnePc`,
  `IslCount`, `NearAt`, `GoodAt`: `NcX`.)
* `al_zero`: `AL` for `J = 0`; `al_all`: `AL`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn MLC.Wd
  MLC.FinOrb MLC.Delay

/--
**The markings of a tower** (T14). `d` is the renormalized parameter of `Fl.stage_down`, `M = l -
(J - 1)` the level of the period `p` in its chain.
-/
def MarkS (𝒥 : ℕ → Prop) : Prop :=
  ∀ (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
    Lvs b c n t t' ρ y →
      ∀ (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ)
        (pr fs is : ℕ → ℂ → ℂ),
        𝒥 J →
          Stage c n J l p U C L Y pr fs is →
            ∃ (d : ℂ) (n' : ℕ → ℕ) (s s' : ℕ → ℝ) (σ v : ℕ → ℂ) (M q : ℕ) (_ : NeZero q) (K
              : Pt p q → Set ℂ) (θ : Pt p q → ℝ) (Θs : ℕ → ℂ → ℂ),
              Lvs b d n' s s' σ v ∧
                1 ≤ M ∧
                  p = n' M ∧
                    q * p = n' (M + 1) ∧
                      Nest d (Btt.Rb d) p q K (fun j => (f d)^[(j - 1).val] (v (M + 1))) θ
                          (Cen d (M + 1) v) ∧
                        (∀ k, Bornology.IsBounded (U k)) ∧
                          Pair d (Btt.Rb d) K (fun j => (f d)^[(j - 1).val] (v (M + 1))) θ
                              (U 0) (U 1) (C 0) (C 1) (Θs 0) (Θs 1) (fs 0) (is 0) ∧
                            (∀ t, Mrk K (U t) (C t) (Θs t)) ∧
                              (∀ t, Tm d K t (U 0) (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)) ∧
                                Lvl d (Btt.Rb d) (fun j => (f d)^[(j - 1).val] (v (M + 1)))
                                  θ (Cen d (M + 1) v) {z | ∃ i, z = (f d)^[i] (v M)} (Θs 0)
                                  (L 0)

/-- all hypotheses on the centers -/
theorem markEx {𝒥 : ℕ → Prop} (hM : MarkS 𝒥) (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ)
    (ρ y : ℕ → ℂ) (Hl : Lvs b c n t t' ρ y) (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ)
    (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) (hJ : 𝒥 J)
    (S : Stage c n J l p U C L Y pr fs is) :
    ∃ (q : ℕ) (_ : NeZero q) (d : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ)
      (θ : Pt p q → ℝ) (Z I : Set ℂ) (Θs : ℕ → ℂ → ℂ) (q₁ t₀ : ℕ),
      2 ≤ q ∧
        q ≤ b ∧
          Nest d r p q K a θ Z ∧
            (∀ k, Bornology.IsBounded (U k)) ∧
              Pair d r K a θ (U 0) (U 1) (C 0) (C 1) (Θs 0) (Θs 1) (fs 0) (is 0) ∧
                (∀ t, Mrk K (U t) (C t) (Θs t)) ∧
                  (∀ t, Tm d K t (U 0) (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)) ∧
                    Strs d r a θ Z I b q₁ t₀ ∧ Lvl d r a θ Z I (Θs 0) (L 0) :=
  by
  obtain ⟨d, n', s, s', σ, v, M, q, _, K, θ, Θs, H', hM1, hp, hq, h1, h2, h3, h4, h5, h6⟩ :=
    hM b c n t t' ρ y Hl J l p U C L Y pr fs is hJ S
  obtain ⟨t₀, X⟩ :=
    strs_chain (H'.ch (M + 1) (by omega)) (by omega) (fun k _ => H'.le k)
      (by simpa using hp) h1
  have hp0 : 0 < p := NeZero.pos p
  have a1 : n' M < n' (M + 1) := H'.mono (Nat.lt_succ_self M)
  have a2 := H'.le M
  rw [← hq, ← hp] at a1 a2
  refine ⟨q, ‹_›, d, _, K, _, θ, _, _, Θs, _, t₀, ?_,
    Nat.le_of_mul_le_mul_right a2 hp0, h1, h2, h3, h4, h5, X, h6⟩
  by_contra h
  have : q * p ≤ 1 * p := Nat.mul_le_mul_right p (by omega)
  omega

/-- **The statements on stars that are left**, for any tower -/
def Geo₂ : Prop :=
  ∀ (p q : ℕ) [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
    (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z I : Set ℂ) (U : ℕ → Set ℂ)
    (C L : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ) (Θs : ℕ → ℂ → ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53) (E : D.Quads h P)
    (A : Fin D.m → CanonProof.Arc P h) (W : Twr c r K a θ Z U C fs is Θs D E A)
    (b q₁ t₀ N : ℕ) (G : Set (Fin D.m × ℝ)) (l : Fin D.m × ℝ → ℝ → ℂ),
    Little U C L fs is →
      Strs c r a θ Z I b q₁ t₀ →
        Lvl c r a θ Z I (Θs 0) (L 0) →
          Gd W N G l → NoCross r a Z U C Θs A ∧ FirstOut r a θ Z I U C fs is Θs A W.hp N G l

/-- **The star package.** -/
theorem sqzEx {𝒥 : ℕ → Prop} (hM : MarkS 𝒥) (hG : Geo₂) : SqzEx 𝒥 := by
  classical
  intro b
  set T : ℕ := 150 * b + (4 * b + 4) + 1 + 2 * (3 * (b + 1) ^ 2 + b ^ 2) with hT
  refine ⟨T, fun m => ?_⟩
  set κf : ℕ → ℕ → ℝ := fun p q =>
    if h : p ≠ 0 ∧ q ≠ 0 then
      (have : NeZero p := ⟨h.1⟩;
        have : NeZero q := ⟨h.2⟩;
        massS p q (T * p)).toReal
    else 0 with
    hκf
  have κ0 : ∀ p q, 0 ≤ κf p q := fun p q => by
    simp only [hκf]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  refine
    ⟨∑ p ∈ Finset.range (b ^ m + 1), ∑ q ∈ Finset.range (b + 1), κf p q,
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => κ0 p q,
      fun c n t t' ρ y Hl J l p _ U C L Y pr fs is hJ S hpm h P D E δ₁ K₀ hK R => ?_⟩
  obtain ⟨q, _, d, r, K, a, θ, Z, I, Θs, q₁, t₀, q2, qb, m1, m2, m3, m4, m5, m6, m7⟩ :=
    markEx hM b c n t t' ρ y Hl J l p U C L Y pr fs is hJ S
  have hr :
    ∀ a, ∃ b : CanonProof.Arc P h, Is E b (a, true) ∧ Rect b (D.XH a) (E.Φ (a, true)) :=
    fun a => by
      obtain ⟨b, -, -, h1, h2⟩ := rect_of_listed R.listed R.pos (a, true)
      exact ⟨b, h1, h2⟩
  choose A a1 a2 using hr
  have hh : ∀ i, h i ≤ 1 := fun i => by
    have h1 := R.lo i
    have h2 := (R.cover i).pos
    rw [le_div_iff₀ h2] at h1; nlinarith
  have W : Twr d r K a θ Z U C fs is Θs D E A :=
    ⟨q2, m1, S.tower, m2, m3, m4, m5, R.cover, hh, R.listed, R.complete, R.pos, a1, a2⟩
  obtain ⟨G, l', H, mass⟩ := exists_gl W (T * p)
  obtain ⟨g2, g4⟩ :=
    hG p q d r K a θ Z I U C L fs is Θs h P D E A W b q₁ t₀ (T * p) G l' S.little m6 m7 H
  have g1 := onePc W m6 H; have g3 := islCount W S.little;
  have g5 := nearAt W m6 S.little m7; have g6 := goodAt W m6 S.little m7 H
  have hq0 : 0 < n (l + 1) / n l :=
    Nat.div_pos (Hl.mono.monotone (Nat.le_succ l)) (Hl.pos l)
  have hqb : n (l + 1) / n l ≤ b := Nat.div_le_of_le_mul (by rw [mul_comm]; exact Hl.le l)
  have s1 : s0 (n (l + 1) / n l) ≤ 4 * b + 4 := (Nat.mul_div_le _ _).trans (by omega)
  have s2 : 1 ≤ s0 (n (l + 1) / n l) := by have := (s0_spec hq0).2.1; omega
  have hLq : Lq p q ≤ 2 * (3 * (b + 1) ^ 2 + b ^ 2) * p := by rw [Lq, ← mul_assoc]; gcongr
  have hN : (150 * b + s0 (n (l + 1) / n l) + 1) * p + Lq p q ≤ T * p :=
    by
    have : (150 * b + s0 (n (l + 1) / n l) + 1) * p ≤ (150 * b + (4 * b + 4) + 1) * p :=
      Nat.mul_le_mul_right p (by omega)
    rw [hT, add_mul _ (2 * (3 * (b + 1) ^ 2 + b ^ 2)) p]; omega
  have hκ :
    massS p q (T * p) ≤
      ENNReal.ofReal (∑ p ∈ Finset.range (b ^ m + 1), ∑ q ∈ Finset.range (b + 1), κf p q) :=
    by
    have e : κf p q = (massS p q (T * p)).toReal := by simp only [hκf]; rw [dite_eq_left
        ⟨NeZero.ne p, NeZero.ne q⟩]
    rw [← ENNReal.ofReal_toReal (massS_ne_top p q (T * p)), ← e]
    refine ENNReal.ofReal_le_ofReal ?_
    exact
      (Finset.single_le_sum (f := fun q => κf p q) (fun q _ => κ0 p q)
            (Finset.mem_range.2 (by omega))).trans
        (Finset.single_le_sum (f := fun p => ∑ q ∈ Finset.range (b + 1), κf p q)
          (fun p _ => Finset.sum_nonneg fun q _ => κ0 p q) (Finset.mem_range.2 (by omega)))
  obtain ⟨I', Ax, NB, O, q₁, X⟩ :=
    sqz_of m6 H (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => κ0 p q) hK R.hi
      (mass.trans (add_le_add le_rfl hκ)) s2 s1 hN g1 g2 g3 g4 g5 g6
  exact ⟨A, I', Ax, NB, O, G, q₁, X⟩

/-- **`AL`** -/
theorem al_all (hM : MarkS fun _ => True) (hG : Geo₂) : Wd.AL := al_iff.1 (al_of_sqz (sqzEx hM hG))
end MLC.Nc
