/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdG
public import LeanPool.MandelbrotLocalConnectivity.ReA
public import LeanPool.MandelbrotLocalConnectivity.RgG
public import LeanPool.MandelbrotLocalConnectivity.FlK
public import LeanPool.MandelbrotLocalConnectivity.FlJ

/-!
# Width bounds from (AL), Theorem A′, counting and growth

`DL-depth.md`, section 5. **This file fixes the interfaces of the middle part.** What is still to
be proved is stated here as `Prop`s, and `bounded_of`, `bddW_of` prove the end result from them:

* `Growth`: `w_l ≤ 2π Δ^l` (`DL-frame.md`, section 2);
* `StageEx`: the towers over the bushes of level `J - 1` exist (`Bounds-blueprint.md`, A6d, A6e);
* `Ct.CountGoal 53`: no escape, on average (`DL-depth.md`, Lemma 4′);
* `AL`: the alignment statement (`AL-proof.md`);
* `WaveBd`: a wave gives a bound (`DL-depth.md`, Lemma 5 = Theorem A′).

Indices. `Lvs b c n …`: `c ∈ E_b`, `n 0 = 1`, and `n 1 < n 2 < …` are the periods of `c`. The
bushes of LEVEL `l` are `Bsh c (n l) (n (l + 1)) i`, `i` mod `n l`; their union is `Lit c (n (l +
1))`. `w_l` = the width at level `l`.
`Stage c n J l p U C L Y pr fs is`: the tower with base `J`, for the flowers of level `l ≥ 1`. For
`J ≥ 1` the base is the union of the bushes of level `j = J - 1`, `𝐟` is a lift of `f^{n j}` and
`p = n l / n j`. For `J = 0` the
base is the filled Julia set `K(f)`, and `𝐟` is a lift of `f`; so `p = n l`. (In `DL-depth.md`
this is the case `j = 0`, where the base is the bush of level `0`. With `K(f)` no tower has to be
constructed.)
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Wd
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl

/-! ## 1. The levels of a parameter -/

/-- `c ∈ E_b`, with the periods `n 1 < n 2 < …`, `n 0 = 1`, and the angles of the small copies -/
structure Lvs (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) : Prop where
  mem : c ∈ M
  mono : StrictMono n
  per : renPeriods c = range fun k => n (k + 1)
  le : ∀ k, n (k + 1) ≤ b * n k
  ch : ∀ N, 1 ≤ N → Nc.Chain c N n t t' ρ y

theorem exists_lvs {c : M} {b : ℕ} (hs : Wr.SatFrom 0 c)
    (hF : TuningData.FeigType (renPeriods c) b) : ∃ n t t' ρ y, Lvs b c n t t' ρ y :=
  by
  obtain ⟨n, t, t', ρ, y, h1, h2, h3, h4⟩ := exists_chain_feig hs hF
  exact ⟨n, t, t', ρ, y, c.property, h1, h2, h3, h4⟩

/-- `w` is the width at level `l` -/
def Wat (c : ℂ) (n : ℕ → ℕ) (l : ℕ) (w : ℝ) : Prop :=
  WidthAt (Vg c) (Lit c (n (l + 1))) (Bu c (n (l + 1))) w

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvs b c n t t' ρ y)
include H

lemma Lvs.zero : n 0 = 1 := (H.ch 1 le_rfl).zero
lemma Lvs.pos (l : ℕ) : 0 < n l :=
  Nat.pos_of_ne_zero (chain_pos (H.ch (l + 1) (by omega)) (Nat.lt_succ_self l)).out
lemma Lvs.dvd {j l : ℕ} (h : j ≤ l) : n j ∣ n l :=
  chain_dvd (H.ch (l + 1) (by omega)) h (Nat.le_succ l)

lemma Lvs.le_pow (j k : ℕ) : n (j + k) ≤ b ^ k * n j := by
  induction k with
  | zero => simp
  | succ k ih => calc n (j + (k + 1)) ≤ b * n (j + k) := H.le _
      _ ≤ b * (b ^ k * n j) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma Lvs.two_mul_le (l : ℕ) : 2 * n l ≤ n (l + 1) := by
  obtain ⟨k, hk⟩ := H.dvd (Nat.le_succ l)
  have h1 := H.mono (Nat.lt_succ_self l)
  rw [hk] at h1 ⊢
  have : 2 ≤ k := by by_contra! h; interval_cases k <;> omega
  rw [mul_comm]; exact Nat.mul_le_mul_left _ this

lemma Lvs.pow_le (j k : ℕ) : 2 ^ k * n j ≤ n (j + k) := by
  induction k with
  | zero => simp
  | succ k ih => calc 2 ^ (k + 1) * n j = 2 * (2 ^ k * n j) := by ring
      _ ≤ 2 * n (j + k) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := H.two_mul_le _

/-- the width of a level exists -/
theorem Lvs.exists_wat (l : ℕ) : ∃ w, 0 < w ∧ Wat c n l w := by
  have C := H.ch (l + 1) (by omega)
  have := chain_pos C (Nat.lt_succ_self l)
  obtain ⟨H', e1, e2⟩ := level_cyc C (Nat.lt_succ_self l)
  obtain ⟨h, P, A⟩ := H'.covers 0
  rw [ZMod.val_zero, ← e1, ← e2] at A
  exact ⟨1 / h, one_div_pos.2 A.pos, h, P, A, rfl⟩

/-- and is unique -/
theorem Lvs.wat_uniq {l : ℕ} {w w' : ℝ} (h1 : Wat c n l w) (h2 : Wat c n l w') : w = w' :=
  by
  have C := H.ch (l + 1) (by omega)
  have := chain_pos C (Nat.lt_succ_self l)
  obtain ⟨H', e1, e2⟩ := level_cyc C (Nat.lt_succ_self l)
  obtain ⟨h, P, A, rfl⟩ := h1
  obtain ⟨h', P', A', rfl⟩ := h2
  rw [e1, e2] at A A'
  exact
    le_antisymm
      (H'.width_level (i := 0) (by rw [ZMod.val_zero]; exact A')
          (by rw [ZMod.val_zero]; exact A)).2
      (H'.width_level (i := 0) (by rw [ZMod.val_zero]; exact A)
          (by rw [ZMod.val_zero]; exact A')).2
end

/-! ## 2. The towers -/

/-- the base of a tower -/
def Base (c : ℂ) (n : ℕ → ℕ) (J : ℕ) : Set ℂ := if J = 0 then {z | Gr c z = 0} else Lit c (n J)

/--
**The tower with base `J` at the flowers of level `l`.** `U k` = `𝕌^k`, `C k i` = the flower `C_i`
in it, `L k i` = the little filled Julia set of level `l` that contains it, `Y k` = the component
`Y_k` of the preimage
of the base, `pr k` = the projection to the plane of `f`. -/
structure Stage (c : ℂ) (n : ℕ → ℕ) (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ)
    (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) : Prop where
  one_le : 1 ≤ l
  le : J ≤ l
  per : p * n (J - 1) = n l
  tower : Tw.Tower p U C fs is
  little : Little U C L fs is
  proj : Proj (f c)^[n (J - 1)] (Om c 0) (Base c n J) 0 U Y pr fs is
  fl : ∀ k i, C k i = Y k ∩ pr k ⁻¹' Bsh c (n l) (n (l + 1)) (n (J - 1) * i.val)
  li : ∀ k i, L k i = Y k ∩ pr k ⁻¹' ((f c)^[n (J - 1) * i.val] '' Tun.Kn c (n l))
  crit : Ct.HasCrit C fs

/-- `w = W(𝕍 ∖ B)`: the width of the disk of the tower around the base -/
def Out (c : ℂ) (n : ℕ → ℕ) (J : ℕ) (U Y : ℕ → Set ℂ) (pr : ℕ → ℂ → ℂ) (w : ℝ) : Prop :=
  ∃ g Q E,
    Filled (Uk (f c)^[n (J - 1)] (Om c 0) 0) (Kk (f c)^[n (J - 1)] (Base c n J) 0)
        (Yk (f c)^[n (J - 1)] (Base c n J) 0 0) g Q (U 0) (Y 0) (pr 0) E ∧
      w = 1 / g

lemma Stage.exists_out {c : ℂ} {n : ℕ → ℕ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ}
    {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}
    (Z : Stage c n J l p U C L Y pr fs is) : ∃ w, 0 < w ∧ Out c n J U Y pr w :=
  by
  obtain ⟨g, Q, E, F⟩ := Z.proj.cover 0
  exact ⟨1 / g, one_div_pos.2 F.ac.h_pos, g, Q, E, F, rfl⟩

/--
**The hypotheses of (AL)** for a tower, its canonical rectangles `D`, `E`, and a number `K`: `lo`,
`hi` are (i), `esc` is (ii), `out` is (iii). (`δ₁` here is `δ₁ / 100` in `AL-proof.md`.)
-/
structure Ready (c : ℂ) (n : ℕ → ℕ) (J p : ℕ) [NeZero p] (U : ℕ → Set ℂ)
    (C : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr is : ℕ → ℂ → ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53) (E : D.Quads h P)
    (T : ℕ) (δ₁ K : ℝ) : Prop where
  cover : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)
  pos : ∀ a, 0 < D.XH a
  ess : AlignM.Essential D
  listed : Listed E
  complete : Complete E
  lo : ∀ i, K / 2 ≤ 1 / h i
  hi : ∀ i, 1 / h i ≤ 2 * K
  esc : lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬Ct.Full is (T * p) D ℓ} ≤ ENNReal.ofReal (δ₁ * (p * K))
  out : ∀ w, Out c n J U Y pr w → w ≤ K

/-! ## 3. The hypotheses -/

/-- the least multiple of `q` that is `≥ 3 q + 5` (`s0_spec`) -/
def s0 (q : ℕ) : ℕ := q * ((4 * q + 4) / q)

lemma s0_spec {q : ℕ} (hq : 0 < q) :
    q ∣ s0 q ∧ 3 * q + 5 ≤ s0 q ∧ ∀ s, q ∣ s → 3 * q + 5 ≤ s → s0 q ≤ s :=
  by
  have h1 := Nat.div_add_mod (4 * q + 4) q
  have h2 := Nat.mod_lt (4 * q + 4) hq
  refine ⟨dvd_mul_right _ _, by rw [s0]; omega, ?_⟩
  rintro _ ⟨k, rfl⟩ h
  refine Nat.mul_le_mul_left q ?_
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq, Nat.succ_eq_add_one, add_mul,
    mul_comm k q];
  omega

/-- **Growth** (`DL-frame.md`, section 2) -/
def Growth : Prop :=
  ∀ b : ℕ,
    ∃ Δ : ℝ,
      0 < Δ ∧
        ∀ (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
          Lvs b c n t t' ρ y → ∀ l w, Wat c n l w → w ≤ 2 * π * Δ ^ l

/-- **The towers exist** (`Bounds-blueprint.md`, A6d, A6e). For `J = 0`: `stage_poly`. -/
def StageEx : Prop :=
  ∀ (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
    Lvs b c n t t' ρ y →
      ∀ (J l p : ℕ) [NeZero p],
        1 ≤ J →
          J ≤ l → p * n (J - 1) = n l → ∃ U C L Y pr fs is, Stage c n J l p U C L Y pr fs is

/--
**(AL)** (`AL-proof.md`). The numbers are chosen in the order `b, δ`; `T, δ₁`; `m`; `K₀`. The
conclusion: a canonical rectangle of width `W ≥ K / 6`, and (H1)-(H4′) for it, for the times `p`
and `s₀ p`.
-/
def AL : Prop :=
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

/--
**Theorem A′ in `𝕍`** (`DL-depth.md`, Lemma 5; there `A = 2^{-6b³} / 2`). `w` is the width of
level `l - 1`, `w'` that of level `l + 1`, `v = W(𝕍 ∖ B)`.
-/
def WaveBd : Prop :=
  ∀ b : ℕ,
    ∃ A : ℝ,
      0 < A ∧
        ∀ (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
          Lvs b c n t t' ρ y →
            ∀ (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
              (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ),
              Stage c n J l p U C L Y pr fs is →
                ∀ (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ),
                  (∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) →
                    ∀ (a : Arc P h) (W δ : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ),
                      0 < δ →
                        δ < 1 / 8 →
                          6 / δ ≤ W →
                            Wave U C L fs is a W δ (s0 (n (l + 1) / n l)) Φ X →
                              ∀ w w' v,
                                Wat c n (l - 1) w →
                                  Wat c n (l + 1) w' →
                                    Out c n J U Y pr v → (A / δ - 1) * W ≤ max (w + v) w'

/-- **Proposition 6**: the widths are bounded by a constant that depends on `b` only. -/
def Bounded : Prop :=
  ∀ b : ℕ,
    ∃ K₁ : ℝ,
      ∀ c : M,
        Wr.SatFrom 0 c →
          TuningData.FeigType (renPeriods c) b →
            ∀ p ∈ renPeriods c, ∀ w, WidthAt (Vg c) (Lit c p) (Bu c p) w → w < K₁

/-! ## 4. The hypotheses of (AL) hold -/

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvs b c n t t' ρ y)
include H

omit H in
lemma om_zero : Om c 0 = {z | Gr c z < 1} := by ext z; rw [mem_Om, neg_zero, Real.rpow_zero]; rfl

/-- **the tower for `J = 0`** -/
theorem stage_poly {l : ℕ} (hl : 1 ≤ l) [NeZero (n l)] :
    Stage c n 0 l (n l) (fun k => Om c k) (fun _ i => Bsh c (n l) (n (l + 1)) i.val)
      (fun _ i => {z | Gr c z = 0} ∩ (f c)^[i.val] '' Tun.Kn c (n l))
      (fun _ => {z | Gr c z = 0}) (fun _ => id) (fun _ => f c) (fun _ => id) :=
  by
  have h0 := Btt.Gr_M H.mem
  have C := H.ch (l + 1) (by omega)
  have : NeZero (n (l + 1 - 1)) := ‹NeZero (n l)›
  obtain ⟨T, L⟩ := little_chain C (by omega) h0
  have hsub : ∀ i : ZMod (n l), Bsh c (n l) (n (l + 1)) i.val ⊆ {z | Gr c z = 0} :=
    fun i z hz => (L.sub 0 i hz).1
  exact
    { one_le := hl, le := Nat.zero_le _, per := by simp [H.zero], tower := T, little := L
      proj := by simpa [Base, H.zero] using proj_poly h0
      fl := fun k i => by simpa [H.zero] using hsub i
      li := fun k i => by simp [H.zero]
      crit := fun k => ⟨0, (bsh_zero C _).2 (by simp), by simp [(hda (c := c) 0).deriv]⟩ }

/-- **(i)-(iii) at the levels `l < m`**, with `J = 0` -/
theorem ready_low {l : ℕ} (hl : 1 ≤ l) [NeZero (n l)] {K : ℝ} (hK : Wat c n l K)
    (hK' : 2 * π ≤ K) {T : ℕ} {δ₁ : ℝ} (hδ : 2 * π * 2 ^ (T * n l) ≤ δ₁ * (n l * K)) :
    ∃ h P D E,
      Ready c n 0 (n l) (fun k => Om c k) (fun _ i => Bsh c (n l) (n (l + 1)) i.val)
        (fun _ => {z | Gr c z = 0}) (fun _ => id) (fun _ => id) h P D E T δ₁ K :=
  by
  have Z := stage_poly H hl
  have C := H.ch (l + 1) (by omega)
  obtain ⟨H', e1, e2⟩ := level_cyc C (Nat.lt_succ_self l)
  have e0 : Om c ((0 : ℕ) : ℝ) = {z | Gr c z < 1} := by rw [Nat.cast_zero]; exact om_zero
  choose h P A using fun i => H'.covers i
  obtain ⟨h₀, P₀, A₀, rfl⟩ := hK
  have hw : ∀ i, 1 / h₀ / 2 ≤ 1 / h i ∧ 1 / h i ≤ 1 / h₀ := fun i =>
    H'.width_level (by rw [ZMod.val_zero, ← e1, ← e2]; exact A₀) (A i)
  have hp : 0 < 1 / h₀ := one_div_pos.2 A₀.pos
  have R := Z.tower.holes 0
  have A' :
    ∀ i,
      Height.AnnularCover (Om c ((0 : ℕ) : ℝ))
        (⋃ j : ZMod (n l), Bsh c (n l) (n (l + 1)) j.val) (Bsh c (n l) (n (l + 1)) i.val)
        (h i) (P i) :=
    fun i => by rw [e0]; exact A i
  obtain ⟨D, E, d1, d2, d3, d4⟩ :=
    canonical' (Om c ((0 : ℕ) : ℝ)) (n l) _ h P R.two_le R.unif R.compact R.conn R.nontriv
      R.full R.sub R.disj A'
  refine
    ⟨h, P, D, E,
      ⟨A', d1, d2, d3, d4, fun i => (hw i).1, fun i => by linarith [(hw i).2], ?_, ?_⟩⟩
  · exact
      (esc_poly H.mem (fun i z hz => (Z.little.sub 0 i hz).1) D (T * n l)).trans
        (ENNReal.ofReal_le_ofReal hδ)
  · rintro w ⟨g, Q, E', F, rfl⟩
    have F' :
      Filled (Om c ((0 : ℕ) : ℝ)) {z | Gr c z = 0} {z | Gr c z = 0} g Q (Om c ((0 : ℕ) : ℝ))
        {z | Gr c z = 0} id E' :=
      by
      have h1 : Yk (f c)^[n (0 - 1)] (Base c n 0) 0 0 = {z | Gr c z = 0} :=
        by
        have := Yk_poly (Btt.Gr_M H.mem) 0
        simpa [Base, H.zero] using this
      have h2 : Uk (f c)^[n (0 - 1)] (Om c 0) 0 = Om c ((0 : ℕ) : ℝ) := by
        rw [Nat.cast_zero]; rfl
      rw [h1, h2] at F
      exact F
    have := gr_height H.mem 0 F'
    rw [pow_zero, mul_one] at this
    exact this.trans hK'

variable {j l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ}
  {pr fs is : ℕ → ℂ → ℂ} (Z : Stage c n (j + 1) l p U C L Y pr fs is)
include Z

omit [NeZero p] Z in
lemma out_filled {v : ℝ} (hv : Out c n (j + 1) U Y pr v) :
    ∃ g Q E,
      Filled {z | Gr c z < 1} (Lit c (n (j + 1))) (Bsh c (n j) (n (j + 1)) 0) g Q (U 0)
          (Y 0) (pr 0) E ∧
        v = 1 / g :=
  by
  obtain ⟨g, Q, E, F, rfl⟩ := hv
  have e1 : Uk (f c)^[n (j + 1 - 1)] (Om c 0) 0 = {z | Gr c z < 1} := om_zero
  have e2 : Kk (f c)^[n (j + 1 - 1)] (Base c n (j + 1)) 0 = Lit c (n (j + 1)) := by
    simp [Kk, Base]
  have e3 : Yk (f c)^[n (j + 1 - 1)] (Base c n (j + 1)) 0 0 = Bsh c (n j) (n (j + 1)) 0 :=
    by
    have := bu_eq (H.ch (j + 1) (by omega))
    rw [Nat.add_sub_cancel] at this
    rw [← this]; simp [Yk, Base, Bu]
  rw [e1, e2, e3] at F
  exact ⟨g, Q, E, F, rfl⟩

/-- the flowers in `𝕍` are all that lies over the union of all flowers -/
lemma stage_union : ⋃ i, C 0 i = Y 0 ∩ pr 0 ⁻¹' Lit c (n (l + 1)) :=
  by
  have C' := H.ch (l + 1) (by omega)
  have hjl : j ≤ l := (Nat.le_succ j).trans Z.le
  have hj : 0 < n j := H.pos j
  have := chain_pos C' (Nat.lt_succ_self l)
  obtain ⟨-, e1, -⟩ := level_cyc C' (Nat.lt_succ_self l)
  obtain ⟨v, -, hv⟩ := Z.exists_out
  obtain ⟨g, Q, E, F, -⟩ := out_filled H hv
  have hper : p * n j = n l := Z.per
  rw [e1]; ext z; constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [Z.fl] at hi
    refine ⟨hi.1, mem_iUnion.2 ⟨((n j * i.val : ℕ) : ZMod (n l)), ?_⟩⟩
    rw [ZMod.val_natCast, bsh_mod]; exact hi.2
  · rintro ⟨hz, hz'⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz'
    have h1 : pr 0 z ∈ Bsh c (n j) (n (j + 1)) 0 := F.img ▸ mem_image_of_mem _ hz
    have h2 := bsh_nest C' hjl (Nat.lt_succ_self l) k.val hk
    have h3 : k.val % n j = 0 := by
      by_contra h
      exact
        disjoint_left.1
          (bsh_disj (H.ch (j + 1) (by omega)) (i := k.val) (j := 0)
            (by rw [Nat.zero_mod]; exact h))
          h2 h1
    have h4 : n j * (k.val / n j) = k.val := by have := Nat.div_add_mod k.val (n j); omega
    have h5 : k.val / n j < p := by rw [Nat.div_lt_iff_lt_mul hj, hper]; exact k.val_lt
    refine mem_iUnion.2 ⟨((k.val / n j : ℕ) : ZMod p), ?_⟩
    rw [Z.fl, ZMod.val_natCast, Nat.mod_eq_of_lt h5]
    refine ⟨hz, ?_⟩
    change pr 0 z ∈ Bsh c (n l) (n (l + 1)) (n j * (k.val / n j))
    rw [h4]; exact hk

/-- **(i)-(iii) at the levels `l ≥ m`**, with `J = j + 1`. The numbers `A₀` are those of
`Ct.CountGoal`. -/
theorem ready_high {T : ℕ} {δ₁ A₀ : ℝ} (hA : ∀ (p : ℕ) [NeZero p] (U : ℕ → Set ℂ)
    (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ), Tw.Tower p U C fs is → Ct.HasCrit C fs →
      ∀ (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ), (∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j)
          (C 0 i) (h i) (P i)) → ∀ (D : Canon (U 0) (C 0) (fun i => 1 / h i) 53),
          Nonempty (D.Quads h P) →
      ∀ K : ℝ, A₀ ≤ p → A₀ ≤ K → (∀ i, 1 / h i ≤ 2 * K) → ∑ a, D.XV a ≤ K → lm D.XH {ℓ | ℓ ∈ Lv
          D.XH ∧ ¬ Ct.Full is (T * p) D ℓ} ≤ ENNReal.ofReal (δ₁ * (p * K)))
    {K w : ℝ} (hK : Wat c n l K) (hw : Wat c n j w) (hwK : w ≤ K) (h1 : A₀ ≤ p) (h2 : A₀ ≤ K)
        : ∃ h P D E, Ready c n (j + 1) p U C Y pr is h P D E T δ₁ K := by
  have C' := H.ch (l + 1) (by omega)
  have hjl : j < l := Z.le
  have R := Z.tower.holes 0
  obtain ⟨h₀, P₀, B₀, e₀⟩ := hK
  obtain ⟨g₀, Q₀, B₁, e₁⟩ := hw
  have hKh : h₀ = 1 / K := by rw [e₀, one_div_one_div]
  have hwg : g₀ = 1 / w := by rw [e₁, one_div_one_div]
  rw [hKh] at B₀; rw [hwg] at B₁
  -- the covers
  obtain ⟨ψ, a, u1, -, u3, -⟩ := R.unif
  have hUc : IsConnected (U 0) := by
    obtain ⟨v, -, hv⟩ := Z.exists_out
    obtain ⟨g, Q, E, F, -⟩ := out_filled H hv
    exact F.d_conn
  have hUb : Bornology.IsBounded (U 0) := by
    obtain ⟨v, -, hv⟩ := Z.exists_out
    obtain ⟨g, Q, E, F, -⟩ := out_filled H hv
    exact F.bdd
  choose h P A _ using fun i => Pw.exists_annular_family (Z.tower.opn 0) hUc hUb R.compact R.conn
      R.full R.nontriv R.disj R.sub i
  have key : ∀ v, Out c n (j + 1) U Y pr v → (∀ i, K / 2 ≤ 1 / h i ∧ 1 / h i ≤ 2 * K) ∧ v ≤ K :=
      fun v hv => by
    obtain ⟨g, Q, E, F, rfl⟩ := out_filled H hv
    obtain ⟨k1, k2⟩ := al_i C' hjl (Nat.lt_succ_self l) B₀ B₁ hwK F
    refine ⟨fun i => k1 (n j * i.val) (h i) (P i) (by simp) ?_, k2⟩
    have := A i
    rw [stage_union H Z, Z.fl] at this
    exact this
  obtain ⟨v, -, hv⟩ := Z.exists_out
  obtain ⟨k1, -⟩ := key v hv
  obtain ⟨D, E, d1, d2, d3, d4⟩ := canonical' (U 0) p _ h P R.two_le R.unif R.compact R.conn
      R.nontriv R.full R.sub R.disj A
  refine ⟨h, P, D, E, ⟨A, d1, d2, d3, d4, fun i => (k1 i).1, fun i => (k1 i).2, ?_,
      fun v hv => (key v hv).2⟩⟩
  refine hA p U C fs is Z.tower Z.crit h P A D ⟨E⟩ K h1 h2 (fun i => (k1 i).2) ?_
  have hv' := (key v hv).2
  obtain ⟨g, Q, E', F, rfl⟩ := out_filled H hv
  exact (sum_XV_le F D fun i z hz => by rw [Z.fl] at hz; exact hz.1).trans hv'
end

/-! ## 5. The end -/

/-- **Proposition 6 of `DL-depth.md`, as an implication.** -/
theorem bounded_lvs (hG : Growth) (hS : StageEx) (hC : Ct.CountGoal 53) (hAL : AL) (hW : WaveBd)
    (b : ℕ) : ∃ K₁ : ℝ, ∀ (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Lvs b c n t t' ρ y → ∀
    l w, Wat c n l w → w < K₁ := by
  -- the numbers
  obtain ⟨Δ, hΔ, G⟩ := hG b
  obtain ⟨A, hA, WB⟩ := hW b
  set lam : ℝ := max 1 Δ + 1 with hlam
  have hl2 : 2 ≤ lam := by have := le_max_left 1 Δ; linarith
  set δ : ℝ := min (1 / 16) (A / (6 * lam + 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hA (by linarith))
  have hδ1 : δ < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hδA : 6 * lam + 2 ≤ A / δ := by
    rw [le_div_iff₀ hδ0, mul_comm, ← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  obtain ⟨T, δ₁, hδ₁, AL⟩ := hAL b δ hδ0 (by linarith)
  obtain ⟨A₀, hA₀, Cn⟩ := hC T δ₁ hδ₁
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (max 100 A₀) one_lt_two
  set m : ℕ := m₀ + 1 with hm
  have hmp : max 100 A₀ ≤ (2 : ℝ) ^ m := hm₀.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
  obtain ⟨K₀, AL⟩ := AL m
  refine ⟨max (max 7 (36 / δ)) (max (max K₀ A₀) (2 * π * 2 ^ (T * b ^ m) / δ₁)), fun c n t t' ρ y
      H => ?_⟩
  set K₁ := max (max 7 (36 / δ)) (max (max K₀ A₀) (2 * π * 2 ^ (T * b ^ m) / δ₁)) with hK₁
  have k7 : 7 ≤ K₁ := (le_max_left _ _).trans (le_max_left _ _)
  have kδ : 36 / δ ≤ K₁ := (le_max_right _ _).trans (le_max_left _ _)
  have kK : K₀ ≤ K₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have kA : A₀ ≤ K₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have kT : 2 * π * 2 ^ (T * b ^ m) / δ₁ ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
  have h2π : 2 * π < 7 := by linarith [Real.pi_lt_d2]
  choose w hw0 hw using H.exists_wat
  suffices hs : ∀ l, w l < K₁ from fun l v hv => H.wat_uniq hv (hw l) ▸ hs l
  have hg : ∀ ε > 0, ∀ᶠ l in atTop, w l ≤ (Δ + ε) ^ l := fun ε hε => by
    have h1 : 1 < (Δ + ε) / Δ := by rw [one_lt_div hΔ]; linarith
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h1).eventually_ge_atTop (2 * π)] with l hl
    rw [div_pow, le_div_iff₀ (pow_pos hΔ l)] at hl
    exact (G c n t t' ρ y H l _ (hw l)).trans hl
  have h0 : w 0 < K₁ := by
    have := G c n t t' ρ y H 0 _ (hw 0)
    rw [pow_zero, mul_one] at this
    linarith
  have hC6 : max 2 lam < (A / δ - 1) / 6 := by
    rw [max_eq_right hl2, lt_div_iff₀ (by norm_num)]
    linarith
  refine prop6Core hΔ.le (fun l => (hw0 l).le) hg (by rw [hlam]; linarith) hC6 h0 fun l hl hK hmax
      _ => ?_
  -- one level
  have hKδ : 6 / δ ≤ w l / 6 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      6 / δ * 6 = 36 / δ := by ring
      _ ≤ w l := kδ.trans hK
  have hb : 1 ≤ b := by
    by_contra! h
    have h1 := H.le 0
    have h2 := H.pos 1
    rw [Nat.lt_one_iff.1 h, zero_mul, zero_add] at h1; omega
  -- what is left after the hypotheses of (AL) are checked
  have fin : ∀ (J p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ)
      (pr fs is : ℕ → ℂ → ℂ), Stage c n J l p U C L Y pr fs is → 100 ≤ p ∨ J = 0 → p ≤ b ^ m →
      (∃ h P D E, Ready c n J p U C Y pr is h P D E T δ₁ (w l)) → ∃ WR, w l / 6 ≤ WR ∧ (A / δ - 1)
          * WR ≤ max (2 * w l) (w (l + 1)) := by
    intro J p _ U C L Y pr fs is Z hp hpm hR
    obtain ⟨h, P, D, E, R⟩ := hR
    obtain ⟨a, W, Φ, X, hW, Wv⟩ := AL c n t t' ρ y H J l p U C L Y pr fs is Z hp hpm h P D E (w l)
        (kK.trans hK) R
    obtain ⟨v, -, hv⟩ := Z.exists_out
    refine ⟨W, hW, (WB c n t t' ρ y H J l p U C L Y pr fs is Z h P R.cover a W δ Φ X hδ0 hδ1
        (hKδ.trans hW) Wv (w (l - 1)) (w (l + 1)) v (hw _) (hw _) hv).trans (max_le_max ?_ le_rfl)⟩
    linarith [R.out v hv, hmax (l - 1) (by omega)]
  rcases lt_or_ge l m with hlm | hlm
  · have : NeZero (n l) := ⟨(H.pos l).ne'⟩
    have hnl : n l ≤ b ^ m := by
      have := H.le_pow 0 l
      rw [zero_add, H.zero, mul_one] at this
      exact this.trans (Nat.pow_le_pow_right hb hlm.le)
    refine fin 0 (n l) _ _ _ _ _ _ _ (stage_poly H hl) (.inr rfl) hnl (ready_low H hl (hw l)
        (by linarith) ?_)
    have h1 : (1 : ℝ) ≤ n l := by exact_mod_cast H.pos l
    calc 2 * π * 2 ^ (T * n l) ≤ 2 * π * 2 ^ (T * b ^ m) := by gcongr; exact one_le_two
      _ ≤ w l * δ₁ := (div_le_iff₀ hδ₁).1 (kT.trans hK)
      _ ≤ n l * (w l * δ₁) := le_mul_of_one_le_left (mul_pos (hw0 l) hδ₁).le h1
      _ = _ := by ring
  · obtain ⟨j, rfl⟩ : ∃ j, l = j + m := ⟨l - m, by omega⟩
    obtain ⟨p, hp⟩ := H.dvd (Nat.le_add_right j m)
    have hj := H.pos j
    have hp1 : p ≤ b ^ m := by
      apply Nat.le_of_mul_le_mul_left _ hj
      have := H.le_pow j m
      rw [hp] at this
      linarith
    have hp2 : 2 ^ m ≤ p := by
      apply Nat.le_of_mul_le_mul_left _ hj
      have := H.pow_le j m
      rw [hp] at this
      linarith
    have : NeZero p := ⟨by have := Nat.one_le_two_pow (n := m); omega⟩
    have hp3 : max 100 A₀ ≤ (p : ℝ) := hmp.trans (by exact_mod_cast hp2)
    obtain ⟨U, C, L, Y, pr, fs, is, Z⟩ := hS b c n t t' ρ y H (j + 1) (j + m) p (by omega)
        (by omega) (by rw [Nat.add_sub_cancel, hp, mul_comm])
    exact fin (j + 1) p U C L Y pr fs is Z (.inl (by exact_mod_cast (le_max_left _ _).trans hp3))
        hp1
      (ready_high H Z Cn (hw _) (hw j) (hmax j (by omega)) ((le_max_right _ _).trans hp3)
          (kA.trans hK))

theorem bounded_of (hG : Growth) (hS : StageEx) (hC : Ct.CountGoal 53) (hAL : AL)
    (hW : WaveBd) : Bounded := fun b =>
  by
  obtain ⟨K₁, h⟩ := bounded_lvs hG hS hC hAL hW b
  refine ⟨K₁, fun c hs hF p hp w hw => ?_⟩
  obtain ⟨n, t, t', ρ, y, H⟩ := exists_lvs hs hF
  rw [H.per] at hp
  obtain ⟨l, rfl⟩ := hp
  exact h c n t t' ρ y H l w hw

/-- **The hypothesis of Part B**, exactly as in `PBw.PartB` -/
theorem bddW_of (hB : Bounded) (b : ℕ) (c : M) (hs : Wr.SatFrom 0 c)
    (hF : TuningData.FeigType (renPeriods c) b) : BddW c :=
  by
  obtain ⟨K₁, h⟩ := hB b
  refine ⟨K₁, fun p hp => ?_⟩
  obtain ⟨n, t, t', ρ, y, H⟩ := exists_lvs hs hF
  have hp' := hp
  rw [H.per] at hp'
  obtain ⟨l, rfl⟩ := hp'
  obtain ⟨w, -, hw⟩ := H.exists_wat l
  exact ⟨w, (h c hs hF _ hp w hw).le, hw⟩

/-- **The middle part and Part B together.** -/
theorem dlfib_of_middle (hG : Growth) (hS : StageEx) (hC : Ct.CountGoal 53) (hAL : AL)
    (hW : WaveBd) (hB : PartB') (b : ℕ) : Wr.DLFib b :=
  Re.partB_of hB b (bddW_of (bounded_of hG hS hC hAL hW) b)

/-! ## 6. The setting has instances -/

end MLC.Wd
