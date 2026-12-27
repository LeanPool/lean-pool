/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtG

/-! # Rounds, I: two families of lines and one cycle

An arc from `0` to the base point of a hole `Y` ends in the annulus around `Y`. In the strip `S h`
that covers this annulus there are two maps to the disk: `A`, the lift on the side where the arc
starts, and `B`, the lift on the side where it ends.
Each of them passes near `0` at one real coordinate, `x` for `A`, `y` for `B`. **The number of
rounds of the arc is `x - y`**, up to a constant. No boundary values and no winding numbers are
needed.

* `Strp`: the maps `A`, `B`: a uniformization of a strip after an equivariant map; `Strp.disp`:
  they move far points apart; `near_pull`;
* `rounds_step`: under a map `Φ` with `Φ (z + d) = Φ z + 1` that is compatible with both sides,
  **the number of rounds is divided by `d`**, up to a constant;
* `rounds_cycle`: if one of the steps of a cycle has `d = 2`, the number of rounds is bounded. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

/-- the hyperbolic distance of the strip `S h` -/
def sd (h : ℝ) (z w : ℂ) : ℝ := dd (cs h z) (cs h w)

section
variable {h h' H : ℝ}

lemma cs_lt (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : ‖cs h z‖ < 1 := mem_ball1.1 (cs_mem hh hz)

lemma sd_comm (z w : ℂ) : sd h z w = sd h w z := dd_comm _ _

lemma sd_tri (hh : 0 < h) {x y z : ℂ} (hx : x ∈ S h) (hy : y ∈ S h) (hz : z ∈ S h) :
    sd h x z ≤ sd h x y + sd h y z :=
  dd_tri (cs_lt hh hx) (cs_lt hh hy) (cs_lt hh hz)

/-- holomorphic maps of the strip to the disk do not increase distances -/
lemma hol_dd (hh : 0 < h) {A : ℂ → ℂ} (h1 : DifferentiableOn ℂ A (S h))
    (h2 : ∀ z ∈ S h, ‖A z‖ < 1) {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h) :
    dd (A z) (A w) ≤ sd h z w :=
  by
  have hF : Self fun u => A (ds h u) :=
    ⟨h1.comp (ds_diff h) fun u hu => ds_mem hh hu, fun u hu =>
      mem_ball1.2 (h2 _ (ds_mem hh hu))⟩
  have := hF.dd (cs_lt hh hz) (cs_lt hh hw)
  simpa only [sd, ds_cs hh hz, ds_cs hh hw] using this

lemma hol_sd (hh : 0 < h) (hh' : 0 < h') {Φ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Φ (S h))
    (h2 : MapsTo Φ (S h) (S h')) {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h) :
    sd h' (Φ z) (Φ w) ≤ sd h z w :=
  hol_dd hh (A := fun z => cs h' (Φ z)) ((cs_diff hh').comp h1 h2)
    (fun _z hz => cs_lt hh' (h2 hz)) hz hw

lemma sd_add (hh : 0 < h) (n : ℤ) {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h) :
    sd h (z + n) (w + n) ≤ sd h z w :=
  hol_sd hh hh (Φ := fun z => z + n) (by fun_prop) (fun z hz => add_int_S hz n) hz hw

lemma sd_mid (hh : 0 < h) {z w : ℂ} (hz : z.im = h / 2) (hw : w.im = h / 2) :
    sd h z w = π / h * |z.re - w.re| :=
  by
  have := step hh (sb_cs hh) z.re w.re
  rwa [← eq_mid hz, ← eq_mid hw] at this

/--
**a map of the strip to the disk of the kind that occurs here**: a uniformization `L` of a strip
of height `≤ C` after an equivariant map `Ψ`
-/
def Strp (C h : ℝ) (A : ℂ → ℂ) : Prop :=
  ∃ (H : ℝ) (L Ψ : ℂ → ℂ),
    0 < H ∧
      H ≤ C ∧
        Sb H L ∧
          DifferentiableOn ℂ Ψ (S h) ∧
            MapsTo Ψ (S h) (S H) ∧
              (∀ z ∈ S h, Ψ (z + 1) = Ψ z + 1) ∧ ∀ z ∈ S h, A z = L (Ψ z)

lemma Strp.holo {C : ℝ} {A : ℂ → ℂ} (T : Strp C h A) :
    DifferentiableOn ℂ A (S h) ∧ ∀ z ∈ S h, ‖A z‖ < 1 :=
  by
  obtain ⟨H, L, Ψ, -, -, h1, h2, h3, -, h5⟩ := T
  exact ⟨(h1.1.comp h2 h3).congr h5, fun z hz => by rw [h5 z hz]; exact h1.lt (h3 hz)⟩

lemma strp_id {C : ℝ} (hh : 0 < h) (hC : h ≤ C) {l : ℂ → ℂ} (hl : Sb h l) : Strp C h l :=
  ⟨h, l, id, hh, hC, hl, differentiableOn_id, fun _ hz => hz, fun _ _ => rfl, fun _ _ =>
    rfl⟩

/-- the points `Ψ z`, `z` on the middle line, are near the middle line -/
lemma equi_mid {K C B : ℝ} (hK : 0 < K)
    (hB :
      ∀ h,
        0 < h →
          h ≤ C →
            ∀ q,
              Sb h q →
                ∀ z ∈ S h,
                  dd (q z) (q (z + 1)) ≤ 2 * (π * K) → dd (q z) (q (z.re + h / 2 * I)) ≤ B)
    (hh : 0 < h) (h1 : 1 / K ≤ h) (hH : 0 < H) (hHC : H ≤ C) {Φ : ℂ → ℂ} {d : ℕ}
    (hd : d ≤ 2) (f1 : DifferentiableOn ℂ Φ (S h)) (f2 : MapsTo Φ (S h) (S H))
    (f3 : ∀ z ∈ S h, Φ (z + d) = Φ z + 1) {z : ℂ} (hz : z.im = h / 2) :
    sd H (Φ z) ((Φ z).re + H / 2 * I) ≤ B :=
  by
  have hzS := mid_mem' hh hz
  have hzd : z + d ∈ S h := by simpa using add_int_S hzS (d : ℤ)
  refine hB H hH hHC _ (sb_cs hH) _ (f2 hzS) ?_
  rw [← f3 z hzS]
  refine (hol_sd hh hH f1 f2 hzS hzd).trans ?_
  rw [sd_mid hh hz (by simpa using hz)]
  have e1 : |z.re - (z + d).re| = d := by simp
  have e2 : π / h ≤ π * K := by
    rw [div_le_iff₀ hK] at h1
    rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
  have e3 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  rw [e1]
  calc
    π / h * d ≤ π * K * 2 := mul_le_mul e2 e3 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end

/-- **far points stay apart** -/
theorem Strp.disp (K C : ℝ) (hK : 0 < K) : ∃ c ≥ 0, ∀ D : ℝ, 0 ≤ D → ∀ h, 1 / K ≤ h → ∀ A,
    Strp C h A → ∀ z w : ℂ, z.im = h / 2 → w.im = h / 2 → dd (A z) (A w) ≤ D → |z.re - w.re| ≤ c *
    (D + 1) := by
  obtain ⟨B, hB⟩ := mid (2 * (π * K)) C
  have pK : 0 < π * K := by positivity
  refine ⟨|C| / π * (2 * |B| + π * K + 1) + 1, by positivity, fun D hD h h1 A T z w hz hw hd => ?_⟩
  have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
  obtain ⟨H, L, Ψ, H0, HC, l1, f1, f2, f3, f4⟩ := T
  have hzS := mid_mem' hh hz; have hwS := mid_mem' hh hw
  set m := ⌊w.re - z.re⌋ with hm
  have m1 := Int.floor_le (w.re - z.re); have m2 := Int.lt_floor_add_one (w.re - z.re)
  rw [← hm] at m1 m2
  -- `w = w' + m`, `w'` near `z`
  set w' : ℂ := w + (-m : ℤ) with hw'
  have w1 : w'.im = h / 2 := by simpa [w'] using hw
  have w2 : w'.re = w.re - m := by simp [w', sub_eq_add_neg]
  have w1S := mid_mem' hh w1
  have w3 : w = w' + m := by simp [w']
  have E := equi_int f3
  have k1 := equi_mid hK hB hh h1 H0 HC (d := 1) (by norm_num) f1 f2 (by simpa using f3) hz
  set y : ℂ := (Ψ z).re + H / 2 * I with hy
  have y1 : y.im = H / 2 := by simp [y]
  have yS := mid_mem' H0 y1
  have k2 : sd H (Ψ z) (Ψ w') ≤ π * K := by
    refine (hol_sd hh H0 f1 f2 hzS w1S).trans ?_
    rw [sd_mid hh hz w1]
    have e2 : π / h ≤ π * K := by
      rw [div_le_iff₀ hK] at h1
      rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
    have e3 : |z.re - w'.re| ≤ 1 := by rw [w2, abs_le]; constructor <;> linarith
    exact (mul_le_mul e2 e3 (abs_nonneg _) pK.le).trans (mul_one _).le
  have k3 : sd H (Ψ z) (Ψ w' + m) ≤ D := by
    rw [f4 z hzS, f4 w hwS, dd_sb H0 l1 (f2 hzS) (f2 hwS), w3, E m _ w1S] at hd; exact hd
  have k4 := sd_add H0 m (f2 w1S) (f2 hzS)
  have k5 := sd_add H0 m (f2 hzS) yS
  have k6 : sd H y (y + m) = π / H * |(m : ℝ)| := by rw [sd_mid H0 y1 (by simpa using y1)]; simp
  have a1 := add_int_S (f2 w1S) m; have a2 := add_int_S (f2 hzS) m; have a3 := add_int_S yS m
  have t1 := sd_tri H0 yS (f2 hzS) a3
  have t2 := sd_tri H0 (f2 hzS) a1 a3
  have t3 := sd_tri H0 a1 a2 a3
  rw [sd_comm] at k1 k4
  have k4' := k4.trans (le_of_eq (sd_comm _ _)) |>.trans k2
  have b0 := le_abs_self B
  have k7 : π / H * |(m : ℝ)| ≤ 2 * |B| + π * K + D :=
    by rw [← k6]; linarith [sd_comm (h := H) (Ψ z) y, sd_comm (h := H) (Ψ w' + m) (Ψ z + m)]
  have k8 : |(m : ℝ)| ≤ |C| / π * (2 * |B| + π * K + D) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ H0] at k7
    have : H ≤ |C| := HC.trans (le_abs_self C)
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    have h9 : 0 ≤ 2 * |B| + π * K + D := by positivity
    nlinarith
  have k9 : |z.re - w.re| ≤ |(m : ℝ)| + 1 := by
    have := abs_le.1 (le_refl |(m : ℝ)|)
    rw [abs_le]; constructor <;> linarith [neg_abs_le (m : ℝ), le_abs_self (m : ℝ)]
  have c1 : 0 ≤ |C| / π := by positivity
  have c2 : 0 ≤ 2 * |B| + π * K := by positivity
  nlinarith [mul_nonneg c1 hD, mul_nonneg (mul_nonneg c1 c2) hD]

/--
a point near `0` on the middle line of the larger strip gives one on that of the smaller strip
-/
theorem near_pull (K C : ℝ) (hK : 0 < K) :
    ∃ c,
      ∀ h H,
        1 / K ≤ h →
          0 < H →
            H ≤ C →
              ∀ A Ψ : ℂ → ℂ,
                DifferentiableOn ℂ A (S H) →
                  (∀ z ∈ S H, ‖A z‖ < 1) →
                    DifferentiableOn ℂ Ψ (S h) →
                      MapsTo Ψ (S h) (S H) →
                        (∀ z ∈ S h, Ψ (z + 1) = Ψ z + 1) →
                          ∀ z : ℂ,
                            z.im = H / 2 →
                              ∃ w : ℂ, w.im = h / 2 ∧ dd 0 (A (Ψ w)) ≤ dd 0 (A z) + c :=
  by
  obtain ⟨B, hB⟩ := mid (2 * (π * K)) C
  refine ⟨B + π * K, fun h H h1 H0 HC A Ψ a1 a2 f1 f2 f3 z hz => ?_⟩
  have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
  have pK : 0 < π * K := by positivity
  set o : ℂ := (h / 2 : ℝ) * I with ho
  have o1 : o.im = h / 2 := by simp [o]
  set m := ⌊z.re - (Ψ o).re⌋ with hm
  have m1 := Int.floor_le (z.re - (Ψ o).re);
  have m2 := Int.lt_floor_add_one (z.re - (Ψ o).re)
  rw [← hm] at m1 m2
  have w1 : (o + m).im = h / 2 := by simpa using o1
  have wS := mid_mem' hh w1
  have hzS := mid_mem' H0 hz
  have k1 := equi_mid hK hB hh h1 H0 HC (d := 1) (by norm_num) f1 f2 (by simpa using f3) w1
  have y1 : ((Ψ (o + m)).re + H / 2 * I : ℂ).im = H / 2 := by simp
  have yS := mid_mem' H0 y1
  have k2 : sd H ((Ψ (o + m)).re + H / 2 * I : ℂ) z ≤ π * K :=
    by
    rw [sd_mid H0 y1 hz]
    have e2 : π / H ≤ π * K :=
      by
      have h2 := h1.trans (equi_le hh H0 f1 f2 f3)
      rw [div_le_iff₀ hK] at h2
      rw [div_le_iff₀ H0]; nlinarith [Real.pi_pos]
    have e3 : |((Ψ (o + m)).re + H / 2 * I : ℂ).re - z.re| ≤ 1 := by
      rw [equi_int f3 m _ (mid_mem' hh o1), abs_le]; simp; constructor <;> linarith
    exact (mul_le_mul e2 e3 (abs_nonneg _) pK.le).trans (mul_one _).le
  refine ⟨o + m, w1, ?_⟩
  have t1 := sd_tri H0 (f2 wS) yS hzS
  have t2 := hol_dd H0 a1 a2 hzS (f2 wS)
  have t3 := dd_tri (a := 0) (by simp) (a2 _ hzS) (a2 _ (f2 wS))
  rw [sd_comm] at t2
  linarith

/-- **one step divides the number of rounds by the degree** -/
theorem rounds_step (K C C₁ : ℝ) (hK : 0 < K) (hC₁ : 0 ≤ C₁) : ∃ c, 0 ≤ c ∧ ∀ (h h' : ℝ)
    (d : ℕ) (A B A' B' Φ G G' : ℂ → ℂ), 1 / K ≤ h → 1 / K ≤ h' → h' ≤ C → 0 < d → d ≤ 2 →
    DifferentiableOn ℂ A (S h) → (∀ z ∈ S h, ‖A z‖ < 1) → DifferentiableOn ℂ B (S h)
    → (∀ z ∈ S h, ‖B z‖ < 1) →
    Strp C h' A' → Strp C h' B' → Self G → G 0 = 0 → Self G' → G' 0 = 0 → DifferentiableOn ℂ Φ
        (S h) → MapsTo Φ (S h) (S h') → (∀ z ∈ S h, Φ (z + d) = Φ z + 1) → (∀ z ∈ S h,
        A' (Φ z) = G (A z)) → (∀ z ∈ S h, B' (Φ z) = G' (B z)) →
    ∀ x y x' y' : ℂ, x.im = h / 2 → y.im = h / 2 → x'.im = h' / 2 → y'.im = h' / 2 → dd 0 (A
        x) ≤ C₁ → dd 0 (B y) ≤ C₁ → dd 0 (A' x') ≤ C₁ → dd 0 (B' y') ≤ C₁ → |(x'.re - y'.re)
        - (x.re - y.re) / d| ≤ c := by
  obtain ⟨B₀, hB⟩ := mid (2 * (π * K)) C
  obtain ⟨c, c0, hc⟩ := Strp.disp K C hK
  have pK : 0 < π * K := by positivity
  set D := 2 * C₁ + |B₀| + 2 * (π * K) with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨2 * (c * (D + 1)) + 1, by positivity, fun h h' d A B A' B' Φ G G' h1 h1' hC' d0 d2
      a1 a2 b1 b2 TA TB g1 g0 g1' g0' f1 f2 f3 fA fB x y x' y' hx hy hx' hy' nx ny nx' ny' => ?_⟩
  have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
  have hh' : 0 < h' := lt_of_lt_of_le (by positivity) h1'
  have dR : (0 : ℝ) < d := by exact_mod_cast d0
  have dR2 : (d : ℝ) ≤ 2 := by exact_mod_cast d2
  have hyS := mid_mem' hh hy; have hxS := mid_mem' hh hx
  set n := ⌊(x.re - y.re) / d⌋ with hn
  have n1 := Int.floor_le ((x.re - y.re) / d); have n2 := Int.lt_floor_add_one ((x.re - y.re) / d)
  rw [← hn] at n1 n2
  -- `x = s + d n`, `s` near `y`
  set s : ℂ := x + (-(d * n) : ℤ) with hs
  have s1 : s.im = h / 2 := by simpa [s] using hx
  have s2 : s.re = x.re - d * n := by simp [s, sub_eq_add_neg]
  have sS := mid_mem' hh s1
  have Fi : ∀ (n : ℤ), ∀ z ∈ S h, Φ (z + (d * n : ℤ)) = Φ z + n := fun n => by
    induction n using Int.induction_on with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have := f3 _ (add_int_S hz (d * n)); rw [ih z hz] at this
      rw [show z + ((d * ((n : ℤ) + 1) : ℤ) : ℂ) = z + ((d * (n : ℤ) : ℤ) : ℂ)
          + d by push_cast; ring, this]; push_cast; ring
    | pred n ih =>
      intro z hz
      have := f3 _ (add_int_S hz (d * (-(n : ℤ) - 1)))
      rw [show z + ((d * (-(n : ℤ) - 1) : ℤ) : ℂ) + d = z + ((d * (-(n : ℤ)) : ℤ) : ℂ)
          by push_cast; ring, ih z hz] at this
      push_cast at this ⊢; linear_combination -this
  have xs : x = s + ((d * n : ℤ) : ℂ) := by simp [s]
  have k0 := equi_mid hK hB hh h1 hh' hC' d2 f1 f2 f3 hy
  set w : ℂ := (Φ y).re + h' / 2 * I with hw
  have w1 : w.im = h' / 2 := by simp [w]
  have wS := mid_mem' hh' w1
  have k1 : sd h' (Φ y) (Φ s) ≤ 2 * (π * K) := by
    refine (hol_sd hh hh' f1 f2 hyS sS).trans ?_
    rw [sd_mid hh hy s1]
    have e2 : π / h ≤ π * K := by
      rw [div_le_iff₀ hK] at h1
      rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
    have e3 : |y.re - s.re| ≤ 2 := by
      rw [le_div_iff₀ dR] at n1; rw [div_lt_iff₀ dR] at n2
      rw [s2, abs_le]; constructor <;> nlinarith
    calc _ ≤ π * K * 2 := mul_le_mul e2 e3 (abs_nonneg _) pK.le
      _ = _ := by ring
  have b0 := le_abs_self B₀
  have z0 : ‖(0 : ℂ)‖ < 1 := by simp
  have cG : ∀ {G : ℂ → ℂ}, Self G → G 0 = 0 → ∀ {u : ℂ}, ‖u‖ < 1 → dd 0 (G u) ≤ dd 0 u :=
      fun {G} g g0 {u} hu => by have := g.dd z0 hu; rwa [g0] at this
  -- the side of `B`
  have hb := TB.holo; have ha := TA.holo
  have q1 : dd (B' w) (B' y') ≤ D := by
    have t1 := hol_dd hh' hb.1 hb.2 (f2 hyS) wS
    have t2 := cG g1' g0' (b2 y hyS); rw [← fB y hyS] at t2
    have t3 := dd_tri (hb.2 _ wS) (hb.2 _ (f2 hyS)) z0
    have t4 := dd_tri (hb.2 _ wS) z0 (hb.2 _ (mid_mem' hh' hy'))
    have t5 := dd_comm (B' w) (B' (Φ y))
    have t6 := dd_comm (B' (Φ y)) 0
    linarith [abs_nonneg B₀]
  -- the side of `A`
  have wn : (w + n).im = h' / 2 := by simpa using w1
  have wnS := mid_mem' hh' wn
  have q2 : dd (A' (w + n)) (A' x') ≤ D := by
    have e1 : Φ x = Φ s + n := by rw [xs, Fi n s sS]
    have t1 := hol_dd hh' ha.1 ha.2 (f2 hxS) wnS
    have t2 := cG g1 g0 (a2 x hxS); rw [← fA x hxS] at t2
    have t3 := dd_tri (ha.2 _ wnS) (ha.2 _ (f2 hxS)) z0
    have t4 := dd_tri (ha.2 _ wnS) z0 (ha.2 _ (mid_mem' hh' hx'))
    have t6 := sd_add hh' n (f2 sS) wS
    have t7 := sd_tri hh' (f2 sS) (f2 hyS) wS
    rw [sd_comm (Φ s) (Φ y)] at t7
    rw [e1] at t1
    rw [e1] at t2 t3
    have t5 := dd_comm (A' (w + n)) (A' (Φ s + n))
    have t8 := dd_comm (A' (Φ s + n)) 0
    linarith
  have r1 := hc D D0 h' h1' _ TB w y' w1 hy' q1
  have r2 := hc D D0 h' h1' _ TA _ x' wn hx' q2
  have r3 : (w + n).re = w.re + n := by simp
  rw [r3] at r2
  rw [abs_le] at r1 r2 ⊢
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]

/-- the arithmetic of one cycle -/
theorem rounds_cycle {q : ℕ} {r : ℕ → ℝ} {d : ℕ → ℕ} {c : ℝ} (_hc : 0 ≤ c)
    (hd : ∀ i < q, 1 ≤ d i) (h2 : ∃ i < q, 2 ≤ d i)
    (hs : ∀ i < q, |r (i + 1) - r i / d i| ≤ c) (he : |r q - r 0| ≤ c) :
    |r 0| ≤ 2 * (q + 1) * c :=
  by
  have key :
    ∀ n ≤ q,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ((∃ i < n, 2 ≤ d i) → t ≤ 1 / 2) ∧ |r n - t * r 0| ≤ n * c :=
    fun n => by
    induction n with
    | zero => intro _; exact ⟨1, by norm_num, le_rfl, fun ⟨i, hi, _⟩ => absurd hi (by omega),
        by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, t0, t1, t2, t3⟩ := ih (by omega)
      have d1 : (1 : ℝ) ≤ d n := by exact_mod_cast hd n (by omega)
      have d0 : (0 : ℝ) < d n := by linarith
      have e1 := hs n (by omega)
      refine
        ⟨t / d n, by positivity, (div_le_one d0).2 (by linarith), fun ⟨i, hi, h⟩ => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        · exact (div_le_self t0 d1).trans (t2 ⟨i, h', h⟩)
        · have : (2 : ℝ) ≤ d i := by exact_mod_cast h
          rw [div_le_div_iff₀ d0 two_pos]; linarith
      · have e2 : |r n / d n - t / d n * r 0| ≤ n * c :=
          by
          rw [show r n / d n - t / d n * r 0 = (r n - t * r 0) / d n by ring, abs_div,
            abs_of_pos d0]
          exact (div_le_self (abs_nonneg _) d1).trans t3
        have := abs_add_le (r (n + 1) - r n / d n) (r n / d n - t / d n * r 0)
        rw [show
            r (n + 1) - r n / d n + (r n / d n - t / d n * r 0) = r (n + 1) - t / d n * r 0
            by ring] at this
        push_cast; linarith
  obtain ⟨t, t0, t1, t2, t3⟩ := key q le_rfl
  have t2 := t2 h2
  have h3 : |r 0 - t * r 0| ≤ (q + 1) * c :=
    by
    have := abs_add_le (r 0 - r q) (r q - t * r 0)
    rw [show r 0 - r q + (r q - t * r 0) = r 0 - t * r 0 by ring,
      abs_sub_comm (r 0) (r q)] at this;
    linarith
  rw [show r 0 - t * r 0 = (1 - t) * r 0 by ring, abs_mul,
    abs_of_nonneg (by linarith)] at h3
  nlinarith [abs_nonneg (r 0)]

end MLC.Bus
