/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvJ

/-!
# The Wave Lemma, part A: the rectangle of the arcs over an interval, and its translates

`notes-review/WaveBd-blueprint.md`, section 4; `DL-waves.md`, Lemma 3.

* `exists_rct`: the conformal rectangle of the quadrilateral `(S h, (v - 1, u), (v, u + 1))`, with
  its values at the rest of the line.
* `Rct.trans`: **the part `1 < Re` of the rectangle is disjoint from all its translates by
  integers**.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Wy
open MLC.Funnel MLC.CanonProof MLC.Pw MLC.Wv MLC.Surf

/--
`Φ : (0, K) × (0, 1) → S h`, with inverse `Ψ`, is the uniformization of the quadrilateral `S h`
with the sides `(v - 1, u)` and `(v, u + 1)`; the outer part of the line is the left side.
-/
structure Rct (h u v K : ℝ) (Φ Ψ : ℂ → ℂ) : Prop where
  pos : 0 < K
  d : DifferentiableOn ℂ Φ (Bx K)
  d' : DifferentiableOn ℂ Ψ (S h)
  m : MapsTo Φ (Bx K) (S h)
  m' : MapsTo Ψ (S h) (Bx K)
  l : ∀ w ∈ Bx K, Ψ (Φ w) = w
  r : ∀ z ∈ S h, Φ (Ψ z) = z
  start :
    ∀ x ∈ Ioo 0 K,
      ∃ s ∈ Ioo (v - 1) u, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) (𝓝 (s : ℂ))
  fin :
    ∀ x ∈ Ioo 0 K,
      ∃ s ∈ Ioo v (u + 1), Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) (𝓝 (s : ℂ))
  bot : ∀ s ∈ Ioo (v - 1) u, Tendsto (fun z => (Ψ z).im) (𝓝[S h] (s : ℂ)) (𝓝 0)
  top : ∀ s ∈ Ioo v (u + 1), Tendsto (fun z => (Ψ z).im) (𝓝[S h] (s : ℂ)) (𝓝 1)
  left : ∀ s : ℝ, s < v - 1 ∨ u + 1 < s → Tendsto (fun z => (Ψ z).re) (𝓝[S h] (s : ℂ)) (𝓝 0)

theorem exists_rct {h u v : ℝ} (hh : 0 < h) (huv : u < v) (hvu : v < u + 1) : ∃ K Φ Ψ,
    Rct h u v K Φ Ψ := by
  have hπ := Real.pi_pos
  obtain ⟨μ, μ', L, h1, h2, k, hk, M⟩ := exists_open' (s := v - 1) (t := u) hh (by linarith)
  set E : ℝ → ℝ := fun x => Real.exp (π * x / h) with hE
  have E0 : ∀ x, 0 < E x := fun x => Real.exp_pos _
  have mono : ∀ {x y : ℝ}, x < y → E x < E y := fun {x y} hxy => Real.exp_lt_exp.2
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hπ) hh)
  set p := E (v - 1) with hp
  set q := E u with hq
  have hpq : p < q := mono (by linarith)
  change Mob h 1 μ k (-k * p) (-k) (k * q) at M
  -- the values at the points that go to the upper line
  set X : ℝ → ℝ := fun e => (e - p) / (e - q) with hX
  have up : ∀ x : ℝ, 0 < X (E x) → Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (((1 / π * Real.log (X (E x))
      : ℝ) : ℂ) + (1 : ℝ) * I)) := fun x hx => by
    have hx1 : E x - q ≠ 0 := fun e => by simp [hX, e] at hx
    have hx2 : E x - p ≠ 0 := fun e => by simp [hX, e] at hx
    have h3 := M.lim one_pos L.m (exp_low x) (show -k * E x + k * q ≠
      0 by rw [show -k * E x + k * q = -k * (E x - q)
      by ring]; exact mul_ne_zero (neg_ne_zero.2 hk.ne') hx1)
      (show k * E x + -k * p ≠ 0 by rw [show k * E x + -k * p =
            k * (E x - p) by ring]; exact mul_ne_zero hk.ne' hx2)
    have e1 : (k * E x + -k * p) / (-k * E x + k * q) = -X (E x) := by
      rw [hX, ← neg_div_neg_eq, show -(-k * E x + k * q) = k * (E x - q) by ring,
          show -(k * E x + -k * p) = k * -(E x - p) by ring, mul_div_mul_left _ _ hk.ne', neg_div]
    change Tendsto μ _ (𝓝 (((1 : ℝ) : ℂ) / π * log (((k * E x + -k * p) / (-k * E x + k * q) : ℝ)
        : ℂ))) at h3
    rw [e1] at h3
    convert h3 using 2
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show log ((-X (E x) : ℝ) : ℂ) = Real.log (X (E x))
      + π * I by rw [log, arg_ofReal_of_neg (neg_lt_zero.2 hx)]; simp [abs_of_pos hx]]
    push_cast; field_simp
  set m : ℝ → ℝ := fun x => 1 / π * Real.log (X (E x)) with hm
  have m_lt : ∀ {x y : ℝ}, 0 < X (E x) → X (E x) < X (E y) → m x < m y := fun {x y}
      h1 h2 => mul_lt_mul_of_pos_left (Real.log_lt_log h1 h2) (by positivity)
  have X_pos : ∀ {x}, u < x → 1 < X (E x) := fun {x} hx => by
    have h3 : q < E x := mono hx
    rw [hX, one_lt_div (by linarith)]; linarith
  have X_anti : ∀ {x y}, u < x → x < y → X (E y) < X (E x) := fun {x y} hx hxy => by
    have h3 : q < E x := mono hx
    have h4 : E x < E y := mono hxy
    simp only [hX]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlo : m (u + 1) < m v := m_lt (zero_lt_one.trans (X_pos (by linarith))) (X_anti huv hvu)
  obtain ⟨K, Φ, Ψ, q'⟩ := MLC.QuadMap.quadMap 1 _ _ one_pos hlo
  have back : ∀ w ∈ Ioo (m (u + 1)) (m v), ∃ x ∈ Ioo v (u + 1), Tendsto μ' (𝓝[S 1] ((w : ℂ)
      + (1 : ℝ) * I)) (𝓝 (x : ℂ)) := fun w hw => by
    set e := Real.exp (π * w / 1) with he
    have e0 : 0 < e := Real.exp_pos _
    have ee : ∀ y, u < y → Real.exp (π * m y / 1) = X (E y) := fun y hy => by
      rw [show π * m y / 1 = Real.log (X (E y)) by simp only [hm]; field_simp, Real.exp_log
          (zero_lt_one.trans (X_pos hy))]
    have h3 : X (E (u + 1)) < e := by rw [← ee _ (by linarith)]; exact Real.exp_lt_exp.2 (by
        nlinarith [hw.1])
    have h4 : e < X (E v) := by rw [← ee _ huv]; exact Real.exp_lt_exp.2 (by nlinarith [hw.2])
    have e1 : 1 < e := (X_pos (by linarith)).trans h3
    have q0 : 0 < q := E0 _
    have h5 : q < E v := mono huv
    have h6 : q < E (u + 1) := mono (by linarith)
    simp only [hX] at h3 h4
    rw [div_lt_iff₀ (by linarith)] at h3
    rw [lt_div_iff₀ (by linarith)] at h4
    have h7 : 0 < q * e - p := by nlinarith
    have h8 : 0 < (q * e - p) / (e - 1) := div_pos h7 (by linarith)
    refine ⟨h / π * Real.log ((q * e - p) / (e - 1)), ⟨?_, ?_⟩, ?_⟩
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hπ, ← div_lt_iff₀' hh, Real.lt_log_iff_exp_lt h8,
        show v * π / h = π * v / h by ring, lt_div_iff₀ (by linarith)]
      change E v * _ < _
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hπ, ← lt_div_iff₀' hh, Real.log_lt_iff_lt_exp h8,
        show (u + 1) * π / h = π * (u + 1) / h by ring, div_lt_iff₀ (by linarith)]
      change _ < E (u + 1) * _
      nlinarith
    · have h9 := Mob.lim_real (M.inv L) hh L.m' (z₀ := (w : ℂ) + (1 : ℝ) * I) (r := -e)
        (exp_up one_pos w) (by
        rw [show (k * q * -e + -(-k * p)) * (-(-k) * -e + k) = k * k * ((q * e - p) * (e - 1))
            by ring]; exact mul_pos (by positivity) (mul_pos h7 (by linarith)))
      rwa [show (k * q * -e + -(-k * p)) / (-(-k) * -e + k) = (q * e - p) / (e - 1) by
        rw [← neg_div_neg_eq, show -(k * q * -e + -(-k * p)) = k * (q * e - p) by ring,
            show -(-(-k) * -e + k) = k * (e - 1) by ring, mul_div_mul_left _ _ hk.ne']] at h9
  have hμ : ∀ s : ℝ, 0 < X (E s) → Tendsto μ (𝓝[S h] (s : ℂ)) (𝓝[S 1] (((m s : ℝ) : ℂ) + (1 : ℝ)
      * I)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨up s hs, eventually_mem_nhdsWithin.mono fun z hz => L.m hz⟩
  refine ⟨K, fun w => μ' (Φ w), fun z => Ψ (μ z), q'.pos, L.d'.comp q'.d q'.m, q'.d'.comp L.d L.m,
      L.m'.comp q'.m, q'.m'.comp L.m, fun w hw => by rw [L.r _ (q'.m hw), q'.l w hw],
    fun z hz => by rw [q'.r _ (L.m hz), L.l z hz], fun x hx => ?_, fun x hx => ?_, fun s hs => ?_,
        fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨r, hr⟩ := q'.start x hx
    obtain ⟨s, hs, h3⟩ := h2 r
    exact ⟨s, hs, h3.comp (tendsto_nhdsWithin_iff.2 ⟨hr, (pt_ev hx).1.mono fun y hy => q'.m hy⟩)⟩
  · obtain ⟨r, hr, h4⟩ := q'.fin x hx
    obtain ⟨s, hs, h3⟩ := back r hr
    exact ⟨s, hs, h3.comp (tendsto_nhdsWithin_iff.2 ⟨h4, (pt_ev hx).2.mono fun y hy => q'.m hy⟩)⟩
  · obtain ⟨r, hr⟩ := h1 s hs
    exact (q'.bot r).comp (tendsto_nhdsWithin_iff.2 ⟨hr, eventually_mem_nhdsWithin.mono fun z hz
        => L.m hz⟩)
  · have h3 : u < s := huv.trans hs.1
    exact (q'.top _ ⟨m_lt (zero_lt_one.trans (X_pos (by linarith))) (X_anti h3 hs.2),
        m_lt (zero_lt_one.trans (X_pos h3)) (X_anti huv hs.1)⟩).comp (hμ s (zero_lt_one.trans
        (X_pos h3)))
  · have h3 : 0 < X (E s) ∧ X (E s) < X (E (u + 1)) := by
      rcases hs with hs | hs
      · have h4 : E s < p := mono hs
        have h5 : 0 < X (E s) := div_pos_of_neg_of_neg (by linarith) (by linarith)
        refine ⟨h5, lt_trans ?_ (X_pos (by linarith))⟩
        simp only [hX]
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · exact ⟨zero_lt_one.trans (X_pos (by linarith)), X_anti (by linarith) hs⟩
    exact (q'.left _ (m_lt h3.1 h3.2)).comp (hμ s h3.1)

namespace Rct
variable {h u v K : ℝ} {Φ Ψ : ℂ → ℂ}

/-- the width of the arcs over `(u, v)` is at most `K` -/
lemma om_le (R : Rct h u v K Φ Ψ) : om h u v ≤ ENNReal.ofReal K :=
  by
  refine pr_open.trans ?_
  rw [pr_fam]
  refine
    Height.pw_le (Ψ := Ψ) ⟨R.d', R.m', ?_, ?_⟩ (isOpen_S h) fun z hz w hw e => by
      rw [← R.r z hz, e, R.r w hw]
  · rintro _ ⟨s, hs, rfl⟩
    exact R.bot s hs
  · rintro _ ⟨s, hs, rfl⟩
    refine (R.top s hs).mono_left ?_
    rw [comap_id]; exact le_rfl

/-- **The part `1 < Re` of the rectangle is disjoint from its translates.** -/
theorem trans (R : Rct h u v K Φ Ψ) (huv : u < v) {j : ℤ} (hj : j ≠ 0) {z : ℂ}
    (hz : z ∈ S h) (h1 : 1 < (Ψ z).re) (h2 : 1 < (Ψ (z + j)).re) : False :=
  by
  have sh : ∀ (i : ℤ) {z : ℂ}, z ∈ S h → z + i ∈ S h := fun i z hz =>
    by
    have h3 : 0 < z.im ∧ z.im < h := hz
    exact ⟨by simpa using h3.1, by simpa using h3.2⟩
  have B : ∀ i : ℤ, BI K K (fun w => Ψ (Φ w + i)) fun w => Ψ (Φ w - i) := fun i =>
    by
    have e : ∀ z, z - i = z + ((-i : ℤ) : ℂ) := fun z => by push_cast; ring
    have hd : ∀ i : ℤ, DifferentiableOn ℂ (fun w => Ψ (Φ w + i)) (Bx K) := fun i =>
      R.d'.comp (R.d.add_const _) fun w hw => sh i (R.m hw)
    refine
      ⟨hd i, fun w hw => R.m' (sh i (R.m hw)), ?_, fun w hw => ?_, fun w hw => ?_,
        fun w hw => ?_⟩
    · exact (hd (-i)).congr fun w _ => congrArg Ψ (e _)
    · simp only [e]; exact R.m' (sh _ (R.m hw))
    · rw [R.r _ (sh i (R.m hw)), add_sub_cancel_right, R.l w hw]
    · simp only [e]; rw [R.r _ (sh _ (R.m hw))]; push_cast;
      rw [neg_add_cancel_right, R.l w hw]
        -- each vertical line has a translated end outside the two sides
  have N :
    ∀ i : ℤ,
      i ≠ 0 → ∀ s ∈ Ioo 0 K, ∀ t > 0, ∃ y ∈ Ioo (0 : ℝ) 1, (Ψ (Φ (s + y * I) + i)).re < t :=
    fun i hi s hs t ht =>
    by
    have key :
      ∀ {l : Filter ℝ} [l.NeBot] {x : ℝ},
        (x + i < v - 1 ∨ u + 1 < x + i) →
          Tendsto (fun y : ℝ => Φ (s + y * I)) l (𝓝 (x : ℂ)) →
            (∀ᶠ y in l, y ∈ Ioo (0 : ℝ) 1) →
              ∃ y ∈ Ioo (0 : ℝ) 1, (Ψ (Φ (s + y * I) + i)).re < t :=
      fun {l _ x} hx hl hm =>
      by
      have h3 : Tendsto (fun y : ℝ => Φ (s + y * I) + i) l (𝓝[S h] ((x + i : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_iff.2
          ⟨by push_cast; exact hl.add_const _, hm.mono fun y hy => sh i (R.m (bx_pt hs hy))⟩
      obtain ⟨y, h4, h5⟩ := ((((R.left _ hx).comp h3).eventually_lt_const ht).and hm).exists
      exact ⟨y, h5, h4⟩
    rcases hi.lt_or_gt with h3 | h3
    · obtain ⟨x, hx, h4⟩ := R.start s hs
      have : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
      exact key (.inl (by linarith [hx.2])) h4 (Ioo_mem_nhdsGT one_pos)
    · obtain ⟨x, hx, h4⟩ := R.fin s hs
      have : (1 : ℝ) ≤ i := by exact_mod_cast h3
      exact key (.inr (by linarith [hx.1])) h4 (Ioo_mem_nhdsLT one_pos)
  refine
    (B j).cross (N j hj) (fun s hs t ht => ?_) (R.m' hz) h1
      (by simpa only [R.r z hz] using h2)
  obtain ⟨y, hy, h3⟩ := N (-j) (neg_ne_zero.2 hj) s hs t ht
  exact ⟨y, hy, by simpa [sub_eq_add_neg] using h3⟩

end Rct

end MLC.Wy
