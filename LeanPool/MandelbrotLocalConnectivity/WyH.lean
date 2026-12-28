/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyG
public import LeanPool.MandelbrotLocalConnectivity.WyD
public import LeanPool.MandelbrotLocalConnectivity.WyF

/-!
# The Wave Lemma, part H: the Wave Lemma for maps of strips

`Q` is the cover downstairs, `χ` the inclusion of the upper disk seen in the strips, `η` the
inclusion of the big preimage (period `d`). `G = Q ∘ χ ∘ η` is a covering with period `d`.
Over `(u, v)` the map `η` has real boundary values for two shifts `ja`, `jb` that are different
modulo `d`. Then the leaves over `(u, v)` lift to two arcs or to a vertical arc, and `strip_bound`
applies.

* `wave`: `ω(u, v) ≤ 2 ^ (N + 1) / h + 24 N + 13`, if `d ≤ 2 ^ N`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Pw MLC.Surf
open MLC.Wv (om)

/-- the part of a curve over an interval -/
noncomputable def cut (c : Cv) {p q : ℝ} (hp : c.a ≤ p) (hpq : p < q) (hq : q ≤ c.b) : Cv where
  a := p
  b := q
  γ := c.γ
  γ' := c.γ'
  X := c.X
  lt := hpq
  cont := c.cont.mono (Ioo_subset_Ioo hp hq)
  cnt := c.cnt
  der t ht := c.der t ⟨Ioo_subset_Ioo hp hq ht.1, ht.2⟩

lemma cut_part (c : Cv) {p q : ℝ} (hp : c.a ≤ p) (hpq : p < q) (hq : q ≤ c.b) :
    Part (cut c hp hpq hq) c :=
  ⟨Ioo_subset_Ioo hp hq, fun _ _ => rfl⟩

/-- two components are equal or disjoint -/
lemma Cmp.eq_or {η : ℂ → ℂ} {h a b p q p' q' : ℝ} {g k k' : ℝ → ℂ} (H : Cmp η h g a b p q k)
    (H' : Cmp η h g a b p' q' k') : (p = p' ∧ q = q') ∨ Disjoint (Ioo p q) (Ioo p' q') :=
  by
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨t, ht, ht'⟩ := not_disjoint_iff.1 h2
  have i1 : ∀ s ∈ Ioo p q, g s ∈ η '' S h := fun s hs =>
    ⟨_, (H.lift s hs).1, (H.lift s hs).2⟩
  have i2 : ∀ s ∈ Ioo p' q', g s ∈ η '' S h := fun s hs =>
    ⟨_, (H'.lift s hs).1, (H'.lift s hs).2⟩
  have e1 : p = p' := by
    rcases lt_trichotomy p p' with h3 | h3 | h3
    · rcases H'.left with h4 | h4
      · linarith [H.ap]
      · exact absurd (i1 p' ⟨h3, ht'.1.trans ht.2⟩) h4
    · exact h3
    · rcases H.left with h4 | h4
      · linarith [H'.ap]
      · exact absurd (i2 p ⟨h3, ht.1.trans ht'.2⟩) h4
  have e2 : q = q' := by
    rcases lt_trichotomy q q' with h3 | h3 | h3
    · rcases H.right with h4 | h4
      · linarith [H'.qb]
      · exact absurd (i2 q ⟨ht'.1.trans ht.2, h3⟩) h4
    · exact h3
    · rcases H'.right with h4 | h4
      · linarith [H.qb]
      · exact absurd (i1 q' ⟨ht.1.trans ht'.2, h3⟩) h4
  exact h1 e1 e2

variable {h h' u v K : ℝ} {N d : ℕ} {Φ Ψ G P η χ : ℂ → ℂ} {β : ℝ ≃o ℝ}

/-- almost every leaf has only lifts that converge at both ends -/
lemma good_leaves (R : Rct h u v K Φ Ψ) (huv : u < v) (hG : DifferentiableOn ℂ G (S h))
    (hc : ∀ z ∈ S h, deriv G z ≠ 0) (hP : DifferentiableOn ℂ P (S h))
    (hPi : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ i : ℤ, w = z + i) :
    ∃ X : Set ℝ,
      volume (Ioo 1 K \ X) = 0 ∧
        ∀ s ∈ X ∩ Ioo 1 K,
          ∀ c,
            Leaf (fun w => P (Φ w)) s c →
              ∀ p q,
                ∀ k : ℝ → ℂ,
                  0 ≤ p →
                    p < q →
                      q ≤ 1 →
                        ContinuousOn k (Ioo p q) →
                          (∀ t ∈ Ioo p q, k t ∈ S h ∧ G (k t) = c.γ t) →
                            (∃ z, Tendsto k (𝓝[>] p) (𝓝 z)) ∧
                              ∃ z, Tendsto k (𝓝[<] q) (𝓝 z) :=
  by
  set X : Set ℝ :=
    {s |
      ∀ c,
        Leaf (fun w => P (Φ w)) s c →
          ∀ p q,
            ∀ k : ℝ → ℂ,
              0 ≤ p →
                p < q →
                  q ≤ 1 →
                    ContinuousOn k (Ioo p q) →
                      (∀ t ∈ Ioo p q, k t ∈ S h ∧ G (k t) = c.γ t) →
                        (∃ z, Tendsto k (𝓝[>] p) (𝓝 z)) ∧
                          ∃ z, Tendsto k (𝓝[<] q) (𝓝 z)} with
    hX
  refine ⟨X, ?_, fun s hs => hs.1⟩
  have sub : ∀ w ∈ Bx (K - 1), w + 1 ∈ Bx K ∧ 1 < (w + 1).re := fun w hw =>
    by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp; linarith [hw.1.1]
    · simp; linarith [hw.1.2]
    · simpa using hw.2
    · simp; linarith [hw.1.1]
  have hq : DifferentiableOn ℂ (fun w => P (Φ (w + 1))) (Bx (K - 1)) :=
    hP.comp (R.d.comp (by fun_prop) fun w hw => (sub w hw).1) fun w hw => R.m (sub w hw).1
  have hi : InjOn (fun w => P (Φ (w + 1))) (Bx (K - 1)) := fun w hw w' hw' e =>
    by
    obtain ⟨i, hi⟩ := hPi _ (R.m (sub w hw).1) _ (R.m (sub w' hw').1) e
    have h1 : i = 0 := by
      by_contra h0
      refine
        R.trans huv h0 (R.m (sub w hw).1) (by rw [R.l _ (sub w hw).1]; exact (sub w hw).2)
          ?_
      rw [← hi, R.l _ (sub w' hw').1]; exact (sub w' hw').2
    rw [h1, Int.cast_zero, add_zero] at hi
    have h2 := congrArg Ψ hi
    rw [R.l _ (sub w hw).1, R.l _ (sub w' hw').1] at h2
    exact (add_right_cancel h2).symm
  set Y : Set ℝ := (fun x : ℝ => x + 1) ⁻¹' (Ioo 1 K \ X) with hY
  have h1 :=
    leaf_lower hq hi (X := Y) fun x hx => ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  rw [hY, measure_preimage_add_right] at h1
  refine le_antisymm (h1.trans ?_) zero_le
  rw [← pw_land hG hc]
  refine w1 ?_
  rintro c ⟨x, ⟨hx1, hx⟩, l1, l2, l3⟩
  rw [hX, mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨c', ⟨m1, m2, m3⟩, p, q, k, k1, k2, k3, k4, k5, k6⟩ := hx
  refine
    ⟨cut c (p := p) (q := q) (by rw [l1]; exact k1) k2 (by rw [l2]; exact k3),
      ⟨k, ⟨k4, fun t ht => ⟨(k5 t ht).1, (k5 t ht).2.trans ?_⟩⟩, fun h9 => ?_⟩,
      cut_part _ _ _ _⟩
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo k1 k3 ht
    change c'.γ t = c.γ t
    rw [m3 t ht', l3 t ht']; push_cast; ring_nf
  · obtain ⟨z, hz⟩ := h9.2; exact k6 h9.1 z hz

/-- **The Wave Lemma for maps of strips.** -/
theorem wave (hh : 0 < h) (huv : u < v) (hvu : v < u + 1) (C : Cm χ h' h β)
    (E : Et η h h' d) (hdN : d ≤ 2 ^ N) {ja jb : ℤ} (hj : ¬(d : ℤ) ∣ ja - jb)
    (ha :
      ∀ s ∈ Ioo (u + ja) (v + ja),
        ∃ s' ∈ Icc (β.symm u) (β.symm v), Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (s' : ℂ)))
    (hb :
      ∀ s ∈ Ioo (u + jb) (v + jb),
        ∃ s' ∈ Icc (β.symm u) (β.symm v), Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (s' : ℂ)))
    (hP : DifferentiableOn ℂ P (S h)) (hP' : ∀ z ∈ S h, deriv P z ≠ 0)
    (hPp : ∀ z ∈ S h, P (z + 1) = P z)
    (hPi : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ i : ℤ, w = z + i) :
    om h u v ≤ ENNReal.ofReal (2 ^ (N + 1) / h + 24 * N + 13) :=
  by
  obtain ⟨K, Φ, Ψ, R⟩ := exists_rct hh huv hvu
  set G : ℂ → ℂ := fun z => P (χ (η z)) with hGdef
  have mG : ∀ z ∈ S h, χ (η z) ∈ S h := fun z hz => C.maps (E.maps hz)
  have hd1 : DifferentiableOn ℂ (fun z => χ (η z)) (S h) := C.hol.comp E.hol E.maps
  have hG : DifferentiableOn ℂ G (S h) := hP.comp hd1 mG
  have hc : ∀ z ∈ S h, deriv G z ≠ 0 := fun z hz =>
    by
    have o := isOpen_S h
    have o' := isOpen_S h'
    have a1 := (E.hol.differentiableAt (o.mem_nhds hz)).hasDerivAt
    have a2 := (C.hol.differentiableAt (o'.mem_nhds (E.maps hz))).hasDerivAt
    have a3 := (hP.differentiableAt (o.mem_nhds (mG z hz))).hasDerivAt
    have a4 := (a3.comp z (a2.comp z a1)).deriv
    change deriv (P ∘ χ ∘ η) z ≠ 0
    rw [a4]
    exact
      mul_ne_zero (hP' _ (mG z hz))
        (mul_ne_zero (C.ne _ (E.maps hz)) (Koebe.deriv_ne_zero_of_injOn o E.hol E.inj hz))
  have hp : ∀ z ∈ S h, G (z + d) = G z := fun z hz => by
    simp only [hGdef]
    rw [E.per z hz, C.per _ (E.maps hz), hPp _ (mG z hz)]
  obtain ⟨X, hX, hL⟩ := good_leaves R huv hG hc hP hPi
  refine strip_bound R hh huv hvu E.d0 hdN hG hc hp hj hP hPi hX fun s hs c hlf => ?_
  have hsK : s ∈ Ioo 0 K := ⟨by linarith [hs.2.1], hs.2.2⟩
  obtain ⟨x, hx, x1⟩ := R.start s hsK
  obtain ⟨y, hy, y1⟩ := R.fin s hsK
  set ℓ : ℝ → ℂ := fun t => Φ (s + t * I) with hℓ
  have hsb : ∀ t ∈ Ioo (0 : ℝ) 1, (s + t * I : ℂ) ∈ Bx K := fun t ht =>
    ⟨by simpa using hsK, by simpa using ht⟩
  have ℓm : ∀ t ∈ Ioo (0 : ℝ) 1, ℓ t ∈ S h := fun t ht => R.m (hsb t ht)
  have ℓc : ContinuousOn ℓ (Ioo 0 1) := R.d.continuousOn.comp (by fun_prop) hsb
  have hcℓ : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t = P (ℓ t) := hlf.2.2
  obtain ⟨T, hT, g, g1, g2, g3, g4⟩ := C.lift ℓc ℓm x1 y1
  have sT : ∀ t ∈ Ioo 0 T, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_le hT.2⟩
  have hLg : Lnd η h g 0 T := fun p q k k1 k2 k3 k4 k5 =>
    hL s hs c hlf p q k k1 k2 (k3.trans hT.2) k4 fun t ht =>
      ⟨(k5 t ht).1, by
        have ht' : t ∈ Ioo 0 T := Ioo_subset_Ioo k1 k3 ht
        simp only [hGdef]
        rw [(k5 t ht).2, (g2 t ht').2, hcℓ t (sT t ht')]⟩
        -- the curve of the strip that belongs to a component
  have mk :
    ∀ {p q k},
      Cmp η h g 0 T p q k →
        ∃ κ e : Cv,
          κ.a = p ∧
            κ.b = q ∧ κ.γ = k ∧ In κ (S h) ∧ Img G κ e ∧ Part e c ∧ e.a = p ∧ e.b = q :=
    fun {p q k} Z => by
    have p1 : c.a ≤ p := by rw [hlf.1]; exact Z.ap
    have q1 : q ≤ c.b := by rw [hlf.2.1]; exact Z.qb.trans hT.2
    have k5 : ∀ t ∈ Ioo p q, k t ∈ S h ∧ G (k t) = (cut c p1 Z.pq q1).γ t := fun t ht =>
      ⟨(Z.lift t ht).1,
        by
        have ht' : t ∈ Ioo 0 T := Ioo_subset_Ioo Z.ap Z.qb ht
        change G (k t) = c.γ t
        simp only [hGdef]
        rw [(Z.lift t ht).2, (g2 t ht').2, hcℓ t (sT t ht')]⟩
    exact
      ⟨(cut c p1 Z.pq q1).lift (isOpen_S h) hG hc Z.cont k5, cut c p1 Z.pq q1, rfl, rfl,
        rfl, fun t ht => (k5 t ht).1, ⟨rfl, rfl, fun t ht => (k5 t ht).2.symm⟩,
        cut_part _ _ _ _, rfl, rfl⟩
  rcases g4 with ⟨rfl, g4⟩ | g4
  · right
    have hlt : β.symm x < β.symm u := β.symm.strictMono hx.2
    have hgt : β.symm v < β.symm y := β.symm.strictMono hy.1
    have hval :
      ∀ {j : ℤ},
        (∀ s ∈ Ioo (u + j) (v + j),
            ∃ s' ∈ Icc (β.symm u) (β.symm v), Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (s' : ℂ))) →
          ∀ s ∈ Ioo (u + j) (v + j),
            ∃ s' ∈ Ioo (β.symm x) (β.symm y), Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (s' : ℂ)) :=
      fun {j} H s hs => by
      obtain ⟨s', h1, h2⟩ := H s hs
      exact ⟨s', ⟨hlt.trans_le h1.1, h1.2.trans_lt hgt⟩, h2⟩
    have gm : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S h' := fun t ht => (g2 t ht).1
    obtain ⟨p, q, k, Z, a, b, k1, k2, k3, k4⟩ :=
      E.over_arc (by linarith) (hval ha) one_pos g1 gm g3 g4 hLg
    obtain ⟨p', q', k', Z', a', b', k1', k2', k3', k4'⟩ :=
      E.over_arc (by linarith) (hval hb) one_pos g1 gm g3 g4 hLg
    obtain ⟨κ, e, m1, m2, m3, m4, m5, m6, m7, m8⟩ := mk Z
    obtain ⟨κ', e', m1', m2', m3', m4', m5', m6', m7', m8'⟩ := mk Z'
    have o1 : Ov h u v ja κ :=
      ⟨m4, a, b, k1, k2, by rw [m1, m3]; exact k3, by rw [m2, m3]; exact k4⟩
    have o2 : Ov h u v jb κ' :=
      ⟨m4', a', b', k1', k2', by rw [m1', m3']; exact k3', by rw [m2', m3']; exact k4'⟩
    rcases Z.eq_or Z' with ⟨rfl, rfl⟩ | hdj
    · have ek : EqOn k' k (Ioo p q) := fun t ht =>
        E.inj (Z'.lift t ht).1 (Z.lift t ht).1 ((Z'.lift t ht).2.trans (Z.lift t ht).2.symm)
      refine ⟨κ, o1, κ, ⟨m4, a', b', k1', k2', ?_, ?_⟩, e, e, ⟨m5, m6⟩, ⟨m5, m6⟩, .inl rfl⟩
      · rw [m1, m3]; exact k3'.congr' (mem_of_superset (Ioo_mem_nhdsGT Z.pq) ek)
      · rw [m2, m3]; exact k4'.congr' (mem_of_superset (Ioo_mem_nhdsLT Z.pq) ek)
    · exact
        ⟨κ, o1, κ', o2, e, e', ⟨m5, m6⟩, ⟨m5', m6'⟩,
          .inr (by rw [m7, m8, m7', m8']; exact hdj)⟩
  · left
    obtain ⟨p, k, Z, ⟨a, k1⟩, k2⟩ := E.esc_arc hT.1 g1 (fun t ht => (g2 t ht).1) g3 g4 hLg
    obtain ⟨κ, e, m1, m2, m3, m4, m5, m6, -, -⟩ := mk Z
    refine ⟨κ, ⟨m4, ?_, ?_⟩, e, m5, m6⟩
    · rw [m1, m3]
      have he := (continuous_im.tendsto _).comp k1
      rwa [ofReal_im] at he
    · rw [m2, m3]
      exact k2

end MLC.Wy
