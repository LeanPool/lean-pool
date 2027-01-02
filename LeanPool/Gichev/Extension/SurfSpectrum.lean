/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfFinite

/-!
# Index spectra of harmonic germs on surfaces
-/

@[expose] public section

/-!
The surface spectrum. The input is a metric in a reference chart and a
compatible oriented isothermal coordinate for it. Existence of the latter
is not part of this theorem. The supplied harmonic equation is tested
in the reference chart and the order is defined by Fréchet differentials.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart
open Filter Topology Real InnerProductSpace
open scoped ContDiff

variable {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {u v : S → ℝ}
  {D : ℤ} {a b : Chart o} {c e : ℂ}

theorem surface_range (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) : a.RangeAt b k l c e D ↔ PairRange k l c e D :=
  h.range.trans (occurs_iff h.conformal hk hl n m)

theorem surface_shared (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : SharedRay k l c e) :
    a.RangeAt b k l c e D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l :=
  h.range.trans (shared_indices h.conformal hk hl n m ray)

theorem surface_separated (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : ¬SharedRay k l c e) :
    (∃! D, a.RangeAt b k l c e D) ∧
    ∀ D, a.RangeAt b k l c e D → D = 0 ∨ D.natAbs = k.gcd l := by
  simp_rw [h.range]
  exact separated_indices h.conformal hk hl n m ray

theorem surface_polynomials (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (d : a.RangeAt b k l c e D) :
    ∃ u v : S → ℝ, b.PolynomialGerm u ∧ b.PolynomialGerm v ∧
      a.Initial b u k c ∧ a.Initial b v l e ∧
      u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D := by
  obtain ⟨u, v, p, q, U, V, zu, zv, i, W⟩ :=
    polynomial_attainment h.conformal hk hl n m (h.range.mp d)
  have f := h.initial.mpr U
  have g := h.initial.mpr V
  exact ⟨u, v, p, q, f, g, zu, zv, i, (h.index_iff f.1 g.1).mpr W⟩

theorem surface_indices (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l) :
    (∃ c e : ℂ, c ≠ 0 ∧ e ≠ 0 ∧ a.RangeAt b k l c e D) ↔
      D = 0 ∨ D.natAbs ∣ k.gcd l := by
  rw [← all_planar_indices hk hl]
  constructor
  · rintro ⟨c, e, n, m, w⟩
    exact ⟨c, e, n, m, (surface_range h hk hl n m).mp w⟩
  rintro ⟨c, e, n, m, w⟩
  exact ⟨c, e, n, m, (surface_range h hk hl n m).mpr w⟩

/-- Positive finite orders, canonical leading forms and the index restriction
at an isolated common zero. No finite-order hypothesis is needed here. -/
theorem surface_point (h : a.IsothermalFor b) (p : a.Harmonic u) (q : a.Harmonic v)
    (zu : u o = 0) (zv : v o = 0) (i : Punctured o u v) :
    ∃ k l : ℕ, ∃ c e : ℂ, 0 < k ∧ 0 < l ∧ c ≠ 0 ∧ e ≠ 0 ∧
      a.Order u k ∧ a.Order v l ∧ b.Taylor u k = piece k c ∧ b.Taylor v l = piece l e ∧
      ∃! D : ℤ, a.Index u v D ∧ (D = 0 ∨ D.natAbs ∣ k.gcd l) ∧
        D.natAbs ≤ k.gcd l ∧ (¬SharedRay k l c e → D = 0 ∨ D.natAbs = k.gcd l) := by
  obtain ⟨⟨k, hk, A⟩, ⟨l, hl, B⟩⟩ := harmonic_orders (h.euclidean.mp p) (h.euclidean.mp q)
    ((b.origin_eq u).trans zu) ((b.origin_eq v).trans zv) (b.isolated_iff.mp i)
  have U := (change_order h.compatible.symm (h.conformal.smooth (h.harmonic.mp p)) A).1
  have V := (change_order h.compatible.symm (h.conformal.smooth (h.harmonic.mp q)) B).1
  obtain ⟨c, n, C, _⟩ := h.leading p hk U
  obtain ⟨e, m, E, _⟩ := h.leading q hl V
  obtain ⟨D, d, uniq⟩ := degree_exists (pair_cont (h.smooth p) (h.smooth q)) (a.isolated_iff.mp i)
  have w : a.RangeAt b k l c e D := ⟨u, v, ⟨p, U, C⟩, ⟨q, V, E⟩, zu, zv, i, d⟩
  have dvd := (surface_indices (D := D) h hk hl).mp ⟨c, e, n, m, w⟩
  refine ⟨k, l, c, e, hk, hl, n, m, U, V, C, E, D, ⟨d, dvd, ?_, ?_⟩, fun i hi => uniq i hi.1⟩
  · rcases dvd with rfl|a
    · simp
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hk) a
  exact fun ray => (surface_separated h hk hl n m ray).2 D w

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart
end
