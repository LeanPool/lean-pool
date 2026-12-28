/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonA

/-!
# Canonical weighted arc diagrams, part B: ideal intervals and arcs

(0.1), (0.3) of `notes-canonical-diagram.md`: the ideal intervals over one end are disjoint or
equal, with their translates. Arcs, their equivalence, reversal.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.CanonProof
open MLC.Funnel

lemma lift_eq_add {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}
    (H : Sys Y F P h) {e f g : ι} {T T' V V' : ℂ → ℂ}
    (L : Lift (P e) (P f) (h e) (h f) T T') (M : Lift (P e) (P g) (h e) (h g) V V') {z : ℂ}
    (hz : z ∈ S (h e)) (h1 : T z ∈ S (h f / 2)) (h2 : V z ∈ S (h g / 2)) :
    f = g ∧ ∃ n : ℤ, ∀ x ∈ S (h e), V x = T x + n :=
  by
  obtain ⟨h3, n, hn⟩ := H.triv (L.symm.trans M) h1 (by simpa [L.l z hz] using h2)
  refine ⟨h3, n, fun x hx => ?_⟩
  have := hn (T x) (L.m hx)
  simpa [L.l x hx] using this

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} (H : Sys Y F P h)
include H

/--
**(0.1)** Two ideal intervals over the end `e` that meet are equal, and the lifts differ by a
translation.
-/
theorem Sys.same {e f g : ι} {T T' V V' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T')
    (N : Nt (h e) (h f) T) (M : Lift (P e) (P g) (h e) (h g) V V') (N' : Nt (h e) (h g) V)
    {x : ℝ} (h1 : x ∈ Jv (h e) (h f) T) (h2 : x ∈ Jv (h e) (h g) V) :
    f = g ∧ ∃ n : ℤ, ∀ z ∈ S (h e), V z = T z + n :=
  by
  obtain ⟨a, b, c, d, C⟩ := H.cf L N
  obtain ⟨a', b', c', d', C'⟩ := H.cf M N'
  obtain ⟨z, hz, k1, k2⟩ := h1
  obtain ⟨w, hw, k3, k4⟩ := h2
  rcases le_total z.im w.im with h | h
  · exact lift_eq_add H L M hw (C.mono L.m hz hw (by rw [k2, k4]) h k1) k3
  · exact lift_eq_add H L M hz k1 (C'.mono M.m hw hz (by rw [k2, k4]) h k3)

theorem Sys.Jv_Ioo {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T')
    (N : Nt (h e) (h f) T) : ∃ lo hi, lo < hi ∧ Jv (h e) (h f) T = Ioo lo hi :=
  by
  obtain ⟨a, b, c, d, C⟩ := H.cf L N
  refine ⟨_, _, ?_, C.Jv_eq L.m⟩
  have h1 := C.α_pos
  have h2 := C.β_lt
  have h3 := H.pos e
  have hp := Real.pi_pos
  refine
    mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos (by linarith) (by linarith))
        (div_lt_div_of_pos_right (by linarith) (by linarith)))
      (by positivity)

omit H in
lemma Jv_congr {h h' : ℝ} {T V : ℂ → ℂ} {n : ℤ} (hV : ∀ z ∈ S h, V z = T z + n) :
    Jv h h' V = Jv h h' T :=
  by
  have e : ∀ z ∈ S h, (V z ∈ S (h' / 2) ↔ T z ∈ S (h' / 2)) := fun z hz => by
    rw [hV z hz]
    simp [S]
  ext x;
  exact
    ⟨fun ⟨z, h1, h2, h3⟩ => ⟨z, h1, (e z h1).1 h2, h3⟩, fun ⟨z, h1, h2, h3⟩ =>
      ⟨z, h1, (e z h1).2 h2, h3⟩⟩

omit H in
lemma Jv_shift {h h' : ℝ} {T : ℂ → ℂ} (n : ℤ) {x : ℝ} :
    x ∈ Jv h h' (fun z => T (z + n)) ↔ x + n ∈ Jv h h' T :=
  by
  constructor
  · rintro ⟨z, h1, h2, h3⟩; exact ⟨z + n, add_mem h1 n, h2, by simp [h3]⟩
  · rintro ⟨z, h1, h2, h3⟩
    refine
      ⟨z - n, by simpa [sub_eq_add_neg] using add_mem h1 (-n), by simpa using h2, by
        simp [h3]⟩

omit H in
lemma Nt_shift {h h' : ℝ} {T : ℂ → ℂ} (N : Nt h h' T) (n : ℤ) :
    Nt h h' (fun z => T (z + n)) := fun _ hz => N _ (add_mem hz n)

/-- distinct translates of an ideal interval are disjoint -/
theorem Sys.trans_disj {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T')
    (N : Nt (h e) (h f) T) {x : ℝ} {n : ℤ} (h1 : x ∈ Jv (h e) (h f) T)
    (h2 : x + n ∈ Jv (h e) (h f) T) : n = 0 :=
  by
  obtain ⟨-, m, hm⟩ :=
    H.same L N ((lift_shift (H.af e) n).trans L) (Nt_shift N n) h1 ((Jv_shift n).2 h2)
  have h3 : ∀ y, y ∈ Jv (h e) (h f) T → y + n ∈ Jv (h e) (h f) T := fun y hy =>
    (Jv_shift n).1 (by rw [Jv_congr hm]; exact hy)
  have h4 : ∀ k : ℕ, x + k * n ∈ Jv (h e) (h f) T := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => have := h3 _ ih; push_cast; convert this using 1; ring
  obtain ⟨lo, hi, -, hJ⟩ := H.Jv_Ioo L N
  rw [hJ] at h4
  by_contra hn
  obtain ⟨k, hk⟩ := exists_nat_gt (hi - lo)
  have h5 := h4 k
  have h6 := h4 0
  have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h8 : |(k : ℝ) * n| < hi - lo := by
    rw [abs_lt]; simp only [mem_Ioo, Nat.cast_zero, zero_mul, add_zero] at h5 h6;
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  rw [abs_mul, Nat.abs_cast] at h8
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end

lemma exp_inj {h : ℝ} (hh : 0 < h) {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h)
    (e : exp (π * z / h) = exp (π * w / h)) : z = w :=
  by
  have h1 := (MLC.CoverFacts.exp_im hh hz).2
  have h2 := (MLC.CoverFacts.exp_im hh hw).2
  have h3 :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [h1.1, Real.pi_pos]) h1.2.le
      (by linarith [h2.1, Real.pi_pos]) h2.2.le e
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp at h3; exact h3

lemma exp_onto {h : ℝ} (hh : 0 < h) {ζ : ℂ} (hζ : 0 < ζ.im) : ∃ z ∈ S h, exp (π * z / h) = ζ := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  refine ⟨((h / π : ℝ) : ℂ) * log ζ, ?_, ?_⟩
  · have h1 : 0 < arg ζ := by
      rcases (arg_nonneg_iff.2 hζ.le).lt_or_eq with h | h
      · exact h
      · have := arg_eq_zero_iff.1 h.symm; rw [← this.2] at hζ; exact absurd hζ (lt_irrefl _)
    have h2 : arg ζ < π := by
      refine lt_of_le_of_ne (arg_le_pi _) fun h => ?_
      have := (arg_eq_pi_iff.1 h).2; linarith
    have hp := Real.pi_pos
    refine ⟨?_, ?_⟩ <;> rw [Complex.im_ofReal_mul, log_im]
    · positivity
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; exact mul_lt_mul_of_pos_left h2 hh
  · rw [show (π * (((h / π : ℝ) : ℂ) * log ζ) / h : ℂ) = log ζ by push_cast; field_simp, exp_log h0]

/-- an involution in Moebius form is trivial or has a fixed point -/
lemma Mob.fix {h : ℝ} (hh : 0 < h) {Q : ℂ → ℂ} {a b c d : ℝ} (M : Mob h h Q a b c d) (hc : c ≠ 0)
    (hm : MapsTo Q (S h) (S h)) (hQ : ∀ z ∈ S h, Q (Q z) = z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ S h) (hne : Q z₀ ≠ z₀) : ∃ z ∈ S h, Q z = z := by
  have h1 := M.eq z₀ hz₀
  have h2 := M.eq _ (hm hz₀)
  rw [hQ z₀ hz₀] at h2
  have h3 : ((a + d : ℝ) : ℂ) * (exp (π * Q z₀ / h) - exp (π * z₀ / h)) = 0 :=
      by push_cast; linear_combination h1 - h2
  have h4 : a + d = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · exact absurd (exp_inj hh (hm hz₀) hz₀ (sub_eq_zero.1 h)) hne
  have hd : d = -a := by linarith
  have hdet : -a ^ 2 - b * c = 1 := by have := M.det; rw [hd] at this; linarith
  obtain ⟨z, hz, he⟩ := exp_onto hh (ζ := ((a / c : ℝ) : ℂ) + ((1 / |c| : ℝ) : ℂ) * I)
      (by
        simp only [add_im, mul_im, ofReal_im, ofReal_re, I_im, I_re, mul_one, zero_mul,
          add_zero, zero_add]
        positivity)
  refine ⟨z, hz, exp_inj hh (hm hz) hz ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs : ((1 / |c| : ℝ) : ℂ) ^ 2 * c ^ 2 = 1 := by
    have : (1 / |c|) ^ 2 * c ^ 2 = 1 := by rw [div_pow, sq_abs]; field_simp
    exact_mod_cast this
  have hq : (a : ℂ) / c * c = a := div_mul_cancel₀ _ hc'
  have hdet' : -(a : ℂ) ^ 2 - b * c = 1 := by exact_mod_cast hdet
  -- the fixed point equation
  have h5 : c * exp (π * z / h) ^ 2 - 2 * a * exp (π * z / h) - b = 0 := by
    refine mul_right_cancel₀ hc' ?_
    have h6 : exp (π * z / h) * c = a + ((1 / |c| : ℝ) : ℂ) * c * I :=
        by rw [he]; push_cast; linear_combination hq
    linear_combination (exp (π * z / h) * c - a + ((1 / |c| : ℝ) : ℂ) * c * I) * h6 - hs + (((1 /
        |c| : ℝ) : ℂ) ^ 2 * c ^ 2) * I_sq + hdet'
  have h7 := M.eq z hz
  have h8 : (c : ℂ) * exp (π * z / h) + d ≠ 0 := by
    intro h9
    have h10 := congrArg Complex.im h9
    rw [he] at h10
    simp only [add_im, mul_im, ofReal_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_mul,
      add_zero, zero_add] at h10
    exact (mul_ne_zero hc (div_ne_zero one_ne_zero (abs_ne_zero.mpr hc))) h10
  refine mul_right_cancel₀ h8 (h7.trans ?_)
  rw [hd]; push_cast; linear_combination -h5

/-! ## Arcs -/

/-- An oriented arc with a choice of its lift: a pair of ideal intervals `(I, J)`. -/
structure Arc {ι : Type*} (P : ι → ℂ → ℂ) (h : ι → ℝ) where
  /-- The index of the strip containing the initial ideal interval. -/
  e : ι
  /-- The index of the strip containing the terminal ideal interval. -/
  f : ι
  /-- The lift from the initial strip to the terminal strip. -/
  T : ℂ → ℂ
  /-- The inverse of the lift on the terminal strip. -/
  T' : ℂ → ℂ
  L : Lift (P e) (P f) (h e) (h f) T T'
  N : Nt (h e) (h f) T

namespace Arc
variable {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- the ideal interval at the far side -/
def J (a : Arc P h) : Set ℝ := Jv (h a.e) (h a.f) a.T

/-- the reversed arc -/
def rev (hp : ∀ e, 0 < h e) (a : Arc P h) : Arc P h :=
  ⟨a.f, a.e, a.T', a.T, a.L.symm, a.N.symm a.L (hp _)⟩

@[simp] lemma rev_rev (hp : ∀ e, 0 < h e) (a : Arc P h) : (a.rev hp).rev hp = a := rfl

/-- `b` is the same arc as `a`, with another lift -/
def Eqv (a b : Arc P h) : Prop :=
  a.e = b.e ∧ a.f = b.f ∧ ∃ n m : ℤ, ∀ z ∈ S (h a.e), b.T (z + n) = a.T z + m

lemma Eqv.refl (a : Arc P h) : a.Eqv a := ⟨rfl, rfl, 0, 0, by simp⟩

lemma Eqv.symm {a b : Arc P h} (E : a.Eqv b) : b.Eqv a := by
  obtain ⟨h1, h2, n, m, h3⟩ := E
  refine ⟨h1.symm, h2.symm, -n, -m, fun z hz => ?_⟩
  have := h3 (z + (-n : ℤ)) (add_mem (by rw [h1]; exact hz) _)
  push_cast at this ⊢
  rw [neg_add_cancel_right] at this; rw [this]; ring

lemma Eqv.trans {a b c : Arc P h} (E : a.Eqv b) (E' : b.Eqv c) : a.Eqv c := by
  obtain ⟨h1, h2, n, m, h3⟩ := E
  obtain ⟨k1, k2, n', m', k3⟩ := E'
  refine ⟨h1.trans k1, h2.trans k2, n + n', m + m', fun z hz => ?_⟩
  have := k3 (z + n) (add_mem (by rw [← h1]; exact hz) _)
  push_cast; rw [← add_assoc, this, h3 z hz]; ring

lemma Eqv.rev (hp : ∀ e, 0 < h e) {a b : Arc P h} (E : a.Eqv b) : (a.rev hp).Eqv (b.rev hp) := by
  obtain ⟨h1, h2, n, m, h3⟩ := E
  refine ⟨h2, h1, m, n, fun w hw => ?_⟩
  have hw : w ∈ S (h a.f) := hw
  have h4 := a.L.m' hw
  have h5 := h3 _ h4
  rw [a.L.r w hw] at h5
  change b.T' (w + m) = a.T' w + n
  rw [← h5, b.L.l _ (by rw [← h1]; exact add_mem h4 n)]

/-- equal as unoriented arcs -/
def Rel (hp : ∀ e, 0 < h e) (a b : Arc P h) : Prop := a.Eqv b ∨ a.Eqv (b.rev hp)

lemma Rel.symm {hp : ∀ e, 0 < h e} {a b : Arc P h} (E : a.Rel hp b) : b.Rel hp a := by
  rcases E with E | E
  · exact .inl E.symm
  · exact .inr (by simpa using E.symm.rev hp)

lemma Rel.trans {hp : ∀ e, 0 < h e} {a b c : Arc P h} (E : a.Rel hp b) (E' : b.Rel hp c) :
    a.Rel hp c := by
  rcases E with E | E <;> rcases E' with E' | E'
  · exact .inl (E.trans E')
  · exact .inr (E.trans E')
  · exact .inr (E.trans (E'.rev hp))
  · exact .inl (E.trans (by simpa using E'.rev hp))

section
variable {Y : Set ℂ} {F : ι → Filter ℂ} (H : Sys Y F P h)
include H

/-- arcs over one end whose intervals meet, after translation, are equal -/
theorem eqv_of_meet {a b : Arc P h} (hab : a.e = b.e) {x : ℝ} {n : ℤ} (h1 : x ∈ a.J)
    (h2 : x + n ∈ b.J) : a.Eqv b :=
  by
  obtain ⟨e, f, T, T', L, N⟩ := a
  obtain ⟨e', f', V, V', M, N'⟩ := b
  obtain rfl : e = e' := hab
  obtain ⟨h3, m, h4⟩ :=
    H.same L N ((lift_shift (H.af e) n).trans M) (Nt_shift N' n) h1 ((Jv_shift n).2 h2)
  exact ⟨rfl, h3, n, m, h4⟩

omit H in
lemma Eqv.J {a b : Arc P h} (E : a.Eqv b) : ∃ n : ℤ, ∀ x : ℝ, x + n ∈ b.J ↔ x ∈ a.J := by
  obtain ⟨e, f, T, T', L, N⟩ := a
  obtain ⟨e', f', V, V', M, N'⟩ := b
  obtain ⟨h1, h2, n, m, h3⟩ := E
  obtain rfl : e = e' := h1
  obtain rfl : f = f' := h2
  refine ⟨n, fun x => ?_⟩
  change _ ∈ Jv _ _ V ↔ _ ∈ Jv _ _ T
  rw [← Jv_shift, Jv_congr h3]

/-- an arc is not equal to its reversal: a lift that exchanges `I` and `J` would be an elliptic
involution -/
theorem not_eqv_rev (a : Arc P h) : ¬ a.Eqv (a.rev H.pos) := by
  obtain ⟨e, f, T, T', L, N⟩ := a
  rintro ⟨h1, -, n, m, h3⟩
  obtain rfl : e = f := h1
  have hh := H.pos e
  replace h3 : ∀ z ∈ S (h e), T' (z + n) = T z + m := h3
  -- `Q = T + m` satisfies `Q (Q z) = z + (n + m)`
  have L1 : Lift (P e) (P e) (h e) (h e) (fun z => T z + m) (fun z => T' (z - m)) :=
      L.trans (lift_shift (H.af e) m)
  have N1 : Nt (h e) (h e) (fun z => T z + m) := fun z hz hz' => N z hz (by simpa [S] using hz')
  have hQ : ∀ z ∈ S (h e), T (T z + m) = z + n := fun z hz => by rw [← h3 z hz, L.r _ (add_mem hz
      n)]
  have hK : n + m = 0 := by
    have h4 : ∀ z ∈ S (h e), T (z + (n + m : ℤ)) = T z + (n + m : ℤ) := fun z hz => by
      have h5 := hQ _ (add_mem (L.m hz) m)
      rw [hQ z hz] at h5
      push_cast; rw [← add_assoc, h5]; ring
    obtain ⟨lo, hi, h5, h6⟩ := H.Jv_Ioo L N
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 h5
    rw [← h6] at hx
    exact H.trans_disj L N hx ((Jv_shift _).1 (by rw [Jv_congr h4]; exact hx))
  obtain ⟨a, b, c, d, C⟩ := H.cf L1 N1
  have hz₁ : pt (h e) 0 (π / 4) ∈ S (h e / 2) := (th_half hh).2 (by rw [th_pt hh]; constructor <;>
      linarith [Real.pi_pos])
  have hne : (fun z => T z + (m : ℂ)) (pt (h e) 0 (π / 4)) ≠ pt (h e) 0 (π / 4) :=
      fun h5 => N1 _ hz₁ (by rw [h5]; exact hz₁)
  obtain ⟨z, hz, h5⟩ := C.toMob.fix hh (right_ne_zero_of_mul C.α_pos.ne) L1.m (fun z hz => by
    have : ((n + m : ℤ) : ℂ) = 0 := by rw [hK]; simp
    simp only [hQ z hz]; push_cast at this; linear_combination this) (half_sub hh hz₁) hne
  have h6 := (H.af e).lift_add L1 hz (n := 0) (by rw [h5]; simp)
  exact hne (by simpa using h6 _ (half_sub hh hz₁))
end
end Arc
end MLC.CanonProof
