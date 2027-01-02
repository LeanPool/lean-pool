/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Legendre
import Mathlib.NumberTheory.SumFourSquares

/-! # Primitives -/

@[expose] public section

/- The split and sign arguments below adapt ThreeSquareLift (credits inline).
   The inverse identities preserve primitivity simultaneously at other primes. -/
namespace Sun273568
/-- The primitive condition used in the primitives argument. -/
def Primitive (x y z : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → (q : ℤ) ∣ x → (q : ℤ) ∣ y → (q : ℤ) ∣ z → False

/-- The strong condition used in the primitives argument. -/
def Strong (k : ℕ) : Prop :=
  ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = k ∧ Primitive x y z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a720b7e018573f5850646404b2e95cf64b776db/proofs/oeis-a094739.R1.H2.lean#L15-L27 (via LTS Wiki)
private lemma split_four {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p ∧
      0 < a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 < p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have ns (t : ℕ) : t ^ 2 ≠ p := fun e =>
    hp.prime.not_isSquare ⟨t, by simpa [sq] using e.symm⟩
  by_cases hpair : 0 < a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 < p
  · exact ⟨a,b,c,d,h,hpair⟩
  · have := ns a
    have := ns b
    have := ns c
    have := ns d
    exact ⟨a,c,b,d,by omega,by omega,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a720b7e018573f5850646404b2e95cf64b776db/proofs/oeis-a094739.R1.H2.lean#L29-L30 (via LTS Wiki)
private def first (a b c d x y z : ℤ) : ℤ :=
  (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z

private lemma back {q p u v w t : ℤ} (hq : Prime q) (hn : ¬ q ∣ p)
    (hu : q ∣ u) (hv : q ∣ v) (hw : q ∣ w)
    (A B C : ℤ) (h : A * u + B * v + C * w = p ^ 2 * t) : q ∣ t := by
  have hd : q ∣ p ^ 2 * t := h ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hu A)
    (dvd_mul_of_dvd_right hv B)) (dvd_mul_of_dvd_right hw C)
  exact (hq.dvd_mul.mp hd).resolve_left (fun hp => hn (hq.dvd_of_dvd_pow hp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a720b7e018573f5850646404b2e95cf64b776db/proofs/oeis-a094739.R1.H2.lean#L32-L38 (via LTS Wiki)
private lemma rotate (a b c d x y z : ℤ) {p k : ℕ}
    (hp : p.Prime) (hs : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ))
    (hk : x ^ 2 + y ^ 2 + z ^ 2 = (k : ℤ)) (h : Primitive x y z)
    (hf : ¬ (p : ℤ) ∣ first a b c d x y z) : Strong (p ^ 2 * k) := by
  let v := 2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z
  let w := 2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z
  refine ⟨first a b c d x y z,v,w,?_,?_⟩
  · push_cast
    rw [← hs, ← hk]
    dsimp [first,v,w]
    ring
  intro q hq hu hv hw
  by_cases eq : q = p
  · subst q
    exact hf hu
  have hn : ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro hqp
    exact eq ((hp.eq_one_or_self_of_dvd q (Int.natCast_dvd_natCast.mp hqp)).resolve_left hq.ne_one)
  have hback := back (Nat.prime_iff_prime_int.mp hq) hn hu hv hw (t := x)
  apply h q hq
  · apply hback (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) (2 * (b * c + a * d)) (2 * (b * d - a * c))
    rw [← hs]
    dsimp [first,v,w]
    ring
  · apply back (Nat.prime_iff_prime_int.mp hq) hn hu hv hw
      (2 * (b * c - a * d)) (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) (2 * (c * d + a * b))
    rw [← hs]
    dsimp [first,v,w]
    ring
  · apply back (Nat.prime_iff_prime_int.mp hq) hn hu hv hw
      (2 * (b * d + a * c)) (2 * (c * d - a * b)) (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2)
    rw [← hs]
    dsimp [first,v,w]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a720b7e018573f5850646404b2e95cf64b776db/proofs/oeis-a094739.R1.H2.lean#L47-L81 (via LTS Wiki)
private lemma lift_unit {p k : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : p ≠ 2)
    (hx : ¬ (p : ℤ) ∣ x) (hn : x ^ 2 + y ^ 2 + z ^ 2 = (k : ℤ))
    (hu : Primitive x y z) : Strong (p ^ 2 * k) := by
  obtain ⟨a,b,c,d,hs,hpos,hlt⟩ := split_four hp
  have htwo : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp h)
    have := hp.two_le
    omega
  have hz := Nat.prime_iff_prime_int.mp hp
  have hs' : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by exact_mod_cast hs
  let A : ℤ := (a : ℤ) ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
  have hA : ¬ (p : ℤ) ∣ A := by
    intro h
    have he : 2 * ((a : ℤ) ^ 2 + b ^ 2) = A + p := by dsimp [A]; linarith
    have hd : (p : ℤ) ∣ 2 * ((a : ℤ) ^ 2 + b ^ 2) := he ▸ dvd_add h (dvd_refl _)
    have hnats : p ∣ a ^ 2 + b ^ 2 := by exact_mod_cast (hz.dvd_mul.mp hd).resolve_left htwo
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt) hnats
  have hsums : first a b c d x y z + first a b c d x (-y : ℤ) (-z : ℤ) = 2 * A * x := by
    dsimp [first,A]
    ring
  by_cases hf : (p : ℤ) ∣ first a b c d x y z
  · have hg : ¬ (p : ℤ) ∣ first a b c d x (-y : ℤ) (-z : ℤ) := by
      intro hh
      have hprod := dvd_add hf hh
      rw [hsums] at hprod
      rcases hz.dvd_mul.mp hprod with h | h
      · exact ((hz.dvd_mul.mp h).elim htwo hA)
      · exact hx h
    apply rotate a b c d x (-y) (-z) hp hs' _ _ hg
    · simpa only [neg_sq] using hn
    · intro q hq u v w
      exact hu q hq u (by simpa using v) (by simpa using w)
  · exact rotate a b c d x y z hp hs' hn hu hf

private theorem raise_rep {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (h : Strong k) : Strong (p ^ 2 * k) := by
  obtain ⟨x,y,z,he,hu⟩ := h
  by_cases hx : (p : ℤ) ∣ x
  · by_cases hy : (p : ℤ) ∣ y
    · exact lift_unit hp ho (hu p hp hx hy)
        (show z ^ 2 + x ^ 2 + y ^ 2 = (k : ℤ) by omega) (fun q hq u v w => hu q hq v w u)
    · exact lift_unit hp ho hy (show y ^ 2 + x ^ 2 + z ^ 2 = (k : ℤ) by omega)
        (fun q hq u v w => hu q hq v u w)
  · exact lift_unit hp ho hx he hu

theorem primitive_of_rep (k x y z : ℕ) (h4 : ¬ 4 ∣ k)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = k) : Strong k := by
  induction k using Nat.strong_induction_on generalizing x y z with
  | ind k ih =>
    by_cases h : Primitive x y z
    · exact ⟨x,y,z,by exact_mod_cast hs,h⟩
    unfold Primitive at h
    push Not at h
    obtain ⟨p,hp,hx,hy,hz,_⟩ := h
    obtain ⟨a,rfl⟩ := Int.natCast_dvd_natCast.mp hx
    obtain ⟨b,rfl⟩ := Int.natCast_dvd_natCast.mp hy
    obtain ⟨c,rfl⟩ := Int.natCast_dvd_natCast.mp hz
    let m := a ^ 2 + b ^ 2 + c ^ 2
    have hm : p ^ 2 * m = k := by simpa only [m, mul_add, mul_pow] using hs
    have ho : p ≠ 2 := by
      intro e
      subst p
      exact h4 ⟨m, hm.symm⟩
    have h4m : ¬ 4 ∣ m := fun hd => h4 (hm ▸ dvd_mul_of_dvd_right hd (p ^ 2))
    have hmpos : 0 < m := by omega
    have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    have hmk : m < k := by nlinarith
    rw [← hm]
    exact raise_rep hp ho (ih m hmk a b c h4m rfl)

theorem primitive_two_mod_four (k : ℕ) (hk : k % 4 = 2) : Strong k := by
  have hex : ∀ a b : ℕ, k ≠ 4 ^ a * (8 * b + 7) := by
    rintro (_|a) b he
    · simp only [pow_zero, one_mul] at he
      omega
    · rw [pow_succ, mul_right_comm] at he
      omega
  obtain ⟨x,y,z,h⟩ := OMAmo302507R1H1Legendre.legendre_three_squares k hex
  exact primitive_of_rep k x y z (by omega) h

end Sun273568
