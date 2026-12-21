/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200Geometry

/-! # Fixed-K all-depth binary codes on the original thermal readout -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Real Polynomial Filter
open scoped ENNReal Topology
noncomputable section

/-- A certificate for a rational one-site input. The joint distribution and
the conditional rival table are then computed by the checked signed-carry DP. -/
structure DigitCertificate {R : ℕ} (u T : Fin R → ℝ) (τ : ℝ) (L : ℕ) where
  /-- The finite alphabet of digit labels. -/
  X : Type
  /-- The finite enumeration of the digit alphabet. -/
  fin : Fintype X
  /-- The rational digit mass function for each specimen row. -/
  q : Fin R → X → ℚ
  pos : ∀ j x, 0 ≤ q j x
  norm : ∀ j, ∑ x, q j x = 1
  /-- Decode a finite digit label as an integer rotor value. -/
  e : X → ℤ
  /-- The shared subprobability mass on integer rotor values for each row. -/
  w : Fin R → ℤ → ℝ≥0∞
  wp : ∀ j x, w j x ≤ thermalSite (u j) (T j) x
  wq : ∀ j x, w j x ≤ epush (fun a => posRat (q j a)) e x
  eps : 2 * (1 - ((∏ j, ∑' x, w j x) ^ L).toReal) ≤ Real.exp (-τ * L)

/-- Dense coefficient vectors can be read back from the actual outer message;
in particular no two of the counted field messages are the same polynomial. -/
theorem poly_coeff {F : Type} [Field F] {m : ℕ} (v : Fin m → F) (j : Fin m) :
    (Resource.poly v).coeff j = v j :=
  by
  simp only [Resource.poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    have ne : (j : ℕ) ≠ (i : ℕ) := fun h' => h (Fin.ext h'.symm)
    simp [ne]
  · simp

open Classical in
/-- All sufficiently large original site counts, including nonmultiples, admit
the stated maximum-error exponential bound and the honest information-bit rate.
Messages are actual field coefficient vectors and the input/output both use
the original single binary command and common-blank cyclic reports. -/
theorem native_at_rate {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ j, 0 < T j) {blank : Fin R}
    {read : Fin (k + 1) → Fin R} {B ri ro target τ : ℝ} (P : TypicalParams u T blank read B)
    (hB : 0 ≤ B) (hi : 0 < ri) (ho : 0 < ro) (ho' : ro < 1) (below : target < ri * ro)
    (ht : 0 < τ) (gap : ri * Real.log 2 + B + 2 * τ ≤ Real.log 2) :
    ∃ c : ℝ,
      0 < c ∧
        ∃ C : ℕ,
          0 < C ∧
            ∀ᶠ d : ℕ in atTop,
              let L := (bitWindow d * C) * P.n
              let w := ⌊ri * L⌋₊
              let m := ⌊ro * (d / L : ℕ)⌋₊
              let F := GaloisField 2 w
              target * d ≤ (w : ℝ) * m ∧
                Nat.card (Fin m → F) = 2 ^ (w * m) ∧
                  ∀ _Q : DigitCertificate u T τ L,
                    ∃ enc : (Fin m → F) → Fin d → Bool,
                      ∃ dec : (Fin (k + 1) → G d) → (Fin m → F),
                        ∀ msg : Fin m → F,
                          (∑' x : Fin d → Fin R → ℤ,
                              if dec (exportCharge blank read (enc msg) x) ≠ msg then
                                thermalGrid R d u T x
                              else 0) ≤
                            ee (-(d : ℝ)) + ee (-c * d) :=
  by
  classical
  let γ := (1 - ro) / 2
  have hg : 0 < γ := by dsimp [γ]; linarith only [ho']
  obtain ⟨a, ha, L₀, d₀, Gc⟩ := certified_physical_code hT P hB ht gap hg
  obtain ⟨C, hC, avail⟩ := eventual_budgets k P.n P.positive hi ho ho' ht below L₀ d₀
  refine ⟨a * γ / 4, by positivity, C, hC, ?_⟩
  filter_upwards [avail] with d H
  intro L w m F
  let n := d / L
  let b := d % L
  let z := (n - m) / 2
  obtain ⟨eq, large, big, width, cnt, span, rad, wp, mp, f1, f2, rate⟩ := H
  change n * L + b = d at eq
  have card := GaloisField.card 2 w (Nat.ne_of_gt wp)
  let fi : Fintype F := Fintype.ofFinite F
  have fc : Fintype.card F = 2 ^ w := by rw [Fintype.card_eq_nat_card]; exact card
  have total : Nat.card (Fin m → F) = 2 ^ (w * m) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, fc, pow_mul]
  refine ⟨rate, total, ?_⟩
  intro Q
  let fiX : Fintype Q.X := Q.fin
  have g := Gc (bitWindow d * C) n b m z
  change L₀ ≤ L → d₀ ≤ n * L + b → _ at g
  have g' :=
    g large (eq.symm ▸ big) (eq.symm ▸ width) cnt (eq.symm ▸ span) rad F
      (by simpa only [fc] using f1) (by simpa only [fc] using f2) Q.q Q.pos Q.norm Q.e Q.w
      Q.wp Q.wq Q.eps
  change ∃ _, ∃ _, ∀ msg : F[X], msg.natDegree < m → _ at g'
  rw [eq] at g'
  obtain ⟨enc, dec, works⟩ := g'
  refine ⟨fun msg => enc (Resource.poly msg), fun y j => (dec y).coeff j, ?_⟩
  intro msg
  apply LE.le.trans ?_ (works (Resource.poly msg) (Resource.poly_degree mp msg))
  apply tsum_le_tsum
  intro x
  dsimp only
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exfalso
    apply h₁
    have equal := not_ne_iff.mp h₂
    funext j
    rw [equal, poly_coeff]
  · exact bot_le
  · exact le_rfl

end
end C200.Coding
