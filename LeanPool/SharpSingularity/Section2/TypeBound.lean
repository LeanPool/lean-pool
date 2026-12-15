/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.KernelBound

/-!
# The type bound for a general edge weight

Let `φ : Γ → Γ → ℂ` be an edge weight on a finite label set, so that a stub pairing `σ` and a
word `t : Fin N → Γ` give the weight `∏_s φ(t_s, t_{σ s})`, in which each edge `{s, σ s}`
contributes `W(a,b) = φ(a,b) φ(b,a)`. With `π` the type of `t` (counts over `N`), suppose
the quadratic form at radii `π^{1-1/d}` is bounded by `B` for all phases. Then

  `|E_σ ∏_s φ(t_s, t_{σ s})| ≤ B^{dN/2} e (e√d)^{|supp π|} ∏_a n_a! / N!`.

This is the bound `|C_W(π)| ≤ C^{k₀} Λ_{1/d}(π)^{dn/2}` of Section 2 (`B = M^{1/d} Λ_{1/d}`)
written per word: multiplying by the number `N!/∏ n_a!` of words of type `π` cancels the last
factor.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex

variable {d : ℕ}

/-- **One word, general weight.** -/
theorem word_bound_gen {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (hd : 2 ≤ d) {N : ℕ}
    (hN0 : 0 < N) (hN : Even (N * d)) (φ : Γ → Γ → ℂ) (t : Fin N → Γ) (B : ℝ)
    (hB : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, φ a b * φ b a *
        (((((cnt t a : ℝ) / N) * ((cnt t b : ℝ) / N)) ^ (1 - 1 / (d : ℝ)) : ℝ) : ℂ) *
          ζ a * ζ b‖ ≤ B) :
    ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ /
        (pairings N d).card ≤
      B ^ (N * d / 2) * ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) /
        ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a)) := by
  classical
  set π : Γ → ℝ := fun a => (cnt t a : ℝ) / N with hπ
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hπ0 : ∀ a, 0 ≤ π a := fun a => by positivity
  set ρ : Γ → ℝ := fun a => π a ^ (1 - 1 / (d : ℝ)) with hρ
  have hB' : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ B := by
    intro ζ hζ
    convert hB ζ hζ using 6 with a _ b _
    simp only [hρ, hπ]
    rw [← Real.mul_rpow (hπ0 a) (hπ0 b)]
  have hρpos : ∀ s : Fin N × Fin d, 0 < ρ (t s.1) := by
    intro s
    have : 0 < cnt t (t s.1) := card_pos.mpr ⟨s.1, by simp⟩
    exact Real.rpow_pos_of_pos (by positivity) _
  have key := norm_pairingSum_le (S := Fin N × Fin d) (fun s => t s.1) φ ρ
    (fun a => Real.rpow_nonneg (hπ0 a) _) hρpos B hB'
  simp only [card_filter_stub, Fintype.card_prod, Fintype.card_fin] at key
  set m := N * d / 2 with hmdef
  have hρpow : ∀ a, ρ a ^ (d * cnt t a) = ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a) := by
    intro a
    simp only [hρ, hπ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp
    push_cast
    ring
  simp only [hρpow] at key
  have hP := card_pairings_mul (d := d) N hN
  have hPpos : (0 : ℝ) < (pairings N d).card := by
    rw [card_pairings]; exact_mod_cast pairCount_pos hN
  have hfac : (0 : ℝ) < (m.factorial * 2 ^ m : ℝ) := by positivity
  rw [div_le_iff₀ hPpos]
  refine (show ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ ≤ _
    from key).trans (le_of_eq ?_)
  rw [← hP]
  field_simp
  rw [← hmdef]
  ring

/-- The factorial ratio for one word, keeping the support size. -/
theorem ratio_supp_bound {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (hd : 2 ≤ d) {N : ℕ}
    (hN0 : 0 < N) (t : Fin N → Γ) :
    (∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) /
        ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a) ≤
      Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ (univ.filter fun a => cnt t a ≠ 0).card *
        ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) := by
  have hsum := sum_cnt t
  have h := multinomial_ratio_le (cnt t) d (by omega) (by rw [hsum]; exact hN0)
  rw [hsum, mul_comm d N] at h
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hP : 0 < ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a) := by
    refine prod_pos fun a _ => ?_
    rcases Nat.eq_zero_or_pos (cnt t a) with h0 | h0
    · rw [h0, mul_zero, pow_zero]; exact one_pos
    · exact pow_pos (by positivity) _
  have hY : 0 < (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hP]
  have hX : (∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) =
      ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (((N.factorial : ℝ) / ∏ a, ((cnt t a).factorial : ℝ)) *
          ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ))) := by
    have : (0 : ℝ) < ∏ a, ((cnt t a).factorial : ℝ) := by positivity
    field_simp
  rw [hX]
  calc ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (((N.factorial : ℝ) / ∏ a, ((cnt t a).factorial : ℝ)) *
          ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ)))
      ≤ ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ (univ.filter fun a => cnt t a ≠ 0).card *
          ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a)) :=
        mul_le_mul_of_nonneg_left h hY.le
    _ = _ := by ring

/-- **The type bound per word.** -/
theorem word_type_bound {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (hd : 2 ≤ d) {N : ℕ}
    (hN0 : 0 < N) (hN : Even (N * d)) (φ : Γ → Γ → ℂ) (t : Fin N → Γ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, φ a b * φ b a *
        (((((cnt t a : ℝ) / N) * ((cnt t b : ℝ) / N)) ^ (1 - 1 / (d : ℝ)) : ℝ) : ℂ) *
          ζ a * ζ b‖ ≤ B) :
    ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ /
        (pairings N d).card ≤
      B ^ (N * d / 2) * (Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^
        (univ.filter fun a => cnt t a ≠ 0).card *
          ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ))) :=
  (word_bound_gen hd hN0 hN φ t B hB).trans
    (mul_le_mul_of_nonneg_left (ratio_supp_bound hd hN0 t) (pow_nonneg hB0 _))

end SharpSingularity
