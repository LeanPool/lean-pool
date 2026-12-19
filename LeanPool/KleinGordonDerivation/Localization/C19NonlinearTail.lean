/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Localization.C19CombesThomas
public import LeanPool.KleinGordonDerivation.Localization.C19RotatingSector

/-!
# Nonlinear matter-tail estimate with a varying substrate

The weighted variable is r*p. The lower bound on r is needed only where
the exterior recursion is used or to recover p from the weighted variable.
No derivative, flatness, or rate-of-recovery assumption is made on r.
-/

@[expose] public section

namespace KleinGordonFormal.Localization.Rotating

noncomputable section

private def weighted (p r : Profile) (x : Site) : ℝ := r x * p x

private def rowWeight (b : Bond) : ℝ := 2 * b.weight

private theorem rowWeight_sum : (directedBonds.map rowWeight).sum = 48 := by
  norm_num [directedBonds, positiveBonds, Bond.reverse, rowWeight]

private theorem lap_eq_row_sub (u : Profile) (x : Site) :
    lap u x = 48 * u x - (directedBonds.map fun b => rowWeight b * u (shift x b)).sum := by
  rw [← rowWeight_sum]
  unfold lap
  generalize directedBonds = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold rowWeight
    ring

private theorem row_le (u : Profile) (x : Site) (M : ℝ)
    (h : ∀ b ∈ directedBonds, u (shift x b) ≤ M) :
    (directedBonds.map fun b => rowWeight b * u (shift x b)).sum ≤ 48 * M := by
  rw [← rowWeight_sum]
  generalize directedBonds = bs at h ⊢
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h b (by simp)) (by unfold rowWeight; positivity))
      (ih (fun b hb => h b (by simp [hb])))

/-- At a site with sufficiently recovered substrate amplitude, the exact nonlinear
matter equation contracts the bound on r*p relative to the 18 neighboring values. -/
theorem nonlinear_exterior_step (p r : Profile) {lam M : ℝ} (x : Site)
    (hLam : lam ≤ 317) (hr : 0 < r x) (hRecovered : 336 ≤ (r x) ^ 2)
    (hp : 0 ≤ p x) (hMatter : matterLoad p r x = lam * p x)
    (hNbr : ∀ b ∈ directedBonds, r (shift x b) * p (shift x b) ≤ M) :
    r x * p x ≤ (12 / 17 : ℝ) * M := by
  let q : ℝ := 361 * ((r x) ^ 2 + (p x) ^ 2 - lam) / (r x) ^ 2
  have hq : 20 ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ (by positivity : 0 < (r x) ^ 2)).2
    nlinarith [sq_nonneg (p x)]
  have hEq : lap (weighted p r) x + q * weighted p r x = 0 := by
    unfold matterLoad at hMatter
    unfold weighted
    dsimp [q]
    field_simp [hr.ne']
    linear_combination 361 * hMatter
  rw [lap_eq_row_sub] at hEq
  have hh := row_le (weighted p r) x M (by simpa [weighted] using hNbr)
  have hg := mul_le_mul_of_nonneg_right hq (mul_nonneg hr.le hp)
  dsimp [weighted] at hEq hh
  linarith

/-- Quantitative tail for the full nonlinear matter equation. Any finite set S
covering the unrecovered sites may serve as the core. For n no greater than
the Chebyshev distance to S the bound holds, so in particular take the integer
distance itself. χ may vary everywhere; only the matter tail is bounded. -/
theorem nonlinear_exterior_decay_in_cells (p r : Profile) (S : Finset Site)
    (hS : S.Nonempty) {lam M : ℝ} (hLam : lam ≤ 317)
    (hr : ∀ y, 9 ≤ r y) (hp : ∀ y, 0 ≤ p y)
    (hM : ∀ y, r y * p y ≤ M)
    (hRecovered : ∀ y ∉ S, 336 ≤ (r y) ^ 2)
    (hMatter : ∀ y ∉ S, matterLoad p r y = lam * p y)
    (n : ℕ) (x : Site) (hx : (n : ℝ) ≤ distanceTo S hS x) :
    p x ≤ M / 9 * (12 / 17 : ℝ)^n := by
  have hProd (n : ℕ) (x : Site) (hx : (n : ℝ) ≤ distanceTo S hS x) :
      r x * p x ≤ M * (12 / 17 : ℝ)^n := by
    induction n generalizing x with
    | zero => simpa using hM x
    | succ n ih =>
      have hxs : x ∉ S := by
        intro h
        have he := distanceTo_zero hS h
        rw [he, Nat.cast_succ] at hx
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnbr (b : Bond) (hb : b ∈ directedBonds) :
          r (shift x b) * p (shift x b) ≤ M * (12 / 17 : ℝ)^n := by
        apply ih
        have hd := (abs_le.mp (distanceTo_step hS x hb)).2
        rw [Nat.cast_succ] at hx
        linarith
      calc
        r x * p x ≤ (12 / 17 : ℝ) * (M * (12 / 17 : ℝ)^n) :=
          nonlinear_exterior_step p r x hLam (by linarith [hr x])
            (hRecovered x hxs) (hp x) (hMatter x hxs) hnbr
        _ = _ := by rw [pow_succ]; ring
  have h := hProd n x hx
  have hmul := mul_le_mul_of_nonneg_right (hr x) (hp x)
  linarith


/-- End-to-end tail certificate for an actual native update of three consecutive
rotating layers at h = 1/19. The cutoff is on the phase multiplier, not on a
fitted exterior parameter. -/
theorem native_rotating_nonlinear_tail (p r : Profile) (S : Finset Site) (hS : S.Nonempty)
    {θ Ω M : ℝ} (hFreq : 722 * (1 - Real.cos Ω) ≤ 317)
    (hr : ∀ y, 9 ≤ r y) (hp : ∀ y, 0 ≤ p y)
    (hM : ∀ y, r y * p y ≤ M)
    (hRecovered : ∀ y ∉ S, 336 ≤ (r y) ^ 2)
    (live : nativeUpdate (1 / 19) (phaseField p r (Real.cos (θ - Ω), Real.sin (θ - Ω)))
      (phaseField p r (Real.cos θ, Real.sin θ))
      (phaseField p r (Real.cos (θ + Ω), Real.sin (θ + Ω))))
    (n : ℕ) (x : Site) (hx : (n : ℝ) ≤ distanceTo S hS x) :
    p x ≤ M / 9 * (12 / 17 : ℝ)^n := by
  apply nonlinear_exterior_decay_in_cells p r S hS hFreq hr hp hM hRecovered _ n x hx
  intro y _
  have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hc : Real.cos (θ - Ω) + Real.cos (θ + Ω) = 2 * Real.cos Ω * Real.cos θ := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hs : Real.sin (θ - Ω) + Real.sin (θ + Ω) = 2 * Real.cos Ω * Real.sin θ := by
    rw [Real.sin_sub, Real.sin_add]
    ring
  have h := (phase_update_equations p r _ _ _ (by norm_num : (1 / 19 : ℝ) ≠ 0)
    hu hc hs live y).1
  norm_num at h
  linear_combination 361 * h

end

end KleinGordonFormal.Localization.Rotating
