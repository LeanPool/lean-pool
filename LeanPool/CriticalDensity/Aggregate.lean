/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalDensity.Stepping

/-!
# Aggregate feasibility over finitely many sites

Each site carries its own density against the same
declared total `S0` (no coupling, no chain energy: that is
PreparedStability's territory, not restated here). The
aggregate questions are purely feasibility-theoretic:
total density against `n * S0`, total compensation,
pigeonhole forcing of an infeasible site, and rigidity at
aggregate saturation.
-/

namespace LeanPool.CriticalDensity

public section

/-- Sum of site densities. -/
@[expose] def siteSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + siteSum xs

theorem siteSum_nil : siteSum [] = 0 := rfl

theorem siteSum_cons (x : Rat) (xs : List Rat) :
    siteSum (x :: xs) = x + siteSum xs := rfl

theorem siteSum_singleton (x : Rat) : siteSum [x] = x := by
  simp only [siteSum]; grind

theorem siteSum_pair (a b : Rat) : siteSum [a, b] = a + b := by
  simp [siteSum]; grind

theorem siteSum_append (xs ys : List Rat) :
    siteSum (xs ++ ys) = siteSum xs + siteSum ys := by
  induction xs with
  | nil => simp only [siteSum, List.nil_append]; grind
  | cons x xs ih => simp only [siteSum, List.cons_append, ih]; grind

theorem siteSum_replicate (x : Rat) (n : Nat) :
    siteSum (List.replicate n x) = (n : Rat) * x := by
  induction n with
  | zero => simp [siteSum]
  | succ n ih =>
    rw [List.replicate_succ, siteSum_cons, ih]
    push_cast
    grind

theorem siteSum_nonneg {xs : List Rat}
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ siteSum xs := by
  induction xs with
  | nil => simp [siteSum]
  | cons x xs ih =>
    rw [siteSum_cons]
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    grind

/-- Total compensation over sites at declared total `S0`. -/
@[expose] def totalCompensation (S0 : Rat) (xs : List Rat) : Rat :=
  (xs.length : Rat) * S0 - siteSum xs

theorem totalCompensation_nil (S0 : Rat) :
    totalCompensation S0 [] = 0 := by
  unfold totalCompensation; simp only [siteSum, List.length_nil]; grind

theorem totalCompensation_cons (S0 x : Rat) (xs : List Rat) :
    totalCompensation S0 (x :: xs) =
      headroom S0 x + totalCompensation S0 xs := by
  unfold totalCompensation headroom
  rw [siteSum_cons]
  simp
  push_cast
  grind


/-- Sum bound from a pointwise bound (no nonnegativity
needed). -/
theorem siteSum_le_of_forall_le {S0 : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, x ≤ S0) :
    siteSum xs ≤ (xs.length : Rat) * S0 := by
  induction xs with
  | nil => simp only [siteSum, List.length_nil]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    rw [siteSum_cons]
    simp only [List.length_cons]
    push_cast
    grind

theorem siteSum_eq_of_forall_eq {S0 : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, x = S0) :
    siteSum xs = (xs.length : Rat) * S0 := by
  induction xs with
  | nil => simp only [siteSum, List.length_nil]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    rw [siteSum_cons, hx, hrest]
    simp only [List.length_cons]
    push_cast
    grind

/-- Main: aggregate feasibility. If every site is feasible
at declared total `S0`, total density is at most
`n * S0` and total compensation is the sum of headrooms,
hence nonnegative. Conversely, if total density exceeds
`n * S0`, some site is infeasible (pigeonhole). -/
theorem aggregate_feasibility {S0 : Rat} {xs : List Rat} :
    ((∀ x ∈ xs, 0 ≤ x ∧ x ≤ S0) →
      siteSum xs ≤ (xs.length : Rat) * S0 ∧
      0 ≤ totalCompensation S0 xs) ∧
    ((xs.length : Rat) * S0 < siteSum xs →
      ∃ x ∈ xs, S0 < x) := by
  constructor
  · intro h
    induction xs with
    | nil =>
      constructor
      · simp only [siteSum, List.length_nil]; grind
      · rw [totalCompensation_nil]; grind
    | cons x xs ih =>
      have hx := h x (by simp)
      have hrest := ih (fun y hy => h y (by simp [hy]))
      rw [siteSum_cons]
      constructor
      · simp only [List.length_cons]
        push_cast
        grind
      · rw [totalCompensation_cons]
        unfold headroom
        have := hrest.2
        grind
  · intro hgt
    by_cases hcon : ∃ x ∈ xs, S0 < x
    · exact hcon
    · exfalso
      have hall : ∀ x ∈ xs, x ≤ S0 := by
        intro x hx
        by_cases hc : x ≤ S0
        · exact hc
        · exfalso
          exact hcon ⟨x, hx, by grind⟩
      have hbound := siteSum_le_of_forall_le hall
      grind

/-- Mean density of feasible sites is feasible. -/
theorem mean_feasible {S0 : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ S0) (hn : xs.length ≠ 0) :
    0 ≤ siteSum xs / (xs.length : Rat) ∧
    siteSum xs / (xs.length : Rat) ≤ S0 := by
  have hnR : (0 : Rat) < (xs.length : Rat) := by
    have : 0 < xs.length := Nat.pos_of_ne_zero hn
    exact_mod_cast this
  have hagg := (aggregate_feasibility.1 h)
  constructor
  · exact div_nonneg_of
      (siteSum_nonneg (fun x hx => (h x hx).1)) hnR
  · have hmul := Rat.mul_le_mul_of_nonneg_right hagg.1
      (show (0 : Rat) ≤ (xs.length : Rat) by grind)
    have hle : siteSum xs / (xs.length : Rat) ≤
        ((xs.length : Rat) * S0) / (xs.length : Rat) :=
      div_le_div_of_cross hnR hnR (by grind)
    have hn0 : (xs.length : Rat) ≠ 0 := by grind
    grind

/-- Main: aggregate saturation rigidity. If every site is
at or below the boundary and the total attains `n * S0`,
then every site is exactly saturated. Aggregate saturation
cannot hide a slack site. -/
theorem aggregate_saturation_rigidity {S0 : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, x ≤ S0)
    (hsat : siteSum xs = (xs.length : Rat) * S0) :
    ∀ x ∈ xs, x = S0 := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    have hy := h y (by simp)
    have hrest_bound : siteSum ys ≤ (ys.length : Rat) * S0 :=
      siteSum_le_of_forall_le (fun z hz => h z (by simp [hz]))
    rw [siteSum_cons] at hsat
    simp only [List.length_cons] at hsat
    push_cast at hsat
    have hy_eq : y = S0 := by grind
    have hys_sat : siteSum ys = (ys.length : Rat) * S0 := by grind
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hy_eq
    · exact ih (fun z hz => h z (by simp [hz])) hys_sat x hx

/-- Aggregate emptiness rigidity, dual statement. -/
theorem aggregate_empty_rigidity {xs : List Rat}
    (h : ∀ x ∈ xs, 0 ≤ x) (hsum : siteSum xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    have hy := h y (by simp)
    have hrest : 0 ≤ siteSum ys :=
      siteSum_nonneg (fun z hz => h z (by simp [hz]))
    rw [siteSum_cons] at hsum
    have hy_eq : y = 0 := by grind
    have hys : siteSum ys = 0 := by grind
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hy_eq
    · exact ih (fun z hz => h z (by simp [hz])) hys x hx

/-- One saturated site plus aggregate slack forces another
site strictly inside: slack lives somewhere. -/
theorem slack_lives_somewhere {S0 : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, x ≤ S0)
    (hslack : siteSum xs < (xs.length : Rat) * S0)
    (_hn : xs.length ≠ 0) :
    ∃ x ∈ xs, x < S0 := by
  by_cases hcon : ∃ x ∈ xs, x < S0
  · exact hcon
  · exfalso
    have hall : ∀ x ∈ xs, x = S0 := by
      intro x hx
      have hle := h x hx
      by_cases hc : x < S0
      · exact absurd ⟨x, hx, hc⟩ hcon
      · grind
    have hsum : siteSum xs = (xs.length : Rat) * S0 :=
      siteSum_eq_of_forall_eq hall
    grind

/-- Transfer between sites preserves aggregate feasibility
bookkeeping: moving `delta` from one site to another
keeps the total, and both stay feasible exactly under the
individual headroom/density bounds. -/
theorem site_transfer {S0 a b delta : Rat}
    (ha : Prepared S0 a (S0 - a)) (hb : Prepared S0 b (S0 - b)) :
    siteSum [a + delta, b - delta] = siteSum [a, b] ∧
    ((∃ p, Prepared S0 (a + delta) p) ∧
      (∃ q, Prepared S0 (b - delta) q) ↔
      delta ≤ headroom S0 a ∧ delta ≤ b ∧
      -a ≤ delta ∧ b - S0 ≤ delta) := by
  have ha1 := ha.1; have ha2 := ha.2.2
  have hb1 := hb.1; have hb2 := hb.2.2
  rw [siteSum_pair, siteSum_pair]
  unfold headroom
  constructor
  · grind
  · constructor
    · rintro ⟨h1, h2⟩
      have e1 := feasibility_characterization.mp h1
      have e2 := feasibility_characterization.mp h2
      refine ⟨by grind, by grind, by grind, by grind⟩
    · rintro ⟨h1, h2, h3, h4⟩
      constructor
      · exact feasibility_characterization.mpr ⟨by grind, by grind⟩
      · exact feasibility_characterization.mpr ⟨by grind, by grind⟩

end

end LeanPool.CriticalDensity
