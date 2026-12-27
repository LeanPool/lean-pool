/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution

/-! # Attainment and obstruction

Candidate model only. Claims only what Lean proves.
No added numbers. Positive drift attains breakup:
width crosses any threshold in finite steps and the
margin goes negative. Zero drift never crosses from
below. Shedding attains every tolerance but, at
positive retention, never finishes in finite steps:
complete breakup is asymptotic in this dynamics, not
an event at a finite step. Driven choices attain
declared targets exactly in one step, uniquely. -/

namespace LeanPool.LostPlanetBreakup

public section

theorem sigmaAt_eventually_gt {s0 d thr : Rat}
    (hd : 0 < d) : ∃ t : Nat, thr < sigmaAt s0 d t := by
  obtain ⟨t, ht⟩ := exists_nat_gt ((thr - s0) / d)
  refine ⟨t, ?_⟩
  unfold sigmaAt
  rw [Rat.div_lt_iff hd] at ht
  have h1 := (Rat.mul_lt_mul_right hd).mpr ht
  grind

theorem margin_eventually_neg {g H s0 d s : Rat}
    (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 < d)
    (hstress : 0 < s) :
    ∃ t : Nat, margin g H (sigmaAt s0 d t) s < 0 := by
  obtain ⟨t, ht⟩ := sigmaAt_eventually_gt (s0 := s0)
    (d := d) (thr := sigmaStar g H s) hd
  refine ⟨t, ?_⟩
  have hge : 0 ≤ sigmaAt s0 d t := by
    have h1 : s0 ≤ sigmaAt s0 d t :=
      sigmaAt_ge (by grind) t
    grind
  exact (margin_neg_iff hH hge hstress).mpr ht

theorem sigmaAt_zero_drift (s0 : Rat) (t : Nat) :
    sigmaAt s0 0 t = s0 := by
  unfold sigmaAt; grind

theorem no_breakup_zero_drift {g H s0 s : Rat}
    (hH : 0 < H) (hs0 : 0 ≤ s0) (hstress : 0 < s)
    (hle : s0 ≤ sigmaStar g H s) (t : Nat) :
    0 ≤ margin g H (sigmaAt s0 0 t) s := by
  rw [sigmaAt_zero_drift]
  by_cases h : s0 = sigmaStar g H s
  · have := (margin_zero_iff hH hs0 hstress).mpr h
    grind
  · have := (margin_pos_iff hH hs0 hstress).mpr
      (show s0 < sigmaStar g H s by grind)
    grind

theorem intact_eventually_lt {x q eps : Rat} (hx : 0 < x)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (heps : 0 < eps) :
    ∃ t : Nat, intact x q t < eps := by
  obtain ⟨t, ht⟩ := powR_tendsto_zero hq0 hq1
    (show 0 < eps / x from div_pos_of_pos_of_pos heps hx)
  refine ⟨t, ?_⟩
  unfold intact
  rw [Rat.lt_div_iff hx] at ht
  grind

theorem shed_eventually_close {x q eps : Rat} (hx : 0 < x)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (heps : 0 < eps) :
    ∃ t : Nat, x - shed x q t < eps := by
  obtain ⟨t, ht⟩ := intact_eventually_lt hx hq0 hq1 heps
  refine ⟨t, ?_⟩
  have h := shed_add_intact x q t
  grind

theorem intact_eq_zero_iff {x q : Rat} {t : Nat}
    (ht : 0 < t) :
    intact x q t = 0 ↔ x = 0 ∨ q = 0 := by
  unfold intact
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => exact Or.inl h1
    | inr h1 => exact Or.inr ((powR_eq_zero_iff ht).mp h1)
  · intro h
    cases h with
    | inl h1 => rw [h1]; grind
    | inr h1 =>
      rw [(powR_eq_zero_iff ht).mpr h1]; grind

theorem pieceMass_eq (M : Rat) (t : Nat) :
    pieceMass M t = M * powR (1 / 2) t := by
  unfold pieceMass fragCount
  rw [powR_inv (by grind : (0 : Rat) < 2) t]
  have h : powR (2 : Rat) t ≠ 0 := powR_ne_zero (by grind) t
  grind

theorem pieceMass_eventually_lt {M eps : Rat} (hM : 0 < M)
    (heps : 0 < eps) :
    ∃ t : Nat, pieceMass M t < eps := by
  obtain ⟨t, ht⟩ := powR_tendsto_zero
    (show (0 : Rat) ≤ 1 / 2 by
      have := div_pos_of_pos_of_pos
        (show (0 : Rat) < 1 by grind)
        (show (0 : Rat) < 2 by grind)
      grind)
    (show (1 : Rat) / 2 < 1 by
      exact div_lt_one_of_lt_of_pos (by grind) (by grind))
    (show 0 < eps / M from div_pos_of_pos_of_pos heps hM)
  refine ⟨t, ?_⟩
  rw [pieceMass_eq]
  rw [Rat.lt_div_iff hM] at ht
  grind

theorem driven_sigma (s0 target : Rat) :
    ∃ d : Rat, sigmaAt s0 d 1 = target
      ∧ ∀ d' : Rat, sigmaAt s0 d' 1 = target → d' = d := by
  refine ⟨target - s0, ?_, ?_⟩
  · unfold sigmaAt; grind
  · intro d' h
    unfold sigmaAt at h
    grind

theorem driven_retention {x target : Rat} (hx : 0 < x)
    (ht0 : 0 ≤ target) (ht1 : target ≤ x) :
    ∃ q : Rat, 0 ≤ q ∧ q ≤ 1 ∧ intact x q 1 = target
      ∧ ∀ q' : Rat, intact x q' 1 = target → q' = q := by
  refine ⟨target / x, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg_of_nonneg_of_pos ht0 hx
  · exact div_le_one_of_le_of_pos hx ht1
  · unfold intact
    have h : x ≠ 0 := by grind
    grind [powR]
  · intro q' h
    unfold intact at h
    have h1 : q' = target / x := by
      have hx' : x ≠ 0 := by grind
      grind [powR]
    exact h1

theorem driven_push {a target : Rat} (ha : 0 < a)
    (ht : 0 < target) :
    ∃ p : Rat, 0 < p ∧ pushA a p 1 = target
      ∧ ∀ p' : Rat, pushA a p' 1 = target → p' = p := by
  refine ⟨target / a, div_pos_of_pos_of_pos ht ha, ?_, ?_⟩
  · unfold pushA
    have h : a ≠ 0 := by grind
    grind [powR]
  · intro p' h
    unfold pushA at h
    have ha' : a ≠ 0 := by grind
    grind [powR]

theorem intact_strict_mono_retention {x q1 q2 : Rat}
    (hx : 0 < x) (hq1 : 0 < q1) (h12 : q1 < q2)
    {t : Nat} (ht : 0 < t) :
    intact x q1 t < intact x q2 t := by
  unfold intact
  exact (Rat.mul_lt_mul_left hx).mpr
    (powR_strict_mono hq1 h12 ht)

theorem shed_strict_anti_retention {x q1 q2 : Rat}
    (hx : 0 < x) (hq1 : 0 < q1) (h12 : q1 < q2)
    {t : Nat} (ht : 0 < t) :
    shed x q2 t < shed x q1 t := by
  unfold shed
  have h := intact_strict_mono_retention hx hq1 h12 ht
  grind

/-! ## Mains: attainment -/

/-- Main declaration: breakup attainment and its
obstructions. Positive drift crosses every threshold
and makes the margin negative in finite steps; zero
drift from at or below threshold never breaks; intact
mass and piece mass attain every positive tolerance;
shed mass comes within every tolerance of the whole;
but at positive starting mass and positive retention
intact mass is never zero at any positive finite step,
so complete breakup is asymptotic, not finite. -/
theorem breakup_attainment
    {g H s0 d s x q M eps : Rat} (hH : 0 < H)
    (hs0 : 0 ≤ s0) (hd : 0 < d) (hstress : 0 < s)
    (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 < M) (heps : 0 < eps) :
    (∃ t : Nat, sigmaStar g H s < sigmaAt s0 d t)
      ∧ (∃ t : Nat, margin g H (sigmaAt s0 d t) s < 0)
      ∧ (s0 ≤ sigmaStar g H s
          → ∀ t : Nat, 0 ≤ margin g H (sigmaAt s0 0 t) s)
      ∧ (∃ t : Nat, intact x q t < eps)
      ∧ (∃ t : Nat, x - shed x q t < eps)
      ∧ (∃ t : Nat, pieceMass M t < eps)
      ∧ (∀ t : Nat, 0 < t → intact x q t ≠ 0) := by
  refine ⟨sigmaAt_eventually_gt hd,
    margin_eventually_neg hH hs0 hd hstress,
    fun hle t => no_breakup_zero_drift hH hs0 hstress hle t,
    intact_eventually_lt hx (by grind) hq1 heps,
    shed_eventually_close hx (by grind) hq1 heps,
    pieceMass_eventually_lt hM heps,
    fun t ht hzero => ?_⟩
  have h := (intact_eq_zero_iff ht).mp hzero
  cases h with
  | inl h1 => grind
  | inr h1 => grind

/-- Main declaration: driven attainment. A declared
width target is attained in one drift step by a unique
drift; a declared intact target between zero and the
start is attained in one shedding step by a unique
retention in range; a declared positive distance
target is attained in one push step by a unique
positive push factor. Targets are declared, not
assigned by the model. -/
theorem driven_attainment
    {s0 sigmaTarget x intactTarget a distTarget : Rat}
    (hx : 0 < x) (ht0 : 0 ≤ intactTarget)
    (ht1 : intactTarget ≤ x) (ha : 0 < a)
    (hdt : 0 < distTarget) :
    (∃ d : Rat, sigmaAt s0 d 1 = sigmaTarget
      ∧ ∀ d' : Rat, sigmaAt s0 d' 1 = sigmaTarget → d' = d)
      ∧ (∃ q : Rat, 0 ≤ q ∧ q ≤ 1
          ∧ intact x q 1 = intactTarget
          ∧ ∀ q' : Rat, intact x q' 1 = intactTarget
              → q' = q)
      ∧ (∃ p : Rat, 0 < p ∧ pushA a p 1 = distTarget
          ∧ ∀ p' : Rat, pushA a p' 1 = distTarget
              → p' = p) := by
  exact ⟨driven_sigma s0 sigmaTarget,
    driven_retention hx ht0 ht1,
    driven_push ha hdt⟩

/-- Main declaration: retention and width comparison.
At any positive step count, strictly larger retention
keeps strictly more intact mass and sheds strictly
less; strictly larger width gives strictly smaller
effective gravity and strictly smaller margin. The two
controls act in opposite directions and neither is
distance. -/
theorem retention_comparison
    {g H s1 s2 s x q1 q2 : Rat} (hg : 0 < g) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h12s : s1 < s2) (hx : 0 < x)
    (hq1 : 0 < q1) (h12q : q1 < q2) {t : Nat} (ht : 0 < t) :
    intact x q1 t < intact x q2 t
      ∧ shed x q2 t < shed x q1 t
      ∧ effGravity g H s2 < effGravity g H s1
      ∧ margin g H s2 s < margin g H s1 s := by
  exact ⟨intact_strict_mono_retention hx hq1 h12q ht,
    shed_strict_anti_retention hx hq1 h12q ht,
    effGravity_strict_anti hg hH hs1 h12s,
    margin_strict_anti hg hH hs1 h12s⟩

end

end LeanPool.LostPlanetBreakup
