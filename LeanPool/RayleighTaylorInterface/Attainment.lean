/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RayleighTaylorInterface.Basic

/-! # Rayleigh-Taylor interface: attainment

Wide enough width drives the buoyancy drive below
every tolerance, and with tension present makes
the interface stable; without tension growth
stays positive at every finite width. Exact
arrival at zero drive, at the sharp drive, or at
unit softening is obstructed at finite positive
width. Driven width, gravity, and tension attain
declared targets uniquely. Candidate only, no
added numbers, declared inputs only. Greg D.
Partin C19 credited distinctly in the card and
formalization, not a coauthor, no C19 result
used.
-/

namespace LeanPool.RayleighTaylorInterface

public section

theorem buoy_below_tolerance {h l g H tol : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (htol : 0 < tol) :
    ∃ sigma : Rat, 0 < sigma
      ∧ buoy h l g H sigma < tol := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  refine ⟨H * (sharpBuoy h l g / tol) + H, ?_, ?_⟩
  · have hp : 0 < H * (sharpBuoy h l g / tol) :=
      Rat.mul_pos hH
        (div_pos_of_pos_of_pos hsharp htol)
    grind
  · have hsig : 0 < H * (sharpBuoy h l g / tol) + H := by
      have hp : 0 < H * (sharpBuoy h l g / tol) :=
        Rat.mul_pos hH
          (div_pos_of_pos_of_pos hsharp htol)
      grind
    rw [buoy_eq_sharp_mul_soft, soft_def]
    rw [show sharpBuoy h l g
        * (H / (H + (H * (sharpBuoy h l g / tol) + H)))
        = sharpBuoy h l g * H
          / (H + (H * (sharpBuoy h l g / tol) + H)) by
        have hne : H + (H * (sharpBuoy h l g / tol) + H)
            ≠ 0 := by grind
        grind]
    rw [div_lt_iff_of_pos (by grind)]
    have hdiv : H * (sharpBuoy h l g / tol) * tol
        = H * sharpBuoy h l g := by
      have hne : tol ≠ 0 := by grind
      grind
    have hp : 0 < tol * H := Rat.mul_pos htol hH
    grind

theorem tolerance_attainment
    {h l g T H k tol : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T) (hH : 0 < H)
    (hk : 0 < k) (htol : 0 < tol) :
    (∃ sigma : Rat, 0 < sigma
      ∧ buoy h l g H sigma < tol
      ∧ growthSq h l g T H sigma k < tol * k)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ growthSq h l g T H sigma k < 0)
      ∧ (∀ sigma : Rat, 0 < sigma
          → 0 < growthSq h l g 0 H sigma k) := by
  obtain ⟨sigma, hsig, hbuoy⟩ :=
    buoy_below_tolerance hh hl hlt hg hH htol
  refine ⟨⟨sigma, hsig, hbuoy, ?_⟩, ?_,
    fun s hs => growthSq_pos_no_tension
      hh hl hlt hg hH hs hk⟩
  · have key := Rat.mul_lt_mul_of_pos_right hbuoy hk
    rw [growthSq_def]
    have hp : 0 < T * k * k * k := by
      apply Rat.mul_pos _ hk
      apply Rat.mul_pos _ hk
      exact Rat.mul_pos hT hk
    grind
  · obtain ⟨s2, hs2, hb2⟩ := buoy_below_tolerance
      hh hl hlt hg hH
      (show (0 : Rat) < T * k * k from
        Rat.mul_pos (Rat.mul_pos hT hk) hk)
    refine ⟨s2, hs2, ?_⟩
    rw [growthSq_factor]
    have hp : 0 < k * (-(buoy h l g H s2 - T * k * k)) :=
      Rat.mul_pos hk (by grind)
    grind

theorem finite_arrival_obstruction
    {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    buoy h l g H sigma ≠ 0
      ∧ buoy h l g H sigma ≠ sharpBuoy h l g
      ∧ soft H sigma ≠ 0
      ∧ soft H sigma ≠ 1
      ∧ atwoodEff h l H sigma ≠ 0
      ∧ atwoodEff h l H sigma ≠ atwood h l := by
  have hb := buoy_pos_of_lt hh hl hlt hg hH hs
  have hblt := buoy_lt_sharp hh hl hlt hg hH hs
  have hsoft := soft_pos hH hs
  have hsoft1 := soft_lt_one hH hs
  have heff := atwoodEff_pos_of_lt hh hl hlt hH hs
  have hefflt := atwoodEff_lt_atwood hh hl hlt hH hs
  refine ⟨by grind, by grind, by grind, by grind,
    by grind, by grind⟩

theorem driven_width_attains {h l g H y : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (hy0 : 0 < y) (hy1 : y < sharpBuoy h l g) :
    ∃ sigma : Rat, 0 < sigma
      ∧ buoy h l g H sigma = y
      ∧ ∀ s2 : Rat, 0 < s2
          → buoy h l g H s2 = y
          → s2 = sigma := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  refine ⟨H * (sharpBuoy h l g / y - 1), ?_, ?_, ?_⟩
  · have hdiv : 1 < sharpBuoy h l g / y := by
      rw [lt_div_iff_of_pos hy0]
      grind
    have hp : 0 < H * (sharpBuoy h l g / y - 1) :=
      Rat.mul_pos hH (by grind)
    exact hp
  · have hne1 : y ≠ 0 := by grind
    have hne2 : H + H * (sharpBuoy h l g / y - 1) ≠ 0 := by
      have hdiv : 1 < sharpBuoy h l g / y := by
        rw [lt_div_iff_of_pos hy0]
        grind
      have hp : 0 < H * (sharpBuoy h l g / y - 1) :=
        Rat.mul_pos hH (by grind)
      grind
    rw [buoy_eq_sharp_mul_soft, soft_def]
    grind
  · intro s2 hs2 heq
    have hrec := recoveredWidth_buoy hh hl hlt hg hH hs2
    rw [heq] at hrec
    rw [recoveredWidth_def] at hrec
    grind

theorem driven_gravity_attains {h l H sigma y : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) (hy : 0 < y) :
    ∃ g : Rat, 0 < g
      ∧ buoy h l g H sigma = y
      ∧ ∀ g2 : Rat, buoy h l g2 H sigma = y
          → g2 = g := by
  have heff := atwoodEff_pos_of_lt hh hl hlt hH hs
  refine ⟨y / atwoodEff h l H sigma,
    div_pos_of_pos_of_pos hy heff, ?_, ?_⟩
  · have hne : atwoodEff h l H sigma ≠ 0 := by grind
    rw [buoy_def]
    grind
  · intro g2 heq
    have hne : atwoodEff h l H sigma ≠ 0 := by grind
    rw [buoy_def] at heq
    grind

theorem driven_tension_attains
    {h l g H sigma k y : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (hk : 0 < k) (hy : y < buoy h l g H sigma * k) :
    ∃ T : Rat, 0 < T
      ∧ growthSq h l g T H sigma k = y
      ∧ ∀ T2 : Rat, growthSq h l g T2 H sigma k = y
          → T2 = T := by
  refine ⟨(buoy h l g H sigma * k - y) / (k * k * k),
    div_pos_of_pos_of_pos (by grind)
      (Rat.mul_pos (Rat.mul_pos hk hk) hk), ?_, ?_⟩
  · have hne : k * k * k ≠ 0 := by
      apply mul_ne_zero_of_ne _ (by grind)
      exact mul_ne_zero_of_ne (by grind) (by grind)
    rw [growthSq_def]
    grind
  · intro T2 heq
    have hne : k * k * k ≠ 0 := by
      apply mul_ne_zero_of_ne _ (by grind)
      exact mul_ne_zero_of_ne (by grind) (by grind)
    rw [growthSq_def] at heq
    grind

theorem driven_attainment
    {h l g H sigma k y yg : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk : 0 < k)
    (hy0 : 0 < y) (hy1 : y < sharpBuoy h l g)
    (hyg : 0 < yg)
    (hyk : yg < buoy h l g H sigma * k) :
    (∃ s2 : Rat, 0 < s2
      ∧ buoy h l g H s2 = y
      ∧ ∀ s3 : Rat, 0 < s3
          → buoy h l g H s3 = y → s3 = s2)
      ∧ (∃ g2 : Rat, 0 < g2
          ∧ buoy h l g2 H sigma = yg
          ∧ ∀ g3 : Rat, buoy h l g3 H sigma = yg
              → g3 = g2)
      ∧ (∃ T : Rat, 0 < T
          ∧ growthSq h l g T H sigma k = yg
          ∧ ∀ T2 : Rat,
              growthSq h l g T2 H sigma k = yg
              → T2 = T) := by
  exact ⟨driven_width_attains hh hl hlt hg hH hy0 hy1,
    driven_gravity_attains hh hl hlt hH hs hyg,
    driven_tension_attains hh hl hlt hg hH hs hk hyk⟩
