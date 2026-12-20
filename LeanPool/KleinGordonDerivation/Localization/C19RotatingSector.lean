/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon001RootAction
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact rotating orthogonal sector of the native nonlinear action

The phase is represented by its real and imaginary parts. The proof tests
the full sitewise variation in every coordinate, including out-of-sector
components, rather than postulating a scalar effective force.
-/

@[expose] public section

namespace KleinGordonFormal.Localization.Rotating

open TrivSqZeroExt

noncomputable section

/-- A real scalar profile indexed by the sites of the native C19 lattice. -/
abbrev Profile := Site → ℝ

/-- Full cell with orthogonal χ and Ψ, and a shared unit matter phase. -/
def phaseCell (p r : ℝ) (z : ℝ × ℝ) : Cell ℝ :=
  ⟨(polarization (p * z.1, p * z.2)).psi, (vacuumCell r).chi⟩

/-- Build the full field from the matter and substrate amplitudes and a common matter phase. -/
def phaseField (p r : Profile) (z : ℝ × ℝ) : Field ℝ :=
  fun x => phaseCell (p x) (r x) z

/-- Positive C19 Laplacian with the two directed incidences included. -/
def lap (u : Profile) (x : Site) : ℝ :=
  (directedBonds.map fun b => (2 * (b.weight : ℝ)) * (u x - u (shift x b))).sum

/-- Onsite well contribution to the substrate amplitude equation. -/
def well (r : ℝ) : ℝ := 3 / 19 ^ 8 * (r ^ 2 - 361) ^ 5 * r

/-- Spatial load in the matter amplitude equation, including the area coupling. -/
def matterLoad (p r : Profile) (x : Site) : ℝ :=
  ((r x) ^ 2 + (p x) ^ 2) * p x + r x / 361 * lap (fun y => r y * p y) x

/-- Spatial load in the substrate amplitude equation, including the onsite well. -/
def substrateLoad (p r : Profile) (x : Site) : ℝ :=
  r x * (p x) ^ 2 + well (r x) + lap r x + p x / 361 * lap (fun y => r y * p y) x

private def probe (z : ℝ × ℝ) (v : Cell ℝ) : ℝ :=
  z.1 * v.psi.b.1 + z.2 * v.psi.b.2

private theorem local_pair (p r : ℝ) (z : ℝ × ℝ) (hz : z.1 ^ 2 + z.2 ^ 2 = 1)
    (v : Cell ℝ) :
    (onsite (inlHom ℝ ℝ) (jetCell (phaseCell p r z) v)).snd =
      (r ^ 2 + p ^ 2) * p * probe z v + (r * p ^ 2 + well r) * v.chi.a.1 := by
  calc
    _ = (r ^ 2 + p ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) * p * probe z v +
        (r * p ^ 2 * (z.1 ^ 2 + z.2 ^ 2) + well r) * v.chi.a.1 := by
      norm_num [onsite, jetCell, jetVec, C3.zip, phaseCell, polarization, vacuumCell,
        C3.zero, square, rho, pairNorm, chi0, well, snd_pow, probe]
      ring
    _ = _ := by rw [hz]; ring

private theorem area_pair (p r u s : ℝ) (z : ℝ × ℝ) (hz : z.1 ^ 2 + z.2 ^ 2 = 1)
    (v : Cell ℝ) (b : Bond) :
    (bondEnergy (inlHom ℝ ℝ) b (jetCell (phaseCell p r z) v)
      (constantCell (phaseCell u s z))).snd =
    (b.weight : ℝ) * (r * p - s * u) / 361 * (r * probe z v + p * v.chi.a.1) := by
  calc
    _ = (b.weight : ℝ) * (r * p - s * u) / 361 *
        (r * probe z v + p * (z.1 ^ 2 + z.2 ^ 2) * v.chi.a.1) := by
      simp [bondEnergy, constantCell, jetCell, jetVec, C3.zip, C3.sub, phaseCell,
        polarization, vacuumCell, Cell.zero, C3.zero, square, rho, pairNorm, cross,
        cmul, csub, chi0, probe]
      ring
    _ = _ := by rw [hz]; ring

private theorem spring_pair (p r u s : ℝ) (z : ℝ × ℝ) (v : Cell ℝ) (b : Bond) :
    (chiSpringEnergy (inlHom ℝ ℝ) b (jetCell (phaseCell p r z) v)
      (constantCell (phaseCell u s z))).snd =
    (b.weight : ℝ) * (r - s) * v.chi.a.1 := by
  simp [chiSpringEnergy, constantCell, jetCell, jetVec, C3.zip, C3.sub, phaseCell,
    polarization, vacuumCell, Cell.zero, C3.zero, square, rho, pairNorm]
  ring

private theorem sumLoads (bs : List Bond) (f g : Bond → ℝ) (k l : ℝ) :
    (bs.map fun b => f b * k + f b * k + g b * l + g b * l).sum =
    (bs.map fun b => 2 * f b).sum * k + (bs.map fun b => 2 * g b).sum * l := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem sumFactor (bs : List Bond) (f : Bond → ℝ) (c : ℝ) :
    (bs.map fun b => f b * c).sum = (bs.map f).sum * c := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Exact acceleration in both fields, against arbitrary full-coordinate tests. -/
theorem phase_acceleration (p r : Profile) (z : ℝ × ℝ) (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    nativeAcceleration (phaseField p r z)
      (phaseField (fun x => -matterLoad p r x) (fun x => -substrateLoad p r x) z) := by
  intro x v
  unfold potentialVariation incidentPotential
  simp only [phaseField, snd_add, snd_sum_eq, List.map_map, Function.comp_def,
    local_pair _ _ z hz, bondEnergy_swap _ _ (constantCell _), area_pair _ _ _ _ z hz,
    chiSpringEnergy_swap _ _ (constantCell _), spring_pair]
  rw [sumLoads directedBonds
    (fun b => (b.weight : ℝ) * (r x * p x - r (shift x b) * p (shift x b)) / 361)
    (fun b => (b.weight : ℝ) * (r x - r (shift x b)))]
  have area :
      (directedBonds.map fun b => 2 * ((b.weight : ℝ) *
        (r x * p x - r (shift x b) * p (shift x b)) / 361)).sum =
      lap (fun y => r y * p y) x * (1 / 361) := by
    unfold lap
    rw [← sumFactor]
    congr 1
    apply congrArg (fun f : Bond → ℝ => List.map f directedBonds)
    funext b
    ring
  have spring :
      (directedBonds.map fun b => 2 * ((b.weight : ℝ) * (r x - r (shift x b)))).sum =
      lap r x := by
    unfold lap
    congr 1
    apply congrArg (fun f : Bond → ℝ => List.map f directedBonds)
    funext b
    ring
  simp only [area, spring, cellPairing, phaseCell, polarization, vacuumCell, zero_mul,
    add_zero, zero_add, matterLoad, substrateLoad, probe]
  ring

/-- Exact centered update for a common phase whose neighboring frames sum to
twice its current phase times gain (e.g. consecutive samples of a rotation). -/
theorem phase_update (p r : Profile) (prev cur next : ℝ × ℝ) (dt gain : ℝ)
    (hUnit : cur.1 ^ 2 + cur.2 ^ 2 = 1)
    (hc : prev.1 + next.1 = 2 * gain * cur.1)
    (hs : prev.2 + next.2 = 2 * gain * cur.2)
    (hMatter : ∀ x, dt ^ 2 * matterLoad p r x = 2 * (1 - gain) * p x)
    (hChi : ∀ x, substrateLoad p r x = 0) :
    nativeUpdate dt (phaseField p r prev) (phaseField p r cur) (phaseField p r next) := by
  refine ⟨_, phase_acceleration p r cur hUnit, ?_⟩
  intro x
  have hh (z : ℝ) : dt ^ 2 * (-(matterLoad p r x) * z) =
      -(2 * (1 - gain) * p x) * z := by
    calc
      _ = -(dt ^ 2 * matterLoad p r x) * z := by ring
      _ = _ := by rw [hMatter x]
  simp only [phaseField, centeredCell, phaseCell, polarization, vacuumCell, C3.zip,
    hChi x, neg_zero, mul_zero, add_zero, sub_zero, hh, Cell.mk.injEq, C3.mk.injEq,
    Prod.mk.injEq, true_and, and_true]
  repeat' apply And.intro
  all_goals first | linear_combination p x * hc | linear_combination p x * hs | ring


/-- Conversely, an exact native update on three such layers enforces the two
amplitude equations: the phase cannot hide a residual in the perpendicular fields. -/
theorem phase_update_equations (p r : Profile) (prev cur next : ℝ × ℝ) {dt gain : ℝ}
    (hdt : dt ≠ 0) (hUnit : cur.1 ^ 2 + cur.2 ^ 2 = 1)
    (hc : prev.1 + next.1 = 2 * gain * cur.1)
    (hs : prev.2 + next.2 = 2 * gain * cur.2)
    (live : nativeUpdate dt (phaseField p r prev) (phaseField p r cur) (phaseField p r next))
    (x : Site) :
    dt ^ 2 * matterLoad p r x = 2 * (1 - gain) * p x ∧ substrateLoad p r x = 0 := by
  obtain ⟨a,ha,ht⟩ := live
  have hA := phase_acceleration p r cur hUnit
  have realPair := (ha x (polarization (1,0))).trans (hA x (polarization (1,0))).symm
  have imagPair := (ha x (polarization (0,1))).trans (hA x (polarization (0,1))).symm
  have chiPair := (ha x (vacuumCell 1)).trans (hA x (vacuumCell 1)).symm
  simp only [cellPairing, phaseField, phaseCell, polarization, vacuumCell, C3.zero,
    mul_zero, mul_one, add_zero, zero_add] at realPair imagPair chiPair
  have er := congrArg (fun q : Cell ℝ => q.psi.b.1) (ht x)
  have ei := congrArg (fun q : Cell ℝ => q.psi.b.2) (ht x)
  have ec := congrArg (fun q : Cell ℝ => q.chi.a.1) (ht x)
  change p x * next.1 = 2 * (p x * cur.1) - p x * prev.1 +
    dt ^ 2 * (a x).psi.b.1 at er
  change p x * next.2 = 2 * (p x * cur.2) - p x * prev.2 +
    dt ^ 2 * (a x).psi.b.2 at ei
  change r x = 2 * r x - r x + dt ^ 2 * (a x).chi.a.1 at ec
  rw [realPair] at er
  rw [imagPair] at ei
  rw [chiPair] at ec
  have he₁ : (dt ^ 2 * matterLoad p r x - 2 * (1 - gain) * p x) * cur.1 = 0 := by
    linear_combination er - p x * hc
  have he₂ : (dt ^ 2 * matterLoad p r x - 2 * (1 - gain) * p x) * cur.2 = 0 := by
    linear_combination ei - p x * hs
  constructor
  · linear_combination cur.1 * he₁ + cur.2 * he₂ -
      (dt ^ 2 * matterLoad p r x - 2 * (1 - gain) * p x) * hUnit
  · have he : dt ^ 2 * substrateLoad p r x = 0 := by linear_combination ec
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hdt)

/-- Actual consecutive frames of a uniform rotation satisfy the native step
if the amplitudes obey the nonlinear loads with gain cos Ω. -/
theorem harmonic_native_update (p r : Profile) (dt θ Ω : ℝ)
    (hMatter : ∀ x, dt ^ 2 * matterLoad p r x = 2 * (1 - Real.cos Ω) * p x)
    (hChi : ∀ x, substrateLoad p r x = 0) :
    nativeUpdate dt (phaseField p r (Real.cos (θ - Ω), Real.sin (θ - Ω)))
      (phaseField p r (Real.cos θ, Real.sin θ))
      (phaseField p r (Real.cos (θ + Ω), Real.sin (θ + Ω))) := by
  apply phase_update p r _ _ _ dt (Real.cos Ω) _ _ _ hMatter hChi
  · linarith [Real.sin_sq_add_cos_sq θ]
  · simp only [Real.cos_add, Real.cos_sub]
    ring
  · simp only [Real.sin_add, Real.sin_sub]
    ring

end

end KleinGordonFormal.Localization.Rotating
