/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon018Shadow

/-! # Nonlinear shadowing from the launch alone

Real orthogonal data on the infinite C19 lattice. Both fields evolve.
The comparison uses the centered scalar equation with identical first layers.
-/
@[expose] public section
namespace KleinGordonFormal.Shadow
open TrivSqZeroExt
noncomputable section

/-- Real profile on the integer sites. -/
abbrev Profile := Site → ℝ

/-- Radial well derivative in the real polarization. -/
def wellForce (r : ℝ) := 3 / 19 ^ 8 * (r ^ 2 - 361) ^ 5 * r

/-- Matter acceleration on the real two-profile sector. -/
def psiForce (p r : Profile) (x : Site) :=
  r x / 361 * scalarForce chi0 (fun i => r i * p i) x - (p x)^3

/-- Background acceleration on the real two-profile sector. -/
def chiForce (p r : Profile) (x : Site) :=
  p x / 361 * scalarForce chi0 (fun i => r i * p i) x +
    (scalarForce chi0 (fun i => r i - 19) x + 361 * (r x - 19)) - wellForce (r x)

private theorem local_pair (p r : ℝ) (v : Cell ℝ) :
    (onsite (inlHom ℝ ℝ) (jetCell (siteCell p r) v)).snd =
      (r ^ 2 + p ^ 2) * p * v.psi.b.1 + (r * p ^ 2 + wellForce r) * v.chi.a.1 := by
  norm_num [onsite,jetCell,jetVec,C3.zip,siteCell,polarization,vacuumCell,
    C3.zero,square,rho,pairNorm,chi0,wellForce,snd_pow]
  ring

private theorem area_pair (p r u s : ℝ) (v : Cell ℝ) (b : Bond) :
    (bondEnergy (inlHom ℝ ℝ) b (jetCell (siteCell p r) v)
      (constantCell (siteCell u s))).snd =
    (b.weight : ℝ) * (s * u - r * p) * (-(r * v.psi.b.1 + p * v.chi.a.1) / 361) := by
  simp [bondEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,siteCell,
    polarization,vacuumCell,Cell.zero,C3.zero,square,rho,pairNorm,cross,cmul,csub,chi0]
  ring

private theorem spring_pair (p r u s : ℝ) (v : Cell ℝ) (b : Bond) :
    (chiSpringEnergy (inlHom ℝ ℝ) b (jetCell (siteCell p r) v)
      (constantCell (siteCell u s))).snd =
    (b.weight : ℝ) * ((s - 19) - (r - 19)) * (-v.chi.a.1) := by
  simp [chiSpringEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,siteCell,
    polarization,vacuumCell,Cell.zero,C3.zero,square,rho,pairNorm]
  ring

/-- Arbitrary tests, including all components normal to the sector. -/
theorem live_acceleration (p r : Profile) :
    nativeAcceleration (fields p r) (fields (psiForce p r) (chiForce p r)) := by
  intro x v
  have aux (bs : List Bond) (f g : Bond → ℝ) (k l : ℝ) :
      (bs.map fun b => 2*(f b*k) + g b*l + g b*l).sum =
      2*(bs.map f).sum*k + 2*(bs.map g).sum*l := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  unfold potentialVariation incidentPotential
  simp only [fields,snd_add,snd_sum_eq,List.map_map,Function.comp_def,
    local_pair,bondEnergy_swap _ _ (constantCell _),area_pair,
    chiSpringEnergy_swap _ _ (constantCell _),spring_pair]
  simp only [← two_mul]
  rw [aux _ (fun b => (b.weight : ℝ)*(r (shift x b)*p (shift x b)-r x*p x))
    (fun b => (b.weight : ℝ)*((r (shift x b)-19)-(r x-19)))]
  norm_num [cellPairing,siteCell,polarization,vacuumCell,psiForce,chiForce,
    scalarForce,square,chi0]
  ring

/-- Matter and background profiles at a single time. -/
structure Pair where
  /-- Real matter profile. -/
  p : Profile
  /-- Real background radius profile. -/
  r : Profile

/-- Simultaneous centered update of the two profiles. -/
def advance (h : ℝ) (u v : Pair) : Pair :=
  ⟨fun i => 2*v.p i - u.p i + h^2 * psiForce v.p v.r i,
   fun i => 2*v.r i - u.r i + h^2 * chiForce v.p v.r i⟩

/-- Nonlinear trajectory from two prescribed layers. -/
def run (h : ℝ) (u v : Pair) : ℕ → Pair
  | 0 => u
  | 1 => v
  | n + 2 => advance h (run h u v n) (run h u v (n + 1))

/-- Scalar tangent evolution from the same matter data. -/
def tangent (h : ℝ) (u v : Pair) : ℕ → Profile
  | 0 => u.p
  | 1 => v.p
  | n + 2 => scalarNext chi0 h (tangent h u v n) (tangent h u v (n + 1))

/-- Native configuration associated with the profile pair. -/
def embed (u : Pair) := fields u.p u.r

theorem run_native (h : ℝ) (u v : Pair) (n : ℕ) :
    nativeUpdate h (embed (run h u v n)) (embed (run h u v (n + 1)))
      (embed (run h u v (n + 2))) := by
  rw [run]
  refine ⟨_,live_acceleration _ _,?_⟩
  intro x
  simp [embed,fields,siteCell,vacuumCell,polarization,centeredCell,C3.zip,advance]

private theorem well_bound {r d : ℝ} (hr : |r - 19| ≤ d) (hd : d ≤ 1) :
    |wellForce r| ≤ d := by
  have hd0 := (abs_nonneg _).trans hr
  obtain ⟨l,u⟩ := abs_le.mp hr
  have a : |r| ≤ 20 := abs_le.mpr (by constructor <;> linarith)
  have b : |r+19| ≤ 39 := abs_le.mpr (by constructor <;> linarith)
  have c : |r^2-361| ≤ d*39 := by
    rw [show r^2-361 = (r-19)*(r+19) by ring,abs_mul]
    exact mul_le_mul hr b (abs_nonneg _) hd0
  have e : d^5 ≤ d := pow_le_of_le_one hd0 hd (by decide)
  unfold wellForce
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (show (0 : ℝ) < 3/19^8 by norm_num)]
  calc
    _ ≤ 3/19^8 * (d*39)^5 * 20 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) c 5) (by norm_num)) a (abs_nonneg _) (by positivity)
    _ ≤ d := by rw [mul_pow]; linarith

theorem chi_bound {p r : Profile} {a : ℝ} (ha : a ≤ 1)
    (hp : UniformBound p a) (hr : UniformBound (fun i => r i - 19) (a ^ 2)) :
    UniformBound (chiForce p r) (900 * a ^ 2) := by
  have ha0 := uniformBound_nonnegative hp
  have hd : a^2 ≤ 1 := by nlinarith
  have c (i : Site) : |r i| ≤ 20 := by
    obtain ⟨l,u⟩ := abs_le.mp (show |r i-19| ≤ a^2 from hr i)
    exact abs_le.mpr (by constructor <;> linarith)
  have prod : UniformBound (fun i => r i*p i) (20*a) := by
    intro i
    rw [abs_mul]
    exact mul_le_mul (c i) (hp i) (abs_nonneg _) (by norm_num)
  intro x
  have f := scalarForce_uniform_bound _ _ prod x
  have g := scalarForce_uniform_bound _ _ hr x
  rw [force_lipschitz_value] at f g
  unfold chiForce
  have b : |p x / 361 * scalarForce chi0 (fun i => r i*p i) x| ≤
      a / 361 * (457*(20*a)) := by
    rw [abs_mul,abs_div,abs_of_pos (show (0 : ℝ) < 361 by norm_num)]
    exact mul_le_mul (div_le_div_of_nonneg_right (hp x) (by norm_num)) f
      (abs_nonneg _) (by positivity)
  have d : |361 * (r x - 19)| ≤ 361*a^2 := by
    rw [abs_mul,abs_of_pos (show (0 : ℝ) < 361 by norm_num)]
    exact mul_le_mul_of_nonneg_left (hr x) (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b
    ((abs_add_le _ _).trans (add_le_add g d)))) (well_bound (hr x) hd)).trans
      (by nlinarith [sq_nonneg a]))

theorem cubic_defect {p r : Profile} {a : ℝ} (ha : a ≤ 1)
    (hp : UniformBound p a) (hr : UniformBound (fun i => r i - 19) (a ^ 2)) :
    UniformBound (defect p r) (51 * a ^ 3) := by
  have ha0 := uniformBound_nonnegative hp
  intro x
  refine (defect_bound hp hr x).trans ?_
  unfold budget
  have e : a^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ a^3 by positivity),
    show 0 ≤ a^3 by positivity]

/-- One weighted norm for launch data, the substrate response and the error. -/
def size (h : ℝ) (u v : Profile) (a : ℝ) :=
  UniformBound v a ∧ UniformBound (fun i => (v i - u i)/h) (24*a)

private theorem propagate {h a b : ℝ} {u v w f : Profile}
    (hh : 0 < h) (hs : h ≤ 1 / 19) (init : size h u v a)
    (force : UniformBound f (900 * a))
    (update : ∀ i, w i = 2 * v i - u i + h ^ 2 * f i)
    (grow : (1 + 72 * h) * a ≤ b) : size h v w b := by
  have ha := uniformBound_nonnegative init.1
  have vel (i : Site) : |(w i - v i)/h| ≤ 24*a + h*(900*a) := by
    rw [show (w i-v i)/h = (v i-u i)/h + h*f i by rw [update]; field_simp; ring]
    refine (abs_add_le _ _).trans (add_le_add (init.2 i) ?_)
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (force i) hh.le
  constructor
  · intro i
    rw [show w i = v i + h*((w i-v i)/h) by field_simp; ring]
    have t := mul_le_mul_of_nonneg_right hs ha
    have c : |h*((w i-v i)/h)| ≤ h*(24*a + h*(900*a)) := by
      rw [abs_mul,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (vel i) hh.le
    exact (abs_add_le _ _).trans ((add_le_add (init.1 i) c).trans
      (by nlinarith [mul_le_mul_of_nonneg_left t hh.le, mul_nonneg hh.le ha]))
  · intro i
    exact (vel i).trans (by nlinarith [mul_nonneg hh.le ha])

/-- Weighted launch bounds on matter and the departure from radius nineteen. -/
def small (h : ℝ) (u v : Pair) (a : ℝ) :=
  size h u.p v.p a ∧ size h (fun i => u.r i - 19) (fun i => v.r i - 19) (a^2)

private theorem one_step {h a b : ℝ} {u v : Pair} {s t : Profile}
    (hh : 0 < h) (hs : h ≤ 1 / 19) (ha : a ≤ 1)
    (init : small h u v a)
    (err : size h (fun i => u.p i - s i) (fun i => v.p i - t i) (a ^ 3))
    (grow : (1 + 72 * h) * a ≤ b) :
    small h v (advance h u v) b ∧
    size h (fun i => v.p i - t i)
      (fun i => (advance h u v).p i - scalarNext chi0 h s t i) (b ^ 3) := by
  have a0 := uniformBound_nonnegative init.1.1
  have ab : a ≤ b := by nlinarith
  have grow2 : (1+72*h)*a^2 ≤ b^2 := by
    nlinarith [mul_le_mul grow ab a0 (a0.trans ab)]
  have grow3 : (1+72*h)*a^3 ≤ b^3 := by
    nlinarith [mul_le_mul grow2 ab a0 (sq_nonneg b)]
  have d := cubic_defect ha init.1.1 init.2.1
  have f (i : Site) : psiForce v.p v.r i = defect v.p v.r i + scalarForce chi0 v.p i :=
    (sub_add_cancel _ _).symm
  refine ⟨⟨propagate hh hs init.1 (f := psiForce v.p v.r) ?_ (fun _ => rfl) grow,
    propagate hh hs init.2 (chi_bound ha init.1.1 init.2.1) ?_ grow2⟩,
    propagate hh hs err (f := fun i => psiForce v.p v.r i - scalarForce chi0 t i)
      ?_ ?_ grow3⟩
  · intro i
    have lin := scalarForce_uniform_bound _ _ init.1.1 i
    rw [force_lipschitz_value] at lin
    rw [f]
    exact (abs_add_le _ _).trans ((add_le_add (d i) lin).trans
      (by linarith [pow_le_of_le_one a0 ha (show (3 : ℕ) ≠ 0 by decide)]))
  · intro i
    simp only [advance]
    ring
  · intro i
    have lin := scalarForce_uniform_bound _ _ err.1 i
    rw [force_lipschitz_value, scalarForce_sub] at lin
    dsimp only
    rw [f,add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add (d i) lin).trans
      (by linarith [show 0 ≤ a^3 by positivity]))
  · intro i
    simp only [advance,scalarNext]
    ring

/-- Exponential growth envelope for the small-data estimate. -/
def envelope (a t : ℝ) := a * Real.exp (72 * t)

/-- All sites on the same history. No caps on intermediate layers are inputs.
The norm controls the backward velocity with weight 1/24. -/
theorem launch_bound {h a : ℝ} {u v : Pair} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (init : small h u v a) (n : ℕ) (window : envelope a (n * h) ≤ 1) :
    let q := run h u v
    let e := fun j i => (q j).p i - tangent h u v j i
    let A := envelope a (n*h)
    small h (q n) (q (n+1)) A ∧ size h (e n) (e (n+1)) (A^3) := by
  have ha := uniformBound_nonnegative init.1.1
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,envelope,mul_zero,Real.exp_zero,mul_one,run,tangent]
    exact ⟨init, by
      simp only [size, UniformBound, sub_self, zero_div, abs_zero]
      exact ⟨fun _ => by positivity, fun _ => by positivity⟩⟩
  | succ n ih =>
    have g : (1+72*h)*envelope a (n*h) ≤ envelope a ((↑(n+1 : ℕ) : ℝ)*h) := by
      simp only [envelope,Nat.cast_add,Nat.cast_one]
      rw [show 72*((n+1)*h) = 72*(n*h)+72*h by ring,Real.exp_add,← mul_assoc a]
      rw [mul_comm (1+72*h)]
      exact mul_le_mul_of_nonneg_left (show 1+72*h ≤ Real.exp (72*h) by
        rw [add_comm]; exact Real.add_one_le_exp _) (by positivity)
    have cut : envelope a (n*h) ≤ 1 := by
      have p : 0 ≤ envelope a (n*h) := by unfold envelope; positivity
      exact (show envelope a (n*h) ≤ (1+72*h)*envelope a (n*h) by nlinarith).trans
        (g.trans window)
    obtain ⟨b,c⟩ := ih cut
    simpa only [Nat.succ_eq_add_one,run,tangent] using one_step hh hs cut b c g

/-- Finite-time error for the original position and backward velocity in
the public stage 18 convention. The window is set at launch. -/
theorem launch_shadow {h a T : ℝ} {u v : Pair} (hh : 0 < h) (hs : h ≤ 1 / 19)
    (init : small h u v a) (window : envelope a T ≤ 1) (n : ℕ) (time : n * h ≤ T) :
    PhaseErrorBound (phaseFromLayers h (fun j => (run h u v j).p) n)
      (phaseFromLayers h (tangent h u v) n) (24 * (envelope a T) ^ 3) := by
  have ha := uniformBound_nonnegative init.1.1
  have hA : envelope a (n*h) ≤ envelope a T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha
  have h0 : 0 ≤ envelope a (n*h) := by unfold envelope; positivity
  have c := pow_le_pow_left₀ h0 hA 3
  obtain ⟨d,e⟩ := (launch_bound hh hs init n (hA.trans window)).2
  constructor
  · intro i
    exact (d i).trans (by linarith [show 0 ≤ (envelope a (n*h))^3 by positivity])
  · intro i
    simp only [ScalarPhase.sub,phaseFromLayers]
    rw [← sub_div,sub_sub_sub_comm]
    exact (e i).trans (by linarith)

end
end KleinGordonFormal.Shadow
