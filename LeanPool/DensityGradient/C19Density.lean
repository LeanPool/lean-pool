/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Bounds

/-!
# C19 background density coupling

C19 input (Greg Partin published action): wedge `W = chi x Psi`,
area coefficient `1/(2*361)`, polarized sector wedge energy
`rho * |du|^2` with `rho = |chi|^2` (proved in Bounce C19 file),
1D normal-mode stiffness `K = 12*rho/361`.
Here: density is background field, sector mass readout declared
`r = kappa*rho`, gradient of stiffness and of mass both exactly
proportional to `D rho`, variation and Hessian of wedge-plus-mass
site energy, prepared-background compensation `rho + p = S0`
keeps local term fixed while stiffness and mass step.
Not proved: existence/stability of prepared background in full
C19, kappa derived from C19, measured tie. Named gaps for Greg.
-/

namespace LeanPool.DensityGradient

public section

/-- C19 stiffness from background density. -/
@[expose] def stiffness (rho : Rat) : Rat := 12 * rho / 361
/-- Wedge-plus-mass site energy. -/
@[expose] def c19SiteEnergy (rho kappa u du : Rat) : Rat :=
  stiffness rho * (du*du) + (kappa*rho)*(kappa*rho)*(u*u)

theorem stiffness_zero : stiffness 0 = 0 := by simp [stiffness] <;> grind
theorem stiffness_pos {rho:Rat}(h:0<rho) : 0 < stiffness rho := by
  simp [stiffness] <;> grind
theorem stiffness_linear (a b:Rat) :
    stiffness (a+b) = stiffness a + stiffness b := by
  simp [stiffness] <;> grind
theorem stiffness_smul (s rho:Rat) :
    stiffness (s*rho) = s * stiffness rho := by
  simp [stiffness] <;> grind
theorem stiffness_ratio (rho1 rho2:Rat)(h:rho2≠0) :
    stiffness rho1 / stiffness rho2 = rho1 / rho2 := by
  simp [stiffness] <;> grind
/-- Gradient of stiffness profile is exactly 12/361 times
density gradient. -/
theorem D_stiffness (rho:Field) :
    D (fun n => stiffness (rho n)) = fun n => (12/361) * D rho n := by
  funext n; simp [D, stiffness] <;> grind
/-- Mass gradient and stiffness gradient are proportional with
exact factor kappa * 361/12 when kappa given. -/
theorem mass_grad_of_stiffness_grad (kappa:Rat)(rho:Field)(n:Nat) :
    D (massProfile kappa rho) n
      = (kappa * 361 / 12) * D (fun k => stiffness (rho k)) n := by
  simp [D, massProfile, stiffness] <;> grind
/-- Constant density: stiffness and mass both constant,
gradient term absent (link to Gradient module). -/
theorem const_density_no_grad (kappa c:Rat)(psi:Spinor) :
    gradTerm (massProfile kappa (constField c)) psi
      = (constField 0, constField 0) := by
  rw [massProfile_const]; exact gradTerm_const _ _
/-- Variation of C19 site energy in perturbation. -/
theorem c19_variation (rho kappa u du v dv eps:Rat) :
    c19SiteEnergy rho kappa (u+eps*v) (du+eps*dv)
      = c19SiteEnergy rho kappa u du
        + eps * (2 * stiffness rho * du * dv
                 + 2*(kappa*rho)*(kappa*rho)*u*v)
        + eps*eps * c19SiteEnergy rho kappa v dv := by
  simp [c19SiteEnergy, stiffness] <;> grind
/-- Hessian of C19 site energy: second variation exactly
`2 eps^2` times energy of perturbation. -/
theorem c19_hessian (rho kappa u du v dv eps:Rat) :
    c19SiteEnergy rho kappa (u+eps*v) (du+eps*dv)
      + c19SiteEnergy rho kappa (u-eps*v) (du-eps*dv)
      - 2 * c19SiteEnergy rho kappa u du
      = 2 * eps*eps * c19SiteEnergy rho kappa v dv := by
  simp [c19SiteEnergy, stiffness] <;> grind
/-- Variation in background density: derivative coefficients
named, stiffness part linear in rho, mass part quadratic. -/
theorem c19_density_variation (rho kappa u du eps:Rat) :
    c19SiteEnergy (rho+eps) kappa u du
      = c19SiteEnergy rho kappa u du
        + eps * ((12/361)*(du*du) + 2*kappa*kappa*rho*(u*u))
        + eps*eps * (kappa*kappa*(u*u)) := by
  simp [c19SiteEnergy, stiffness] <;> grind
/-- Prepared background: compensation p = S0 - rho keeps local
S = rho+p constant while stiffness steps with rho. -/
theorem prepared_S_const (S0 rho:Rat) : rho + (S0 - rho) = S0 := by grind
theorem prepared_stiffness_steps (rho1 rho2:Rat)(h:rho1≠rho2) :
    stiffness rho1 ≠ stiffness rho2 := by
  intro he; apply h; simp [stiffness] at he <;> grind
theorem prepared_mass_steps (kappa rho1 rho2:Rat)
    (hk:kappa≠0)(h:rho1≠rho2) :
    massProfile kappa (constField rho1) 0
      ≠ massProfile kappa (constField rho2) 0 := by
  simp [massProfile, constField] <;> grind
/-- Sector readout at lab density with kappa = 511/1000:
mass 511/1000, stiffness 12/361, exact. -/
theorem lab_readout :
    massProfile (511/1000) (constField 1) 0 = 511/1000
    ∧ stiffness 1 = 12/361 := by
  constructor <;> simp [massProfile, constField, stiffness] <;> grind
/-- Gradient bound through C19 coupling: sector A bound already
proved; stiffness gradient bound same form. -/
theorem stiffness_grad_bound (rho:Field)(n:Nat)(B:Rat)
    (h1:absRat (D rho n) ≤ B) :
    absRat (D (fun k => stiffness (rho k)) n) ≤ (12/361) * B := by
  have he : D (fun k => stiffness (rho k)) n = (12/361) * D rho n := by
    simp [D, stiffness] <;> grind
  rw [he, absRat_mul,
    show absRat (12/361 : Rat) = 12/361 from absRat_of_nonneg (by grind)]
  exact Rat.mul_le_mul_of_nonneg_left h1 (by grind)
/-- Obstruction restated for C19 readout: varying rho with
kappa nonzero admits no constant mass at two sites. -/
theorem c19_no_constant_mass (kappa:Rat)(rho:Field)(i j:Nat)
    (hk:kappa≠0)(h:rho i ≠ rho j) :
    ∀ c:Rat, ¬ (massProfile kappa rho i = c
                ∧ massProfile kappa rho j = c) := by
  intro c hc; apply h
  simp [massProfile] at hc
  grind
/-- Energy nonnegativity under sign hypotheses stated. -/
theorem c19_energy_nonneg (rho kappa u du:Rat)
    (h1:0 ≤ stiffness rho * (du*du))
    (h2:0 ≤ (kappa*rho)*(kappa*rho)*(u*u)) :
    0 ≤ c19SiteEnergy rho kappa u du := by
  simp [c19SiteEnergy] <;> grind

end

end LeanPool.DensityGradient
