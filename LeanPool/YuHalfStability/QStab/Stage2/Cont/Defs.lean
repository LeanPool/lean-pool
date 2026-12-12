/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Basic
public import LeanPool.YuHalfStability.QStab.Analysis.DFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 10 of (M) and extended continuation of (C): definitions

Definitions for the continuation argument on `[1/4, 27/50]` (`(M)` Section 10,
`refs/M/qstability_below_one_v6.txt` l. 3210–3940; `(C)` Subsection "Extended continuation",
`refs/check/corrections_and_improvements.tex` l. 490–592; certificate program
`refs/check/programs/continuation.py`).

All notation local to Section 10 is placed in the namespace `QStab.Cont` so that `Cont.phi`
(`φ = -D'` on `(-1, 1)`) does not clash with `QStab.phi` (`1 - D/√2` from Section 7).

## Contents
* Scalar functions `sigmaP`, `sigmaM`, `phi`, `dphi`, `ddphi`, `d3phi`, `dF`, `ddF`, `wFun`,
  `eFun`, `s0`, `sOf`, `J`, `Fsup`, `F`, `PhiF` (`(M)` Section 10.1, l. 3300–3412; `(C)` l.
  518–532).
* Constants `xstar`, `beta`, `pi0`, `C0`, `k0`, `etaCont`, `y1Cont`, `wMain`, `wTail`,
  `rhoMin`, `rhoMax` (`(M)` l. 3548, 3637; `(C)` l. 494, 505).
* Per-`ρ` scalar quantities `M`, `dM`, `K`, `PhiM`, `dPhiM`, `pstar`, `dpstar`, `alpha`, `dalpha`,
  `lam`, `dlam`, `qlo`, `mubar`, `cbar0`, `cbar`, `t1`, `t2` (`(M)` l. 3401, 3629, 3755–3772).
* Two-variable functions `PhiHat`, `Theta`, `Theta1`, `Theta2`, `R`, `R1`, `R2`, `Z`, `Z1`, `Z2`,
  `lM`, `Gamma`, `Gamma1`, `Gamma2`, `P0`, `P01`, `varpi`, `Pbeta`, `Qw`, `Qw1`, `Qw2`, `Q`,
  `XiMinus`, `XiPlus`, `XiMinus1`, `XiPlus1`, and partial `ρ`-derivatives (`(M)` l. 3522–3692;
  `(C)` l. 536–551).
* Cube-level operators and central-band functionals `energy`, `numOp`, `dT`, `maxL1`, `H0`, `V0`,
  `spreadW`, `c0Spread`, `cSpread` (`(M)` l. 3291–3297, 3416–3418, 3584–3586, 3703–3711).
* `ScalarHyp ρ`: the scalar hypotheses at correlation `ρ` consumed by the central-band proof and
  established by the certificate (`(C)` Lemma `continuationcert`, l. 498–501).
-/

@[expose] public section

namespace QStab.Cont

open Finset Real

/-! ## Scalar functions (`(M)` Section 10.1, l. 3300–3412) -/

/-- `σ_+(x) = (1 + x) / 2` (`(M)` l. 3302). -/
noncomputable def sigmaP (x : ℝ) : ℝ := (1 + x) / 2

/-- `σ_-(x) = (1 - x) / 2` (`(M)` l. 3302). -/
noncomputable def sigmaM (x : ℝ) : ℝ := (1 - x) / 2

/-- `φ(x) = -D'(x) = (σ_-(x)^{-1/2} - σ_+(x)^{-1/2}) / 4` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306).
-/
noncomputable def phi (x : ℝ) : ℝ :=
  (sigmaM x ^ (-(1 / 2 : ℝ)) - sigmaP x ^ (-(1 / 2 : ℝ))) / 4

/-- `φ'(x) = (σ_-(x)^{-3/2} + σ_+(x)^{-3/2}) / 16` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3306). -/
noncomputable def dphi (x : ℝ) : ℝ :=
  (sigmaM x ^ (-(3 / 2 : ℝ)) + sigmaP x ^ (-(3 / 2 : ℝ))) / 16

/-- `φ''(x) = 3 (σ_-(x)^{-5/2} - σ_+(x)^{-5/2}) / 64` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3310). -/
noncomputable def ddphi (x : ℝ) : ℝ :=
  3 * (sigmaM x ^ (-(5 / 2 : ℝ)) - sigmaP x ^ (-(5 / 2 : ℝ))) / 64

/-- `φ'''(x) = 15 (σ_-(x)^{-7/2} + σ_+(x)^{-7/2}) / 256` on `(-1, 1)` (`(M)` Lemma 10.2, l. 3312).
-/
noncomputable def d3phi (x : ℝ) : ℝ :=
  15 * (sigmaM x ^ (-(7 / 2 : ℝ)) + sigmaP x ^ (-(7 / 2 : ℝ))) / 256

/-- `F'(x) = √(φ'(x))` on `(-1, 1)` (`(M)` Lemma 10.3(i), l. 3326). -/
noncomputable def dF (x : ℝ) : ℝ := Real.sqrt (dphi x)

/-- `F''(x) = φ''(x) / (2 F'(x))` on `(-1, 1)` (`(M)` l. 3537). -/
noncomputable def ddF (x : ℝ) : ℝ := ddphi x / (2 * dF x)

/-- `w(x) = 1 / F'(x) = (φ'(x))^{-1/2}` on `(-1, 1)` (`(M)` Lemma 10.4, l. 3376). -/
noncomputable def wFun (x : ℝ) : ℝ := 1 / dF x

/-- The desingularised integrand `e(s) = 2 √(1 + s^6 (1 - s^4)^{-3/2})` (`(M)` Lemma 10.3(ii), l.
3330). -/
noncomputable def eFun (s : ℝ) : ℝ :=
  2 * Real.sqrt (1 + s ^ 6 * (1 - s ^ 4) ^ (-(3 / 2 : ℝ)))

/-- The upper endpoint `s_0 = 2^{-1/4} = √(√(1/2))` (`(M)` Lemma 10.3(ii), l. 3333). -/
noncomputable def s0 : ℝ := Real.sqrt (Real.sqrt (1 / 2))

/-- The substitution `s(x) = ((1 - x) / 2)^{1/4} = √(√((1 - x) / 2))` (`(M)` Lemma 10.3(ii), l.
3330). -/
noncomputable def sOf (x : ℝ) : ℝ := Real.sqrt (Real.sqrt ((1 - x) / 2))

/-- The primitive `J(t) = ∫_0^t e(s) ds` (`(C)` l. 520). -/
noncomputable def J (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, eFun s

/-- The limit value `F(1) = J(2^{-1/4}) = ∫_0^{2^{-1/4}} e(s) ds` (`(M)` Lemma 10.3(ii), l. 3338;
`(C)` l. 521). -/
noncomputable def Fsup : ℝ := J s0

/-- `F(x) = ∫_0^x √(φ'(z)) dz` on `(-1, 1)` (`(M)` l. 3324). -/
noncomputable def F (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, dF z

/-- `Φ(F(x)^2) = x φ(x) - F(x)^2` (`(M)` (10.3), l. 3397, composed with `v = F(x)^2`). -/
noncomputable def PhiF (x : ℝ) : ℝ := x * phi x - F x ^ 2

/-! ## Constants (`(M)` l. 3548, 3637; `(C)` l. 494, 505) -/

/-- `x_* = 23/25` (`(M)` l. 3637; `(C)` l. 494). -/
def xstar : ℚ := 23 / 25

/-- `β = 2/5` (`(M)` l. 3637; `(C)` l. 494). -/
def beta : ℚ := 2 / 5

/-- `π_0 = 3/250` (`(M)` l. 3638; `(C)` l. 494). -/
def pi0 : ℚ := 3 / 250

/-- `C_0 = 1/5` (`(M)` l. 3638; `(C)` l. 495). -/
def C0 : ℚ := 1 / 5

/-- `k_0 = 11/25` (`(M)` l. 3638; `(C)` l. 495). -/
def k0 : ℚ := 11 / 25

/-- Window padding `η = 1/50` (`(C)` l. 505). -/
def etaCont : ℚ := 1 / 50

/-- Tail cutoff `y_1 = 199/200` (`(M)` l. 3548; `(C)` l. 505). -/
def y1Cont : ℚ := 199 / 200

/-- Main weight `ϖ = 1 + β = 7/5` on `[0, x_*)` (`(M)` l. 3641; `(C)` l. 512). -/
def wMain : ℚ := 7 / 5

/-- Tail weight `ϖ = (1 + 1/β) π_0 = 21/500` on `[x_*, 1]` (`(M)` l. 3641; `(C)` l. 513). -/
def wTail : ℚ := 21 / 500

/-- Lower endpoint `ρ_{\min} = 1/4` of the extended continuation (`(C)` l. 500). -/
def rhoMin : ℚ := 1 / 4

/-- Upper endpoint `ρ_0 = 27/50` of the continuation (`(M)` l. 3225; `(C)` l. 500). -/
def rhoMax : ℚ := 27 / 50

/-! ## Per-`ρ` scalar quantities (`(M)` Lemma 10.5, l. 3401, l. 3629, Prop. 10.10, l. 3755–3772) -/

/-- `M(ρ) = F(ρ)^2` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def M (ρ : ℝ) : ℝ := F ρ ^ 2

/-- `M'(ρ) = 2 F(ρ) F'(ρ)` (`(C)` l. 545; `continuation.py` l. 91). -/
noncomputable def dM (ρ : ℝ) : ℝ := 2 * F ρ * dF ρ

/-- `K(ρ) = ρ φ(ρ)` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def K (ρ : ℝ) : ℝ := ρ * phi ρ

/-- `Φ(M(ρ)) = K(ρ) - M(ρ) = ρ φ(ρ) - F(ρ)^2` (`(M)` Lemma 10.5, l. 3405). -/
noncomputable def PhiM (ρ : ℝ) : ℝ := K ρ - M ρ

/-- `p_*(ρ) = (φ(ρ) + ρ φ'(ρ)) / (2 F(ρ) F'(ρ)) - 1 = Φ'(M(ρ))` (`(M)` Lemma 10.5, l. 3401). -/
noncomputable def pstar (ρ : ℝ) : ℝ := (phi ρ + ρ * dphi ρ) / dM ρ - 1

/-- `p_*'(ρ)` (`continuation.py` l. 93–94). -/
noncomputable def dpstar (ρ : ℝ) : ℝ :=
  (2 * dphi ρ + ρ * ddphi ρ) / dM ρ - (pstar ρ + 1) * (2 * dphi ρ + 2 * F ρ * ddF ρ) / dM ρ

/-- `(Φ(M))'(ρ) = p_*(ρ) M'(ρ)` (`(C)` l. 545; `continuation.py` l. 100). -/
noncomputable def dPhiM (ρ : ℝ) : ℝ := pstar ρ * dM ρ

/-- `α(ρ) = F(ρ) / ρ` (`(M)` l. 3629). -/
noncomputable def alpha (ρ : ℝ) : ℝ := F ρ / ρ

/-- `α'(ρ) = F'(ρ)/ρ - F(ρ)/ρ^2` (`continuation.py` l. 98). -/
noncomputable def dalpha (ρ : ℝ) : ℝ := dF ρ / ρ - F ρ / ρ ^ 2

/-- `λ(ρ) = 2 F(ρ) F'(ρ) / φ(ρ)` (`(M)` l. 3629). -/
noncomputable def lam (ρ : ℝ) : ℝ := dM ρ / phi ρ

/-- `λ'(ρ)` (`continuation.py` l. 96). -/
noncomputable def dlam (ρ : ℝ) : ℝ :=
  (2 * dphi ρ + 2 * F ρ * ddF ρ) / phi ρ - lam ρ * dphi ρ / phi ρ

/-- `q_{\rm lo}(ρ) = M(ρ) - Φ(M(ρ))` (`(M)` Prop. 10.10, l. 3755). -/
noncomputable def qlo (ρ : ℝ) : ℝ := M ρ - PhiM ρ

/-- `μ_avg(ρ) = k_0 √(Φ(M) / (C_0 q_{\rm lo}))` (`(M)` Prop. 10.10). -/
noncomputable def mubar (ρ : ℝ) : ℝ :=
  (k0 : ℝ) * Real.sqrt (PhiM ρ / ((C0 : ℝ) * qlo ρ))

/-- `c_avg_0(ρ) = 2√3 + 2μ_avg(ρ)` (`(M)` Prop. 10.10, l. 3767). -/
noncomputable def cbar0 (ρ : ℝ) : ℝ := 2 * Real.sqrt 3 + 2 * mubar ρ

/-- `c_avg(ρ) = (c_avg_0(ρ) + √(c_avg_0(ρ)^2 + 4)) / 2` (`(M)` Prop. 10.10, l. 3767). -/
noncomputable def cbar (ρ : ℝ) : ℝ := (cbar0 ρ + Real.sqrt (cbar0 ρ ^ 2 + 4)) / 2

/-- `t_1(ρ) = p_* / ((1 + p_*) q_{\rm lo} C_0)` (`(M)` Prop. 10.10, l. 3771). -/
noncomputable def t1 (ρ : ℝ) : ℝ := pstar ρ / ((1 + pstar ρ) * qlo ρ * (C0 : ℝ))

/-- `t_2(ρ) = p_* c_avg^2 / (1 - p_*)` (`(M)` Prop. 10.10, l. 3771). -/
noncomputable def t2 (ρ : ℝ) : ℝ := pstar ρ * cbar ρ ^ 2 / (1 - pstar ρ)

/-! ## Two-variable functions and explicit derivatives (`(M)` l. 3522–3692; `(C)` l. 536–551) -/

/-- The piecewise-linear tangent minorant `Φ̂(v) = max(0, Φ(M) + p_*(v - M))` (`(M)` (10.6), l.
3522). -/
noncomputable def PhiHat (ρ v : ℝ) : ℝ := max 0 (PhiM ρ + pstar ρ * (v - M ρ))

/-- `Θ(ρ, x) = F(x)^2 - M(ρ)` (`(M)` l. 3631). -/
noncomputable def Theta (ρ x : ℝ) : ℝ := F x ^ 2 - M ρ

/-- `Θ'(x) = 2 F(x) F'(x)` (`(C)` l. 548). -/
noncomputable def Theta1 (x : ℝ) : ℝ := 2 * F x * dF x

/-- `Θ''(x) = 2 φ'(x) + 2 F(x) F''(x)` (`(C)` l. 548). -/
noncomputable def Theta2 (x : ℝ) : ℝ := 2 * dphi x + 2 * F x * ddF x

/-- `R(ρ, x) = F(x) - α(ρ) x` (`(M)` l. 3633). -/
noncomputable def R (ρ x : ℝ) : ℝ := F x - alpha ρ * x

/-- `R'(ρ, x) = F'(x) - α(ρ)` (`(C)` l. 549). -/
noncomputable def R1 (ρ x : ℝ) : ℝ := dF x - alpha ρ

/-- `R''(x) = F''(x)` (`(C)` l. 549). -/
noncomputable def R2 (x : ℝ) : ℝ := ddF x

/-- `Z(ρ, x) = λ(ρ) (D(x) - D(ρ))` (`(M)` l. 3633). -/
noncomputable def Z (ρ x : ℝ) : ℝ := lam ρ * (Spec.D x - Spec.D ρ)

/-- `Z'(ρ, x) = -λ(ρ) φ(x)` (`(C)` l. 550). -/
noncomputable def Z1 (ρ x : ℝ) : ℝ := -lam ρ * phi x

/-- `Z''(ρ, x) = -λ(ρ) φ'(x)` (`(C)` l. 550). -/
noncomputable def Z2 (ρ x : ℝ) : ℝ := -lam ρ * dphi x

/-- `l_M(ρ, y) = Φ(M) + p_*(F(y)^2 - M)` (`(M)` l. 3533). -/
noncomputable def lM (ρ y : ℝ) : ℝ := PhiM ρ + pstar ρ * Theta ρ y

/-- `Γ(ρ, y) = y φ(y) - (1 + p_*) F(y)^2 - Φ(M) + p_* M = Φ(F(y)^2) - l_M(y)` (`(M)` l. 3534). -/
noncomputable def Gamma (ρ y : ℝ) : ℝ :=
  y * phi y - (1 + pstar ρ) * F y ^ 2 - PhiM ρ + pstar ρ * M ρ

/-- `Γ'(ρ, y) = φ(y) + y φ'(y) - (1 + p_*) Θ'(y)` (`(M)` l. 3536). -/
noncomputable def Gamma1 (ρ y : ℝ) : ℝ := phi y + y * dphi y - (1 + pstar ρ) * Theta1 y

/-- `Γ''(ρ, y) = 2 φ'(y) + y φ''(y) - (1 + p_*) Θ''(y)` (`(M)` l. 3537). -/
noncomputable def Gamma2 (ρ y : ℝ) : ℝ := 2 * dphi y + y * ddphi y - (1 + pstar ρ) * Theta2 y

/-- `P_0(ρ, x) = Θ(ρ, x) - R(ρ, x)^2 + Z(ρ, x)` (`(M)` l. 3631). -/
noncomputable def P0 (ρ x : ℝ) : ℝ := Theta ρ x - R ρ x ^ 2 + Z ρ x

/-- `P_0'(ρ, x) = Θ'(x) - 2 R(ρ, x) R'(ρ, x) + Z'(ρ, x)` (`continuation.py` l. 171). -/
noncomputable def P01 (ρ x : ℝ) : ℝ := Theta1 x - 2 * R ρ x * R1 ρ x + Z1 ρ x

/-- The step weight `ϖ(x) = 1 + β = 7/5` for `|x| < x_*` and `(1 + 1/β) π_0 = 21/500` for `|x| ≥
x_*`
(`(M)` l. 3641). -/
noncomputable def varpi (x : ℝ) : ℝ := if |x| < (xstar : ℝ) then (wMain : ℝ) else (wTail : ℝ)

/-- `P_β(ρ, x) = Θ(ρ, x) - ϖ(x) R(ρ, x)^2 + Z(ρ, x)` (`(M)` l. 3643). -/
noncomputable def Pbeta (ρ x : ℝ) : ℝ := Theta ρ x - varpi x * R ρ x ^ 2 + Z ρ x

/-- `Q_w(ρ, x) = Θ(ρ, x) - w R(ρ, x)^2 + Z(ρ, x) - C_0 Θ(ρ, x)^2` with fixed weight `w` (`(C)` l.
541). -/
noncomputable def Qw (w ρ x : ℝ) : ℝ := Theta ρ x - w * R ρ x ^ 2 + Z ρ x - (C0 : ℝ) * Theta ρ x ^ 2

/-- `Q_w'(ρ, x)` with fixed weight `w` (`continuation.py` l. 152). -/
noncomputable def Qw1 (w ρ x : ℝ) : ℝ :=
  Theta1 x - 2 * w * R ρ x * R1 ρ x + Z1 ρ x - 2 * (C0 : ℝ) * Theta ρ x * Theta1 x

/-- `Q_w''(ρ, x)` with fixed weight `w` (`continuation.py` l. 154–155). -/
noncomputable def Qw2 (w ρ x : ℝ) : ℝ :=
  Theta2 x - 2 * w * (R1 ρ x ^ 2 + R ρ x * ddF x) + Z2 ρ x -
    2 * (C0 : ℝ) * (Theta1 x ^ 2 + Theta ρ x * Theta2 x)

/-- `Q(ρ, x) = P_β(ρ, x) - C_0 Θ(ρ, x)^2 = Q_{ϖ(x)}(ρ, x)` (`(M)` l. 3643). -/
noncomputable def Q (ρ x : ℝ) : ℝ := Qw (varpi x) ρ x

/-- `Ξ_+(ρ, x) = k_0 Θ(ρ, x) - R(ρ, x)` (called `Xm` in `continuation.py` l. 141; `(M)` l. 3692). -/
noncomputable def XiMinus (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta ρ x - R ρ x

/-- `Ξ_-(ρ, x) = k_0 Θ(ρ, x) + R(ρ, x)` (called `Xp` in `continuation.py` l. 143; `(M)` l. 3692). -/
noncomputable def XiPlus (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta ρ x + R ρ x

/-- `(Ξ_+)'(ρ, x) = k_0 Θ'(x) - R'(ρ, x)` (called `Xmx` in `continuation.py` l. 157). -/
noncomputable def XiMinus1 (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta1 x - R1 ρ x

/-- `(Ξ_-)'(ρ, x) = k_0 Θ'(x) + R'(ρ, x)` (called `Xpx` in `continuation.py` l. 159). -/
noncomputable def XiPlus1 (ρ x : ℝ) : ℝ := (k0 : ℝ) * Theta1 x + R1 ρ x

/-- Partial `ρ`-derivative `∂_ρ Γ = -p_*' Θ` (`(C)` l. 537; `continuation.py` l. 179). -/
noncomputable def dGammaRho (ρ y : ℝ) : ℝ := -dpstar ρ * Theta ρ y

/-- Partial `ρ`-derivative `∂_ρ l_M = p_*' Θ` (`(C)` l. 538; `continuation.py` l. 181). -/
noncomputable def dlMRho (ρ y : ℝ) : ℝ := dpstar ρ * Theta ρ y

/-- Partial `ρ`-derivative `∂_ρ Q_w = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'`
(`(C)` l. 541–542; `continuation.py` l. 183–185). -/
noncomputable def dQwRho (w ρ x : ℝ) : ℝ :=
  2 * w * R ρ x * dalpha ρ * x + dlam ρ * (Spec.D x - Spec.D ρ) + 2 * (C0 : ℝ) * Theta ρ x * dM ρ

/-- Partial `ρ`-derivative `∂_ρ (P_0 - Φ(M)/π_0)` (`continuation.py` l. 187–188). -/
noncomputable def dPRho (ρ x : ℝ) : ℝ :=
  2 * R ρ x * dalpha ρ * x + dlam ρ * (Spec.D x - Spec.D ρ) - dPhiM ρ / (pi0 : ℝ)

/-- Partial `ρ`-derivative `∂_ρ (k_0 Θ - R) = -k_0 M' + α' x` (`continuation.py` l. 190). -/
noncomputable def dXiMinusRho (ρ x : ℝ) : ℝ := -(k0 : ℝ) * dM ρ + dalpha ρ * x

/-- Partial `ρ`-derivative `∂_ρ (k_0 Θ + R) = -k_0 M' - α' x` (`continuation.py` l. 192). -/
noncomputable def dXiPlusRho (ρ x : ℝ) : ℝ := -(k0 : ℝ) * dM ρ - dalpha ρ * x

/-! ## Cube-level functionals (`(M)` Section 10.2, l. 3291–3297, 3416–3418; Section 10.5, l.
3584–3711) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Dirichlet-type energy `E(u) = ∑_i E[∂_i u ∂_i φ(u)]` (`(M)` Section 10.2, l. 3417).
Since `∂_i u(x) = sgn(x_i) · secD i u x` and `sgn(x_i)^2 = 1`, `∂_i u · ∂_i v = secD i u · secD i
v`. -/
noncomputable def energy (u : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, E (fun x => secD i u x * secD i (fun y => phi (u y)) x)

/-- The number operator `N u (x) = ∑_S |S| û(S) χ_S(x)` (`(M)` (10.2), l. 3292–3296). -/
noncomputable def numOp (u : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * fc u S * chi S x

/-- The `ρ`-derivative of the noise operator: `(∂_ρ T_ρ f)(x) = ∑_S |S| ρ^{|S|-1} f̂(S) χ_S(x)`. -/
noncomputable def dT (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * ρ ^ (S.card - 1) * fc f S * chi S x

/-- `l(g) = max_i ĝ({i})^2` (`(M)` Section 10.5, l. 3584; `0` if `ι` is empty). -/
noncomputable def maxL1 (g : (ι → Bool) → ℝ) : ℝ :=
  Finset.fold max 0 (fun i : ι => fc g {i} ^ 2) Finset.univ

/-- `H_0(g) = Var g - w_1(g)`, the Fourier weight of `g` above degree `1` (`(M)` l. 3586). -/
noncomputable def H0 (g : (ι → Bool) → ℝ) : ℝ := Var g - W1 g

/-- `V_0(ρ, g) = E[(g^2 - M(ρ))^2]` (`(M)` l. 3586). -/
noncomputable def V0 (ρ : ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => (g x ^ 2 - M ρ) ^ 2)

/-- `W(g) = 2 (w_1(g)^2 - ∑_i ĝ({i})^4)` (`(M)` Lemma 10.14, l. 3703). -/
noncomputable def spreadW (g : (ι → Bool) → ℝ) : ℝ :=
  2 * (W1 g ^ 2 - ∑ i : ι, fc g {i} ^ 4)

/-- `c_0(g) = 2√3 + 2|E g| / √(w_1(g))` (`(M)` Lemma 10.14, l. 3710). -/
noncomputable def c0Spread (g : (ι → Bool) → ℝ) : ℝ :=
  2 * Real.sqrt 3 + 2 * |E g| / Real.sqrt (W1 g)

/-- `c(g) = (c_0(g) + √(c_0(g)^2 + 4)) / 2` (`(M)` Lemma 10.14, l. 3710). -/
noncomputable def cSpread (g : (ι → Bool) → ℝ) : ℝ :=
  (c0Spread g + Real.sqrt (c0Spread g ^ 2 + 4)) / 2

end Cube

/-! ## Scalar hypothesis bundle (`(M)` Lemmas 10.9, 10.12, 10.13, Prop. 10.10; `(C)` Lemma
`continuationcert`) -/

/-- The scalar hypotheses at correlation `ρ` established by the certificate (`(C)` Lemma
`continuationcert`, l. 498–501) and consumed by the central-band proof (`(M)` Section 10.5). -/
structure ScalarHyp (ρ : ℝ) : Prop where
  /-- `0 ≤ p_*(ρ)` (`(M)` Lemma 10.9, l. 3518). -/
  pstar_nonneg : 0 ≤ pstar ρ
  /-- `p_*(ρ) < 1` (`(M)` Lemma 10.9, l. 3518). -/
  pstar_lt_one : pstar ρ < 1
  /-- `Φ(M(ρ)) > 0` (`(M)` Lemma 10.9, l. 3518). -/
  PhiM_pos : 0 < PhiM ρ
  /-- `q_{\rm lo}(ρ) = M(ρ) - Φ(M(ρ)) > 0` (`(M)` Prop. 10.10, l. 3758). -/
  qlo_pos : 0 < qlo ρ
  /-- Spread absorption condition `t_1(ρ) + t_2(ρ) < 2` (`(M)` Prop. 10.10, l. 3773). -/
  absorb : t1 ρ + t2 ρ < 2
  /-- Tangent inequality `Γ(ρ, y) ≥ 0` on `[0, 1)` (`(M)` Lemma 10.9, l. 3534–3558). -/
  tangent : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y
  /-- Tail bound `(V1)`: `Φ(M)/π_0 ≤ P_0(ρ, x)` on `[x_*, 1)` (`(M)` Lemma 10.12, l. 3652). -/
  V1 : ∀ x ∈ Set.Ico (xstar : ℝ) 1, PhiM ρ / (pi0 : ℝ) ≤ P0 ρ x
  /-- Positivity `(V2)`: `Q(ρ, x) > 0` on `[0, 1) \ {ρ}` (`(M)` Lemma 10.12, l. 3654). -/
  V2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, x ≠ ρ → 0 < Q ρ x
  /-- Mean bound `|R(ρ, x)| ≤ k_0 |Θ(ρ, x)|` on `[0, 1)` (`(M)` Lemma 10.13, l. 3690). -/
  KA : ∀ x ∈ Set.Ico (0 : ℝ) 1, |R ρ x| ≤ (k0 : ℝ) * |Theta ρ x|

end QStab.Cont
