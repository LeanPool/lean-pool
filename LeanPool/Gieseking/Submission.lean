/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Gieseking.Clausen
public import LeanPool.Gieseking.Dilogarithm
public import LeanPool.Gieseking.LogSineIntegral
public import LeanPool.Gieseking.TorusMahlerMeasure
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Real
open scoped Interval

public theorem problem_G_e_Clausen :
    BibliotecaDoG.Cl2 (π / 3) = SerieDoTres.G :=
  _root_.BibliotecaDoG.G_e_Clausen

public theorem problem_F_derivada_log :
    ∀ (z : ℂ), z ∈ LiDoisFora.D → z ≠ 0 →
      HasDerivAt LiDoisFora.F (-Complex.log (1 - z) / z) z :=
  _root_.LiDoisFora.F_derivada_log

public theorem problem_Clausen_integral :
    ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 2 * π →
      BibliotecaDoG.Cl2 θ = ∫ t in (0 : ℝ)..θ, -Real.log (2 * Real.sin (t / 2)) :=
  _root_.IntegralDaCorda.Clausen_integral

public theorem problem_smyth_no_toro :
    MahlerNoToro.mahlerToro (fun x y ↦ 1 + x + y) = SerieDoTres.G / π :=
  _root_.MahlerNoToro.smyth_no_toro
