/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/

module

public import LeanPool.BBLWealth.Dynamics
public import LeanPool.BBLWealth.Ergodic
public import LeanPool.BBLWealth.Explosive
public import LeanPool.BBLWealth.FiniteChain
public import LeanPool.BBLWealth.GrowthRate
public import LeanPool.BBLWealth.LifeCycle
public import LeanPool.BBLWealth.Markov
public import LeanPool.BBLWealth.Relative
public import LeanPool.BBLWealth.Spectral
public import LeanPool.BBLWealth.SpectralRadius
public import LeanPool.BBLWealth.Stationary

/-!
# Nonstationarity and growth in the Benhabib–Bisin–Luo wealth model

Source: arxiv:2612.29086
Authors: Alexis Akira Toda
Status: verified
Main declarations: `BBL.Economy.Assumptions.theorem_1`, `BBL.Economy.Assumptions.theorem_2`
Tags: wealth-distribution, finite-markov-chains, ergodic-theory, perron-frobenius
MSC: 91B70, 60J10, 15B51
-/
