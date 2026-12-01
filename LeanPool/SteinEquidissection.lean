/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. This port supplies the Lean Pool project entry point. -/

module

public import LeanPool.SteinEquidissection.Main
public import LeanPool.SteinEquidissection.FlowTheorem
public import LeanPool.SteinEquidissection.Examples

/-!
# Stein's equidissection conjecture

Source: arxiv:2611.20240, url:https://github.com/yooeonwoo/stein-equidissection-lean/tree/a0c4d0ef5c0a93eb4d96055cb41225d4ceed7a7f
Authors: Eonwoo Yoo
Status: verified
Main declarations: `SteinEquidissection.stein_equidissection_proved`,
  `SteinEquidissection.flow_cancellation_dvr_proved`,
  `SteinEquidissection.flow_cancellation_numberField_proved`
Tags: discrete-geometry, combinatorics, valuation-theory
MSC: 52C20, 05C21, 12J20
-/
