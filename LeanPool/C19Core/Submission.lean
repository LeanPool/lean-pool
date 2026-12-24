/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Core.Dynamics
public import LeanPool.C19Core.Incident
public import LeanPool.C19Core.C19Fourier
public import LeanPool.C19Core.V37Substrate
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_substrate_action :
    ∀ {Site : Type}, LeanDirac.SubstrateActionCertificate Site :=
  _root_.LeanDirac.substrate_action

public theorem problem_substrate_action_variation :
    ∀ {Site : Type}, LeanDirac.SubstrateActionVariationCertificate Site :=
  _root_.LeanDirac.substrate_action_variation
