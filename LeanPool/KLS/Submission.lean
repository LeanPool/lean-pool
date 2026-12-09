/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KLS.FunctionalInequalities.KLS.Target
public import LeanPool.KLS.KLSOpenAI.Target
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_kls :
    FunctionalInequalities.KLS.Conjecture :=
  _root_.FunctionalInequalities.KLS.kls

public theorem problem_kls_2 :
    OAI.LeanBlast.KLS.KLSStatement :=
  _root_.KLSOpenAI.kls

public theorem problem_kls_locallyLipschitz :
    KLSOpenAI.LocallyLipschitzStatement :=
  _root_.KLSOpenAI.kls_locallyLipschitz
