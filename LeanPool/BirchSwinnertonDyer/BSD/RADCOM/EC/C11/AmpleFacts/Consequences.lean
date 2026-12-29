/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Twist
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Presentation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.AmpleFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.AmpleProvider

/-! # Consequences of `AmpleFacts` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

open Filter

namespace AmpleFacts

variable [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]
variable {a b c : Type} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  {U : Bundle X a} {V : Bundle X b} {W : Bundle X c}

lemma extend_multiple {f} (hf : f ∈ U.hom V) (he : Mat.SplitMono f)
    {g} (hg : g ∈ U.hom W) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ (n • boxL x).sects,
      ∃ h ∈ V.hom (W.twist (n • boxL x)), h * f = s • g :=
  (extend x W hf he).mono fun _ h _ hs => h _ (Bundle.smul_mem hs hg)

lemma lift_multiple {f} (hf : f ∈ U.hom V) (he : Mat.SplitEpi f)
    {g} (hg : g ∈ W.hom V) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ (n • boxL x).sects,
      ∃ h ∈ (W.twist (-(n • boxL x))).hom U, f * h = s • g := by
  refine (lift x W hf he).mono fun n h s hs => h _ ?_
  rw [Bundle.twist_left, neg_neg]
  exact Bundle.smul_mem hs hg

end AmpleFacts

end OAI.NumberTheory.BSD.RADCOM.C11EC
