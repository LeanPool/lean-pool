/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.GammaDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.ScalingDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core

/-!
# Interface for sections

Sections with their rank formulas, functoriality, and scaling of capacity and pressure.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {G : QGroup}

namespace Rotor

/-- Sections, rank formulas, error estimate. -/
structure Sections (R : Rotor W G) : Prop where
  le_Γ_iff {T : Kernel W G} {A : W.C.Ob} {X U : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    U ≤ T.Γ R A X ↔ T.Pass R A X U
  clear_Γ {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    W.Clear (T.obj * A) (T.Γ R A X)
  len_Γ {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    len (T.Γ R A X) = T.ρ * W.cap A X T.width
  len_masked {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (M : Profile G) :
    len (T.masked R A X M) = T.ρ * W.cap A X (T.width - M.mass)
  uniform_masked {A : W.C.Ob} {X : W.G.Cut}
    (hX : R.action.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃T : Kernel W G⦄, T.Input R →
        ∀ (M : Profile G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
          gap (T.masked R A X M) (W.cyl T.obj A (T.ker (M + P)) (R.action.tr A X y)) ≤
            T.ρ * P.mass * ε

/-- Functoriality properties of sections. -/
structure SectionFun (R : Rotor W G) : Prop where
  Γ_mono {T : Kernel W G} {A : W.C.Ob} {X Y : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core A Y) (h : X ≤ Y) :
    T.Γ R A X ≤ T.Γ R A Y
  Γ_inf {T : Kernel W G} {A : W.C.Ob} {X Y : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (hY : R.action.Core A Y) :
    T.Γ R A (X ⊓ Y) = T.Γ R A X ⊓ T.Γ R A Y
  Γ_mul_full {T : Kernel W G} {A B : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (hB : W.Neutral B) :
    T.Γ R (A * B) (X * (W.η.ob B).full) = T.Γ R A X * (W.η.ob B).full
  Γ_clear {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : W.Clear A X) :
    T.Γ R A X = (W.η.ob T.obj).full * X
  Γ_comap {T : Kernel W G} {A B : W.C.Ob} {Y : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hA : W.Neutral A)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) :
    T.Γ R A (f.comap Y) = ((W.η.ob T.obj).id * f).comap (T.Γ R B Y)
  map_Γ_le {T : Kernel W G} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) (h : f.map X ≤ Y) :
    ((W.η.ob T.obj).id * f).map (T.Γ R A X) ≤ T.Γ R B Y
  Γ_amplify {T : Kernel W G} {A B : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hB : W.Neutral B) (hBr : 0 < W.r B) :
    (T.amplify B).Γ R A X = (W.η.ob B).full * T.Γ R A X
  map_kernel_Γ_le {T S : Kernel W G} {A : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : f :ₒ W.η.ob T.obj ⟶ W.η.ob S.obj) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → f.map (T.ker P) ≤ S.ker P) :
    (f * (W.η.ob A).id).map (T.Γ R A X) ≤ S.Γ R A X
  Γ_eq_kernel_comap {T S : Kernel W G} {A : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : f :ₒ W.η.ob T.obj ⟶ W.η.ob S.obj) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → T.ker P = f.comap (S.ker P)) :
    T.Γ R A X = (f * (W.η.ob A).id).comap (S.Γ R A X)

end Rotor

namespace C08

/-- Theorem interface providing capacity scaling, pressure scaling and sections for rotors with
tapes. -/
class SectionTheory : Prop where
  capScaling {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.action.CapScaling
  scaling {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.action.Scaling
  sections {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.Sections
  sectionFun {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.SectionFun

/-- Theorem interface: every lawful rotor with tapes has an optimal action. -/
class OptimizerTheory : Prop where
  optimal {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.action.Optimal

attribute [instance] SectionTheory.capScaling SectionTheory.scaling OptimizerTheory.optimal

end C08

/-! ### Dot notation API -/

variable [W.Core] [W.Scaled]
  {R : Rotor W G} [R.Law] [R.HasTapes]
  {A B : W.C.Ob} {X Y U : W.G.Cut}

end OAI.NumberTheory.BSD.RADCOM
