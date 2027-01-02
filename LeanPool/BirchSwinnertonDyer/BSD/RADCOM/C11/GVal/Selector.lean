/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Selector.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Grade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Score.Power

/-!
# T pieces selector

T (clamped, trivial a.e.) is finite-valued. This gives a selector on the letter.
Similarly the tuple of the Ts on each word.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace C11

/-- The block diagonal integer matrix of a tuple of selected matrices. -/
def wordBin {S : Finset TBin} {I : Type} [DecidableEq I]
    (x : I → S) : Matrix (I × Fin 2) (I × Fin 2) ℤ :=
  blocks fun i => (x i).val

variable (S : Finset TBin) [Nonempty S]

open Classical in
/-- The element of `S` equal to `t` if `t ∈ S`, and an arbitrary element otherwise. -/
def TBin.clamp (t : TBin) : S :=
  if h : t ∈ S then ⟨t, h⟩ else Classical.ofNonempty

theorem TBin.clamp_val {t : TBin} (h : t ∈ S) : (TBin.clamp S t).val = t := by
  simp [TBin.clamp, h]

namespace GVal

/-- The integer component of a grade value clamped into `S`. -/
def bin (x : GVal) : S :=
  x.t.clamp S

/-- The componentwise clamped integer matrices of a tuple of grade values. -/
def bins {I : Type} (x : I → GVal) : I → S :=
  fun i => (x i).bin S

@[fun_prop]
theorem bin_continuous : Continuous (bin S) := by
  have : Continuous (TBin.clamp S) := continuous_of_discreteTopology
  exact this.comp continuous_snd

@[fun_prop]
theorem bins_continuous {I : Type} : Continuous (bins (I := I) S) :=
  continuous_pi fun i => (bin_continuous S).comp (continuous_apply i)

@[fun_prop]
theorem bin_measurable : Measurable (bin S) :=
  (bin_continuous S).measurable

@[fun_prop]
theorem bins_measurable {I : Type} : Measurable (bins (I := I) S) :=
  Measurable.of_eval fun i => (bin_measurable S).comp (measurable_pi_apply i)

theorem bin_val {x : GVal} (h : x.t ∈ S) : (x.bin S).val = x.t :=
  TBin.clamp_val _ h

end GVal
end C11

namespace Label
open C11

/-- The selector obtained from a label by pulling events back along a measurable map to a discrete
space. -/
def selOf {R : Type*} [Ring R] [MetricSpace R] {α Λ : Type*}
    [MeasurableSpace α] [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]
    (L : Label R α) (f : α → Λ) (hf : Measurable f) : Selector R Λ where
  event p := L.event (f ⁻¹' p)
  event_univ := L.event_univ
  event_compl _ := L.event_compl (hf .of_discrete)
  event_inter _ _ := L.event_inter (hf .of_discrete) (hf .of_discrete)

variable {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob} (L : Label W.End GVal)
variable (S : Finset TBin) [Nonempty S]

/-- The selector on the letter by the clamped integer component of the grade label. -/
def gradeSel : Selector W.End S :=
  L.selOf _ (GVal.bin_measurable S)

theorem gradeSel_apply (E) :
    L.gradeSel S E = L.event (GVal.bin S ⁻¹' E) := rfl

variable [C.Tensor] (I : Type) [Fintype I]

/-- The selector on each word by the tuple of clamped integer components. -/
def wordSel : Selector (W.word I).End (I → S) :=
  (L.power I).selOf _ (GVal.bins_measurable S)

theorem wordSel_apply (E) :
    L.wordSel S I E = (L.power I).event (GVal.bins S ⁻¹' E) := rfl

end Label
end OAI.NumberTheory.BSD.RADCOM
