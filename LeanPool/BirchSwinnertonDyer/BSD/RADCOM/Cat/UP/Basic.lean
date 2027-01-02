/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Image

/-!
# Basic API for the rank ultraproduct
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

section Fits

theorem Fits.of_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

theorem Fits.congr (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : Fits U Y :=
  hx.of_le (h.mono fun _ he => le_of_eq (congrArg _ he.symm))

theorem Fits.of_tendsto {r : ℝ} (h : Tendsto (fun i => (X i).rk) U (𝓝 r)) :
    Fits U X := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨b, h.eventually (ge_mem_nhds hb)⟩

theorem FitsArr.of_on (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), f i :ₒ X i ⟶ Y i) :
    FitsArr U f :=
  ⟨hx.congr (h.mono fun _ hf => hf.src.symm), hy.congr (h.mono fun _ hf => hf.tgt.symm)⟩

theorem FitsArr.of_par (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    FitsArr U g := .of_on hf.src hf.tgt h

theorem FitsArr.congr (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    FitsArr U g := hf.of_par (h.mono fun _ he => he ▸ .refl _)

theorem FitsCut.congr (ha : FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

theorem fits_zero : Fits U (C := C) (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by rw [Ob.rk, Ob.full_zero, Cut.len_bot]⟩

theorem Fits.id (hx : Fits U X) : FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩

theorem Fits.zero (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩

theorem Fits.full (hx : Fits U X) : FitsCut U (fun i => (X i).full) :=
  .full hx

theorem Fits.cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    FitsCut U A := hx.full.mono h

theorem FitsArr.comp (hg : FitsArr U g) (hf : FitsArr U f) :
    FitsArr U (fun i => g i ⊚ f i) := ⟨hf.src, hg.tgt⟩

theorem FitsArr.neg (hf : FitsArr U f) : FitsArr U (fun i => -f i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.add (hf : FitsArr U f) : FitsArr U (fun i => f i + g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.sub (hf : FitsArr U f) : FitsArr U (fun i => f i - g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsCut.bot : FitsCut U (C := C) (fun _ => ⊥) :=
  fits_zero.cut (.of_forall fun _ => bot_le)

theorem FitsCut.inf_left (hb : FitsCut U B) : FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (.of_forall fun _ => inf_le_right)

theorem FitsCut.inf_right (ha : FitsCut U A) : FitsCut U (fun i => A i ⊓ B i) :=
  ha.mono (.of_forall fun _ => inf_le_left)

theorem FitsArr.map (hf : FitsArr U f) : FitsCut U (fun i => (f i).map (A i)) :=
  hf.tgt.cut (.of_forall fun _ => Arr.map_le_full ..)

theorem FitsArr.comap (hf : FitsArr U f) : FitsCut U (fun i => (f i).comap (A i)) :=
  hf.src.cut (.of_forall fun _ => Arr.comap_le_full ..)

theorem FitsArr.ker (hf : FitsArr U f) : FitsCut U (fun i => (f i).ker) :=
  hf.comap (A := fun _ => ⊥)

theorem FitsArr.im (hf : FitsArr U f) : FitsCut U (fun i => (f i).im) :=
  hf.map (A := fun i => (f i).src.full)

end Fits

variable [Small.{1} ι]

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
