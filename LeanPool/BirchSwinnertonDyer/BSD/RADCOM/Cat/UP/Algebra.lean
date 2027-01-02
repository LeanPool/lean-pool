/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Plus
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Sub

/-!
# Additive structure, subobjects and quotients in a rank ultraproduct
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

theorem Fits.of_mono (ht : Fits U (fun i => (f i).tgt))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    Fits U (fun i => (f i).src) :=
  ht.of_le (h.mono fun _ => Arr.Mono.rk_le)

theorem Fits.of_epi (hs : Fits U (fun i => (f i).src))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    Fits U (fun i => (f i).tgt) :=
  hs.of_le (h.mono fun _ => Arr.Epi.rk_le)

theorem Fits.plus (hx : Fits U X) (hy : Fits U Y) :
    Fits U (fun i => X i ⊞ Y i) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x+y, (hx.and hy).mono fun i h => ?_⟩
  rw [Ob.rk_plus]
  exact add_le_add h.1 h.2

theorem Fits.fst (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).fst (Y i)) :=
  ⟨hx.plus hy, hx⟩

theorem Fits.snd (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).snd (Y i)) :=
  ⟨hx.plus hy, hy⟩

theorem Fits.inl (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inl (Y i)) :=
  ⟨hx, hx.plus hy⟩

theorem Fits.inr (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inr (Y i)) :=
  ⟨hy, hx.plus hy⟩

theorem FitsArr.plus (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => f i ⊞ g i) :=
  ⟨hf.src.plus hg.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.pair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).pair (g i)) :=
  ⟨hf.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.copair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).copair (g i)) :=
  ⟨hf.src.plus hg.src, hf.tgt⟩

theorem FitsArr.graph (hf : FitsArr U f) :
    FitsCut U (fun i => (f i).graph) :=
  (hf.src.id.pair hf).im

theorem Fits.box (hx : Fits U X) (hy : Fits U Y) :
    FitsCut U (fun i => (X i).box (Y i) (A i) (B i)) :=
  ((hx.inl hy).map (A := A)).sup ((hx.inr hy).map (A := B))

theorem FitsArr.inv (hf : FitsArr U f) :
    FitsArr U (fun i => (f i).inv) :=
  .of_on hf.tgt hf.src (.of_forall fun _ => ⟨Arr.src_inv _, Arr.tgt_inv _⟩)

theorem Fits.incl [∀ i, (C i).Reg] (hx : Fits U X) :
    FitsArr U (fun i => (X i).incl (A i)) := by
  have ht : Fits U (fun i => ((X i).incl (A i)).tgt) := by simpa only [Ob.tgt_incl]
  exact ⟨ht.of_mono (.of_forall fun _ => Ob.mono_incl ..), ht⟩

theorem Fits.sub [∀ i, (C i).Reg] (hx : Fits U X) :
    Fits U (fun i => (X i).sub (A i)) :=
  (hx.incl (A := A)).src

theorem Fits.proj [∀ i, (C i).Coker] (hx : Fits U X) :
    FitsArr U (fun i => (X i).proj (A i)) := by
  have hs : Fits U (fun i => ((X i).proj (A i)).src) := by simpa only [Ob.src_proj]
  exact ⟨hs, hs.of_epi (.of_forall fun _ => Ob.epi_proj ..)⟩

theorem Fits.quot [∀ i, (C i).Coker] (hx : Fits U X) :
    Fits U (fun i => (X i).quot (A i)) :=
  (hx.proj (A := A)).tgt

variable [Small.{1} ι]

theorem zero_aux {D : Sheet} {x y : D.Ob} {g : D.Arr}
    (hg : g :ₒ x ⟶ y) (h : g + g = g) : g = x.zero y := by
  apply Arr.ext hg.src hg.tgt
  intro v
  have e := Arr.congr_apply h v
  rw [Arr.add_apply (.refl _)] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem neg_aux {D : Sheet} {a b : D.Arr}
    (hp : a.Par b) (h : a + b = a.src.zero a.tgt) :
    b = -a := by
  refine Arr.ext hp.src.symm hp.tgt.symm ?_
  intro v
  have e := Arr.congr_apply h v
  rw [Arr.add_apply hp] at e
  exact add_left_cancel (e.trans (add_neg_cancel _).symm)

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
