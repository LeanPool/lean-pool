/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Plus
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Sub
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Algebra
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Basic.Consequences

/-! # Consequences of `UPTheory` -/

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

variable [Small.{1} ι]

theorem arr_zero (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).zero (Y i)) = (ob U X).zero (ob U Y) := by
  refine zero_aux (arr_on (.of_forall fun _ => ⟨rfl, rfl⟩)) ?_
  rw [← arr_add (hx.zero hy) (hx.zero hy)]
  exact arr_congr (.of_forall fun _ => Arr.add_zero_arr ..)

theorem arr_neg (hf : FitsArr U f) :
    arr U (fun i => -f i) = -arr U f := by
  refine neg_aux (arr_par (.of_forall fun _ => ⟨rfl, rfl⟩)) ?_
  rw [← arr_add hf hf.neg, src_arr, tgt_arr, ← arr_zero hf.src hf.tgt]
  exact arr_congr (.of_forall fun _ => Arr.add_neg_arr _)

theorem arr_sub (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i - g i) = arr U f - arr U g :=
  (arr_add hf hg.neg).trans (by rw [arr_neg hg]; rfl)

theorem arr_inl (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).inl (Y i)) = (ob U X).inl (ob U Y) := by
  apply Arr.tgt_plus_ext _ rfl
  · rw [Ob.fst_inl, ← arr_fst hx hy, ← arr_comp (hx.fst hy) (hx.inl hy), ← arr_id hx]
    exact arr_congr (.of_forall fun _ => Ob.fst_inl ..)
  · rw [Ob.snd_inl, ← arr_snd hx hy, ← arr_comp (hx.snd hy) (hx.inl hy), ← arr_zero hx hy]
    exact arr_congr (.of_forall fun _ => Ob.snd_inl ..)
  · rw [tgt_arr]
    exact ob_plus hx hy

theorem arr_inr (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).inr (Y i)) = (ob U X).inr (ob U Y) := by
  apply Arr.tgt_plus_ext _ rfl
  · rw [Ob.fst_inr, ← arr_fst hx hy, ← arr_comp (hx.fst hy) (hx.inr hy), ← arr_zero hy hx]
    exact arr_congr (.of_forall fun _ => Ob.fst_inr ..)
  · rw [Ob.snd_inr, ← arr_snd hx hy, ← arr_comp (hx.snd hy) (hx.inr hy), ← arr_id hy]
    exact arr_congr (.of_forall fun _ => Ob.snd_inr ..)
  · rw [tgt_arr]
    exact ob_plus hx hy

theorem arr_pair (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (f i).pair (g i)) = (arr U f).pair (arr U g) := by
  unfold Arr.pair
  have hl := hf.tgt.inl hg.tgt
  have hr := hf.tgt.inr hg.tgt
  rw [arr_add (hl.comp hf) (hr.comp hg), arr_comp hl hf, arr_comp hr hg,
    arr_inl hf.tgt hg.tgt, arr_inr hf.tgt hg.tgt, tgt_arr, tgt_arr]

theorem arr_copair (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (f i).copair (g i)) = (arr U f).copair (arr U g) := by
  unfold Arr.copair
  have hl := hf.src.fst hg.src
  have hr := hf.src.snd hg.src
  rw [arr_add (hf.comp hl) (hg.comp hr), arr_comp hf hl, arr_comp hg hr,
    arr_fst hf.src hg.src, arr_snd hf.src hg.src, src_arr, src_arr]

theorem arr_plus (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i ⊞ g i) = arr U f ⊞ arr U g := by
  simp only [Arr.plus_eq_pair]
  have hl := hf.src.fst hg.src
  have hr := hf.src.snd hg.src
  rw [arr_pair (hf.comp hl) (hg.comp hr), arr_comp hf hl, arr_comp hg hr,
    arr_fst hf.src hg.src, arr_snd hf.src hg.src, src_arr, src_arr]

theorem cut_graph (hf : FitsArr U f) :
    cut U (fun i => (f i).graph) = (arr U f).graph := by
  unfold Arr.graph
  rw [cut_im (hf.src.id.pair hf), arr_pair hf.src.id hf, arr_id hf.src, src_arr]

theorem cut_box (hx : Fits U X) (hy : Fits U Y) (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U (fun i => (X i).box (Y i) (A i) (B i)) =
    (ob U X).box (ob U Y) (cut U A) (cut U B) := by
  unfold Ob.box
  have hl := hx.inl hy
  have hr := hx.inr hy
  rw [cut_sup (hl.map (A := A)) (hr.map (A := B)), cut_map hl ha, cut_map hr hb,
    arr_inl hx hy, arr_inr hx hy]

section Reg
variable [∀ i, (C i).Reg]

theorem im_arr_incl (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (arr U (fun i => (X i).incl (A i))).im = cut U A := by
  rw [← cut_im hx.incl]
  exact cut_congr (h.mono fun _ => Ob.im_incl)

theorem exists_incl (x : (UP U C).Ob) (a) (ha : a ≤ x.full) :
    ∃ f : (UP U C).Arr, f.tgt = x ∧ f.Mono ∧ f.im = a := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨A, h, rfl⟩ := cut_lift_on hx ha
  exact ⟨_, arr_tgt (.of_forall fun _ => Ob.tgt_incl ..),
    arr_mono hx.incl (.of_forall fun _ => Ob.mono_incl ..),
    im_arr_incl hx (.of_forall h)⟩

instance : (UP U C).Reg where
  incl x a h := (exists_incl x a h).choose
  incl_tgt x a h := (exists_incl x a h).choose_spec.1
  incl_mono x a h := (exists_incl x a h).choose_spec.2.1
  incl_im x a h := (exists_incl x a h).choose_spec.2.2

end Reg

section Coker
variable [∀ i, (C i).Coker]

theorem ker_arr_proj (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (arr U (fun i => (X i).proj (A i))).ker = cut U A := by
  rw [← cut_ker hx.proj]
  exact cut_congr (h.mono fun _ => Ob.ker_proj)

theorem exists_proj (x : (UP U C).Ob) (a) (ha : a ≤ x.full) :
    ∃ f : (UP U C).Arr, f.src = x ∧ f.Epi ∧ f.ker = a := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨A, h, rfl⟩ := cut_lift_on hx ha
  exact ⟨_, arr_src (.of_forall fun _ => Ob.src_proj ..),
    arr_epi hx.proj (.of_forall fun _ => Ob.epi_proj ..),
    ker_arr_proj hx (.of_forall h)⟩

instance : (UP U C).Coker where
  proj x a h := (exists_proj x a h).choose
  proj_src x a h := (exists_proj x a h).choose_spec.1
  proj_epi x a h := (exists_proj x a h).choose_spec.2.1
  proj_ker x a h := (exists_proj x a h).choose_spec.2.2

end Coker

instance [∀ i, (C i).Ab] : (UP U C).Ab where
  toReg := inferInstance
  toCoker := inferInstance

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
