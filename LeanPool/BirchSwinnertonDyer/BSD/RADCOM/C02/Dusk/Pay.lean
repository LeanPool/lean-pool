/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Folio
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowProviders
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowAPI.Consequences

/-! # Profile length measurability and increment API -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open Witt

variable {p : Nat.Primes} {D D' : Type} [AddCommGroup D] [AddCommGroup D']

section
lemma ker_pos (r : Row p D) (a : ℝ) : r.ker a⁺ = r.ker a := by
  rcases le_total 0 a with h|h
  · rw [posPart_eq_self.mpr h]
  · rw [posPart_eq_zero.mpr h,RowAPI.ker_of_nonpos _ h,RowAPI.ker_of_nonpos _ le_rfl]

lemma len_pos (l : Rows p D) (r : Row p D) (a : ℝ) :
    Rows.len ((r,a⁺) :: l) = Rows.len ((r,a) :: l) := by
  simp only [Rows.len,Rows.ker_cons,ker_pos]

lemma len_switch (l k : Rows p D) (r : Row p D) (a : ℝ) :
    Rows.len ((r,a) :: (l ++ k)) = Rows.len (l ++ (r,a) :: k) := by
  simp only [Rows.len,Rows.ker_append,Rows.ker_cons]
  rw [inf_left_comm]

lemma len_zero (l : Rows p D) (r : Row p D) :
    Rows.len ((r,0) :: l) = l.len := by
  simp only [Rows.len,Rows.ker_cons,RowAPI.ker_of_nonpos _ le_rfl,top_inf_eq]

namespace Folio

variable {E : Type} [m : MeasurableSpace E] {l : Folio p D E}

lemma len_measurable (h : ∀ r ∈ l, Measurable fun u => (r.2 u)⁺) :
    Measurable (fun u => (l.eval u).len) := by
  suffices ∀ k, Measurable (fun u => Rows.len (l.eval u ++ k)) from by simpa using this []
  induction l with
  | nil =>
    intro k
    simp only [eval_nil,List.nil_append]
    exact measurable_const
  | cons r l ih =>
    intro k
    obtain ⟨hr,hl⟩ := List.forall_mem_cons.mp h
    let F (a : ℝ) (u : E) := Rows.len ((r.1,a) :: (eval l u ++ k))
    have m : Measurable (Function.uncurry F) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro u
        refine LipschitzWith.continuous (K:=r.1.k) (.of_dist_le_mul fun a b => ?_)
        simp only [Real.dist_eq, NNReal.coe_natCast]
        exact RowAPI.len_cons ..
      · intro a
        simp_rw [F, len_switch]
        exact ih hl _
    simpa only [Function.comp_def, Function.uncurry, F, len_pos,id_eq,eval_cons,List.cons_append]
      using m.comp (hr.prodMk measurable_id)

lemma len_aemeasurable {μ : Measure E} (h : ∀ r ∈ l, AEMeasurable (fun u => (r.2 u)⁺) μ) :
    AEMeasurable (fun u => (l.eval u).len) μ := by
  exact NullMeasurable.aemeasurable (len_measurable (E:=NullMeasurableSpace E μ)
    (fun r hr => (h r hr).nullMeasurable))

lemma len_integrable {μ : Measure E} (h : ∀ r ∈ l, Integrable (fun u => (r.2 u)⁺) μ) :
    Integrable (fun u => (l.eval u).len) μ := by
  induction l with
  | nil => simp [RowAPI.len_nil]
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.forall_mem_cons.mp h
    refine ((ih hl).add (hr.const_mul (r.1.k:ℝ))).mono'
      (len_aemeasurable (fun r hr => (h r hr).aemeasurable)).aestronglyMeasurable
      (.of_forall fun u => ?_)
    simp only [eval_cons, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (RowAPI.len_nonneg _)]
    rw [add_comm, ← sub_le_iff_le_add]
    have b := RowAPI.len_cons (eval l u) r.1 (r.2 u)⁺ 0
    rw [len_pos,len_zero,sub_zero,abs_of_nonneg (posPart_nonneg _)] at b
    exact (le_abs_self _).trans b

lemma OK.len_integrable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : l.OK) :
    Integrable (fun u => (l.eval u).len) (Λ _) :=
  Folio.len_integrable h

lemma On.len_ae {Ω : Set E} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : l.On Ω) :
    ∀ᵐ u ∂Λ E, u ∉ Ω → (l.eval u).len = 0 := by
  filter_upwards [(eventually_all_finite (List.finite_toSet l)).mpr h] with u hu e
  apply Rows.len_of_nonpos
  intro _ hr
  obtain ⟨r,H,rfl⟩ := List.mem_map.mp hr
  exact hu r H e

end Folio
end

/-- Interface for the cash bound on adding a second folio request, given by the increment in profile
length. -/
class PayAPI : Prop where
  pay {S : Scene} (F : Frame S) {p : Nat.Primes}
      {D : Type} [AddCommGroup D] {α : Type} [Finite α] [Nonempty α]
      (x : F.M) (f : α → D)
      {l k : Folio p D F.M} (hl : l.OK) (hk : k.OK) :
    ask F x f l + ask F x f k ≤ ask F x f l +
      cash (∫ u, Rows.len (l.eval u ++ k.eval u) - (l.eval u).len ∂Λ _)

/-- Interface bounding the stamp of an integer residue modulo `p^k` by a digit ledger along the
arrow. -/
class ResidueAPI : Prop where
  residue {S : Scene} (F : Frame S) {p : Nat.Primes}
      {α : Type} [Finite α] [Nonempty α]
      {Ω} (sh : Shell p Ω)
      (x y : F.M) (f : α → ℤ) (k : ℕ) :
    stamp S p (F.site y) (fun a => (f a : ZMod (p.val ^ k))) ≤
      digit F x (fun a => (f a : Ainf p)) k (arrow Ω (y-x))

export ResidueAPI (residue)

end OAI.NumberTheory.BSD.RADCOM.Dusk
