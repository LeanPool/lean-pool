/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Limits

/-!
# Thermal width deficit and clean-up lemma
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {K E S : Type} [Field K]

open scoped Classical in
lemma lift_shared {I F : Type} [Field F] (e : K →+* F) :
    e ∘ shared I Bool K = shared I Bool F := by ext; simp [shared]

variable {v : Flavor K} {t : ℕ+} {σ₀ : Arch K}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical in
/-- The width on `s` of the quote's price pulled back along `Grove.base`. -/
def Quote.baseWidth (q : Quote (Grove E) v t) (s : Finset E) :=
  (q.price.pull Grove.base).width s

namespace Sky

variable (A : Sky (Grove E) σ₀)

open scoped Classical in
/-- The width on `s` of the frost ice pulled back along `Grove.base`. -/
def morning (s : Finset E) :=
  (A.frost.ice.pull Grove.base).width s

open scoped Classical in
lemma baseWidth_cold (ω) (s : Finset E) :
    ((A.law .cold t).q ω).baseWidth s = A.morning s := by
  rw [Quote.baseWidth, morning, QPrice.width, QPrice.width, QPrice.pull_real,
    QPrice.pull_real, A.cold]

open scoped Classical in
lemma baseWidth_le {s : Finset E} (hs : s.Nonempty) (ω) :
    ((A.law v t).q ω).baseWidth s ≤ A.morning s + (v.tariff t).c := by
  let L := Layout.shared (Subtype.val : s → E) Bool
  let q := (A.law v t).q ω
  have c : (q.price.pull (fun _ : E => 0)).width s = (v.tariff t).c := by
    rw [QPrice.pull_width, Finset.image_const hs, QPrice.flavor_singleton]
  rw [Quote.baseWidth, morning, ← c]
  simp only [QPrice.width, QPrice.pull_real, Layout.map_const]
  rw [← add_div, QPrice.flavor_atom_real]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  simpa only [lift_shared] using (A.law v t).dom ω (L.map Grove.base) (shared s Bool K)

open scoped Classical in
omit [InnerProductSpace ℝ E] in
lemma baseWidth_bounded (s : Finset E) :
    Mean.Bounded (fun q : Quote (Grove E) v t => q.baseWidth s) := by
  simp only [Quote.baseWidth, QPrice.pull_width]
  exact ⟨_, fun q => by
    rw [abs_of_nonneg (q.price.width_nonneg _)]
    exact q.width_le 0 _⟩

open scoped Classical in
/-- The mean over the law at flavor `v` and level `t` of the base widths on `s`. -/
def avgWidth (s : Finset E) (t : ℕ+) (v : Flavor K) :=
  (A.law v t).μ.avg (fun ω => ((A.law v t).q ω).baseWidth s)

open scoped Classical in
lemma avgWidth_le {s : Finset E} (hs : s.Nonempty) :
    A.avgWidth s t v ≤ A.morning s + (v.tariff t).c :=
  Mean.le_const _ ((baseWidth_bounded s).comp _) (A.baseWidth_le hs)

variable [NumberField K] [FiniteDimensional ℝ E]

open scoped Classical in
lemma clean (sy : A.Symmetric)
    (wd : ∀ {s : Finset E}, s.Nonempty → A.morning s = OAI.NumberTheory.HeckeWeil.T.width s)
    (bal : ∀ {s : Finset E}, s.Nonempty → ∀ (t : ℕ+) (u : Finset (Flavor K)), Team u →
      0 ≤ ∑ v ∈ u, (A.avgWidth s t v - (OAI.NumberTheory.HeckeWeil.T.width s + (v.tariff t).c))) :
    ∃ B : Sky (Grove E) σ₀, B.Symmetric ∧ B.Tight := by
  obtain ⟨B,h⟩ := limit (pure ()) (fun _ => A)
  refine ⟨B, ?_, ?_⟩
  · intro v t ω X _ L T f hf
    obtain ⟨p,c⟩ := h v t ω
    exact tendsto_nhds_unique_of_eventuallyEq (c ..) (c ..)
      (.of_forall fun x => sy v t x.2 L T f hf)
  intro v t ω s hs
  obtain ⟨p,c⟩ := h v t ω
  have eq : A.avgWidth s t v = A.morning s + (v.tariff t).c := by
    by_cases hv : v = .cold
    · subst v
      rw [avgWidth]
      simp_rw [A.baseWidth_cold, Mean.const]
      rw [(Flavor.cold (K := K)).c, ite_eq_left rfl, add_zero]
    let u := insert v (Finset.univ.image Flavor.arch)
    have b := bal hs t u ⟨by simp [u], by simp [u, Ne.symm hv]⟩
    rw [← wd hs] at b
    have nn (w : Flavor K) (_ : w ∈ u) :
        A.avgWidth s t w - (A.morning s + (w.tariff t).c) ≤ 0 := sub_nonpos.mpr (A.avgWidth_le hs)
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos nn).mp
      ((Finset.sum_nonpos nn).antisymm b) v (Finset.mem_insert_self ..))
  rw [← v.c, ← wd hs]
  refine (sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.sub (QPrice.Converges.width (c.pull Grove.base) s)) ?_)).symm
  refine p.tendsto_zero (.of_forall fun _ =>
      (Mean.Bounded.const _).sub ((baseWidth_bounded s).comp (A.law v t).q))
    (.of_forall fun _ ω => sub_nonneg.mpr (A.baseWidth_le hs ω)) ?_
  refine tendsto_const_nhds.congr (fun _ => ?_)
  rw [Mean.sub, Mean.const]
  exact (sub_eq_zero.mpr eq.symm).symm

end Sky
end OAI.NumberTheory.BSD.RADCOM.TPM
