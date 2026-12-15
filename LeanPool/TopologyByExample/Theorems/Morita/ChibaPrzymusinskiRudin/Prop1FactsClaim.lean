/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Prop1FactsFour

/-!
# Chiba–Przymusiński–Rudin, Proposition 1: the countability Claim

We finish the first part of the proof of Proposition 1 of K. Chiba, T. C. Przymusiński and
M. E. Rudin, *Normality of product spaces and Morita's conjectures*, Topology Appl. 22 (1986),
19–32, in the setting of
`TopologyByExample.OpenProblems.Solutions.Morita.ChibaPrzymusinskiRudin.Prop1Facts`.

Say that `Y` has property `(★)` when for every increasing `ω₁`-sequence `(A_α)` of subsets of `Y`
the closure of the union is contained in the union of the closures.

**Claim.** If `Y` has `(★)`, then for every `y` the set `Σ_y` of minimal `σ` with `y ∈ V_σ` is
countable. This holds for any set `V ⊆ Y × H`.

The proof follows the paper's. If `Σ_y` is uncountable, the Δ-system lemma and a counting
argument give an injective `ω₁`-sequence `σ_α` in `Σ_y` whose domains pairwise meet in a fixed
finite root `R` and whose values on `R` agree, and a member `σ*` of the same family whose domain
is strictly larger than `R`. The sets `A_α` of points `x` with some `γ ∈ Γ_x` agreeing with `σ*`
on `R` whose domain meets the union `E` of the domains only inside `E_α = ⋃_(β<α) dom σ_β`
increase, `y` is in the closure of their union but in the closure of none, contradicting `(★)`.
The handling of the domains in the Δ-system step is our detail; nothing here is claimed to be new.

We then package Facts (3) and (4) and the Claim in `exists_prop1Facts`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample.Morita.Prop1Facts

open BingCPR

/-- Property `(★)`: for every increasing `ω₁`-sequence of subsets, the closure of the union is
contained in the union of the closures. -/
def Star (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ A : Omega1 → Set Y, Monotone A → closure (⋃ α, A α) ⊆ ⋃ α, closure (A α)

/-- `Omega1` is uncountable. -/
theorem not_countable_omega1 : ¬ Countable Omega1 := by
  rw [← mk_le_aleph0_iff, mk_omega1, not_le]
  exact aleph0_lt_aleph_one

/-- Every countable subset of `Omega1` is bounded above strictly. -/
theorem exists_gt_of_countable {s : Set Omega1} (hs : s.Countable) : ∃ α, ∀ β ∈ s, β < α := by
  have hc : (⋃ β ∈ s, Iic β).Countable := hs.biUnion fun β _ ↦ by
    rw [← insert_Iio]
    exact (countable_Iio_omega1 β).insert β
  obtain ⟨α, hα⟩ : ∃ α, α ∉ ⋃ β ∈ s, Iic β := by
    by_contra h
    push Not at h
    exact not_countable_omega1 (countable_univ_iff.1 (hc.mono fun α _ ↦ h α))
  exact ⟨α, fun β hβ ↦ not_le.1 fun h ↦ hα (mem_biUnion hβ h)⟩

/-- An uncountable set has cardinality at least `ℵ₁`. -/
theorem aleph_one_le_mk_of_not_countable {α : Type} {s : Set α} (hs : ¬ s.Countable) :
    ℵ₁ ≤ #s := by
  rw [← not_lt, lt_aleph_one_iff, le_aleph0_iff_set_countable]
  exact hs

variable {Y P : Type} [TopologicalSpace Y]

/-- **The Claim** of CPR Proposition 1: under `(★)` every `Σ_y` is countable. -/
theorem countable_minAt (V : Set (Y × BingCPR P)) (hstar : Star Y) (y : Y) :
    {σ | MinAt V y σ}.Countable := by
  classical
  by_contra hS
  -- Step 0: a Δ-system with constant values on its root.
  obtain ⟨T, hTS, hTκ, R, hRT, hTdisj⟩ := Morita.exists_deltaSystem isRegular_aleph_one
    aleph0_lt_aleph_one (aleph_one_le_mk_of_not_countable hS) (fun σ : Sig P ↦ σ.domFinset)
  have hTunc : ¬ T.Countable := by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff, not_lt]
    exact hTκ
  obtain ⟨g, hg⟩ : ∃ g : R → Option Bool, ¬ {σ ∈ T | ∀ A : R, σ.toFun A = g A}.Countable := by
    by_contra h
    push Not at h
    refine hTunc ((countable_iUnion h).mono fun σ hσ ↦ ?_)
    exact mem_iUnion.2 ⟨fun A ↦ σ.toFun A, hσ, fun _ ↦ rfl⟩
  set T₂ := {σ ∈ T | ∀ A : R, σ.toFun A = g A} with hT₂
  obtain ⟨σs, hσsT₂, hσsR⟩ : ∃ σ ∈ T₂, σ.domFinset ≠ R := by
    by_contra h
    push Not at h
    exact hg ((finite_domFinset_eq R).countable.mono fun σ hσ ↦ h σ hσ)
  obtain ⟨e⟩ : Nonempty (Omega1 ↪ T₂) := by
    rw [← Cardinal.le_def, mk_omega1]
    exact aleph_one_le_mk_of_not_countable hg
  let σ (α : Omega1) : Sig P := (e α).val
  have hσT₂ (α : Omega1) : σ α ∈ T₂ := (e α).property
  have hmin (α : Omega1) : MinAt V y (σ α) := hTS (hσT₂ α).1
  have hdelta : ∀ α β, α ≠ β → ∀ A, A ∈ (σ α).domFinset → A ∈ (σ β).domFinset → A ∈ R := by
    intro α β hαβ A hα hβ
    by_contra hAR
    have hne : σ α ≠ σ β := fun h ↦ hαβ (e.injective (Subtype.ext h))
    exact Finset.disjoint_left.1 (hTdisj (hσT₂ α).1 (hσT₂ β).1 hne)
      (Finset.mem_sdiff.2 ⟨hα, hAR⟩) (Finset.mem_sdiff.2 ⟨hβ, hAR⟩)
  have hR : ∀ α, ∀ A ∈ R, (σ α).toFun A = σs.toFun A := fun α A hA ↦
    ((hσT₂ α).2 ⟨A, hA⟩).trans (hσsT₂.2 ⟨A, hA⟩).symm
  have hRs : R ⊆ σs.domFinset := hRT σs hσsT₂.1
  have hmins : MinAt V y σs := hTS hσsT₂.1
  -- Step 1: the increasing sequence.
  let E (α : Omega1) : Set (Set P) := {A | ∃ β < α, A ∈ (σ β).domFinset}
  let Eall : Set (Set P) := {A | ∃ β, A ∈ (σ β).domFinset}
  let Ys (α : Omega1) : Set Y := {x | ∃ γ ∈ gammaSet V x,
    (∀ A ∈ R, ∀ b, γ.toFun A = some b → σs.toFun A = some b) ∧
      ∀ A ∈ γ.domFinset, A ∈ Eall → A ∈ E α}
  have hmono : Monotone Ys := by
    intro α α' hαα' x ⟨γ, hγ, hγR, hγE⟩
    refine ⟨γ, hγ, hγR, fun A hA hAE ↦ ?_⟩
    obtain ⟨β, hβ, hAβ⟩ := hγE A hA hAE
    exact ⟨β, hβ.trans_le hαα', hAβ⟩
  -- Step 2: `y` is not in the closure of any `Ys α`.
  have hstep2 : ∀ α, y ∉ closure (Ys α) := by
    intro α hcl
    obtain ⟨x, hxV, γ, hγ, hγR, hγE⟩ := mem_closure_iff.1 hcl _ (isOpen_intV V _) (hmin α).1
    refine intV_subset_preV V _ hxV γ hγ fun A b c hb hc ↦ ?_
    have hAdom := Sig.mem_domFinset_of_eq_some hb
    obtain ⟨β, hβα, hAβ⟩ := hγE A (Sig.mem_domFinset_of_eq_some hc) ⟨α, hAdom⟩
    have hAR := hdelta α β hβα.ne' A hAdom hAβ
    rw [hR α A hAR, hγR A hAR c hc] at hb
    exact (Option.some_injective _ hb).symm
  -- Step 3: `y` is in the closure of the union.
  obtain ⟨A₀, hA₀dom, hA₀R⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hRs, hσsR.symm⟩)
  have hy₀ : y ∉ intV V (sigErase σs A₀) :=
    hmins.2 _ (sigErase_lt (Sig.mem_domFinset.1 hA₀dom))
  have hstep3 : y ∈ closure (⋃ α, Ys α) := by
    refine mem_closure_iff.2 fun O hO hyO ↦ ?_
    have hnot : ¬ O ⊆ preV V (sigErase σs A₀) := fun h ↦ hy₀ (mem_interior.2 ⟨O, h, hO, hyO⟩)
    obtain ⟨x, hxO, hxV⟩ := not_subset.1 hnot
    have hxV' : ¬ ∀ γ ∈ gammaSet V x, ¬ (sigErase σs A₀).Compatible γ := hxV
    push Not at hxV'
    obtain ⟨γ, hγ, hcomp⟩ := hxV'
    have hbd : ∀ A ∈ γ.domFinset.filter (· ∈ Eall), ∃ β, A ∈ (σ β).domFinset :=
      fun A hA ↦ (Finset.mem_filter.1 hA).2
    choose f hf using hbd
    obtain ⟨α, hα⟩ := exists_gt_of_countable (countable_range
      (fun A : γ.domFinset.filter (· ∈ Eall) ↦ f A.val A.property))
    refine ⟨x, hxO, mem_iUnion.2 ⟨α, γ, hγ, fun A hAR b hb ↦ ?_, fun A hA hAE ↦ ?_⟩⟩
    · obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 (Sig.mem_domFinset.1 (hRs hAR))
      have hne : A ≠ A₀ := fun h ↦ hA₀R (h ▸ hAR)
      have h1 : (sigErase σs A₀).toFun A = some b' := (sigErase_toFun_of_ne hne).trans hb'
      rw [hb', hcomp A b' b h1 hb]
    · have hmem : A ∈ γ.domFinset.filter (· ∈ Eall) := Finset.mem_filter.2 ⟨hA, hAE⟩
      exact ⟨f A hmem, hα _ ⟨⟨A, hmem⟩, rfl⟩, hf A hmem⟩
  obtain ⟨α, hα⟩ := mem_iUnion.1 (hstar Ys hmono hstep3)
  exact hstep2 α hα

/-- **CPR Proposition 1, first part.** Let `Y` be `T₁` with `Y × H` normal, where `H` is the
modified Bing space over the pairs `(x, U)`. There are open sets `V σ`, increasing in `σ`, and a
choice `sig x U` of finite partial functions such that

* (Fact (3)) for `x ∈ U` with `U` open, `x ∈ V (sig x U)`, the closure of `V (sig x U)` lies in
  `U`, and `sig x U` is minimal: no proper restriction `τ` has `x ∈ V τ`;
* (Fact (4)) if every `(x, U) ∈ Q` has `U` open, `x ∈ U`, `y ∉ U` and `sig x U` with domain of
  size at most `n`, then `y` is not in the closure of `⋃_(q ∈ Q) V (sig q)`;
* (the Claim) if `Y` has `(★)`, then for every `y` the minimal `σ` with `y ∈ V σ` are countably
  many. -/
theorem exists_prop1Facts [T1Space Y] (hN : NormalSpace (Y × BingCPR (Pair Y))) :
    ∃ (V : Sig (Pair Y) → Set Y) (sig : Y → Set Y → Sig (Pair Y)),
      (∀ σ, IsOpen (V σ)) ∧ (∀ σ τ, σ ≤ τ → V σ ⊆ V τ) ∧
      (∀ x U, x ∈ U → IsOpen U →
        x ∈ V (sig x U) ∧ closure (V (sig x U)) ⊆ U ∧ ∀ τ < sig x U, x ∉ V τ) ∧
      (∀ (n : ℕ) (y : Y) (Q : Set (Y × Set Y)),
        (∀ q ∈ Q, q.1 ∈ q.2 ∧ IsOpen q.2 ∧ (sig q.1 q.2).domFinset.card ≤ n ∧ y ∉ q.2) →
          y ∉ closure (⋃ q ∈ Q, V (sig q.1 q.2))) ∧
      (Star Y → ∀ y, {σ | y ∈ V σ ∧ ∀ τ < σ, y ∉ V τ}.Countable) := by
  obtain ⟨W, hW, hK0, hK1⟩ := exists_open_sep hN
  refine ⟨intV W, sig W, isOpen_intV W, fun σ τ h ↦ intV_mono W h, fun x U hx hU ↦ ?_,
    fun n y Q hQ ↦ fact4 hW hK0 hK1 n y Q hQ, fun hstar y ↦ countable_minAt W hstar y⟩
  exact ⟨(sig_minAt hW hK0 hK1 hx hU).1, closure_intV_sig_subset hW hK0 hK1 hx hU,
    (sig_minAt hW hK0 hK1 hx hU).2⟩

end TopologyByExample.Morita.Prop1Facts
