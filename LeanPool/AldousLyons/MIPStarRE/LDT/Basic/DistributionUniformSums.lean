/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Basic.Distribution
public import LeanPool.AldousLyons.MIPStarRE.LDT.Basic.PMFUniformAverages

/-!
# Module-valued uniform finite sums for project distributions

This module contains the module-valued finite-sum algebra for the project
`Distribution` type.  The statements keep the paper-facing
`uniformDistribution` notation, but their proofs reduce the probability
calculation to the finite-expectation API for Mathlib probability mass
functions.

## Main declarations

* `Distribution.sum_smul_eq_toPMF_support_sum`
* `Distribution.sum_smul_eq_toPMF_sum`
* `uniformDistribution_sum_smul_eq_pmf_sum`
* `uniformDistribution_sum_smul_equiv`
* `uniformDistribution_sum_smul_prod`
* `uniformDistribution_sum_smul_comm`
* `uniformDistribution_sum_smul_prod_swap`
* `uniformDistribution_sum_smul_equiv_prod`
* `uniformDistribution_sum_smul_equiv_fst`
* `uniformDistribution_sum_smul_equiv_snd`
* `uniformDistribution_map_sum_smul_eq_uniform_of_factor_equiv`
* `uniformOnFinset_sum_smul_eq_subtype`
* `uniformOnFinset_filter_sum_smul_equiv`

## References

These are formalization-internal finite probability lemmas for the low
individual degree test development.
-/

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.LDT

namespace Distribution

/-- A module-valued finite weighted sum against a probabilistic project
distribution may be written with the real weights of the associated Mathlib
probability mass function, over the stored support. -/
theorem sum_smul_eq_toPMF_support_sum {α M : Type*}
    [AddCommMonoid M] [Module Error M]
    (𝒟 : Distribution α) (h𝒟 : 𝒟.IsProbability) (f : α → M) :
    ∑ a ∈ 𝒟.support, 𝒟.weight a • f a =
      ∑ a ∈ 𝒟.support, (𝒟.toPMF h𝒟 a).toReal • f a := by
  exact Finset.sum_congr rfl fun a _ => by
    rw [Distribution.toPMF_apply_toReal]

/-- A module-valued finite weighted sum against a probabilistic project
distribution may be written as a full finite sum with the real weights of the
associated Mathlib probability mass function. -/
theorem sum_smul_eq_toPMF_sum {α M : Type*} [Fintype α]
    [AddCommMonoid M] [Module Error M]
    (𝒟 : Distribution α) (h𝒟 : 𝒟.IsProbability) (f : α → M) :
    ∑ a ∈ 𝒟.support, 𝒟.weight a • f a =
      ∑ a : α, (𝒟.toPMF h𝒟 a).toReal • f a := by
  rw [Distribution.sum_smul_eq_toPMF_support_sum 𝒟 h𝒟 f]
  exact (Distribution.sum_univ_eq_sum_support 𝒟
    (fun a => (𝒟.toPMF h𝒟 a).toReal • f a)
    (by
      intro a ha
      rw [Distribution.toPMF_apply_of_notMem 𝒟 h𝒟 ha]
      simp)).symm

end Distribution

/-- Module-valued finite-sum expression for the uniform distribution, stated
without measurable-space assumptions. -/
theorem uniformDistribution_sum_smul_eq_pmf_sum {α M : Type*}
    [Fintype α] [Nonempty α]
    [AddCommMonoid M] [Module Error M] (f : α → M) :
    ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a • f a =
      ∑ a : α, (PMF.uniformMass α a).toReal • f a := by
  classical
  rw [Distribution.sum_smul_eq_toPMF_sum
    (uniformDistribution α) (uniformDistribution_isProbability α)]
  rw [uniformDistribution_toPMF]

/-- A finite-support uniform weighted sum is the corresponding Mathlib uniform
PMF-weighted sum. -/
theorem uniformOnFinset_sum_smul_eq_pmf_sum {α M : Type*}
    [AddCommMonoid M] [Module Error M]
    (s : Finset α) (hs : s.Nonempty) (f : α → M) :
    ∑ a ∈ (Distribution.uniformOnFinset s).support,
        (Distribution.uniformOnFinset s).weight a • f a =
      ∑ a ∈ s, (PMF.uniformMassOn s hs a).toReal • f a := by
  rw [Distribution.sum_smul_eq_toPMF_support_sum
    (Distribution.uniformOnFinset s)
    (Distribution.uniformOnFinset_isProbability s hs)]
  rw [Distribution.uniformOnFinset_support, Distribution.uniformOnFinset_toPMF]

/-- A constant family has uniform module-valued average equal to that constant.
This is the project-distribution form of `PMF.sum_const_smul`. -/
theorem uniformDistribution_sum_smul_const {α M : Type*}
    [Fintype α] [Nonempty α]
    [AddCommMonoid M] [Module Error M] (x : M) :
    ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a • x = x := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum]
  exact PMF.sum_const_smul (PMF.uniformMass α) x

/-- Reindex a uniform module-valued average along an equivalence. -/
theorem uniformDistribution_sum_smul_equiv {α β M : Type*}
    [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (e : α ≃ β) (f : α → M) :
    ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a • f a =
      ∑ b ∈ (uniformDistribution β).support,
        (uniformDistribution β).weight b • f (e.symm b) := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_equiv (e := e) (f := f)

/-- Split a uniform module-valued average over a product into iterated uniform
module-valued averages. -/
theorem uniformDistribution_sum_smul_prod {α β M : Type*}
    [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (f : α → β → M) :
    ∑ ab ∈ (uniformDistribution (α × β)).support,
        (uniformDistribution (α × β)).weight ab • f ab.1 ab.2 =
      ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a •
        ∑ b ∈ (uniformDistribution β).support,
          (uniformDistribution β).weight b • f a b := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α × β)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simp_rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_prod (f := f)

/-- Swap two nested uniform module-valued averages over finite nonempty types. -/
theorem uniformDistribution_sum_smul_comm {α β M : Type*}
    [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (f : α → β → M) :
    ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a •
        ∑ b ∈ (uniformDistribution β).support, (uniformDistribution β).weight b • f a b =
      ∑ b ∈ (uniformDistribution β).support, (uniformDistribution β).weight b •
        ∑ a ∈ (uniformDistribution α).support,
          (uniformDistribution α).weight a • f a b := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simp_rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simp_rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_comm (f := f)

/-- Split a uniform module-valued average over a product into iterated uniform
module-valued averages, with the second coordinate averaged first. -/
theorem uniformDistribution_sum_smul_prod_swap {α β M : Type*}
    [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (f : α → β → M) :
    ∑ ab ∈ (uniformDistribution (α × β)).support,
        (uniformDistribution (α × β)).weight ab • f ab.1 ab.2 =
      ∑ b ∈ (uniformDistribution β).support, (uniformDistribution β).weight b •
        ∑ a ∈ (uniformDistribution α).support,
          (uniformDistribution α).weight a • f a b := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α × β)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simp_rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_prod_swap (f := f)

/-- Transport a uniform module-valued average through an equivalence whose
target is a product, then split the product average. -/
theorem uniformDistribution_sum_smul_equiv_prod {γ α β M : Type*}
    [Fintype γ] [Nonempty γ]
    [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (e : γ ≃ α × β) (f : γ → M) :
    ∑ x ∈ (uniformDistribution γ).support, (uniformDistribution γ).weight x • f x =
      ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a •
        ∑ b ∈ (uniformDistribution β).support,
          (uniformDistribution β).weight b • f (e.symm (a, b)) := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := γ)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simp_rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_equiv_prod (e := e) (f := f)

/-- Transport a uniform module-valued average through an equivalence whose
target is a product, then split the product average in the other order. -/
theorem uniformDistribution_sum_smul_equiv_prod_swap {γ α β M : Type*}
    [Fintype γ] [Nonempty γ]
    [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (e : γ ≃ α × β) (f : γ → M) :
    ∑ x ∈ (uniformDistribution γ).support, (uniformDistribution γ).weight x • f x =
      ∑ b ∈ (uniformDistribution β).support, (uniformDistribution β).weight b •
        ∑ a ∈ (uniformDistribution α).support,
          (uniformDistribution α).weight a • f (e.symm (a, b)) := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := γ)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simp_rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_equiv_prod_swap (e := e) (f := f)

/-- A function depending only on the first coordinate of a product equivalence
has the first-coordinate uniform module-valued marginal. -/
theorem uniformDistribution_sum_smul_equiv_fst {γ α β M : Type*}
    [Fintype γ] [Nonempty γ]
    [Fintype α] [Nonempty α]
    [Finite β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (e : γ ≃ α × β) (f : α → M) :
    ∑ x ∈ (uniformDistribution γ).support,
        (uniformDistribution γ).weight x • f (e x).1 =
      ∑ a ∈ (uniformDistribution α).support, (uniformDistribution α).weight a • f a := by
  classical
  have := Fintype.ofFinite β
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := γ)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_equiv_fst (e := e) (f := f)

/-- A function depending only on the second coordinate of a product equivalence
has the second-coordinate uniform module-valued marginal. -/
theorem uniformDistribution_sum_smul_equiv_snd {γ α β M : Type*}
    [Fintype γ] [Nonempty γ]
    [Finite α] [Nonempty α]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (e : γ ≃ α × β) (f : β → M) :
    ∑ x ∈ (uniformDistribution γ).support,
        (uniformDistribution γ).weight x • f (e x).2 =
      ∑ b ∈ (uniformDistribution β).support, (uniformDistribution β).weight b • f b := by
  classical
  have := Fintype.ofFinite α
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := γ)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := β)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_equiv_snd (e := e) (f := f)

/-- A uniformly sampled seed has the uniform module-valued average of an
equivalent observed coordinate. -/
theorem uniformDistribution_sum_smul_factor_equiv {α β γ M : Type*}
    [Fintype α] [Nonempty α]
    [Fintype γ] [Nonempty γ]
    [AddCommMonoid M] [Module Error M]
    (m : α → β) (g : β → γ) (e : α ≃ γ)
    (h : ∀ a, g (m a) = e a) (f : γ → M) :
    ∑ a ∈ (uniformDistribution α).support,
        (uniformDistribution α).weight a • f (g (m a)) =
      ∑ c ∈ (uniformDistribution γ).support, (uniformDistribution γ).weight c • f c := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := γ)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_factor_equiv
      (m := m) (g := g) (e := e) (h := h) (f := f)

/-- A uniformly sampled seed has the first-coordinate uniform module-valued
marginal when the observed coordinate factors through a product equivalence. -/
theorem uniformDistribution_sum_smul_factor_equiv_fst {α β γ δ M : Type*}
    [Fintype α] [Nonempty α]
    [Fintype γ] [Nonempty γ]
    [Finite δ] [Nonempty δ]
    [AddCommMonoid M] [Module Error M]
    (m : α → β) (g : β → γ) (e : α ≃ γ × δ)
    (h : ∀ a, g (m a) = (e a).1) (f : γ → M) :
    ∑ a ∈ (uniformDistribution α).support,
        (uniformDistribution α).weight a • f (g (m a)) =
      ∑ c ∈ (uniformDistribution γ).support, (uniformDistribution γ).weight c • f c := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := γ)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_factor_equiv_fst
      (m := m) (g := g) (e := e) (h := h) (f := f)

/-- A uniformly sampled seed has the second-coordinate uniform module-valued
marginal when the observed coordinate factors through a product equivalence. -/
theorem uniformDistribution_sum_smul_factor_equiv_snd {α β γ δ M : Type*}
    [Fintype α] [Nonempty α]
    [Finite γ] [Nonempty γ]
    [Fintype δ] [Nonempty δ]
    [AddCommMonoid M] [Module Error M]
    (m : α → β) (g : β → δ) (e : α ≃ γ × δ)
    (h : ∀ a, g (m a) = (e a).2) (f : δ → M) :
    ∑ a ∈ (uniformDistribution α).support,
        (uniformDistribution α).weight a • f (g (m a)) =
      ∑ d ∈ (uniformDistribution δ).support, (uniformDistribution δ).weight d • f d := by
  classical
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := α)]
  rw [uniformDistribution_sum_smul_eq_pmf_sum (α := δ)]
  simpa [PMF.realWeightedSum] using
    PMF.realWeightedSum_uniformOfFintype_factor_equiv_snd
      (m := m) (g := g) (e := e) (h := h) (f := f)

/-- A uniform push-forward has the uniform module-valued average induced by an
equivalent observed coordinate. -/
theorem uniformDistribution_map_sum_smul_eq_uniform_of_factor_equiv
    {α β γ M : Type*}
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Fintype γ] [Nonempty γ]
    [AddCommMonoid M] [Module Error M]
    (m : α → β) (g : β → γ) (e : α ≃ γ)
    (h : ∀ a, g (m a) = e a) (f : γ → M) :
    ∑ b ∈ ((uniformDistribution α).map m).support,
        ((uniformDistribution α).map m).weight b • f (g b) =
      ∑ c ∈ (uniformDistribution γ).support, (uniformDistribution γ).weight c • f c := by
  classical
  rw [Distribution.map_sum_smul]
  exact uniformDistribution_sum_smul_factor_equiv
    (m := m) (g := g) (e := e) (h := h) (f := f)

/-- A uniform push-forward has the first-coordinate uniform module-valued
marginal when the observed coordinate factors through a product equivalence. -/
theorem uniformDistribution_map_sum_smul_eq_uniform_fst_of_factor_equiv
    {α β γ δ M : Type*}
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Fintype γ] [Nonempty γ]
    [Finite δ] [Nonempty δ]
    [AddCommMonoid M] [Module Error M]
    (m : α → β) (g : β → γ) (e : α ≃ γ × δ)
    (h : ∀ a, g (m a) = (e a).1) (f : γ → M) :
    ∑ b ∈ ((uniformDistribution α).map m).support,
        ((uniformDistribution α).map m).weight b • f (g b) =
      ∑ c ∈ (uniformDistribution γ).support, (uniformDistribution γ).weight c • f c := by
  classical
  rw [Distribution.map_sum_smul]
  exact uniformDistribution_sum_smul_factor_equiv_fst
    (m := m) (g := g) (e := e) (h := h) (f := f)

/-- A uniform push-forward has the second-coordinate uniform module-valued
marginal when the observed coordinate factors through a product equivalence. -/
theorem uniformDistribution_map_sum_smul_eq_uniform_snd_of_factor_equiv
    {α β γ δ M : Type*}
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Finite γ] [Nonempty γ]
    [Fintype δ] [Nonempty δ]
    [AddCommMonoid M] [Module Error M]
    (m : α → β) (g : β → δ) (e : α ≃ γ × δ)
    (h : ∀ a, g (m a) = (e a).2) (f : δ → M) :
    ∑ b ∈ ((uniformDistribution α).map m).support,
        ((uniformDistribution α).map m).weight b • f (g b) =
      ∑ d ∈ (uniformDistribution δ).support, (uniformDistribution δ).weight d • f d := by
  classical
  rw [Distribution.map_sum_smul]
  exact uniformDistribution_sum_smul_factor_equiv_snd
    (m := m) (g := g) (e := e) (h := h) (f := f)

/-- A finite-support uniform module-valued average is the corresponding uniform
average over the support subtype. -/
theorem uniformOnFinset_sum_smul_eq_subtype {α M : Type*}
    [AddCommMonoid M] [Module Error M]
    (s : Finset α) [Nonempty {a : α // a ∈ s}] (f : α → M) :
    ∑ a ∈ (Distribution.uniformOnFinset s).support,
        (Distribution.uniformOnFinset s).weight a • f a =
      ∑ a ∈ (uniformDistribution {a : α // a ∈ s}).support,
        (uniformDistribution {a : α // a ∈ s}).weight a • f a.val := by
  classical
  have hs : s.Nonempty := by
    rcases (inferInstance : Nonempty {a : α // a ∈ s}) with ⟨a⟩
    exact ⟨a.val, a.property⟩
  have hcard : (s.card : Error) = (Fintype.card {a : α // a ∈ s} : Error) := by
    rw [Fintype.card_coe s]
  rw [uniformOnFinset_sum_smul_eq_pmf_sum s hs, uniformDistribution_sum_smul_eq_pmf_sum]
  simp only [PMF.uniformMass_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← hcard]
  calc
    ∑ x ∈ s, (PMF.uniformMassOn s hs x).toReal • f x
        = ∑ x ∈ s, (s.card : Error)⁻¹ • f x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          simp [PMF.uniformMassOn_apply, hx, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
    _ = ∑ x ∈ s.attach, (s.card : Error)⁻¹ • f x.val := by
          exact (Finset.sum_attach s (fun x : α => (s.card : Error)⁻¹ • f x)).symm
    _ = ∑ x : {x : α // x ∈ s}, (s.card : Error)⁻¹ • f x.val := by
          rw [Finset.attach_eq_univ]

/-- A finite-support uniform module-valued average may be reindexed by any
finite type equivalent to the support subtype. -/
theorem uniformOnFinset_sum_smul_equiv {α β M : Type*}
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (s : Finset α) (e : β ≃ {a : α // a ∈ s}) (f : α → M) :
    ∑ a ∈ (Distribution.uniformOnFinset s).support,
        (Distribution.uniformOnFinset s).weight a • f a =
      ∑ b ∈ (uniformDistribution β).support,
        (uniformDistribution β).weight b • f (e b).val := by
  classical
  have : Nonempty {a : α // a ∈ s} :=
    ⟨e (Classical.choice (inferInstance : Nonempty β))⟩
  calc
    ∑ a ∈ (Distribution.uniformOnFinset s).support,
        (Distribution.uniformOnFinset s).weight a • f a =
        ∑ a ∈ (uniformDistribution {a : α // a ∈ s}).support,
          (uniformDistribution {a : α // a ∈ s}).weight a • f a.val := by
          exact uniformOnFinset_sum_smul_eq_subtype s f
    _ = ∑ b ∈ (uniformDistribution β).support,
          (uniformDistribution β).weight b • f (e b).val := by
          simpa using
            (uniformDistribution_sum_smul_equiv (e := e.symm)
              (f := fun a : {a : α // a ∈ s} => f a.val))

/-- A uniform module-valued average over a filtered finite support is the uniform
average over the finite subtype satisfying the predicate. -/
theorem uniformOnFinset_filter_sum_smul_eq_subtype {α M : Type*}
    [Fintype α]
    (p : α → Prop) [DecidablePred p] [Nonempty {a : α // p a}]
    [AddCommMonoid M] [Module Error M] (f : α → M) :
    ∑ a ∈ (Distribution.uniformOnFinset (Finset.univ.filter p)).support,
        (Distribution.uniformOnFinset (Finset.univ.filter p)).weight a • f a =
      ∑ a ∈ (uniformDistribution {a : α // p a}).support,
        (uniformDistribution {a : α // p a}).weight a • f a.val := by
  classical
  let support : Finset α := Finset.univ.filter p
  let e : {a : α // a ∈ support} ≃ {a : α // p a} :=
    { toFun := fun a => ⟨a.val, (Finset.mem_filter.mp a.property).2⟩
      invFun := fun a =>
        ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ a.val, a.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Nonempty {a : α // a ∈ support} := by
    rcases (inferInstance : Nonempty {a : α // p a}) with ⟨a⟩
    exact ⟨⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ a.val, a.property⟩⟩⟩
  calc
    ∑ a ∈ (Distribution.uniformOnFinset (Finset.univ.filter p)).support,
        (Distribution.uniformOnFinset (Finset.univ.filter p)).weight a • f a =
        ∑ a ∈ (Distribution.uniformOnFinset support).support,
          (Distribution.uniformOnFinset support).weight a • f a := by
          rfl
    _ = ∑ a ∈ (uniformDistribution {a : α // a ∈ support}).support,
          (uniformDistribution {a : α // a ∈ support}).weight a • f a.val := by
          exact uniformOnFinset_sum_smul_eq_subtype support f
    _ = ∑ a ∈ (uniformDistribution {a : α // p a}).support,
          (uniformDistribution {a : α // p a}).weight a • f a.val := by
          simpa [e] using
            (uniformDistribution_sum_smul_equiv (e := e)
              (f := fun a : {a : α // a ∈ support} => f a.val))

/-- A uniform module-valued average over a filtered finite type may be reindexed
by any finite seed type equivalent to the predicate subtype. -/
theorem uniformOnFinset_filter_sum_smul_equiv {α β M : Type*}
    [Fintype α] (p : α → Prop) [DecidablePred p]
    [Fintype β] [Nonempty β]
    [AddCommMonoid M] [Module Error M]
    (e : β ≃ {a : α // p a}) (f : α → M) :
    ∑ a ∈ (Distribution.uniformOnFinset (Finset.univ.filter p)).support,
        (Distribution.uniformOnFinset (Finset.univ.filter p)).weight a • f a =
      ∑ b ∈ (uniformDistribution β).support,
        (uniformDistribution β).weight b • f (e b).val := by
  classical
  have : Nonempty {a : α // p a} :=
    ⟨e (Classical.choice (inferInstance : Nonempty β))⟩
  calc
    ∑ a ∈ (Distribution.uniformOnFinset (Finset.univ.filter p)).support,
        (Distribution.uniformOnFinset (Finset.univ.filter p)).weight a • f a =
        ∑ a ∈ (uniformDistribution {a : α // p a}).support,
          (uniformDistribution {a : α // p a}).weight a • f a.val := by
          exact uniformOnFinset_filter_sum_smul_eq_subtype p f
    _ = ∑ b ∈ (uniformDistribution β).support,
          (uniformDistribution β).weight b • f (e b).val := by
          simpa using
            (uniformDistribution_sum_smul_equiv (e := e.symm)
              (f := fun a : {a : α // p a} => f a.val))

end MIPStarRE.LDT
