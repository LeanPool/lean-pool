/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Complete

/-!
# Stresses on a cone over a rigid base

Let `Y ⊂ E` be finite and nonempty with direction `U = W_Y`, let `B_Y` be a framework on `Y` with
`Row(B_Y) = Eq(Y)`, and let `w_1, …, w_q ∈ E \ Y` be distinct. The cone framework
`H = B_Y ∪ {{v, w_i}}` then satisfies, in `ℤ`,
`dim S(B_Y) + (|Y| - dim U - 1)(q - (d_E - dim U)) ≤ dim S(H)`
(`finrank_stressSpace_cone_ge`), the combined inequality consumed by the face-link stress theorem.

The proof fixes a point `y₀ ∈ Y`. Put
* `L = ker (λ ↦ (∑ λ_v, ∑ λ_v (v - y₀))) ⊆ ℝ^Y`, the affine dependencies of `Y`;
* `K = ker (μ ↦ ∑ μ_i (w_i - y₀) mod U) ⊆ ℝ^q`;
* `M ⊆ ℝ^(Y × q)`, the matrices with every column in `L` and every row in `K` (`dualCore`).

(a) `dim M ≥ dim L · dim K`: the products `l_j ⊗ k_k` of bases of `L` and `K` are independent
elements of `M` (`le_finrank_dualCore`). Only this inequality is used, so the isomorphism
`M ≅ Hom(K, L)` is not formalised.
(b) For `σ ∈ M` the load `λ_σ = ∑ σ(v, i) ρ_{v, w_i}` lies in `Eq(Y)`
(`sum_barRow_cone_mem_eqLoads`); with a linear right inverse `R` of `δ_{B_Y}` onto `Eq(Y)`, `(ω, σ)
↦ ω + σ - R λ_σ` (extensions by zero, via `map_stressSpace_inclusion`) is an injective map `S(B_Y) ×
M → S(H)`, since restriction to the cone bars recovers `σ` (`finrank_stressSpace_add_le_cone`).
(c) Rank-nullity gives `dim L ≥ |Y| - dim U - 1 ≥ 0` and `dim K ≥ q - (d_E - dim U)`.
The integer inequality follows by a case split on the sign of `q - (d_E - dim U)`.

Everything here is general linear algebra; `E` is finite-dimensional only in the last section.
-/

@[expose] public section

open Module Set Submodule

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### (a) Matrices with columns in `L` and rows in `K` -/

section DualCore

variable {α β : Type*}

/-- The matrices `σ : α × β → ℝ` all of whose columns `σ(·, b)` lie in `L` and all of whose rows
`σ(a, ·)` lie in `K` (the space `M` of the cone-core-stress lemma). -/
private def dualCore (L : Submodule ℝ (α → ℝ)) (K : Submodule ℝ (β → ℝ)) :
    Submodule ℝ (α × β → ℝ) :=
  (⨅ b, L.comap (LinearMap.funLeft ℝ ℝ fun a => (a, b))) ⊓
    ⨅ a, K.comap (LinearMap.funLeft ℝ ℝ fun b => (a, b))

private theorem mem_dualCore {L : Submodule ℝ (α → ℝ)} {K : Submodule ℝ (β → ℝ)}
    {σ : α × β → ℝ} :
    σ ∈ dualCore L K ↔ (∀ b, (fun a => σ (a, b)) ∈ L) ∧ ∀ a, (fun b => σ (a, b)) ∈ K := by
  simp only [dualCore, mem_inf, mem_iInf, mem_comap]
  rfl

/-- The product `σ(a, b) = l(a) k(b)` of `l ∈ L` and `k ∈ K` lies in `dualCore L K`. -/
private theorem mul_mem_dualCore {L : Submodule ℝ (α → ℝ)} {K : Submodule ℝ (β → ℝ)}
    {l : α → ℝ} {k : β → ℝ} (hl : l ∈ L) (hk : k ∈ K) :
    (fun p : α × β => l p.1 * k p.2) ∈ dualCore L K := by
  refine mem_dualCore.2 ⟨fun b => ?_, fun a => ?_⟩
  · have : (fun a => l a * k b) = k b • l := by
      ext a; simp [mul_comm]
    exact this ▸ L.smul_mem _ hl
  · have : (fun b => l a * k b) = l a • k := by
      ext b; simp
    exact this ▸ K.smul_mem _ hk

/-- The products of two linearly independent families of functions are linearly independent. -/
private theorem linearIndependent_mul {m n : ℕ} {u : Fin m → α → ℝ} {u' : Fin n → β → ℝ}
    (hu : LinearIndependent ℝ u) (hu' : LinearIndependent ℝ u') :
    LinearIndependent ℝ (fun jk : Fin m × Fin n => fun p : α × β => u jk.1 p.1 * u' jk.2 p.2) := by
  rw [Fintype.linearIndependent_iff] at hu hu' ⊢
  intro g hg
  have h1 : ∀ a k, ∑ j, g (j, k) * u j a = 0 := by
    intro a
    refine hu' (fun k => ∑ j, g (j, k) * u j a) ?_
    ext b
    have := congrFun hg (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Pi.zero_apply] at this ⊢
    rw [Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rintro ⟨j, k⟩
  refine hu (fun j => g (j, k)) ?_ j
  ext a
  simpa [Finset.sum_apply] using h1 a k

variable [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
/-- (a) of the cone-core-stress lemma, in the form used: `dim L · dim K ≤ dim M`. -/
private theorem le_finrank_dualCore [Finite α] [Finite β]
    (L : Submodule ℝ (α → ℝ)) (K : Submodule ℝ (β → ℝ)) :
    finrank ℝ L * finrank ℝ K ≤ finrank ℝ (dualCore L K) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨bL⟩ : Nonempty (Basis (Fin (finrank ℝ L)) ℝ L) := ⟨Module.finBasis ℝ L⟩
  obtain ⟨bK⟩ : Nonempty (Basis (Fin (finrank ℝ K)) ℝ K) := ⟨Module.finBasis ℝ K⟩
  have hL : LinearIndependent ℝ (fun j => (bL j : α → ℝ)) :=
    bL.linearIndependent.map' L.subtype (ker_subtype L)
  have hK : LinearIndependent ℝ (fun k => (bK k : β → ℝ)) :=
    bK.linearIndependent.map' K.subtype (ker_subtype K)
  let f : Fin (finrank ℝ L) × Fin (finrank ℝ K) → dualCore L K := fun jk =>
    ⟨fun p => (bL jk.1 : α → ℝ) p.1 * (bK jk.2 : β → ℝ) p.2,
      mul_mem_dualCore (bL jk.1).property (bK jk.2).property⟩
  have hcomp : (dualCore L K).subtype ∘ f =
      fun jk p => (bL jk.1 : α → ℝ) p.1 * (bK jk.2 : β → ℝ) p.2 := by
    ext jk p
    simp [f]
  have hf : LinearIndependent ℝ f := by
    refine LinearIndependent.of_comp (dualCore L K).subtype ?_
    rw [hcomp]
    exact linearIndependent_mul (m := finrank ℝ L) (n := finrank ℝ K)
      (u := fun j => (bL j : α → ℝ)) (u' := fun k => (bK k : β → ℝ)) hL hK
  have := hf.fintype_card_le_finrank
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this

end DualCore

/-! ### (b) The cone load of a matrix, and the stresses it yields -/

section Cone

variable {Y : Set E} [Fintype Y] {q : ℕ} {w : Fin q → E}

/-- The cone load `λ_σ = ∑ σ(v, i) ρ_{v, w_i}`, split into its values at the base points `v` and
at the apices `w_i`. -/
private theorem sum_barRow_cone_eq (σ : Y × Fin q → ℝ) :
    ∑ p : Y × Fin q, σ p • barRow s((p.1 : E), w p.2) =
      ∑ v : Y, Finsupp.single (v : E) (∑ i, σ (v, i) • ((v : E) - w i)) +
        ∑ i, Finsupp.single (w i) (∑ v : Y, σ (v, i) • (w i - v)) := by
  simp only [barRow_mk, smul_add, Finsupp.smul_single, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Finsupp.single_finsetSum]
  congr 1
  exact Finset.sum_comm

/-- (b) of the cone-core-stress lemma, first half: if every column of `σ` is an affine dependency of
`Y` and every row `μ` satisfies `∑ μ_i (w_i - y₀) ∈ U`, then `λ_σ ∈ Eq(Y)`. -/
private theorem sum_barRow_cone_mem_eqLoads {y₀ : E} (hy₀ : y₀ ∈ Y) (σ : Y × Fin q → ℝ)
    (hcol : ∀ i, ∑ v : Y, σ (v, i) = 0 ∧ ∑ v : Y, σ (v, i) • ((v : E) - y₀) = 0)
    (hrow : ∀ v : Y, ∑ i, σ (v, i) • (w i - y₀) ∈ vectorSpan ℝ Y) :
    ∑ p : Y × Fin q, σ p • barRow s((p.1 : E), w p.2) ∈ eqLoads Y := by
  classical
  -- zero force and zero moment: the rows are equilibrium loads on `Y ∪ range w`
  have hbig : ∑ p : Y × Fin q, σ p • barRow s((p.1 : E), w p.2) ∈ eqLoads (Y ∪ range w) :=
    sum_mem fun p _ => smul_mem _ _ (barRow_mem_eqLoads (Or.inl p.1.property) (Or.inr ⟨p.2, rfl⟩))
  obtain ⟨-, -, hforce, hmom⟩ := mem_eqLoads_iff.1 hbig
  -- columns in `L`: the load vanishes at every apex
  have hw0 : ∀ i, ∑ v : Y, σ (v, i) • (w i - v) = 0 := by
    intro i
    obtain ⟨h1, h2⟩ := hcol i
    have : ∀ v : Y, σ (v, i) • (w i - v) = σ (v, i) • (w i - y₀) - σ (v, i) • ((v : E) - y₀) :=
      fun v => by rw [← smul_sub]; congr 1; abel
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, ← Finset.sum_smul, h1,
      zero_smul, h2, sub_zero]
  -- rows in `K`: the values at the base points lie in `U`
  have hU : ∀ v : Y, ∑ i, σ (v, i) • ((v : E) - w i) ∈ vectorSpan ℝ Y := by
    intro v
    have : ∀ i, σ (v, i) • ((v : E) - w i) = σ (v, i) • ((v : E) - y₀) - σ (v, i) • (w i - y₀) :=
      fun i => by rw [← smul_sub]; congr 1; abel
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.sum_smul]
    exact sub_mem (smul_mem _ _ (vsub_mem_vectorSpan ℝ v.property hy₀)) (hrow v)
  have hF : ∑ p : Y × Fin q, σ p • barRow s((p.1 : E), w p.2) =
      ∑ v : Y, Finsupp.single (v : E) (∑ i, σ (v, i) • ((v : E) - w i)) := by
    rw [sum_barRow_cone_eq]
    simp [hw0]
  rw [hF] at hforce hmom ⊢
  refine mem_eqLoads_iff.2 ⟨fun z hz => ?_, fun z => ?_, hforce, hmom⟩
  · obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hz)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
    exact v.property
  · rw [sum_apply]
    refine sum_mem fun v _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hU v
    · exact zero_mem _

variable {BY : Set (Sym2 E)}

omit [AddCommGroup E] [Module ℝ E] [Fintype Y] in
/-- A framework with all vertices in a finite set is finite. -/
private theorem finite_of_forall_mem (hY : Y.Finite) (hBY : ∀ e ∈ BY, ∀ z ∈ e, z ∈ Y) :
    BY.Finite := by
  refine ((hY.prod hY).image fun x : E × E => s(x.1, x.2)).subset fun e he => ?_
  induction e using Sym2.ind with
  | mk a b =>
    exact ⟨(a, b), ⟨hBY _ he a (Sym2.mem_mk_left a b), hBY _ he b (Sym2.mem_mk_right a b)⟩, rfl⟩

/-- (b) of the cone-core-stress lemma: for a space `M` of coefficient matrices whose cone loads lie
in `Eq(Y) = Row(B_Y)`, `dim S(B_Y) + dim M ≤ dim S(H)`. The map `S(B_Y) × M → S(H)` is
`(ω, σ) ↦ ω + σ - R λ_σ` with a linear right inverse `R` of `δ_{B_Y}`; restriction to the cone bars
recovers `σ`, so it is injective. -/
private theorem finrank_stressSpace_add_le_cone (hBY : ∀ e ∈ BY, ∀ z ∈ e, z ∈ Y)
    (hrow : rowspace BY = eqLoads Y) (hw : Function.Injective w) (hwY : ∀ i, w i ∉ Y)
    (M : Submodule ℝ (Y × Fin q → ℝ))
    (hM : ∀ σ ∈ M, ∑ p : Y × Fin q, σ p • barRow s((p.1 : E), w p.2) ∈ eqLoads Y) :
    finrank ℝ (stressSpace BY) + finrank ℝ M ≤
      finrank ℝ (stressSpace (BY ∪ {e | ∃ v ∈ Y, ∃ i, e = s(v, w i)})) := by
  classical
  set H := BY ∪ {e | ∃ v ∈ Y, ∃ i, e = s(v, w i)} with hH
  have hBYfin : BY.Finite := finite_of_forall_mem (Set.toFinite Y) hBY
  have hHfin : H.Finite := by
    refine hBYfin.union ((Set.finite_range fun p : Y × Fin q => s((p.1 : E), w p.2)).subset ?_)
    rintro _ ⟨v, hv, i, rfl⟩
    exact ⟨(⟨v, hv⟩, i), rfl⟩
  have : Finite H := hHfin.to_subtype
  have : Finite BY := hBYfin.to_subtype
  have hsub : BY ⊆ H := subset_union_left
  -- the cone bars, their chains and the restriction to them
  let cb : Y × Fin q → H := fun p => ⟨s((p.1 : E), w p.2), Or.inr ⟨p.1, p.1.property, p.2, rfl⟩⟩
  have hcb : Function.Injective cb := by
    rintro ⟨v, i⟩ ⟨v', i'⟩ h
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext (Subtype.ext h1) (hw h2)
    · exact absurd (h1 ▸ v.property) (hwY i')
  let chain : (Y × Fin q → ℝ) →ₗ[ℝ] (H →₀ ℝ) :=
    Fintype.linearCombination ℝ fun p => Finsupp.single (cb p) 1
  let res : (H →₀ ℝ) →ₗ[ℝ] (Y × Fin q → ℝ) := LinearMap.pi fun p =>
    FunLike.evalLinearMap ℝ (H →₀ ℝ) (cb p)
  let ext : (BY →₀ ℝ) →ₗ[ℝ] (H →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (Set.inclusion hsub)
  have hres_chain : ∀ σ, res (chain σ) = σ := by
    intro σ
    ext p
    simp [res, chain, Fintype.linearCombination_apply, Finsupp.single_apply, hcb.eq_iff]
  have hres_ext : ∀ ω, res (ext ω) = 0 := by
    intro ω
    ext p
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨e, he⟩
    have h := congrArg Subtype.val he
    simp only [cb] at h
    exact hwY p.2 (hBY _ (h ▸ e.property) _ (Sym2.mem_mk_right _ _))
  have hδchain : ∀ σ, equilibriumMap H (chain σ) =
      ∑ p : Y × Fin q, σ p • barRow s((p.1 : E), w p.2) := by
    intro σ
    simp [chain, Fintype.linearCombination_apply, equilibriumMap, cb]
  have hδext : ∀ ω, equilibriumMap H (ext ω) = equilibriumMap BY ω := fun ω => by
    rw [← LinearMap.comp_apply, equilibriumMap_comp_lmapDomain_inclusion]
  have hext : ∀ ω ∈ stressSpace BY, ext ω ∈ stressSpace H := fun ω hω =>
    ((map_stressSpace_inclusion hsub).le ⟨ω, hω, rfl⟩).1
  -- a linear right inverse of `δ_{B_Y}` onto `Eq(Y)`
  let δ' : (BY →₀ ℝ) →ₗ[ℝ] eqLoads Y := (equilibriumMap BY).codRestrict (eqLoads Y) fun ω => by
    rw [← hrow, ← range_equilibriumMap]
    exact LinearMap.mem_range_self _ ω
  have hsurj : LinearMap.range δ' = ⊤ := by
    rw [LinearMap.range_codRestrict, range_equilibriumMap, hrow, comap_subtype_self]
  obtain ⟨R, hR⟩ := δ'.exists_rightInverse_of_surjective hsurj
  have hR' : ∀ x, equilibriumMap BY (R x) = x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hR x)
  let lam : M →ₗ[ℝ] eqLoads Y :=
    LinearMap.codRestrict (eqLoads Y) (equilibriumMap H ∘ₗ chain ∘ₗ M.subtype) fun σ => by
      simpa [hδchain] using hM σ σ.property
  -- the map `S(B_Y) × M → S(H)`
  let Ψ₀ : stressSpace BY × M →ₗ[ℝ] (H →₀ ℝ) :=
    (ext ∘ₗ (stressSpace BY).subtype).coprod (chain ∘ₗ M.subtype - ext ∘ₗ R ∘ₗ lam)
  have hΨ₀ : ∀ x, Ψ₀ x ∈ stressSpace H := by
    rintro ⟨ω, σ⟩
    have h1 : equilibriumMap H (chain σ - ext (R (lam σ))) = 0 := by
      rw [map_sub, hδext, hR']
      simp [lam]
    have h2 : chain σ - ext (R (lam σ)) ∈ stressSpace H := h1
    simpa [Ψ₀] using add_mem (hext ω ω.property) h2
  let Ψ : stressSpace BY × M →ₗ[ℝ] stressSpace H := Ψ₀.codRestrict (stressSpace H) hΨ₀
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 ?_
    rintro ⟨ω, σ⟩ h
    have h0 : Ψ₀ (ω, σ) = 0 := congrArg Subtype.val h
    have hσ : σ = 0 := by
      have := congrArg res h0
      simp only [Ψ₀, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Submodule.subtype_apply, map_add, map_sub, hres_ext, hres_chain, map_zero, zero_add,
        sub_zero] at this
      exact Subtype.ext this
    subst hσ
    have hω : ext ω = 0 := by simpa [Ψ₀] using h0
    have : (ω : BY →₀ ℝ) = 0 :=
      Finsupp.mapDomain_injective (Set.inclusion_injective hsub) (hω.trans (map_zero ext).symm)
    rw [Prod.mk_eq_zero]
    exact ⟨Subtype.ext this, rfl⟩
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_prod] at this

end Cone

/-! ### (c) The dimensions of `L` and `K` -/

section Dependencies

variable (Y : Set E)

/-- The map `λ ↦ (∑ λ_v, ∑ λ_v (v - y₀)) ∈ ℝ × U`, whose kernel is the space `L` of affine
dependencies of `Y`. -/
private noncomputable def affDepMap [Fintype Y] {y₀ : E} (hy₀ : y₀ ∈ Y) :
    (Y → ℝ) →ₗ[ℝ] ℝ × vectorSpan ℝ Y :=
  (Fintype.linearCombination ℝ fun _ => (1 : ℝ)).prod
    ((Fintype.linearCombination ℝ fun v : Y => (v : E) - y₀).codRestrict (vectorSpan ℝ Y)
      fun l => by
        rw [Fintype.linearCombination_apply]
        exact sum_mem fun v _ => smul_mem _ _ (vsub_mem_vectorSpan ℝ v.property hy₀))

/-- The map `μ ↦ ∑ μ_i (w_i - y₀) mod U`, whose kernel is the space `K` of dependencies of the
quotient vectors `z_i = (w_i - y₀) + U ∈ E ⧸ U`. -/
private noncomputable def transDepMap {q : ℕ} (w : Fin q → E) (y₀ : E) :
    (Fin q → ℝ) →ₗ[ℝ] E ⧸ vectorSpan ℝ Y :=
  (vectorSpan ℝ Y).mkQ ∘ₗ Fintype.linearCombination ℝ fun i => w i - y₀

variable {Y}

private theorem mem_ker_affDepMap [Fintype Y] {y₀ : E} (hy₀ : y₀ ∈ Y) {l : Y → ℝ} :
    l ∈ LinearMap.ker (affDepMap Y hy₀) ↔
      ∑ v : Y, l v = 0 ∧ ∑ v : Y, l v • ((v : E) - y₀) = 0 := by
  simp [affDepMap, Fintype.linearCombination_apply]

private theorem mem_ker_transDepMap {q : ℕ} {w : Fin q → E} {y₀ : E} {μ : Fin q → ℝ} :
    μ ∈ LinearMap.ker (transDepMap Y w y₀) ↔ ∑ i, μ i • (w i - y₀) ∈ vectorSpan ℝ Y := by
  simp only [transDepMap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Fintype.linearCombination_apply]
  exact Submodule.Quotient.mk_eq_zero _

/-- (c) of the cone-core-stress lemma, first half: `dim L ≥ |Y| - dim U - 1`. -/
private theorem finrank_ker_affDepMap_ge [Fintype Y] {y₀ : E} (hy₀ : y₀ ∈ Y) :
    (Fintype.card Y : ℤ) - finrank ℝ (vectorSpan ℝ Y) - 1 ≤
      finrank ℝ (LinearMap.ker (affDepMap Y hy₀)) := by
  have : FiniteDimensional ℝ (vectorSpan ℝ Y) :=
    finite_vectorSpan_of_finite ℝ (Set.toFinite Y)
  have h1 := LinearMap.finrank_range_add_finrank_ker (affDepMap Y hy₀)
  have h2 := Submodule.finrank_le (LinearMap.range (affDepMap Y hy₀))
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_prod, Module.finrank_self] at h2
  omega

/-- (c) of the cone-core-stress lemma, second half: `dim K ≥ q - (d_E - dim U)`. -/
private theorem finrank_ker_transDepMap_ge [FiniteDimensional ℝ E] {q : ℕ} (w : Fin q → E)
    (y₀ : E) :
    (q : ℤ) - ((finrank ℝ E : ℤ) - finrank ℝ (vectorSpan ℝ Y)) ≤
      finrank ℝ (LinearMap.ker (transDepMap Y w y₀)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (transDepMap Y w y₀)
  have h2 := Submodule.finrank_le (LinearMap.range (transDepMap Y w y₀))
  have h3 := Submodule.finrank_quotient_add_finrank (vectorSpan ℝ Y)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  omega

/-- `|Y| ≥ dim U + 1` for a finite nonempty `Y`. -/
private theorem finrank_vectorSpan_add_one_le [Fintype Y] (hY : Y.Nonempty) :
    finrank ℝ (vectorSpan ℝ Y) + 1 ≤ Fintype.card Y := by
  have : Nonempty Y := hY.to_subtype
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card Y = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_pos.ne'
  have := finrank_vectorSpan_range_le ℝ (Subtype.val : Y → E) hn
  rw [Subtype.range_coe] at this
  omega

end Dependencies

/-! ### The combined integer inequality -/

/-- Stresses on a cone over a rigid base, in the integer form used by
the face-link stress theorem. Let `Y ⊂ E` be finite and nonempty with direction `U = W_Y`, let `B_Y`
be a framework on `Y` with `Row(B_Y) = Eq(Y)`, and let `w_1, …, w_q ∈ E \ Y` be distinct. For the
cone framework `H = B_Y ∪ {{v, w_i} : v ∈ Y, 1 ≤ i ≤ q}`,
`dim S(B_Y) + (|Y| - dim U - 1)(q - (d_E - dim U)) ≤ dim S(H)` in `ℤ`. -/
theorem finrank_stressSpace_cone_ge [FiniteDimensional ℝ E] {Y : Set E} (hY : Y.Finite)
    (hYne : Y.Nonempty) {BY : Set (Sym2 E)} (hBY : ∀ e ∈ BY, ∀ z ∈ e, z ∈ Y)
    (hrow : rowspace BY = eqLoads Y) {q : ℕ} (w : Fin q → E) (hw : Function.Injective w)
    (hwY : ∀ i, w i ∉ Y) :
    (Module.finrank ℝ (stressSpace BY) : ℤ) +
        ((Y.ncard : ℤ) - Module.finrank ℝ (vectorSpan ℝ Y) - 1) *
          ((q : ℤ) - ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ (vectorSpan ℝ Y))) ≤
      (Module.finrank ℝ (stressSpace (BY ∪ {e | ∃ v ∈ Y, ∃ i, e = s(v, w i)})) : ℤ) := by
  have := hY.fintype
  obtain ⟨y₀, hy₀⟩ := hYne
  set L := LinearMap.ker (affDepMap Y hy₀)
  set K := LinearMap.ker (transDepMap Y w y₀)
  have hcore := finrank_stressSpace_add_le_cone hBY hrow hw hwY (dualCore L K) fun σ hσ => by
    obtain ⟨hcol, hrow'⟩ := mem_dualCore.1 hσ
    exact sum_barRow_cone_mem_eqLoads hy₀ σ (fun i => (mem_ker_affDepMap hy₀).1 (hcol i))
      fun v => mem_ker_transDepMap.1 (hrow' v)
  have ha := le_finrank_dualCore L K
  have hL := finrank_ker_affDepMap_ge hy₀
  have hK := finrank_ker_transDepMap_ge (Y := Y) w y₀
  have hpos := finrank_vectorSpan_add_one_le ⟨y₀, hy₀⟩ (Y := Y)
  have hcard : Fintype.card Y = Y.ncard :=
    (Nat.card_eq_fintype_card (α := Y)).symm.trans (Nat.card_coe_set_eq Y)
  rw [← hcard]
  set a : ℤ := (Fintype.card Y : ℤ) - finrank ℝ (vectorSpan ℝ Y) - 1
  set b : ℤ := (q : ℤ) - ((finrank ℝ E : ℤ) - finrank ℝ (vectorSpan ℝ Y))
  have ha0 : 0 ≤ a := by omega
  have hab : a * b ≤ (finrank ℝ L : ℤ) * finrank ℝ K := by
    rcases le_or_gt b 0 with hb | hb
    · exact (mul_nonpos_of_nonneg_of_nonpos ha0 hb).trans (by positivity)
    · calc a * b ≤ (finrank ℝ L : ℤ) * b := mul_le_mul_of_nonneg_right hL hb.le
        _ ≤ (finrank ℝ L : ℤ) * finrank ℝ K := mul_le_mul_of_nonneg_left hK (by positivity)
  have hcore' : ((finrank ℝ (stressSpace BY) : ℕ) : ℤ) + (finrank ℝ (dualCore L K) : ℤ) ≤
      (finrank ℝ (stressSpace (BY ∪ {e | ∃ v ∈ Y, ∃ i, e = s(v, w i)})) : ℤ) := by
    exact_mod_cast hcore
  have ha' : ((finrank ℝ L * finrank ℝ K : ℕ) : ℤ) ≤ (finrank ℝ (dualCore L K) : ℤ) := by
    exact_mod_cast ha
  push_cast at ha'
  linarith

end KalaiD5
