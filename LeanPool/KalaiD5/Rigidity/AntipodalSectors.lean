/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Antipodal

/-!
# The sector count and even equilibrium loads

Both counts choose one element from each orbit of a fixed-point-free involution
(`exists_transversal_of_involutive`), so that the orbit set is a transversal `H` and the counted
set has `2 |H|` elements (`ncard_eq_two_mul_of_transversal`).

* Sector count: for an antipodal framework `B`, signed extension identifies `ℝ^(H)` with the odd
  weights `O` (`IsAntipodal.range_signedExt`), so `2 dim O = |B|`; the equilibrium map sends `O`
  onto `Row(B) ∩ L^ev(E)` (`IsAntipodal.map_equilibriumMap_oddWeights`) with kernel `S^-(B)`.
  Rank-nullity gives `2 dim S^-(B) + 2 dim (Row(B) ∩ L^ev(E)) = |B|`, that is
  `dim S^-(B) = b - dim (Row(B) ∩ L^ev(E))` with `|B| = 2b`, stated without subtraction.
* Even equilibrium loads: for `X` finite, `-X = X`, `0 ∉ X` and `W_X = E`, an even load supported
  on `X` has zero moment automatically (`moment_eq_zero_of_mem_evenLoads`); symmetrization
  `g ↦ g - J g` identifies loads on a transversal `H` with even loads on `X`; and the force map
  onto `E` is surjective. Rank-nullity gives `2 dim (Eq(X) ∩ L^ev(E)) + 2 d = d |X|`.

Everything here is general linear algebra over an arbitrary real vector space.
-/

@[expose] public section

open Module

namespace KalaiD5

/-! ### Transversals of a fixed-point-free involution -/

/-- A set `S` closed under an involution `σ` without fixed points in `S` has a transversal: a
subset `H` meeting each orbit `{a, σ a}` in exactly one point. -/
theorem exists_transversal_of_involutive {α : Type*} {σ : α → α} (hσ : Function.Involutive σ)
    {S : Set α} (hS : ∀ a ∈ S, σ a ∈ S) (hfix : ∀ a ∈ S, σ a ≠ a) :
    ∃ H ⊆ S, (∀ a ∈ H, σ a ∉ H) ∧ ∀ a ∈ S, a ∈ H ∨ σ a ∈ H := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨∅, Set.empty_subset _, by simp, fun a => isEmptyElim a⟩
  let r : α → α := fun a => Classical.epsilon (· ∈ ({a, σ a} : Set α))
  have hr : ∀ a, r a = a ∨ r a = σ a := fun a =>
    Classical.epsilon_spec (p := (· ∈ ({a, σ a} : Set α))) ⟨a, Set.mem_insert _ _⟩
  have hrσ : ∀ a, r (σ a) = r a := fun a => by
    change Classical.epsilon (· ∈ ({σ a, σ (σ a)} : Set α)) =
      Classical.epsilon (· ∈ ({a, σ a} : Set α))
    rw [hσ a, Set.pair_comm]
  refine ⟨{a ∈ S | r a = a}, fun a ha => ha.1, ?_, fun a ha => ?_⟩
  · rintro a ⟨haS, ha⟩ ⟨-, hσa⟩
    exact hfix a haS (hσa.symm.trans ((hrσ a).trans ha))
  · rcases hr a with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨hS a ha, (hrσ a).trans h⟩

/-- A finite set with a transversal `H` of a fixed-point-free involution has `2 |H|` elements. -/
theorem ncard_eq_two_mul_of_transversal {α : Type*} {σ : α → α} (hσ : Function.Involutive σ)
    {S H : Set α} (hfin : S.Finite) (hHS : H ⊆ S) (hS : ∀ a ∈ S, σ a ∈ S)
    (hH : ∀ a ∈ H, σ a ∉ H) (hcov : ∀ a ∈ S, a ∈ H ∨ σ a ∈ H) :
    S.ncard = 2 * H.ncard := by
  have hU : S = H ∪ σ '' H := by
    ext a
    constructor
    · intro ha
      rcases hcov a ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨σ a, h, hσ a⟩
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact hHS h
      · exact hS b (hHS hb)
  have hd : Disjoint H (σ '' H) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨b, hb, rfl⟩
    exact hH b hb ha
  have hHfin := hfin.subset hHS
  rw [hU, Set.ncard_union_eq hd hHfin (hHfin.image σ),
    Set.ncard_image_of_injective _ hσ.injective, two_mul]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The sector count -/

namespace IsAntipodal

variable {B : Set (Sym2 E)}

omit [Module ℝ E] in
/-- Signed extension from a transversal `H` of bar negation maps `ℝ^(H)` onto the odd weights. -/
theorem range_signedExt (hB : IsAntipodal B) {H : Set (Sym2 E)} (hHB : H ⊆ B)
    (hH : ∀ e ∈ H, e.map Neg.neg ∉ H) (hcov : ∀ e ∈ B, e ∈ H ∨ e.map Neg.neg ∈ H) :
    LinearMap.range (hB.signedExt hHB) = oddWeights B := by
  classical
  refine le_antisymm ?_ fun ω hω => ?_
  · rintro _ ⟨ω, rfl⟩
    exact hB.sub_weightNeg_mem_oddWeights _
  have hω' := hB.mem_oddWeights_iff.1 hω
  refine ⟨Finsupp.comapDomain (Set.inclusion hHB) ω (Set.inclusion_injective hHB).injOn, ?_⟩
  ext ⟨e, he⟩
  rw [hB.signedExt_apply hHB hH]
  split_ifs with h h'
  · rw [Finsupp.comapDomain_apply]
  · rw [Finsupp.comapDomain_apply]
    have h2 := hω' ⟨e.map Neg.neg, hB.map_neg_mem e he⟩
    rw [show hB.barNeg ⟨e.map Neg.neg, hB.map_neg_mem e he⟩ = ⟨e, he⟩ from
      Subtype.ext (map_neg_map_neg e)] at h2
    rw [h2]
  · exact ((hcov e he).elim h h').elim

omit [Module ℝ E] in
/-- The odd weights of a finite antipodal framework have dimension `|B| / 2`. -/
theorem finrank_oddWeights (hB : IsAntipodal B) (hfin : B.Finite) :
    2 * finrank ℝ (oddWeights B) = B.ncard := by
  obtain ⟨H, hHB, hH, hcov⟩ := exists_transversal_of_involutive
    (σ := Sym2.map (Neg.neg : E → E)) map_neg_map_neg hB.map_neg_mem hB.map_neg_ne
  have := (hfin.subset hHB).fintype
  rw [ncard_eq_two_mul_of_transversal (σ := Sym2.map (Neg.neg : E → E)) map_neg_map_neg hfin hHB
    hB.map_neg_mem hH hcov, ← hB.range_signedExt hHB hH hcov,
    LinearMap.finrank_range_of_inj (hB.signedExt_injective hHB hH), Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The equilibrium map sends the odd weights onto `Row(B) ∩ L^ev(E)`. -/
theorem map_equilibriumMap_oddWeights (hB : IsAntipodal B) :
    (oddWeights B).map (equilibriumMap B) = rowspace B ⊓ evenLoads := by
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨ω, hω, rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [← range_equilibriumMap]
      exact LinearMap.mem_range_self _ _
    · have hα : hB.weightNeg ω = -ω := by
        ext e
        rw [weightNeg_apply, hB.mem_oddWeights_iff.1 hω e, Finsupp.neg_apply]
      rw [← loadNeg_eq_neg_iff, ← hB.equilibriumMap_weightNeg, hα, map_neg]
  obtain ⟨hrow, hev⟩ := Submodule.mem_inf.1 hf
  rw [← range_equilibriumMap] at hrow
  obtain ⟨ω, rfl⟩ := hrow
  refine ⟨(1 / 2 : ℝ) • (ω - hB.weightNeg ω),
    Submodule.smul_mem _ _ (hB.sub_weightNeg_mem_oddWeights ω), ?_⟩
  rw [map_smul, map_sub, hB.equilibriumMap_weightNeg, loadNeg_eq_neg_iff.2 hev, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

/-- Sector count: for a finite antipodal framework,
`2 dim S^-(B) + 2 dim (Row(B) ∩ L^ev(E)) = |B|`. With `|B| = 2b` this is
`dim S^-(B) = b - dim (Row(B) ∩ L^ev(E))`. -/
theorem finrank_negStressSpace (hB : IsAntipodal B) (hfin : B.Finite) :
    2 * finrank ℝ (negStressSpace B) + 2 * finrank ℝ ↥(rowspace B ⊓ evenLoads) = B.ncard := by
  have := hfin.fintype
  set T := equilibriumMap B ∘ₗ (oddWeights B).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have hrange : LinearMap.range T = rowspace B ⊓ evenLoads := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hB.map_equilibriumMap_oddWeights]
  have hker : finrank ℝ (LinearMap.ker T) = finrank ℝ (negStressSpace B) := by
    rw [LinearMap.ker_comp, (Submodule.equivMapOfInjective _ (oddWeights B).injective_subtype
      _).finrank_eq, Submodule.map_comap_subtype, negStressSpace, stressSpace, inf_comm]
  rw [hrange, hker] at h1
  rw [← hB.finrank_oddWeights hfin, ← h1]
  ring

end IsAntipodal

/-! ### Even equilibrium loads -/

/-- `J` sends a single load at `y` to the opposite single load at `-y`. -/
theorem loadNeg_single (y w : E) : loadNeg (Finsupp.single y w) = Finsupp.single (-y) (-w) := by
  rw [loadNeg, LinearMap.neg_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.single_neg]

/-- The symmetrization `g - J g` is `x ↦ g(x) + g(-x)`. -/
theorem sub_loadNeg_apply (g : E →₀ E) (x : E) : (g - loadNeg g) x = g x + g (-x) := by
  rw [Finsupp.sub_apply, loadNeg_apply, sub_neg_eq_add]

/-- The symmetrization `g - J g` is even. -/
theorem sub_loadNeg_mem_evenLoads (g : E →₀ E) : g - loadNeg g ∈ evenLoads := by
  rw [mem_evenLoads_iff]
  intro x
  rw [sub_loadNeg_apply, sub_loadNeg_apply, neg_neg, add_comm]

/-- An even load has zero moment: the terms at `x` and
`-x` cancel. -/
theorem moment_eq_zero_of_mem_evenLoads {f : E →₀ E} (hf : f ∈ evenLoads) (φ ψ : Dual ℝ E) :
    f.sum (fun x v => φ x * ψ v - ψ x * φ v) = 0 := by
  have hmap : f.mapDomain Neg.neg = f := by
    ext x
    rw [mapDomain_neg_apply, mem_evenLoads_iff.1 hf]
  have h := congrArg (fun g : E →₀ E => g.sum (fun x v => φ x * ψ v - ψ x * φ v)) hmap
  rw [Finsupp.sum_mapDomain_index_inj neg_injective] at h
  have key : (f.sum fun x v => φ (-x) * ψ v - ψ (-x) * φ v) =
      -f.sum (fun x v => φ x * ψ v - ψ x * φ v) := by
    simp only [Finsupp.sum, ← Finset.sum_neg_distrib, map_neg]
    exact Finset.sum_congr rfl fun x _ => by ring
  linarith

/-- In a real vector space, `-x = x` forces `x = 0`. -/
private theorem eq_zero_of_neg_eq {x : E} (h : -x = x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Even equilibrium loads: for a finite `X ⊆ E` with `-X = X`,
`0 ∉ X` and `W_X = E`, `2 dim (Eq(X) ∩ L^ev(E)) + 2 d_E = d_E |X|`, i.e.
`dim (Eq(X) ∩ L^ev(E)) = d_E |X| / 2 - d_E`. Finite-dimensionality of `E` follows from the
hypotheses. -/
theorem finrank_eqLoads_inf_evenLoads {X : Set E} (hX : X.Finite) (hneg : ∀ x ∈ X, -x ∈ X)
    (h0 : (0 : E) ∉ X) (hspan : vectorSpan ℝ X = ⊤) :
    2 * finrank ℝ ↥(eqLoads X ⊓ evenLoads) + 2 * finrank ℝ E = finrank ℝ E * X.ncard := by
  classical
  have : FiniteDimensional ℝ E := by
    have h := finiteDimensional_vectorSpan_of_finite ℝ hX
    rw [hspan] at h
    exact Module.Finite.equiv Submodule.topEquiv
  obtain ⟨H, hHX, hH, hcov⟩ := exists_transversal_of_involutive (σ := (Neg.neg : E → E))
    neg_neg hneg fun x hx hxx => h0 (eq_zero_of_neg_eq hxx ▸ hx)
  have hcard := ncard_eq_two_mul_of_transversal (σ := (Neg.neg : E → E)) neg_neg hX hHX hneg hH
    hcov
  have := (hX.subset hHX).fintype
  -- symmetrization identifies loads on `H` with even loads on `X`
  set V : Submodule ℝ (E →₀ E) := Finsupp.supported E ℝ X ⊓ evenLoads
  set S : ↥(Finsupp.supported E ℝ H) →ₗ[ℝ] (E →₀ E) :=
    (LinearMap.id - loadNeg) ∘ₗ (Finsupp.supported E ℝ H).subtype
  have hS : ∀ g x, S g x = (g : E →₀ E) x + (g : E →₀ E) (-x) := fun g x => sub_loadNeg_apply _ x
  have hSinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hgH := (Finsupp.mem_supported' ℝ _).1 g.2
    refine Subtype.ext (Finsupp.ext fun x => ?_)
    by_cases hx : x ∈ H
    · have := hS g x
      rw [hg, hgH _ (hH x hx), add_zero] at this
      exact this.symm
    · exact hgH x hx
  have hSrange : LinearMap.range S = V := by
    refine le_antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, rfl⟩
      have hgH := (Finsupp.mem_supported' ℝ _).1 g.2
      refine Submodule.mem_inf.2 ⟨(Finsupp.mem_supported' ℝ _).2 fun x hx => ?_,
        sub_loadNeg_mem_evenLoads _⟩
      rw [hS, hgH x fun h => hx (hHX h), hgH (-x) fun h => hx (neg_neg x ▸ hneg _ (hHX h)),
        add_zero]
    obtain ⟨hfX, hev⟩ := Submodule.mem_inf.1 hf
    have hfX' := (Finsupp.mem_supported' ℝ _).1 hfX
    refine ⟨⟨Finsupp.filter (· ∈ H) f, (Finsupp.mem_supported' ℝ _).2 fun x hx =>
      Finsupp.filter_apply_neg _ _ hx⟩, Finsupp.ext fun x => ?_⟩
    rw [hS]
    simp only [Finsupp.filter_apply]
    by_cases hx : x ∈ H
    · simp [hx, hH x hx]
    · by_cases hx' : -x ∈ H
      · simp [hx, hx', mem_evenLoads_iff.1 hev]
      · simp [hx, hx', hfX' x fun h => (hcov x h).elim hx hx']
  have hV : finrank ℝ V = H.ncard * finrank ℝ E := by
    rw [← hSrange, LinearMap.finrank_range_of_inj hSinj,
      (Finsupp.supportedEquivFinsupp H).finrank_eq, Module.finrank_finsupp,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  -- the force map
  set F : (E →₀ E) →ₗ[ℝ] E := Finsupp.lsum ℝ fun _ : E => (LinearMap.id : E →ₗ[ℝ] E)
  have hF : ∀ f, F f = f.sum (fun _ v => v) := fun f => Finsupp.lsum_apply ℝ _ f
  set T := F ∘ₗ V.subtype
  have hT : LinearMap.range T = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ?_
    rcases X.eq_empty_or_nonempty with hXe | ⟨x0, hx0⟩
    · have hv : v ∈ vectorSpan ℝ X := hspan ▸ Submodule.mem_top
      rw [hXe, vectorSpan_empty, Submodule.mem_bot] at hv
      exact ⟨0, by rw [map_zero, hv]⟩
    obtain ⟨y, hy⟩ : ∃ y, y ∈ H := (hcov x0 hx0).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    set g : ↥(Finsupp.supported E ℝ H) :=
      ⟨Finsupp.single y ((1 / 2 : ℝ) • v), Finsupp.single_mem_supported ℝ _ hy⟩
    refine ⟨⟨S g, hSrange ▸ LinearMap.mem_range_self S g⟩, ?_⟩
    change F (Finsupp.single y ((1 / 2 : ℝ) • v) - loadNeg (Finsupp.single y ((1 / 2 : ℝ) • v)))
      = v
    rw [loadNeg_single, map_sub, Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.id_apply,
      LinearMap.id_apply, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hVF : V ⊓ LinearMap.ker F = eqLoads X ⊓ evenLoads := by
    ext f
    simp only [V, Submodule.mem_inf, LinearMap.mem_ker, hF, mem_eqLoads_iff,
      Finsupp.mem_supported]
    constructor
    · rintro ⟨⟨hfX, hev⟩, hf0⟩
      refine ⟨⟨hfX, fun x => ?_, hf0, moment_eq_zero_of_mem_evenLoads hev⟩, hev⟩
      rw [hspan]
      exact Submodule.mem_top
    · rintro ⟨⟨hfX, -, hf0, -⟩, hev⟩
      exact ⟨⟨hfX, hev⟩, hf0⟩
  have hker : finrank ℝ (LinearMap.ker T) = finrank ℝ ↥(eqLoads X ⊓ evenLoads) := by
    rw [LinearMap.ker_comp, (Submodule.equivMapOfInjective _ V.injective_subtype _).finrank_eq,
      Submodule.map_comap_subtype, hVF]
  have : FiniteDimensional ℝ ↥(Finsupp.supported E ℝ H) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp H).symm
  have : FiniteDimensional ℝ V := by
    rw [← hSrange]
    exact LinearMap.finiteDimensional_range S
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  rw [hT, finrank_top, hker, hV] at h1
  rw [hcard]
  calc 2 * finrank ℝ ↥(eqLoads X ⊓ evenLoads) + 2 * finrank ℝ E
      = 2 * (finrank ℝ E + finrank ℝ ↥(eqLoads X ⊓ evenLoads)) := by ring
    _ = finrank ℝ E * (2 * H.ncard) := by rw [h1]; ring

end KalaiD5
