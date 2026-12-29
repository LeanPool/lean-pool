/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.Lefschetz
public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Iwahori.ExponentOfLabel
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.Main.SplitPlaceCount
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Character.WeylTrace

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Transfer of eigensystems between inner forms of a unitary group differing at a
real place. It is shown here only that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), for n odd and with a cuspidal type at one split
place. The proof compares two finite counts, without stabilisation. Source: Harris and Labesse,
Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse, Changement
de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The topological
trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math. 132 (1974).

Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish (known
result; see Lib.Shimura.TraceFormula.MarkedEqDefinite).

This file: Regular test function with cuspidal type that does not kill the given vector. Eigensystem
of a definite form occurs in each Hodge weight for signature (1,n-1). Lagrangians exist; PEL data
with odd theta group, good at the safe places. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

section

open NumberField Matrix Polynomial Submodule Set Subgroup Valued Fin Finset Fintype LinearMap
variable {E} [Field E] [NumberField E] [IsCMField E] {a 𝔑 W} [AddCommGroup.{0} W] [Module ℂ W]

/-- w₀ ≠ w₁, w₁ ∣ 𝔑, wBar₀, wBar₁ ∤ 𝔑; through `conjAtSplit`, K(𝔑) at w₀ lies in J ≤ GL_n(O_w₀),
at w₁ in I₁; χ satisfies `IsCuspidalType`; J acts on v ≠ 0 by χ, GL_n(O_w₁) trivially. -/
structure IsTestVector 𝔑 (π : Representation ℂ (GL (Fin a) (𝔸f E)) W) (v : W) (w₀ w₁ :
  SplitFinPlace E) {J} χ where
  places : w₀ ≠ w₁.val ∧ 𝔑 ∉ (star w₀.val).asIdeal ∧ 𝔑 ∈ w₁.val.asIdeal ∧ 𝔑 ∉ (star w₁.val).asIdeal
  level₀ : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₀) ≤ J ∧ J ≤ Kw _ _
  isCuspidalType : IsCuspidalType J χ
  level₁ : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₁) ≤ proIwahori
  ne_zero : v ≠ 0
  mem_levelSpace : v ∈ levelSpace (π.comp (conjAtSplit _)) J χ
  fixed : v ∈ levelSpace (π.comp (conjAtSplit w₁)) (Kw ..)

/-- Let 𝔑 ≠ 0, wBar ∤ 𝔑, K(𝔑) ∩ GL(E_w) ≤ ker χ ≤ J ≤ GL(O_w), z central, zt in `GUPlus`.
Some Hecke element b supported on Jzt sends K(𝔑)-fixed vectors to χ-eigenvectors, and Tz⁻¹bx
= y whenever T(jt·x) = χ(j)y for all j in J. -/
lemma exists_local_hecke_element (π : Representation ℂ _ W) {w J z} (c : J ≤ Kw ..) (χ :
  J →* ℂ) (hχ : ∀ g, conjAtSplit w g ∈ levelGU (Fin a) 𝔑 → ∃ h, χ ⟨g, h⟩ = 1) (hw :
  𝔑 ∉ (star w.val).asIdeal) t (cz : ∀ g, Commute g z)
  (o : z * conjAtSplit w t ∈ GUPlus E _) : let r (j : J) := conjAtSplit w j * (z * conjAtSplit w t)
  ∃ b : heckeAlgebra _ ℂ 𝔑, b.val ∈ spanOn ℂ (Set.range r) ∧
    b.val ∈ fixedToEigen (levelGU _ 𝔑) (conjAtSplit w) J χ ∧ ∀ {x} T y,
    (∀ j, T (π (conjAtSplit w (↑j * t)) x) = χ j • y) → (T * π z⁻¹) (π.asAlgebraHom b x) = y := by
  intro r; simp_rw [Subtype.exists, bex_def]; have n j : χ j ≠ 0 := (χ.toHomUnits j).ne_zero
  let L : OpenSubgroup (type_of% t) := ⟨_, isOpen_comap_conjAtSplit (by bound : 𝔑 ≠ 0)⟩
  let U := (L ⊓ L.comap (MulAut.conj t⁻¹) (IsTopologicalGroup.continuous_conj _)).subgroupOf J
  have := U.fintypeOfIndexNeZero ((isCompact_Kw _).relIndex_ne_zero
    (L ⊓ _).isOpen' ∘ relIndex_eq_zero_of_le_right c); let f j := (χ j * this.card)⁻¹
  refine ⟨∑ q : _ ⧸ U, f q.out • .single (r q.out) 1, (fun H ↦ .symm ⟨H, mem_heckeAlgebra hw H.1
    (fun | _, ⟨j, rfl⟩ => ⟨mul_mem ⟨by
    simp, (conjAtSplit_mem_intGL_iff.2 (c j.property)).isIntMatrix_inv⟩
    o, by simp_all [r]⟩) fun _ _ _ _ _ x l ↦ ((hχ _ l.property).2 ▸ H.2.1 x _ :)⟩)
    ⟨sum_smul_mem _ _ (by
    aesop (add simp spanOn)),
    fun _ _ _ π _ h ↦ ?_, by simp_all [f, r, ← smul_assoc, (cz _).left_comm]⟩⟩
  simpa [r, heckeFun] using heckeFun_mem_levelSpace (χ' := χ.domRestrict ⊤) (π := π.comp
    (.domRestrict ..)) (toFinite _) (fun _ k ↦ by simp [f, (hχ k k.property.1).2]) (by
    simp [*, field])
    (map_mem_levelSpace_of_commute (fun k : U ↦ by simpa using h ⟨_, k.property.2⟩) fun _ ↦
        (cz _).map π)

/-- Let φ be K(𝔑)-fixed with `IsTestVector`, c a Hecke element supported on similitudes trivial at
w₁, cφ = φ. For some Hecke element b and all m ≥ 1: (bc)^m φ ≠ 0, (bc)^m is regular, and sends
K(𝔑)-fixed vectors to χ-eigenvectors of J at w₀. -/
lemma exists_test_function {w₀ w₁ J χ π} {φ : W} (h₂ : φ ∈ levelSpace π (levelGU (Fin a) 𝔑)) :
  IsTestVector 𝔑 π φ _ w₁ χ → ∀ {c : heckeAlgebra _ ℂ 𝔑}, c.val ∈ spanOn ℂ (GU E _ ⊓ (dualComponent
  w₁).ker).carrier → π.asAlgebraHom c φ = φ → ∃ b, ∀ m, π.asAlgebraHom ((b * c) ^ m).val
  φ ≠ 0 ∧ let f := (b * c) ^ (m + 1); IsRegularHecke f ∧ ↑f ∈ fixedToEigen (levelGU _ 𝔑)
    (conjAtSplit w₀) J χ := fun ⟨⟨h, n₀, n₁, hw₁'⟩, ⟨hK, hJ⟩, _, M, h₁, h₃, h₄⟩ c hc hv ↦ by
  let ρ := Rep.of (smoothVectorRep (π.comp (conjAtSplit w₁))); have ⟨t, ht, I⟩ :=
    exists_iwahoriHeckeHom_injective ρ (v_uniformizer _)
  have ⟨N, n, hz⟩ := exists_forall_mul_mem_Ô (conjAtSplit _ (diagGL t)).inv.uncurry
  have ⟨b₀, u₀, a₀⟩ := exists_local_hecke_element π hJ χ (fun g hg ↦
    ⟨hK hg, smul_left_injective _ h₁ ((h₃ _).symm.trans (h₂ ⟨_, hg⟩))⟩) n₀ 1 .one_right (by simp)
  obtain ⟨b₁, u₁, a₁⟩ := exists_local_hecke_element π (z :=
    (.scalar _ (principalIdele (.mk0 N (mod_cast n))))⁻¹) (sep_subset ..) 1 (by simpa) hw₁' _
    (by simp [commute_scalar_GL]) ⟨mul_mem ⟨N * N, by simpa, 1, gram_inv_of_gram_eq (by
    simp [smul_one_eq_diagonal, -map_natCast])⟩ (by simp), by simpa [← nsmul_eq_mul'] using! hz⟩
  have o := spanOn.mul u₀ hc (forall_mem_range.2 fun _ _ ↦ Subgroup.mul_mem _ (by
    simp [dualComponent, evalAt_conjAtSplit_of_ne _ h.symm (by grind [star_star])]))
  have C : Commute (b₀ * c) _ := Subtype.ext (Commute.span_left (Set.forall_mem_image.2 fun _ h ↦
    .span_right (by simp (maxDischargeDepth := 3) [commute_conjAtSplit h, commute_scalar_GL]) _ u₁)
    _ o)
  have d := spanOn.mul (D'' := {g | ∃ s, StrictMono (v <| s · |>.val) ∧
    ∃ k l : proIwahori, dualComponent _ g = k.val * diagGL s * l.val}) u₁ o
    (fun | _, ⟨j, rfl⟩, g, p => ⟨(.mk0 N (mod_cast n) * t ·), by
       simpa [StrictMono, _root_.pos_iff_ne_zero, n], j, 1, by
       simp [↓map_mul, ↓dualComponent_conjAtSplit, ↓MonoidHom.mem_ker.1 p.2,
       dualComponent, invTransposeGL, Equiv.symm, Units.ext_iff, Matrix.map_natCast, map_zero]⟩)
  use b₁ * b₀, mul_assoc b₁ .. ▸ fun m ↦ ⟨(?_ : _ ∈ (levelSpace (π.comp (conjAtSplit w₁))
    proIwahori).carrier \ {0}).2, fun y x hy ↦ ?_, fun _ _ _ _ _ h ↦ ?_⟩
  · induction m with
    | zero => simpa [*] using (h₄ ⟨·, ·.1⟩)
    | succ m ih =>
      simpa [pow_succ', ((C.mul_right rfl).pow_right _).right_comm, hv, -SubmonoidClass.coe_pow,
      -mem_levelSpace, by simpa using a₀.2 1 φ (by simpa using h₃)] using (Submodule.subtype _ ∘ₗ
      compactMean ρ.ρ proIwahori).exists_extend.elim fun T e ↦
      ⟨a₁.1 ((_ : heckeAlgebra ..).property.2 h₂),
      ne_zero_of_map ((a₁.2 T _ fun j ↦ by simpa using! congr($e (ρ (j * _) ⟨_, _⟩))).trans_ne (mt
      ((injective_iff_map_eq_zero _).1 I ⟨⟨_, .mono (isOpen_proIwahori.mem_nhds (one_mem _))
        (fun g hg ↦ by
        change (π (conjAtSplit w₁ g)) ((π.asAlgebraHom ↑((b₁ * (b₀ * c)) ^ m)) φ) =
          (π.asAlgebraHom ↑((b₁ * (b₀ * c)) ^ m)) φ
        simpa only [MonoidHom.one_apply, one_smul, MonoidHom.comp_apply] using ih.1 ⟨g, hg⟩)⟩,
        (Subtype.ext <| ih.1 ·)⟩ ∘
          Subtype.ext ∘ Submodule.coe_eq_zero.1) (ih.2 congr($(·)))))⟩
  · obtain ⟨g, ⟨t, ht, k, l, h⟩, e⟩ := spanOn.exists_mem_of_cosetFn_ne_zero
      (m.rec (by simpa) fun _ ↦
      (spanOn.mul · d (by exact fun _ ⟨t, ht, k, l, h⟩ _ ⟨s, hs, k', l', _⟩ ↦
      (exists_unipotent_conj_mem_proIwahori hs.monotone (l * k').property).elim fun x ⟨hx, H⟩ ↦
      ⟨t * s, by simpa using! ht.mul hs, k * ⟨_, conj_unitriangular_mem_proIwahori ht.monotone hx⟩,
      ⟨_, H⟩ * l', by simp [*, mul_assoc]⟩)) : _ ^ (m + 1) ∈ _) hy
    choose c _ d hd e using exists_twisted_conj_diag ht 1 (by simp) continuous_id (⟨·,
      rfl⟩) (Set.mul_mem_mul (Set.mul_mem_mul k.property rfl) (mul_mem l.property
      (M (conjAtSplit_dualComponent hw₁' (QuotientGroup.eq.1 e)).1)))
    erw [← separable_map (algebraMap _ (LocField w₁.val)), ← charpoly_map, ← charpoly_transpose,
      ← charpoly_units_conj' (_ * c), show _ * (dualComponent _ (toFinGL y⁻¹)).val * _ =
      _ by simpa [mul_assoc, h] using congr($(e).val), charpoly_diagonal,
      separable_prod_X_sub_C_iff]
    exact .of_comp (f :=
      v) (.subst (by simpa [funext_iff] using v_diag_eq_one_of_mem_proIwahori hd) ht.injective)
  · erw [pow_succ', ← C, mul_assoc, mul_assoc, map_mul]; use a₀.1 ((c * _).property.2 h)

attribute [-simp] univ_val_map

private lemma rootCoeffEval_X_zero {a : ℕ} [NeZero a] {R : Type} [CommRing R] (ha : Odd a)
    (r : Fin a → R) : @rootCoeffEval a _ _ (Finset.univ.val.map r) (.X 0) =
      -Finset.univ.prod r := by
  simp [ha, rootCoeffEval, coeff_zero_eq_eval_zero, eval_prod, prod_neg]

private lemma occursInWeight_of_testVector {E W : Type} [Field E] [CMType E]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] {a d₀ : ℕ} [NeZero a]
    [HasQuadSubfield d₀ E] (ha : Odd a) (i : QuadField d₀ →+* E) (σ : E →+* ℂ)
    (l : (E →+* ℂ) → Fin a → ℕ) (m : ℕ) (j : Fin a)
    {ξ : Representation ℂ (GL (Fin a) E) W} :
    let p (τ : E →+* ℂ) := τ.comp i = σ.comp i
    let q (τ : E →+* ℂ) := ite (p τ) (genericSchur (l τ)) ((-.X 0) ^ m)
    let d := m * (a - 1 + a * (numInfPlaces E - 1)) + l σ j
    (∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ τ, rootCoeffEval (y.val.charpoly.map τ).roots (q τ)) →
    ∀ [Ψ : CMBase E] {𝔑 w₀ w₁ J χ φ} {θ : SafePlace 𝔑 → ℕ → ℂ},
      Ψ.Φ v₀ = σ → (∀ v ≠ v₀, (Ψ.Φ v).comp i ≠ (Ψ.Φ v₀).comp i) →
      IsNeat (Fin a) 𝔑 → IsTestVector 𝔑 (rightRegular ..) φ w₀ w₁ (J := J) χ →
      φ ∈ definiteForms 𝔑 ξ →
      (∀ w j, (rightRegular ..).asAlgebraHom (heckeSum _ ℂ w.val j) φ = θ w j • φ) →
      OccursInWeight a (∑ τ, (q τ).totalDegree).succ θ d := by
  intro p q d V Ψ 𝔑 w₀ w₁ J χ φ θ h hΨ hN hs hφ hEigen s c e H
  have hl {R} [CommRing R] (r : Fin a → R) := rootCoeffEval_X_zero ha r
  have A L := List.prod_hom_rel L (f := tauHecke) (g := ↿θ) (r := fun x t ↦
    ↑x ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier ∧
    (rightRegular ℂ ..).asAlgebraHom x.val φ = t • φ) ⟨subset_span ⟨1, by bound⟩, by simp⟩
    fun p _ _ h ↦ ⟨spanOn.mul tau_mem_spanOn h.1 fun _ ⟨U, Q⟩ ↦ Q ▸ fun _ ↦ Subgroup.mul_mem _
    ⟨(heckeIsogeny_mem_GUPlus ..).1, by clear * - hs; simp only [ne_eq, dualComponent,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.ker_mulEquiv_comp, MonoidHom.ker_toSubmonoid,
      heckeIsogeny, MonoidHom.coe_comp, RingHom.toMonoidHom_eq_coe, Function.comp_apply,
      map_inv, map_pow, SetLike.mem_coe, MonoidHom.mem_mker, map_mul]; erw
    [evalAt_centralScalar_of_ne, evalAt_conjAtSplit_of_ne] <;> simp <;> grind only [IsSafe,
    below_star, star_star, hs.places]⟩, by simp [tauHecke, *, smul_smul, mul_comm]; rfl⟩
  let f : heckeAlgebra (Fin a) ℂ 𝔑 := ∑ L ∈ s, c L • (L.map tauHecke).prod
  have hf : f.val = ∑ L ∈ s, c L •
      ((L.map tauHecke).prod : heckeAlgebra (Fin a) ℂ 𝔑).val := by
    change (heckeAlgebra (Fin a) ℂ 𝔑).val (∑ L ∈ s, c L • (L.map tauHecke).prod) = _
    simp only [map_sum, map_smul, Subalgebra.val_apply]
  have support : f.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier := by
    rw [hf]
    exact Submodule.sum_mem _ fun L hL ↦ Submodule.smul_mem _ (c L) (A L).1
  have eigenvalue : (rightRegular ℂ ..).asAlgebraHom f φ = φ := by
    change (rightRegular ℂ ..).asAlgebraHom f.val φ = φ
    rw [hf, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, (A _).2, smul_smul, ← sum_smul, e, one_smul]
  obtain ⟨b, hb⟩ := exists_test_function hφ.2 hs support eigenvalue
  have T := trace_definiteForms ξ hN; cases T 1 1
  refine ((definiteForms.rep 𝔑 ξ _).isNilpotent_iff_charpoly.2
    ((charpoly_eq_mul_of_trace_pow_add _ ∅ (·) ?_).trans
    (by simp only [Finset.prod_empty, mul_one]; exact charpoly_zero))).elim fun _ k ↦
      (hb _).1 congr($((map_pow ..).trans k) ⟨_, hφ⟩)
  rintro ⟨⟩ <;> simp only [↓toMatrix_pow, pow_zero, toMatrix_one, one_classical,
    Matrix.trace_one, Finset.sum_const, Finset.card_empty, zero_nsmul, add_zero, ← map_pow, ←
    trace_eq_matrix_trace, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, map_zero, trace_zero, Finset.sum_empty]
  cases (hb ‹_›).2; rw [pow_succ, ← mul_assoc] at *; choose K L using H _ ‹_›
  let w P (k : Fin a) :=
    ((Lagrange.basis Finset.univ (numberedRoots σ P) k).comp (X * C (numberedRoots σ P k)) * ∏ s,
    rootCoeffEval (lieRoots P (numberedRoots σ P k) s) (q s)).lcoeff ℂ d / #{i | l σ j = l σ i}
  rw [(T _ w).2.2 ‹_› fun y _ ↦ ?_, ← sum_countTerm_marked_eq_definite hN (by simpa) ‹_›
    hs.isCuspidalType ‹_› _ (fun polarity ↦ by
      by_cases p : polarity
      · rw [show polarity = True from propext (by simp [p])]
        exact K 1
      · rw [show polarity = False from propext (by simp [p])]
        exact (T _ 1).2.1)]
  · erw [finsum_countTerm_eq_sum w (K 1), ← (K 1).toFinset.sum_coe_sort]
    simp only [w, ← h, mul_div, ← sum_div, div_eq_zero_iff]
    refine .inl (map_prod_rootCoeffEval_eq_zero (ι := Fin (∑ σ, (q σ).totalDegree).succ) ?_
      algebraicIndependent_emb (by simp [lieRoots, IsAlgClosed.card_roots_eq_natDegree])
      (dotProductBilin ℂ ℂ _ ∘ₗ (lcoeff ..).compLeft _ ∘ₗ mulLeft ..) ?_)
    · intro σ
      rw [Fintype.card_fin]
      exact (Finset.single_le_sum (fun i _ ↦ Nat.zero_le ((q i).totalDegree))
        (Finset.mem_univ σ)).trans (Nat.le_succ _)
    · intro α
      have vanishes := L α
      erw [finsum_countTerm_eq_sum _ (K 1), ← (K 1).toFinset.sum_coe_sort] at vanishes
      simpa [localTerm, dotProduct, LinearMap.compLeft_apply] using vanishes
  · dsimp only [w]
    rw [← sum_div, ← map_sum, (?_ : Finset.univ.sum _ = C ((ξ y⁻¹).trace ℂ _) *
      ∑ i, X ^ (d - l σ j + l σ i))]
    · simp [d]
    · simp only [X_mul_C, d, Nat.add_sub_cancel, Nat.mul_add]
      have := sum_lagrange_smul_rootCoeffEval (l σ) (numberedRoots σ y.val.charpoly); subst h
      simp only [p, q, X_mul_C, smul_eq_mul, ← rootCoeffEval_map, Multiset.map_map,
        Function.comp_apply,
        comp_eq_aeval, ↓@prod_embeddings_eq_prod_pairs _ _ _ _ Ψ.toPlaceEmbedding, lieRoots,
        roots_eq_map_numberedRoots, IsLieRoot, mk_Φ, RCLike.star_def, ne_eq, ite_true_right,
        ↓roots_map_conjugate, InfinitePlace.mk_conjugate_eq, conjugate_ne_self, ite_false_right,
        (RingHom.injective _).eq_iff, ComplexEmbedding.conjugate_comp, prod_eq_mul_prod_subtype_ne
        _ v₀, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, forall_const, true_and, ite_not, map_pow,
        map_neg, prod_mul_distrib, prod_ite, prod_const_one, filter_ne', Finset.prod_const,
        Finset.mem_univ, card_erase_of_mem, card_univ, Fintype.card_fin, one_mul, neg_neg,
        mul_pow, ← mul_assoc, @Subtype.prop _ (· ≠ _), IsEmpty.forall_iff, not_false_eq_true,
        false_and, card_subtype_compl, card_unique, ← sum_mul, map_mul, map_prod, pow_add, ←
        mul_sum, *] at this ⊢; rw [this]; ring

/-- For a odd and E⁺ ≠ ℚ, the weight κ extends to ξ on GL_a(E), with xBar ∈ ℚ(√−d₀)^× acting by
s₀(x)^{−μ} sBar₀(x)^{−A}. For σ over s₀, a CM type with Φ(v₀) = σ alone over s₀ and neat
level, eigenvalues of test vectors in `definiteForms` occur in weights z + μ ≥ 0, z the
jumps of κ at σ.

Known result: Transfer of eigensystems between inner forms of a unitary group differing at a real
place. -/
lemma exists_occursInWeight {E} [Field E] [CMType E] {a d₀} [HasQuadSubfield d₀ E] (ha : Odd a) (i :
  QuadField d₀ →+* E) s₀ (κ : Weight E) : ∃ (ξ : Representation ℂ (GL (Fin a) E) _) (μ N : ℕ) (A : _
  → ℤ), A s₀ = μ ∧ (∀ y, (stdSpace E _).weightRep κ.1 κ.2 (entryConj y) = ξ y.val) ∧
  (∀ x : (QuadField
  d₀)ˣ, ξ (.scalar _ (star (x.map i))) = (∏ s, s x ^ (-A s)) • 1) ∧ ∀ σ, σ.comp i = s₀ → ∀ z ∈ jumps
  κ a σ, 0 ≤ z + μ ∧ ∀ [Ψ : CMBase E] {𝔑 w₀ w₁ J χ φ} {θ : SafePlace 𝔑 → ℕ → ℂ}, Ψ.Φ v₀ = σ →
  (∀ v ≠ v₀, (Ψ.Φ v).comp i ≠ (Ψ.Φ v₀).comp i) → IsNeat (Fin a) 𝔑 → IsTestVector 𝔑 (rightRegular ..)
  φ w₀ w₁ (J := J) χ → φ ∈ definiteForms 𝔑 ξ → (∀ w j, (rightRegular ..).asAlgebraHom (heckeSum _ ℂ
  w.val j) φ = θ w j • φ) → OccursInWeight a N.succ θ (z + μ).toNat := have := NeZero.of_pos ha.pos
  have hu :=
    eq_univ_of_card {star s₀, s₀} (by simp [NumberField.Embeddings.card, QuadField.finrank_K])
  let p := (.comp · i = s₀)
  have hs σ : (∀ x, σ (i x) = ite (p σ) (s₀ x) (star s₀ x)) ∧ (p (star σ) ↔ ¬p σ) := show _ ∧
    (star (σ.comp _) = _ ↔ _) by grind [Finset.mem_univ (σ.comp i), RingHom.comp_apply, star_star]
  let θ := MonoidHom.mk' (fun (z : GL (Fin a) E) σ ↦ ite (p σ) (z.map σ)
    (transposeGL (z⁻¹.map (star σ)))) (by simp +contextual [funext_iff, apply_ite, Units.ext_iff])
  let u σ (j : Fin a) := κ.2 (.mk σ) + (diagramWeight (rankAt (Fin a)) κ.1 (.mk σ, j.rev) + j)
  let k σ j := ite (σ = Φ (.mk σ)) (a - 1 - u σ j.rev) (u σ j)
  (Finite.exists_le (Int.natAbs ∘ k.uncurry)).elim fun m hm ↦ by
  choose l hm using fun σ j ↦ CanLift.prf (β := ℕ) (m + k σ j) (by grind [hm (σ, j)])
  let q σ := ite (p σ) (genericSchur (l σ)) ((-.X 0) ^ m)
  have hl {R} [CommRing R] (r : Fin a → R) := rootCoeffEval_X_zero ha r
  let ξ : _ →* _ := ⟨⟨fun z ↦ ((∏ σ : _ →+* ℂ, σ z⁻¹.val.det) ^ m • weylRep κ.1 κ.2
    (θ z ∘ Φ)).toLinAlgEquiv', by simp⟩, by simp [smul_smul, mul_pow, Pi.mul_comp]⟩
  have V y (h : y.val.charpoly.Separable) :
      (ξ y⁻¹).trace ℂ _ = ∏ σ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ) := by
    let r σ : Fin a ↪ _ := numberedRoots σ y.val.charpoly
    have hP := isRoot_numberedRoots h
    let x σ : _ ↪ ℂ := ⟨fun i ↦ ite (p σ) (r σ i.rev)⁻¹ (r (star σ) i), fun _ ↦ by grind⟩
    erw [← mul_left_inj' (prod_ne_zero_iff.2 fun v _ ↦
        det_vandermonde_ne_zero_iff'.2 (x (Φ v)).inj'),
      trace_mulVecLin_eq, trace_smul, smul_mul_assoc, trace_weylRep _ _ (by simp_all [θ, x, r,
         apply_ite, -coe_units_inv, -IsRoot.def, ← mem_spectrum_iff_isRoot_charpoly])]
    simp only [inv_inv, RingHom.map_det, RingHom.mapMatrix_apply, (y.val.map
      _).det_eq_prod_roots_charpoly, charpoly_map, prod_embeddings_eq_prod_pairs, ←
      Finset.prod_pow, val_rev, Nat.cast_add, smul_eq_mul, ← prod_mul_distrib,
      Function.Embedding.toFun_eq_coe]
    congr with v
    have (w : Fin a → ℤ) := by
      simpa [← add_sub_assoc, submatrix] using (det_submatrix_equiv_self (revPerm (n := a)) _).trans
        (det_zpow_add (hP (Φ v)) (1 - a) (a - 1 - w ·.rev))
    have S := (fun σ ↦ rootCoeffEval_genericSchur_mul_det (l σ) (r σ)) (ite (p (Φ v)) id star (Φ v))
    split at S <;> simp [k, u, r, roots_eq_map_numberedRoots, x, *, ← zpow_natCast, mul_zpow, q,
      vandermonde, det_zpow_add (hP _), -_root_.inv_zpow', _root_.inv_zpow] at S ⊢ <;> grind
  refine ⟨ξ, a * numInfPlaces E * m, ∑ σ, (q σ).totalDegree, (if · = s₀ then _ else -_),
    ite_eq_left rfl, fun y ↦ LinearMap.ext fun _ ↦ (stdSpace_weightRep_apply ..).trans ?_,
      fun x ↦ by
    simp +contextual [-prod_mul_distrib, -pow_ite, ξ, weylRep, fun v ↦ (by split <;> simp [θ, *,
      smul_one_eq_diagonal, ← map_inv] : (θ (.scalar _ (star (x.map i))) v).val = star s₀ x ^ ite (p
      v) 1 (-1 : ℤ) • 1), prod_embeddings_eq_prod_pairs, mul_comm (starRingEnd ℂ _ ^ (a : ℤ)), hs,
      schur_smul, Units.smul_def, smul_smul, ← zpow_natCast, ← _root_.zpow_mul, ← hu,
      ← zpow_sum_of_ne_zero, mul_zpow, ← zpow_add₀, -_root_.zpow_neg, mul_assoc]
    ring, fun σ ↦ Multiset.forall_mem_map_iff.2 ∘ ?_⟩
  · simp only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply, coe_units_inv,
      det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, prod_inv_distrib,
      prod_embeddings_eq_prod_pairs, ComplexEmbedding.conjugate_coe_eq, inv_pow, map_smul,
      MonoidHom.coe_mk, OneHom.coe_mk, fun v ↦ by
      simpa [mul_comm] using congr(Φ v (det $(y.property))),
      prod_const_one, one_pow, inv_one, one_smul, toLinAlgEquiv'_apply, ξ]
    rcongr; simp [θ, entryConj, invTransposeGL, transposeGL, @starRingEnd_apply E, apply_ite,
      Matrix.ite_apply, ← map_inv, inv_eq_left_inv y.property]
  · rintro rfl n o; let j := ite (σ = Φ (.mk σ)) id rev ⟨n, Finset.mem_range.1 o⟩
    let d := m * (a - 1 + a * (numInfPlaces E - 1)) + l σ j
    rw [show _ + _ =
      ↑d by simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Fintype.card_pos, Nat.cast_pred,
        hm, val_rev, diagramWeight_apply, Fintype.card_fin, Order.add_one_le_iff, is_lt,
        Nat.cast_sub, Nat.cast_one, d, k, u]; clear * - o; grind]
    clear_value ξ
    refine ⟨by simp, @fun Ψ 𝔑 w₀ w₁ J χ φ θ h hΨ hN hs hφ hEigen ↦ ?_⟩
    exact occursInWeight_of_testVector ha i σ l m j V h hΨ hN hs hφ hEigen

end

open NumberField InfinitePlace FractionalIdeal Algebra Ideal Nat AddSubgroup QuadField Quotient

attribute [local simp] xiForm map_ofNat RingOfIntegers.ext_iff mul_sub AddChar.map_sub_eq_div

/-- Existence of Lagrangians. For an alternating bimultiplicative pairing `e` on an abelian
group, every isotropic set lies in a subgroup equal to its own annihilator. -/
lemma exists_lagrangian {V G} [AddCommGroup V] [CommGroup G] (e : V → V → G) (l : ∀ x y z, e (x -
  y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y) (h : ∀ x, e x x = 1) S (i : IsChain (e · · =
  1) S) : ∃ Λ : AddSubgroup V, S ⊆ Λ ∧ ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, e x y = 1 := i.exists_maxChain.rec
  fun M ⟨hM, k⟩ ↦ have H x : x ∈ M ↔ ∀ y ∈ M, e x y = 1 := ⟨fun hx y ↦ by grind [hM.1 hx,
    h (x - y), div_eq_one], fun H ↦ hM.2 (hM.1.insert (by tauto)) (by simp) ▸ by simp⟩
  ⟨.ofSub M (hM.nonempty_iff.1 ⟨0⟩) (by grind [=_ sub_eq_add_neg, div_self']), k, H⟩

private lemma exists_polarization_multiple {E : Type} [Field E] [NumberField E] [IsCMField E]
    [StablyUnram E] [PlaceEmbedding E] (s : ℕ) (hs : 0 < s) :
    ∃ (ξ : E) (c : 𝓞 E), star ξ = -ξ ∧ (∀ v : InfinitePlace E, 0 < (Φ v ξ).im) ∧ (∀ u ∈ Ô E,
      ψf E (u * (ξ : E)) = 1) ∧ ∃ m ∈ differentIdeal ℤ (𝓞 E), (s * c - 1 : 𝓞 E) = m • ξ := by
  let F := maximalRealSubfield E
  obtain ⟨⟨C, p, -, _, b, -, -, h⟩, ⟨γ, -, i, k, -⟩, μ, e⟩ :=
    exists_hasFundDomain_toAdele (E := E), ‹StablyUnram E›.exists_i_c₀,
    IsDedekindDomain.exists_add_spanSingleton_mul_eq (@coeIdeal_le_one (𝓞 F) _ _ F _ _ (span
    {↑s})) (by simp [hs.ne']) (dual_ne_zero ℤ ℚ one_ne_zero)
  have one_mem := one_le.1 e.ge
  choose c a o e' using by simpa [mem_add, mem_singleton_mul, -Subtype.exists] using one_mem
  obtain ⟨⟨μ, hμ, rfl⟩, y, h, -⟩ := (coeIdeal_differentIdeal ..).ge (spanSingleton_le_iff_mem.1 ((
    le_div_iff_mul_le (by simp)).2 (e ▸ le_add_self))), h ((Φ · (a * γ / 2 / s) - ⟨0, C + C⟩), 0)
  let z : 𝓞 E := ⟨y, by simpa using! (b h).2⟩
  exact ⟨a * γ + ↑(s * (z - star z)), μ • γ * (z - star z) +
    c • 1, by simp [← coe_star_ringOfIntegers, k, mem_maximalRealSubfield_iff_star_eq.1,
    add_comm], fun v ↦ by
      have positive : (0 : ℝ) < s := by exact_mod_cast hs
      simp only [mul_sub, map_sub, map_mul, map_natCast, coe_star_ringOfIntegers, map_add,
        map_star_complex, RCLike.star_def, Complex.add_im, Complex.mul_im, Complex.sub_im,
        Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, Complex.conj_im, mul_neg,
        Complex.conj_re, sub_neg_eq_add, gt_iff_lt]
      linarith! [by simpa [field, positive.ne'] using (lt_add_of_le_of_pos
        ((Complex.im_le_norm _).trans (dist_pi_le_iff'.1 (b h).1 v)) p)],
    forall_ψf_mul_eq_one.2 fun e
    h ↦ (map_mul ..).subst (algebraMap_mem_Ô.2 (((mem_inv_iff (by simp)).1 ((
    coeIdeal_differentIdeal ..).le ⟨e, h, rfl⟩) _ (by apply_rules [smul_mem_dual_one (hx := o) ..,
    Submodule.add_mem, coe_mem_one, one_le_dual_one])).choose_spec.2.subst (Subtype.prop _))),
    γ * _, (differentIdeal_eq_differentIdeal_mul_differentIdeal ..).ge (mul_mem_mul (by simp [F])
    (mem_map_of_mem _ hμ)), by
    linear_combination (norm := (simp [smul_def]; ring!)) congr($(e').val - μ • a * $i)⟩

private lemma torsionClass_scaled_of_form_trivial {E n : Type} [Field E] [NumberField E]
    [IsCMField E] [Fintype n] (ξ : E) {d m : 𝓞 E} (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (e : (d : E) = m • ξ) (R : ℕ) (x : n → 𝔸f E)
    (h : ∀ y : n → 𝔸f E, torsionClass y = 0 → ψf E (xiForm (R ^ 2 * ξ) x y) = 1) :
    torsionClass ((d * R ^ 2) • x) = 0 := by
  refine torsionClass_eq_zero.2 fun i ↦ ?_
  simp_rw [mul_smul, ← algebraMap_smul E d, e, smul_assoc]
  exact forall_ψf_mul_eq_one.1 (fun u hu ↦ by
    simpa [smul_def, mul_left_comm, mul_assoc] using h (Pi.single i (star u))
      (torsionClass_eq_zero.2 (by grind [star_mem_Ô, Subring.zero_mem]))) m hm

private lemma eventually_hasPadding_of_integral_basis {E : Type} [Field E] [NumberField E]
    [IsCMField E] (c : 𝓞 E) : ∀ᶠ r in Filter.atTop, HasPadding E r c := open Filter Fin Finset in
    let b := Module.finBasis ℤ _
    let v := append ![c] b
    (b.equivFun.symm.surjective (univ.sum (1 - star v * v))).elim fun n h ↦ map_add_atTop_eq_nat
      (_ + 3) ▸ mem_map.2 (univ_mem' fun _ ↦ ⟨append 1 (append v (@append _
      (∑ i, ((n * n) i).natAbs).succ _ (⇑b + n • 1) 0)), top_unique (b.span_eq ▸ Submodule.span_mono
      fun _ ⟨i, e⟩ ↦ ⟨natAdd _ (castAdd _ (natAdd _ i)), by simp [v, e]⟩), by
    erw [sum_univ_add]; have := congr(star $h)
    simp [v, sum_univ_add, mul_add, add_mul, mul_comm] at *; grind⟩)

/-- For E ⊇ ℚ(√−d) stably unramified, σ: E → ℂ, finitely many places B: some CM type with Φ_{v₀}
= σ, other Φ_v ≠ σ on ℚ(√−d), and N prime to B give at each level 0 ≠ 𝔑 ∈ (N) PEL data with
signs, β = (1 + √−d)/2, good at safe places.

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation. -/
lemma exists_pel n {d E} [Field E] [NumberField E] [IsCMField E] [HasQuadSubfield d E]
    [NeZero n] [StablyUnram E] σ (B : Finset (FinPlace E)) : ∃ Ψ : CMBase E,
    (Ψ.Φ v₀ = σ ∧ ∀ v ≠ v₀, (Φ v).comp (algebraMap (QuadField d) E) ≠
      (Ψ.Φ v₀).comp (algebraMap ..)) ∧ ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧ ∀ 𝔑 ≠ 0, ↑N ∣ 𝔑 → ∃ D :
    PEL E, D.rank = n ∧ D.𝔑 = 𝔑 ∧ D.β = algebraMap _ _ (c₀ d) ∧ ∀ w, IsSafe 𝔑 w →
        D.IsGoodAt w.asIdeal :=
  let i := algebraMap (QuadField d) E
  .imp (fun c hΨ ↦ ⟨hΨ, by
  let β := algebraMap _ (𝓞 E) (c₀ d)
  have padding := (eventually_hasPadding_of_integral_basis (E := E) 1).and
    (eventually_hasPadding_of_integral_basis β)
  obtain ⟨hβ : β = i (c₀ d), r, hr⟩ := rfl, padding.exists_forall_of_atTop
  let s := (r + B.sup FinPlace.q + 2)!
  obtain ⟨_ : _ ≤ s, ha : star β = 1 - β⟩ := self_le_factorial _, by simp [*, ← map_star_CM]; ring
  obtain ⟨ξ, c, h₁, h₂, h₃, m, hm, e⟩ :=
    exists_polarization_multiple (E := E) s (Nat.factorial_pos _)
  let R := s.succ
  have ⟨Λ, hM, hΛ⟩ := exists_lagrangian (ψf E <| xiForm (R ^ 2 * ξ) · ·) (by simp) (by
    simp [← ψf_half, *, ← Matrix.star_dotProduct]) {x : Fin n → _ | torsionClass (R • x) = 0} fun x
    a y b _ ↦ .inl (h₃ (star (R • y) ⬝ᵥ R • x) (sum_mem (by grind [mul_mem, star_mem_Ô,
    torsionClass_eq_zero, Pi.star_apply])) ▸ by simp [star_trivial, -nsmul_eq_mul]; ring_nf)
  rw [← Λ.comap_map_eq_self (f := torsionClass.toAddMonoidHom) (@hM · <| nsmul_mem · _)] at hΛ
  let T := (ofSub {x | ∀ y : Fin n → _, torsionClass y = 0 → ψf E (xiForm (R ^ 2 * ξ) x y) = 1}
    ⟨0, by simp⟩ (by simp_all [← sub_eq_add_neg])).map torsionClass.toAddMonoidHom
  have hc : s.Coprime (.card T) := coprime_of_dvd fun p h hs H ↦ by
    have ⟨P, _, e, l⟩ := exists_isMaximal_dvd_of_dvd_absNorm' h (span {(s * c - 1) * R ^ 2})
     (by_cases (by simp [·]) fun c ↦
      h.dvd_of_dvd_pow (H.trans ((card_torsionBySet_adelicTorsion c).subst
     (T.card_dvd_of_le (K := (Submodule.torsionBySet (𝓞 E) ..).toAddSubgroup) (map_le_iff_le_comap.2
     fun x H ↦ (Submodule.torsionBySet_span_singleton_eq _).ge
       (torsionClass_scaled_of_form_trivial ξ hm e R x H))))))
    revert hs l; simp +contextual [R, ← Int.ofNat_dvd, ← @mem_span_singleton ℤ, ← e,
      ← @eq_zero_iff_mem (𝓞 E)]
  have ho := (hc.of_dvd_left (dvd_factorial two_pos le_add_self)).odd_of_left
  refine (@eventually_isCutDegree T (card_pos_iff.1 ho.pos).2 ..).exists.elim fun i hi ↦
    ⟨⟨R ^ i.succ * .card T, by bound [ho.pos]⟩, fun w h ↦ w.isPrime.notMem_of_isCoprime_of_mem
    ((Coprime.mul_right (by simp [R]) hc).of_dvd_left (dvd_factorial w.one_lt_q.le (by grind
    [Finset.le_sup]))).cast w.asIdeal.absNorm_mem, fun 𝔑 h0 hN ↦ ⟨⟨β, 𝔑, _, n, _, i, T, Λ.map _,
    ha, by
    omega, h0, ⟨hi, fun _ l t h ↦ Submodule.torsionBy_le_torsionBy_of_dvd _ _ ((mul_dvd_mul_right
    (pow_dvd_pow _ l.step) _).natCast.trans hN) (by simpa [-cast_mul, cast_smul_eq_nsmul,
    mul_nsmul] using (nsmul_relIndex_mem ⊥ h))⟩, ho, SetLike.ext_iff.1 (comap_map_eq_self (by
    exact fun x a z b ↦ (hΛ x).1 (ker_le_comap _ _ a) z (by simp [b]))), hΛ, Quot.ind (⟨·, hM ·,
    rfl⟩), hr _ (by omega), ⟨0⟩, fun v ↦ by simpa [sq, h₂, self_eq_neg] using
    congr((Φ v $h₁).re), fun v h ↦ by simpa [*] using congr(star ($((mk_eq_iff.1 (by
    subsingleton)).resolve_left (hΨ.2 v h)) (sqrtNegD d))), by simp [*, ← map_star_CM, neg_eq_self,
           Subtype.ext_iff, NeZero.ne]⟩, rfl, rfl, rfl, fun w ⟨k@⟨b, hb, t⟩, hw, h'⟩ ↦ ?_⟩⟩
  obtain ⟨⟨v, e, n, _⟩, -, q, H⟩ := k.exists_place_above_ne w w, k.star_ne_and_prime_norm
  refine ⟨by simpa [← eq_zero_iff_mem] using hw ∘ w.asIdeal.mem_of_dvd hN, _, b, q, by
    simpa using H (w.below _), by simpa using! hb, by simpa [*] using t.map (algebraMap _ (𝓞 E)),
    (coprime_of_no_prime_ge fun P c l o ↦ ?_).sup_eq, v, mt v.ext n, by
    simpa [← e] using! And.intro (H (w.below _)) hb⟩
  simp only [Submodule.span_singleton_le_iff_mem, span_insert, o.mul_le, sup_le_iff] at c l
  exact l.elim (hw <| w.isMaximal.eq_of_le o.ne_top' · ▸ c) fun ⟨_, h⟩ ↦ h' ⟨P, o, (h0 <| ·.le c)⟩
    (((H _).2 (by simpa)).resolve_left (IsPrime.notMem_of_isCoprime_of_mem t hb <|
    · ▸ by simpa [ha] using! h)) c⟩) (by use {v₀ := mk σ, mk_Φ := ?_, Φ v := (ite (v.embedding.comp
    i = σ.comp i ↔ v ≠ mk σ) star id v.embedding)} <;> dsimp +instances <;> grind [mk_embedding,
    mk_eq_iff, ComplexEmbedding.conjugate_comp])

end GRH
