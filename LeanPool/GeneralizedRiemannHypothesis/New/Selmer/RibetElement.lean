/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.LabelledColumns
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.OnePlaceDefect
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.RowBalanced
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.TateTwistSteps
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cyclotomic.OddSha.OddShaBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Ribet's method with congruent blocks and tied auxiliary primes. In any rank the method gives a
Hecke element, polynomial in the tie parameters, that kills a determinant vanishing on lifts modulo
the ties, and on lifts it has no term below the product of all parameters, whose coefficient has
valuation bounded without the even classes. Fitting-ideal forms of Ribet's method are known for
distinct blocks in any rank and for congruent characters in rank 2. Related work:
Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2, 2023;
Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009; Urban, Selmer
groups and the Eisenstein–Klingen ideal, 2001.

Crystalline losses above ℓ are affordable. The torsion cocycles that Ribet's method produces in the
blocks of a lift's Galois representation need not reduce from crystalline ones, but local duality
and a case analysis on ℓ bound their total distance from the crystalline condition, over all blocks
and places above ℓ, by an explicit, affordable loss. It is known that torsion crystalline classes
can miss reductions of crystalline ones by a bounded defect that vanishes for small weights. Related
work: Sweeting, Bloch–Kato conjecture for four-dimensional symplectic representations, 2025;
Chang–Diamond, Extensions of rank one (φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, 2007.

This file: Ribet's Hecke element for columns with ties; valuation at the lift within budget. -/

@[expose] public section

namespace GRH

open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField
  Polynomial Matrix.Module

attribute [-instance] NormedAlgebra.toAlgebra Subalgebra.isScalarTower_left

attribute [-simp] IsUnit.dvd length_eq_zero

/-- The budget at ℓ per unit of rank: h₂²⁷(cr_ℓ + v_ℓ(X)) + 4f·loss_ℓ, with X the integer of
`exists_length_shaOdd_le` for E and t. -/
noncomputable def rowBudget {P} (D : Data P) ℓ := D.h₂ ^ 27 * (crudeUnit ℓ D + padicValNat ℓ
  (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose) + 4 * D.f * loss D ℓ

variable {ℓ} [ThePrime ℓ] {P} {D : Data P} {K Y n r : Type} [Fintype n] [Fintype r]
  {t ν : ℕ} {w} {τ φ : K → AbsGal D} {u : Y → GalRep ℓ D.E n} {O : CoeffRing ℓ}

lemma obeyingCocycles.mem_selmerModule [Finite Y] {u : Y → AbsGal D →* Matrix n n O} (hc : ∀ x,
  Continuous (u x)) {S} (hS : ∀ g ∈ inertiaAbove Sᶜ, ∀ x, u x g = 1) {ρ : _ →* Matrix r r O} {b c L}
  (h : c ∈ obeyingCocycles u ρ b) [NeZero b] (l : c ∈ obeying L _) : c ∈ selmerModule ρ S L _ := by
  let := Fintype.ofFinite Y
  choose k _ p H using exists_graph_subrepresentation u _ h
  refine mem_selmerModule_iff.2 ⟨mem_obeying_cocycleRels.1 h.1, fun g k ↦ congr($(@p ⟨_, H g 0⟩ 0
    (by ext; simp [*])).val.2), l, (IsLocallyConstant.iff_exists_open _).2 fun g ↦
    ⟨_, (continuous_pi
    (hc · |>.matrix_map (Ideal.span {b ^ k}).continuous_mkQ)).isOpen_preimage {_} (by
    simp), rfl, fun h K ↦ ?_⟩⟩
  choose w hw using (Ideal.mk_span_eq_iff_dvd_sub.1 congr($K · · ·))
  exact congr($(@p ⟨_, H h 0⟩ ⟨_, H g (of ∘ w)⟩ (by ext; simp [← hw])).val.2)

/-- Let τ_j, φ_j satisfy `IsNewPlaces` at level ℓ^ν and the u_x be conjugate self-dual
(`IsConjSelfDual`). If `IsTraceIdeal` holds for u, ℓ^ν, τ, φ, it still holds after
adding τ_j^{−c}, φ_j^{−c}, with the same variable for both copies of j. -/
lemma isTraceIdeal_withConjInv (hw : IsNewPlaces ν w τ φ) {S 𝒥 e} (hu : ∀ x, IsConjSelfDual t (u x))
  (h : IsTraceIdeal (S := S) (L := PadicAlgCl ℓ) 𝒥 (u · · |>.val) (ℓ ^ ν : ↑O) τ φ id e) :
  IsTraceIdeal 𝒥 (u · · |>.val) (ℓ ^ ν) (withConjInv τ) (withConjInv φ) (·.1) e :=
  h.imp_right (.imp_right fun k g ↦ (k g).imp_right fun a (j, b) ↦ b.rec (by
  have H h i x : (u x (withConjInv h (j, false) ^ i * g)).val.trace =
      cycInv ℓ _ O (withConjInv h (j,
    false) ^ i * g) ^ (t - 1) • (u x (h j ^ i * (conjGal g)⁻¹)).val.trace := by
    simpa [idOrConjInv, cycInv, trace_mul_comm _⁻¹, O.val.smul_def] using
      (hu x).trace_conj ((h j)⁻¹ ^ i * conjGal g)
  choose d hd using (hw.cycInv_withConjInv O (j, false)).2
  convert 𝒥.smul_of_tower_mem (cycInv ℓ _ O g ^ (t - 1))
    (sub_mem ((k (conjGal g)⁻¹).2 j) (𝒥.smul_mem ⟨_, h.1 j⟩ (sum_mem fun i _ ↦ 𝒥.smul_of_tower_mem
    (d ((t - 1) * i) * ((X - 1) * e j).coeff i) (k (φ j ^ i * (conjGal g)⁻¹)).1)))
  on_goal 1 =>
    simp [*, Subalgebra.smul_def, ↓aeval_eq_sum_range, sum_mul, sub_mul, mul_sum, mul_sub,
      eq_add_of_sub_eq' (hd _), sub_sub, add_mul, mul_add, MvPolynomial.smul_eq_C_mul,
      by simpa [hw.cycInv_withConjInv, mul_pow, ← pow_mul'] using And.intro H (H τ <| Bool.toNat ·)]
    ac_rfl) (a j))

variable [Finite Y] [PadicIso ℓ] {V : AuxPair D.E r n} {c ϑ} (hc : IsApt V c ϑ)

/-- Fix a row of rank r and finitely many `IsLabelledColumn` representations with common jumps,
level and apt labels times (X − 1)^t. For O large, lattices u_x in them, one being
T ⊕ O ⊕ … ⊕ O(1 − t), T a lattice in the row above ℓ: the losses of the blocks, at any moduli,
total ≤ 4rf·loss.

Crystalline losses above ℓ are affordable. -/
lemma sum_blockLoss_le (hc : IsApt V c ϑ) {τ τ' S R} {R' : Y → _} (hT : IsRow D t τ R)
    (hC : ∀ x, IsLabelledColumn V t τ' (twistedLabel V c · * (X - 1) ^ t) S (R' x))
    (coordinateEquivalence : Sigma (@RowBlockIndex r t) ≃ n) π :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∀ T {T₀} (u : Y → _ →* Matrix n n
  O) (M : Option (Fin t) → ℕ), (∀ g, u π g =
    reindex coordinateEquivalence coordinateEquivalence (blockDiagonal' (blockRep T · g))) →
  (∀ x, IsLatticeIn (R' x) (u x)) → IsLatticeIn R T₀ → (∀ v : placesDividing D.E ℓ,
  T.comp (decompGroup _ (placeOver v.val)).subtype = T₀.comp (Subgroup.subtype _)) →
  ∑ i, O.normLength (blockLoss (blockRep T i) u (M i)) ≤ 4 * card r * D.f * loss D ℓ := by
  let := Fintype.ofFinite Y
  have he v := (localChart ℓ D.E v).inducesPlace.2
  filter_upwards [Eventually.all (block_defect_le_at_place hT.toIsRowType <| he ·)] with O h T _ u M
      hπ Z Y H
  simp_rw [blockLoss, obeying_crysRels]
  let L H i := matrixLattice ((blockRep (t := t) T i).comp (Subgroup.subtype H))
  let f := .funCongrLeft O O coordinateEquivalence ≪≫ₗ .piCurry _ fun _ _ ↦ _
  have hf H i g x : f (u π g.val *ᵥ x) i = (L H i).ρ g (f x i) := by simp +zetaDelta [funext_iff,
    hπ, mulVec_apply_eq_sum, reindex_equiv coordinateEquivalence, Fintype.sum_sigma,
      blockDiagonal'_apply', Sigma.curry]
  have hu v x := inClass_of_isLatticeIn v (hC x).toIsColumn (hC x) (Z x)
  have S v i :=
    InClass.of_jointly_injective (fun _ ↦ (hu v π).2) (fun () ↦ f.symm ∘ₗ .single _ (L _ ·) i)
    (by simp [f.symm_apply_eq, funext_iff, hf, (Pi.apply_single fun i ↦ (L _ i).ρ ·)]) (by simp)
  grw (transparency := default) [relLength_iInf_le, (map_sum ..).le,
    relLength_obeyingCocycles_le (he _).1
    (hu _ · |>.2) _ (S ..), fun v i ↦ h v ((em (v.val ∈ placesAboveG D)).imp (·.imp fun k b ↦ by
    cases (v.val.charP_quotient b).eq _ (v.val.charP_quotient v.property)
    use rfl, fun s w ↦ ((exists_inertia_eigenvalues n hc b v.val.isPlaceOver_placeOver
      _).choose_spec.2 _ ((localChart ..).isWeilPair_zero_iff.1 w)).elim fun μ H ↦
      isTameType_of_roots (by grw [H.1, hc.rank_le.1, hT.t_le]) (H.2.1 · · |>.2.2) fun _ _ ↦
      ⟨⟨k, b⟩, fun _ N ↦ ⟨_, (H.2.2 N).1, by simpa [eval_multiset_prod]⟩⟩) (by simp [·,
    funext_iff])) (fun g a this ↦ exists_jump_of_jointly_injective (S v · |>.isPotCrys) (.proj · ∘ₗ
    f.toLinearMap) (hf _) (by simp [← funext_iff,
                                ← Pi.zero_def]) (surjInv_eq coeffEmb_surjective g ▸
    ((hu v π).1 ..).trans_ne (by
    simpa))) (Option.rec (H v ▸ inClass_of_isLatticeIn v hT.toIsColumn hT Y).1
    fun c _ _ ↦ by rw [hasJumps_of_cyclotomicGp_zpow _ (tateTwist_smul _), finrank_pi]; simp!)
    (finrank_pi _) i (S ..)]
  conv => simp (config := { autoUnfold := true }) [L, (he _).index_eq_card_range, ← sum_mul]
  simp_rw [Finset.card_eq_sum_ones]
  norm_cast
  grw [sum_complexEmbOf_le, hT.t_le.trans (le_mul_of_one_le_left' hT.rank_mem.1)]
  have := D.t_odd.pos.ne'
  simp [Embeddings.card, finrank_eq_two_mul_card_infinitePlace, field]; linarith

private lemma mul_single_self_apply {R : Type*} [CommSemiring R] [DecidableEq r]
    (A : Matrix r r R) (a b : r) :
    (A * Matrix.single b a (1 : R) * A) a b = A a b ^ 2 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a, Matrix.mul_single_apply_same, mul_one, pow_two]
  · intro i _ different
    rw [Matrix.mul_single_apply_of_ne (c := (1 : R)) b a a i different A, zero_mul]
  · simp

omit [Fintype n] [Fintype r] [Finite Y] [PadicIso ℓ] [ThePrime ℓ] in
private lemma rowBudget_bound {rank diff h sCount placeCount triangleCount : ℕ}
    {twistBudget rowLength : ℝ≥0∞} {defects : Option (Fin diff) → ℝ≥0∞}
    (rankPositive : 1 ≤ rank) (rank_le : rank ≤ D.r) (diff_le : diff ≤ D.t)
    (v sha : ℝ≥0∞) (h_le : (h : ℝ≥0∞) ≤ v) (v_le : v ≤ crudeUnit ℓ D)
    (triangle : (triangleCount : ℝ≥0∞) * (D.h₂ * h) + sCount * (D.h₂ * h) ≤ D.h₂ ^ 22 * h)
    (twist : twistBudget ≤ crudeUnit ℓ D)
    (chosen : placeCount ≤ 4 * D.f)
    (row : rowLength ≤ 10 * D.f * rank * crudeUnit ℓ D + crudeUnit ℓ D)
    (blocks : ∑ i, defects i ≤ 4 * rank * D.f * loss D ℓ) :
    3 * v + ((defects none + rowLength) +
      ((∑ x, defects (some x)) + diff * sha +
        diff * (twistBudget + placeCount * v + (twistBudget + placeCount * v) +
          (sCount * (D.h₂ * h) + (triangleCount * (D.h₂ * h) + triangleCount * (D.h₂ * h)) +
            (sCount * (D.h₂ * h) + (triangleCount * (D.h₂ * h) + triangleCount * (D.h₂ * h))))) +
      (triangleCount * (D.h₂ * h) + D.h₂ * h))) ≤
      rank * (D.h₂ ^ 27 * crudeUnit ℓ D + D.h₂ ^ 27 * sha + 4 * D.f * loss D ℓ) := by
  grw [row, rank_le, mul_add (rank : ℝ≥0∞),
    ← le_mul_of_one_le_left' (mod_cast rankPositive), twist, chosen,
    le_self_add.trans triangle, le_add_self.trans triangle, h_le, diff_le, v_le]
  exact (add_le_add (by gcongr <;> exact_mod_cast D.nat_le_of_hasLogBound)
    (blocks.trans_eq (by ring)) : ((4 + D.t *
    (2 + 10 * D.f + 6 * D.h₂ ^ 22) + D.h₂ ^ 22 + D.h₂) * _ + D.t * _ + _ : ℝ≥0∞) ≤
    _).trans_eq' (by simp only [sum_option, Data.t]; push_cast; ring1!)

omit [Finite Y] in
private lemma aeval_chosenInertia_eq_zero (hc : IsApt V c ϑ) {d : ℕ} {J S} {R : GalRep ℓ D.E n}
    (labelled : IsLabelledColumn V d J (twistedLabel V c · * (X - 1) ^ d) S R)
    {v : FinPlace D.E} {i : Fin 2} (hi : ↑(D.g i) ∈ v.asIdeal)
    (away : v ∉ placesDividing D.E ℓ) {A : ClosurePlace} (a : IsPlaceOver A v)
    {s : AbsGal D} (hs : s ∈ inertiaGroup _ A) :
    Polynomial.aeval (R s).val ((X : (PadicAlgCl ℓ)[X]) ^ D.chosenGroupOrder - 1) = 0 := by
  obtain ⟨μ, _, roots, kills⟩ := (exists_inertia_eigenvalues n hc hi a d).choose_spec.2 _ hs
  apply (labelled.local_conditions v (fun h ↦ h.2 (.inr ⟨i, hi⟩)) a).1.aeval_eq_zero_of_roots
    (a.valuation_natCast_eq_one_iff.2 away) hs (kills labelled).1
  intro z hz
  have member : z ∈ μ := by
    simpa [Polynomial.IsRoot, eval_multiset_prod, eval_sub, eval_X, eval_C,
      Multiset.prod_eq_zero_iff, sub_eq_zero, eq_comm] using hz
  simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
  exact (roots z member).2.2.elim fun degree ⟨bound, power⟩ ↦
    (g_pow_sub_one_dvd_chosenGroupOrder D
      ⟨bound.1, bound.2.trans (Nat.le_mul_of_pos_right _ D.t_odd.pos)⟩).choose_spec ▸
      by rw [pow_mul, power, one_pow]

omit [Finite Y] [Fintype r] [PadicIso ℓ] in
private lemma traceIdeal_of_column_lattices (O' : CoeffRing ℓ)
    {S : Subalgebra (↑O') (Y → MvPolynomial K (PadicAlgCl ℓ))}
    (𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))) (η : K → (↑O')[X])
    (u' : Y → AbsGal D →* Matrix n n O') (hL : ∀ x, IsLatticeIn (u x) (u' x))
    (F : Y → Matrix n n O' →ₐ[O'] Matrix n n (PadicAlgCl ℓ))
    (f : ∀ x g, F x (u' x g) = (u x g).val)
    (tr : ∀ x A, (F x A).trace = A.trace.val)
    (traceIdeal : IsTraceIdeal 𝒥 (u · · |>.val) (ℓ ^ ν)
      (withConjInv τ) (withConjInv φ) Prod.fst η) :
    IsTraceIdeal 𝒥 (u' · ·) (ℓ ^ ν) (withConjInv τ) (withConjInv φ) Prod.fst η := by
  simpa [IsTraceIdeal, ↓(hL _).charpoly_eq_map, ← f, aeval_algHom_apply (F _), ← map_mul, sub_mul,
    tr, O'.val.smul_def] using traceIdeal

omit [Finite Y] [Fintype r] [PadicIso ℓ] in
private lemma traceIdeal_of_tied_columns (O' : CoeffRing ℓ)
    {S : Subalgebra (intQpBar ℓ) (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))}
    (u' : Y → AbsGal D →* Matrix n n O') (hL : ∀ x, IsLatticeIn (u x) (u' x))
    (F : Y → Matrix n n O' →ₐ[O'] Matrix n n (PadicAlgCl ℓ))
    (f : ∀ x g, F x (u' x g) = (u x g).val) (tr : ∀ x A, (F x A).trace = A.trace.val)
    (η : K → (↑O')[X]) (e : K → (intQpBar ℓ)[X])
    (hε : ∀ j, (η j).map (algebraMap (↑O') (PadicAlgCl ℓ)) = (e j).map (intQpBar ℓ).subtype)
    {place : K → FinPlace D.E} (places : IsNewPlaces ν place τ φ)
    (conjugateDual : ∀ x, IsConjSelfDual t (u x))
    (traceIdeal : IsTraceIdeal 𝒥 (u · · |>.val) (ℓ ^ ν) τ φ id e) :
    let scalars : Subalgebra O' (Y → MvPolynomial K (PadicAlgCl ℓ)) :=
      ⟨S.toSubsemiring, fun x ↦ S.algebraMap_mem' ⟨x, norm_le_one _⟩⟩
    IsTraceIdeal (S := scalars) 𝒥 (u' · ·) (ℓ ^ ν) (withConjInv τ) (withConjInv φ) Prod.fst η := by
  intro scalars
  refine traceIdeal_of_column_lattices O' (S := scalars) 𝒥 η u' hL F f tr ?_
  refine isTraceIdeal_withConjInv places (e := η) conjugateDual ?_
  simpa [IsTraceIdeal, hε, ← aeval_map_algebraMap (PadicAlgCl ℓ),
    show algebraMap (intQpBar ℓ) (PadicAlgCl ℓ) = (intQpBar ℓ).subtype from rfl]
    using! traceIdeal

omit [Finite Y] [PadicIso ℓ] in
private lemma exists_column_block_lattice (O' : CoeffRing ℓ) (x : Y) {d : ℕ}
    (coordinates : Sigma (@RowBlockIndex r d) ≃ n)
    (T : AbsGal D →* Matrix r r O')
    (nondegenerate : IsTraceNondeg (u x))
    (spanning : Submodule.span O' (Set.range T) = ⊤)
    (trace_eq : ∀ g, (u x g).val.trace =
      (reindex coordinates coordinates
        (blockDiagonal' (fun i ↦ (blockRep T i g).map O'.val.val))).trace) :
    ∃ v : AbsGal D →* Matrix n n O', IsLatticeIn (u x) v ∧
      ∀ g, v g = reindex coordinates coordinates (blockDiagonal' (blockRep T · g)) := by
  let Φ R [CommRing R] :=
    (reindexAlgEquiv R R coordinates).toAlgHom.comp blockDiagonalAlgHom
  let ρ := MonoidHom.pi (O'.val.val.mapMatrix.toRingHom.toMonoidHom.comp <| blockRep (t := d) T ·)
  obtain ⟨Z, c⟩ := nondegenerate.exists_conj_of_trace_eq ρ (Φ _) (fun y _ H ↦ by
    ext (_ | e) a b
    · have entry := congrFun₂ (LinearMap.congr_fun
        (LinearMap.ext_on_range (g := 0) (f := .mulLeftRight _ (y _, y _) ∘ₗ
          (Algebra.linearMap O' _).mapMatrix) spanning (congr($(H ·) _))) (.single b a 1)) a b
      exact sq_eq_zero_iff.1 (by simpa [mul_single_self_apply] using entry)
    · with_unfolding_all simpa using! (sum_singleton _ a).symm.trans congr($(H 1) _ a a))
    trace_eq
  refine ⟨(Φ _).toRingHom.toMonoidHom.comp (.pi _), ⟨Z, fun g ↦ ?_⟩, fun _ ↦ rfl⟩
  simp [c, mul_assoc, Φ, ← submatrix_map, blockDiagonal'_map, ρ]
  rfl

/-- Ribet's method. Let u_x be `IsLabelledColumn`, of trace ψ·row + Σ_{e<t} cyc^{−e} with
`SelmerLengthLe` on 𝓧, with places `IsPrimeTriangle`, and S, 𝒥 as in `IsTraceIdeal`, e_j(1) = 1.
Then x ↦ det Σ_g ω_g(u_x(g) − 1), ω from `ribetNormaliser`, satisfies `IsRibetElement` at π with
coefficient d, v(`chosenGroupOrder`³·d) ≤ |r|·`rowBudget`.

Ribet's method with congruent blocks and tied auxiliary primes. -/
lemma ribet_columns (hc : IsApt V c ϑ) {J' ψ Q} (hq : IsAuxTwist (badPlaces D ℓ) Q ψ (crudeUnit ℓ
  D)) [Fintype K] [LinearOrder K] {ty a h} (hh : h ≤ padicValNat ℓ D.chosenGroupOrder) (tri :
  IsPrimeTriangle ν w τ φ a V.rankDiff ty (D.h₂ * h) (D.h₂ ^ 22 * h)) (S : Subalgebra (intQpBar ℓ)
  (Y → MvPolynomial K (PadicAlgCl ℓ))) (hu : ∀ x, IsLabelledColumn V V.rankDiff J'
  (twistedLabel V c · * (X - 1) ^ V.rankDiff) (.conjClosure Q ∪ (Set.range w).conjClosure) (u x) ∧
  ∀ g ∈ inertiaAbove (.conjClosure Q), ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0) {𝓧 : Set Y}
  {J R γ y : 𝓧 → _} {m₀} (hm : ⌊D.r * rowBudget D ℓ⌋₊ < m₀) (hR : ∀ x, IsRow (n := r) D V.rankDiff
  (J x) (R x) ∧ SelmerLengthLe ψ (R x) Q m₀ (γ x) (y x)) (hl' : ∀ (x : 𝓧) g, (u x g).val.trace =
  ψ g *
  (R x g).val.trace + ∑ e ∈ range V.rankDiff, cycInv ℓ _ _ g ^ e) {𝒥 e} (h𝒥 : IsTraceIdeal (S :=
  S) 𝒥
  (u · · |>.val) (ℓ ^ ν) τ φ id e) (he' : ∀ j, (e j).eval 1 = 1) π θ : ∃ d, IsRibetElement 𝒥
      (fun x ↦
  ((ribetNormaliser (γ π) a (y π) (ℓ ^ (m₀ + D.h₂ * h)) θ).linearCombination (intQpBar ℓ) fun g ↦
  (u x g).val - 1).det) π d ∧ @ellVal ℓ _ (D.chosenGroupOrder ^ 3 * d) ≤ card r *
      rowBudget D ℓ := by
  let := Fintype.ofFinite Y
  obtain ⟨-, hψ, σ, hq⟩ := hq
  obtain ⟨hJ⟩ := hR π
  obtain ⟨s, hs, hr⟩ := tri.detect
  obtain ⟨od, -, odd⟩ := (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose_spec
  have o := of_pos hc.odd.2.pos
  let hG := ((finite_toSet _).subset (placesDividing_union_subset_badPlaces D ℓ)).sdiff
    (t := placesDividing _ ℓ)
  let coordinateEquivalence : Sigma (@RowBlockIndex r V.rankDiff) ≃ n :=
    equivOfCardEq (by simp! [V.rank_lt.le])
  let z := σ ⊕ᵥ fun v : hG.toFinset ↦ v.val.isPlaceOver_placeOver.tameGenerator
  have N : IsNewPlaces 0 (_ ⊕ᵥ _) z 1 :=
    Sum.rec hq.1 (⟨hG.mem_toFinset.1 ·.property |>.2, map_one _, _, _, rfl⟩)
  have M k {S} h : withConjInv z k ∈ inertiaAbove S := (N k.1).2.2.elim fun _ ⟨a, e⟩ ↦
    idOrConjInv_mem_inertiaAbove a (e ▸ a.tameGenerator.property) h _
  let extra : Set (FinPlace D.E) := Set.range
    ((Subtype.val : Q → FinPlace D.E) ⊕ᵥ (Subtype.val : hG.toFinset → FinPlace D.E))
  have twist_subset : (↑Q : Set (FinPlace D.E)) ⊆ extra :=
    fun v hv ↦ ⟨.inl ⟨v, hv⟩, rfl⟩
  have covering : placesDividing D.E ℓ ∪ placesAboveG D ∪
      ((↑Q : Set (FinPlace D.E)).conjClosure ∪ (Set.range w).conjClosure) ⊆
      placesDividing D.E ℓ ∪ (Set.range w).conjClosure ∪ extra.conjClosure := by
    rintro v ((atEll | aboveG) | (atTwist | atAux))
    · exact Or.inl (Or.inl atEll)
    · by_cases atEll : v ∈ placesDividing D.E ℓ
      · exact Or.inl (Or.inl atEll)
      · exact Or.inr (Or.inl ⟨.inr ⟨v, hG.mem_toFinset.2 ⟨Or.inr aboveG, atEll⟩⟩, rfl⟩)
    · exact Or.inr (atTwist.imp (fun h ↦ twist_subset h) (fun h ↦ twist_subset h))
    · exact Or.inl (Or.inr atAux)
  have coefficients (j : K) : ∀ᶠ O : CoeffRing ℓ in atTop,
      ∀ a ∈ Set.range (e j).coeff, (a : PadicAlgCl ℓ) ∈ O.val :=
    (e j).coeff.finite_range.eventually_all.2 fun a _ ↦ eventually_mem a.property
  choose O' l hL ζ η hR' R₀ ψ' y' ey hl hψ' e₀ hy c₀ hS using
    ((sum_blockLoss_le hc hJ (hu · |>.1) coordinateEquivalence π).and
      (.and (.all (eventually_exists_isLatticeIn <| hu · |>.1.continuous))
        ((eventually_primitiveRoot (Monoid.exponent (ZMod D.cycloConductor)ˣ)).and
          (.and (.all coefficients) (.all (hR · |>.elim (·.span_and_scalar.and ·))))))).exists
  choose η hε using fun j ↦ (mem_lifts ((e j).map (intQpBar ℓ).subtype)).1 ((mem_map_rangeS
    (algebraMap O' _)).2 (⟨⟨_, η j _ ⟨·, rfl⟩⟩, by simp⟩))
  let T x := twistRep (.id _) (ψ' x) (R₀ x)
  have p1 {g} (h : ψ g = 1) : T π g = R₀ π g := by ext; simp [*, T, twistRep]
  have sp x := Basis.units_smul_span_eq_top (w := (ψ' x).toHomUnits) (hR' x _ (hl x)).1
  let Φ R [CommRing R] :=
    (reindexAlgEquiv R R coordinateEquivalence).toAlgHom.comp blockDiagonalAlgHom
  have B x (e : Fin V.rankDiff) g : Eq (blockRep (T x) (some e) g) fun _ _ ↦
    cycInv ℓ _ O' g ^ e.val := funext₂ fun _ _ ↦ ite_eq_left rfl
  have blockTrace (x : 𝓧) (g : AbsGal D) :
      (u x g).val.trace = (reindex coordinateEquivalence coordinateEquivalence
        (blockDiagonal' (fun i ↦ (blockRep (T x) i g).map O'.val.val))).trace := by
    simp [↓hl' x, ↓← (hl x).trace_eq, ← hψ' x, trace, sum_range, mul_sum,
      reindex_equiv coordinateEquivalence, Fintype.sum_sigma, B, cycInv]
    simp!
    rfl
  have blockLattice (x : Y) : ∃ v : AbsGal D →* Matrix n n O', IsLatticeIn (u x) v ∧
      ∀ h g, v g = Φ (↑O') (blockRep (T ⟨x, h⟩) · g) := by
    by_cases h : x ∈ 𝓧
    · have lattices := exists_column_block_lattice O' x coordinateEquivalence (T ⟨x, h⟩)
        (hu x).1.nondeg (sp ⟨x, h⟩) (blockTrace ⟨x, h⟩)
      exact lattices.imp fun _ ⟨lattice, formula⟩ ↦ ⟨lattice, fun _ ↦ formula⟩
    · exact (hL x).imp (by tauto)
  choose u' hL hB using blockLattice
  choose F I f d tr using (hL · |>.exists_algHom)
  have hC x := (hL x).continuous (hu x).1.continuous
  have U g h x := (hL x).eq_one ((hu x).1.eq_one_of_mem_inertiaAbove g h)
  let blockCoordinates : (r ⊕ Fin V.rankDiff) ≃ n :=
    .trans ⟨(⟨none, ·⟩) ⊕ᵥ (⟨some ·, ()⟩), (·.rec (·.rec .inl fun e _ ↦ .inr e)),
      by rintro ⟨⟩ <;> rfl, by rintro ⟨⟨⟩⟩ <;> rfl⟩ coordinateEquivalence
  let twist (e : Fin V.rankDiff) : AbsGal D →* O' := cycInv ℓ _ O' ^ e.val
  let traceScalars : Subalgebra O' (Y → MvPolynomial K (PadicAlgCl ℓ)) :=
    ⟨S.toSubsemiring, fun x ↦ S.algebraMap_mem' ⟨x, norm_le_one _⟩⟩
  have traceLattices : IsTraceIdeal (S := traceScalars) 𝒥 (u' · ·) (ℓ ^ ν)
      (withConjInv τ) (withConjInv φ) Prod.fst η :=
    traceIdeal_of_tied_columns O' u' hL F f tr η e hε tri.isNewPlaces
        (hu · |>.1.toIsColumn.toIsConjSelfDual) h𝒥
  let determinant (x : Y) := (Finsupp.linearCombination (intQpBar ℓ)
    (fun g : AbsGal D ↦ (u x g).val - 1)
    (ribetNormaliser (γ π) a (y π) (ℓ ^ (m₀ + D.h₂ * h)) θ)).det
  have blocks (x : 𝓧) (g : AbsGal D) :
      u' x g = reindex blockCoordinates blockCoordinates (fromBlocks (T x g) 0 0
        (diagonal (fun e ↦ twist e g))) := by
    apply (reindex ..).symm_apply_eq.1
    ext1 ⟨⟩ ⟨⟩ <;> simp [blockCoordinates, hB, Φ, blockDiagonal', B, twist] <;> rfl
  refine (ribet_first_order (S := traceScalars) (ε := η) (ξ := twist) (τ := withConjInv τ)
    (φ := withConjInv φ) (p := (ℓ ^ ν : ↑O')) (p₀ := (ℓ ^ m₀ : ↑O'))
    (C := (ℓ ^ (D.h₂ * h) : ↑O')) (β := determinant) u' 𝒥 blockCoordinates
    π T (by simp [twist]) blocks (sp π) e₀ hy (by simp [twist, cycInv, c₀]) out traceLattices
    (fun e k ↦ by
    simpa [twist, by simpa [eval_map, he'] using (congr(Polynomial.eval 1 $(hε ·)))]
      using ((tri.isNewPlaces.cycInv_withConjInv ..).2 e).trans (sub_dvd_eval_sub _ 1 (η _))) _
    (by simpa [twist, cycInv] using
    (map_dvd (algebraMap _ O') <| tri.prod_dvd ·)) ⟨(ty ·), ty.monotone'⟩ out (.trans (by
    simp [determinant, ribetNormaliser, Finsupp.linearCombination_apply ℕ, Finsupp.sum, f,
      pow_add, ey, O'.val.smul_def]
    rfl) <| d · _) (le_self_add.trans_lt (O'.normLength_mono.reflect_lt ((le_add_self.trans
    ?H).trans_lt (by grw [hJ.rank_mem.2]; simpa using mod_cast Nat.lt_of_floor_lt hm))))
    ((relLength_add_length_inf _ (obeying
    (crysRels (T π)) _)).ge.trans (add_le_add (relLength_mono (fun _ ↦ (·.1.1)) le_rfl)
    (length_mono (T := _ ⊓ _) fun c k ↦ ⟨tri.isNewPlaces.mem_selmerModule_of_tame_eq_zero
    (obeyingCocycles.mem_selmerModule hC U k.1.1.1 k.2) (k.1.1.2 _ ⟨·, rfl⟩) (Set.union_assoc ..).ge
    fun g ⟨v, hv, H⟩ _ ↦ (p1 (hψ.eq_one_of_mem_inertiaAbove g ⟨v, mt .inr hv, H⟩)).trans ((hl
    π).eq_one (hJ.eq_one_of_mem_inertiaAbove g ⟨v, mt (.imp_right nofun) hv, H⟩)), k.1.2⟩))) (o :=
    fun k ↦ ite k.1.isLeft (C (ψ' π (withConjInv z k)) - X) (∑ i ∈ range D.chosenGroupOrder,
    X ^ i)) (by simp [twist, N.cycInv_withConjInv]) (by
    rintro ⟨j | j, b⟩ x <;> apply I x
    on_goal 1 =>
      simpa [f, ← hψ' π, Algebra.smul_def, ← neg_mul] using! congr(-$((hu x).2 _ (M _ (by simp))))
    have ⟨v, ⟨⟨i, b⟩, l⟩, A, a, s⟩ := @M (.inr j,
      b) (placesAboveG D \ placesDividing _ ℓ) (by simpa using j.property)
    have value := aeval_chosenInertia_eq_zero hc (hu x).1 b l a s
    simpa [f, geom_sum_mul] using value) (s := s ∪ image (withConjInv τ) univ) fun e Z H ↦ (fun N ↦
    ⟨hasTriangleCost_tateTwist tri N (H · · |>.2.2) (add_le_add (relLength_mono (H · · |>.1) le_rfl)
    (odd ℓ _ ⟨ζ, inferInstance⟩ e (e.isLt.trans_le hJ.t_le) ν)), fun c k b ↦ hr _ e c
    (tri.isNewPlaces.mem_selmerModule_of_tame_eq_zero (N c k) (by simp [b]) le_rfl
      (by intro g _ hg; simp [tateTwist, cycInv, hg])) (by simp +contextual
    [b])⟩) fun c k ↦ N.mem_selmerModule_of_tame_eq_zero (obeyingCocycles.mem_selmerModule hC U (H c
    k).1 (by simp [obeying])) (H c k).2.1 covering
      (by intro g _ hg; simp [twist, cycInv, hg])).elim fun d k ↦ ⟨d, k.1, .trans (by
    refine (ellVal_mul_le ..).trans (add_le_add_right ?_ _)
    refine (normLength_addVal (O := O') d).symm.le.trans ?_
    apply (O'.normLength_mono k.2).trans
    gcongr) ?H⟩
  have cardinalBound : #(s ∪ image (withConjInv τ) univ) ≤ #s + Fintype.card K * 2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans_eq (by simp)) _)
  grw [cardinalBound]
  have hs' : (Fintype.card K : ℝ≥0∞) * (D.h₂ * h) + (#s : ℝ≥0∞) * (D.h₂ * h) ≤
      (D.h₂ : ℝ≥0∞) ^ 22 * h := by
    rw [← add_mul]
    exact_mod_cast hs
  conv =>
    simp [rowBudget, mul_add (_ ^ 27), ellVal_natCast, ne, od, two_mul, mul_two, add_mul, hψ',
      sum_prod_type, hψ.apply_idOrConjInv, z, -AddValuation.map_pow, -ENat.natCast_sub,
      -natCast_sub]
  let defects (i : Option (Fin V.rankDiff)) :=
    O'.normLength (blockLoss (blockRep (T π) i) u' (i.elim m₀ fun _ ↦ ν))
  have blockBound : ∑ i, defects i ≤ 4 * card r * D.f * loss D ℓ :=
    l _ u' (·.elim m₀ fun _ ↦ ν) (hB _ _) hL (hl π) fun v ↦
      MonoidHom.ext (p1 <| hψ.eq_one_of_mem_decompGroup v.property v.val.isPlaceOver_placeOver
          ·.property)
  have countBound : #hG.toFinset ≤ 4 * D.f := card_le_of_subset_placesAboveG D (by simp)
  have hVal : (h : ℝ≥0∞) ≤ padicValNat ℓ D.chosenGroupOrder := by exact_mod_cast hh
  have vBound : (padicValNat ℓ D.chosenGroupOrder : ℝ≥0∞) ≤ crudeUnit ℓ D := by simp [crudeUnit]
  have budget := rowBudget_bound (D := D) (ℓ := ℓ) (defects := defects)
    hJ.rank_mem.1 hJ.rank_mem.2 hJ.t_le
    (padicValNat ℓ D.chosenGroupOrder : ℝ≥0∞)
    (padicValNat ℓ (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose : ℝ≥0∞)
    hVal vBound hs' hq.2 countBound (hS π) blockBound
  have samePlaces :
      (placesDividing D.E ℓ ∪ placesAboveG D) \ placesDividing D.E ℓ =
        placesAboveG D \ placesDividing D.E ℓ := sup_sdiff_left_self
  have sameFinset : (samePlaces ▸ hG).toFinset = hG.toFinset := by
    ext v
    simp only [Set.Finite.mem_toFinset, samePlaces]
  simpa only [defects, blockRep, blockLoss, Option.elim_none, Option.elim_some, tateTwist, twist, T,
    sameFinset] using! budget

end GRH
