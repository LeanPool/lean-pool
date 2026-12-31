/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Finset.Interval
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.RootsOfUnityPoints
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.WeightCongruence.WeightCongruence
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.TiltingLemma

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Tied conditions at new primes shrink Selmer groups. At new split primes a slope ties a cocycle's
value on tame inertia to its value at Frobenius, as the twist chosen later nearly imposes, and by
reciprocity a good prime and a generic slope shorten a long tied Selmer group, so boundedly many
primes make all these groups short. Lowering Selmer groups mod ℓ^n by new local conditions at
Chebotarev primes with trivial Frobenius is known. Related work: Fakhruddin–Khare–Patrikis, Relative
deformation theory and lifting irreducible Galois representations, 2021; Mazur–Rubin, Diophantine
stability, 2018; Darmon–Diamond–Taylor, Fermat's Last Theorem, 1995.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

This file: Boundedly many tied primes shorten Selmer groups; one anticyclotomic twist then does,
controlling L-values. -/

@[expose] public section

namespace GRH

open Module Fintype NeZero Finset Fint
variable {ℓ} [ThePrime ℓ] {E ι : Type} [Field E] [UnramCMField E] [Finite ι] {n : ι → Type} [∀ i,
  Fintype (n i)] {S₀ S : Finset (FinPlace E)} {z M} {γ β : ι → _} (hS : S ⊆ S₀) (hz :
  z ∈ inertiaAbove (S₀ \ placesDividing E ℓ))
include hS hz
attribute [-simp] Set.insert_eq_of_mem

open IsLocalRing Ideal LinearMap Order Matrix.Module Function Ideal.Quotient in
/-- Let ρ_i over O (`PadicIntegerRing`) be balanced up to β_i, S ⊆ S₀, W a neighbourhood of z
inertial at S₀ off ℓ, a ∣ ℓ^M. For some J₀ and every N, some set of at most J₀ primes as in
`IsPencil` makes each tied Selmer module mod a, zero at γ_i, of length ≤ β_i.

Tied conditions at new primes shrink Selmer groups. -/
lemma exists_isPencil {O W} [CommRing O] [PadicIntegerRing O ℓ] {ρ : ∀ i, _ →* Matrix _ (n i) O}
  {L : ∀ _, Set _} (h : ∀ i, IsBalanced ℓ S (ρ i) (L i) (γ i) (β i) M) (hW : W ∈ nhds z) {a : O} :
  a ∣ ℓ ^ M → ∃ J₀, ∀ N, let X T J x i a := selmerModule (ρ i) (unionWithConj S T) (L i ∪
    tieRelations J x i ∪ {.single (γ i) 1}) (QuotSpan a)
  let Q := IsPencil ℓ S₀ (fun i g ↦ reduceModPow ℓ M (ρ i) g = 1) W N
  ∃ P₀ J x, Q P₀ J x ∧ #J ≤ J₀ ∧ ∀ i, length O (X J J x i a) ≤ β i := by
  refine WfDvdMonoid.induction_on_irreducible a (by simp [ne] at ·) (fun a u _ ↦
    ⟨1, (exists_isAnticyclotomicAt · ∅ S₀.finite_toSet (Subgroup.subset_normalClosure (by simpa))
    hW |>.imp fun P₀ ⟨_, _, A, _⟩ ↦ ⟨{P₀}, fun _ ↦ (A, 0), by constructor <;> simp_all [IsAuxiliary,
    isSplit_of_q_prime], by simp [(length_mono le_top).trans, u]⟩)⟩) fun a ϖ z hϖ ih ha ↦ ?_
  obtain _ := NeZero.mk z, NeZero.mk hϖ.ne_zero, dvd_of_mul_left_dvd ha
  have F i J R : Finite (selmerModule ..) := let := IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
    have ⟨_, _, _, _, _, H⟩ :=
      exists_corepresenting_coords _ (ρ i) ((h i).isLocallyConstant.eventually_eq 1)
          (finite_toSet J) R
    .of_injective _ (H _ (nsmul_quot_eq_zero ha) fun g e b ↦ congr($e • b).trans
      (by simp)).2.1.injective
  have finite_length i (J : Finset (FinPlace E)) R :
      length O (selmerModule (ρ i) J R (QuotSpan (ϖ * a))) ≠ ⊤ := by
    let _ := F i J R
    exact length_ne_top
  let f : {f // ker f = ⊥} := ⟨_, (span {a}).ker_liftQ_eq_bot' ((span {ϖ * a}).mkQ ∘ₗ (ϖ • 1)) (ext
    (by simp [ker_comp, mem_span_singleton, mul_dvd_mul_iff_left, ne]))⟩
  obtain ⟨J₁, ih⟩ := ih (dvd_of_mul_left_dvd ha)
  let cost i := length O (Fin J₁ →₀ Bool × n i → QuotSpan (ϖ * a)) +
    length O (selmerModule (ρ i) (unionWithConj S ∅) ∅ (QuotSpan (ϖ * a)))
  let limit := ((J₁ : ℕ∞) + ∑ i, cost i).toNat
  refine ⟨limit, ?_⟩
  intro N X Q
  choose P₀ J x q d b using ih N
  have I {J x} (hp : Q P₀ J x) T ⦃k : O⦄ (hk : k ∣ ℓ ^ M) {i R K} l : selmerModule (ρ i)
    (unionWithConj S J) R (QuotSpan k) ⊓ ker (pi fun v : ↥(J \ T) ↦ evalConjPair (x v).1.γ) ≤
    selmerModule _ (unionWithConj S T) K _ := fun c ⟨a, z'⟩ ↦ selmerModule_mono
    a l fun v o ↦ have ⟨w, j, e⟩ : ∃ w ∈ J \ T, v = w ∨ v = star w := by clear * - o; grind
    (hp.anticyclotomic w (sdiff_subset j) |> fun p ↦
        exists_conj_side_detects (nsmul_quot_eq_zero hk) _ p.tame_gen.2.2
      p.notMem (by clear * - o h; grind [inertiaAbove, IsBalanced]) e).elim fun b ⟨_, _, H⟩ ↦
    (H c a congr(($z' ⟨w, j⟩ ⟨b, ·⟩))).1
  let g (s : _ × _) k i := length O (X s.1 s.1 s.2 i k)
  obtain ⟨⟨J, x⟩, ⟨h₀, B, d⟩, W⟩ := (InvImage.wf (univ.sum <| g · (ϖ * a)) wellFounded_lt).has_min
    {t | Q P₀ t.1 t.2 ∧ g t a ≤ β ∧ #t.1 + univ.sum (g t (ϖ * a)) ≤ limit} ⟨(J, x), q, b, by
    unfold limit cost
    have finite_finsupp i : length O (Fin J₁ →₀ Bool × n i → QuotSpan (ϖ * a)) ≠ ⊤ := by
      let _ : Finite (QuotSpan (ϖ * a)) := inferInstance
      let _ : Finite (Fin J₁ →₀ Bool × n i → QuotSpan (ϖ * a)) :=
        Finite.of_injective DFunLike.coe DFunLike.coe_injective
      exact length_ne_top
    grw [ENat.natCast_toNat, d, sum_le_sum fun i _ ↦ by grw [← relLength_add_length_inf,
      length_mono (I q ∅ ha bot_le), relLength_ker, length_mono le_top, length_top, length_pi,
      (by simpa : ENat.card _ ≤ .card (Fin J₁)), ← length_finsupp]]
    all_goals simp [finite_length, finite_finsupp, -length_finsupp, sum_add_distrib]⟩
  refine ⟨_, _, _, h₀, Nat.cast_le.1 (le_of_add_le_left d), fun i ↦
    by_cases (h₀.length_le_of_unseen_class (h i) rfl hS ha · fun P q Z r ↦
    relLength_eq_zero.1 (not_bot_lt_iff.1 fun y ↦ ?_)) fun u ↦ (B i).trans' (length_le_of_le_map
    ((f.val.compLeft _).compLeft _) _ (mk_surjective.comp_left.comp_left.forall.2 fun s v ↦ by
    choose a e using (mem_span_singleton.1 <| hϖ.maximalIdeal_eq.le fun h ↦ u ⟨_, v, ·, ·, h.map _⟩)
    cases funext₂ e
    exact ⟨(a · ·), v.imp (fun h ↦ (comp_mem_obeying_iff .id).2 (f.property.le <|
      (comp_mem_obeying_iff _).1 h · · ·)) (.desc _ _ · (ker_eq_bot.1 f.property).comp_left),
      rfl⟩))⟩
  have K := by simpa [q, ker_pi, iInf_subtype] using I (r 0) J
  choose b c H using fun k [NeZero k] ↦
    tilting (evalConjPair Z.γ) (evalConjPair Z.φ) (X (insert P J) J x i k)
  obtain ⟨t, v, ht, hu⟩ := by simpa [residue_surjective.exists] using
    Cardinal.exists_notMem_of_length_lt (0 :: b (ϖ * a) ++ b a) (.trans_le (mod_cast
    (h i).lt_card_residue.trans_le' (by
    clear * - c; grind [card_prod, card_bool])) (Cardinal.natCast_toNat_le _))
  let u := (insert P J, update x P (Z, Pi.single i v.unit.inv))
  have A j k : X u.1 u.1 u.2 j k ≤ X u.1 J x .. ⊓ ker (evalConjPair Z.γ - (u.2 P).2 j • evalConjPair
    Z.φ) := by
    intro c member
    have subset : tieRelations (n := n j) J x j ⊆ tieRelations (insert P J) u.2 j := by
      rintro _ ⟨⟨v, side⟩, rfl⟩
      have ne : v.val ≠ P := ne_of_mem_of_not_mem v.property q
      exact ⟨(⟨v.val, mem_insert_of_mem v.property⟩, side), by
          simp only [u, Function.update_of_ne ne]⟩
    refine ⟨selmerModule_mono member ?_, ?_⟩
    · exact Set.union_subset_union (Set.union_subset_union (fun _ h ↦ h) subset) (fun _ h ↦ h)
    have tie (b : Bool) := mem_obeying.1 (mem_selmerModule_iff.1 member).2.2.1
      (Finsupp.single (idOrConjInv b Z.γ) 1 -
        Finsupp.single (idOrConjInv b Z.φ) ((u.2 P).2 j • 1)) (by
        exact Or.inl (Or.inr ⟨(⟨P, mem_insert_self ..⟩, b), by simp only [u, update_self]⟩))
    apply LinearMap.mem_ker.mpr
    funext b
    simpa [evalConjPair, relEval, funext_iff, Function.uncurry, LinearMap.funLeft] using
      congrFun (tie b.1) b.2
  have U {k} [NeZero k] hk h := (forall_update_iff ⊥ fun j r ↦ r + g u k j ≤ g (J, x) ..).2 ⟨by
    unfold g
    grw [length_mono, H k t h, length_mono, relLength_add_length_inf]
    all_goals try grw [K hk .rfl]
    grw [A]
    simp +contextual [u, smul_smul, le_iff_mem_imp_mem],
    fun j e ↦ by simpa [bot_eq_zero'] using length_mono ((A ..).trans (by simp [u, X, *]))⟩
  have L := lt_of_le_of_lt' (by simpa [bot_eq_zero', sum_update_of_mem, X] using sum_mono (U ha
    ht)) (ENat.lt_add_left (by simp [g, X, finite_length]) y)
  exact W u ⟨r _, B.trans' (le_of_add_le_right (U ‹_› hu)), by
    grw [card_insert_le, Nat.cast_succ, add_right_comm, add_assoc, add_one_le_of_lt L, d]⟩ L

open Matrix Filter MvPolynomial ENNReal NNReal CoeffRing IsDiscreteValuationRing Subalgebra

omit hS hz in
private lemma eval_line_at_one {R J : Type*} [CommRing R] (direction : J → R)
    (P : MvPolynomial J R) :
    eval (1 : Fin 1 → R) (eval₂ C (fun j ↦ 1 + C (direction j) * (X 0 - 1)) P) =
      eval 1 P := by
  rw [← eval_assoc]
  apply congrArg (fun x ↦ eval x P)
  funext j
  simp

omit hS hz in
private lemma eval_line {R J : Type*} [CommRing R] (u : Fin 1 → R) (direction : J → R)
    (P : MvPolynomial J R) :
    eval u (eval₂ C (fun j ↦ 1 + C (direction j) * (X 0 - 1)) P) =
      eval (fun j ↦ 1 + direction j * (u 0 - 1)) P := by
  rw [← eval_assoc]
  apply congrArg (fun x ↦ eval x P)
  funext j
  simp

omit hS hz in
private lemma selmerModule_twistAtPoint_one {R I J B : Type} [CommRing R] [Fintype I] [Fintype J]
    [AddCommGroup B] [Module R B] {q : ℕ}
    (θ : J → Gal(Ω/E) →* Multiplicative (ZMod q))
    (ρ : Gal(Ω/E) → Matrix I I R) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix I I R)) :
    selmerModule (twistAtPoint θ 1 (RingHom.id R) ρ) S (mapRel (RingHom.id R) '' L) B =
      selmerModule ρ S L B := by
  have plain : twistAtPoint θ (1 : J → R) (RingHom.id R) ρ = ρ := by
    funext g
    simp [twistAtPoint]
  have rel_map : mapRel (RingHom.id R) = (id : (Gal(Ω/E) →₀ Matrix I I R) → _) := by
    funext relation
    ext g row col
    simp [mapRel.eq_def]
  rw [plain, rel_map, Set.image_id]

omit hS hz in
private lemma addVal_eval_one_le_of_drop_tie {O : CoeffRing ℓ} {N : ℕ} {I Index : Type} [Fintype I]
    {J : Finset (FinPlace E)} {P₀ : FinPlace E} (o : P₀ ∈ J) (i : Index)
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (Index → ↑O))
    (ρ : Gal(Ω/E) →* Matrix I I ↑O) (galoisElement : Gal(Ω/E))
    (L : Set (Gal(Ω/E) →₀ Matrix I I ↑O))
    (G : MvPolynomial J ↑O)
    (initial : addVal ↑O (eval 1 G) ≤
      length ↑O (selmerModule (twistAtPoint (fun j : J ↦ (x j).1.h) 1 (RingHom.id _) ρ)
        (unionWithConj S J) (mapRel (RingHom.id _) ''
          (L ∪ {.single galoisElement 1} ∪ tieRelations (J.erase P₀) x i)) (QuotSpan (ℓ ^ M : ↑O))))
    (drop :
      let y (j : J) := 1 + (if (j : FinPlace E) = P₀ then 1 else (RingHom.id ↑O) ((x j).2 i)) *
        ((1 : ↑O) - 1)
      let rep := twistAtPoint (fun j : J ↦ (x j).1.h) y (RingHom.id ↑O) ρ
      let coeff := QuotSpan (ℓ ^ M : ↑O)
      length ↑O (selmerModule rep (unionWithConj S J)
        (mapRel (RingHom.id _) ''
          (L ∪ {.single galoisElement 1} ∪ tieRelations (J.erase P₀) x i)) coeff) ≤
        length ↑O (selmerModule rep (unionWithConj S J) (mapRel (RingHom.id _) ''
          (L ∪ {.single galoisElement 1} ∪ tieRelations (J.erase P₀) x i ∪
            tieRelations {P₀} x i)) coeff) +
        ∑ p : ({P₀} : Finset (FinPlace E)) × Bool,
          addVal ↑O ((1 : ↑O) • (ρ (idOrConjInv p.2 z)).map (RingHom.id ↑O) - 1).det) :
    addVal ↑O (eval 1 G) ≤ length ↑O (selmerModule ρ (unionWithConj S J)
      (L ∪ tieRelations J x i ∪ {.single galoisElement 1}) (QuotSpan (ℓ ^ M : ↑O))) +
      ∑ b, addVal ↑O (ρ (idOrConjInv b z) - 1).det := by
  have reduction := drop
  have direction_one : (fun j : J ↦
      1 + (if (j : FinPlace E) = P₀ then 1 else (RingHom.id ↑O) ((x j).2 i)) * (1 - 1)) =
      (1 : J → ↑O) := by
    funext j
    simp
  erw [direction_one] at reduction
  have combined := initial.trans reduction
  have split_ties : tieRelations (n := I) (J.erase P₀) x i ∪ tieRelations (n := I) {P₀} x i =
      tieRelations (n := I) J x i := by
    ext relation
    constructor
    · rintro (⟨⟨v, b⟩, rfl⟩ | ⟨⟨v, b⟩, rfl⟩)
      · exact ⟨(⟨v.val, mem_of_mem_erase v.property⟩, b), rfl⟩
      · have same : v.val = P₀ := mem_singleton.1 v.property
        exact ⟨(⟨v.val, show v.val ∈ J from same.symm ▸ o⟩, b), rfl⟩
    · rintro ⟨⟨v, b⟩, rfl⟩
      by_cases same : v.val = P₀
      · exact Or.inr ⟨(⟨v.val, mem_singleton.2 same⟩, b), rfl⟩
      · exact Or.inl ⟨(⟨v.val, mem_erase.2 ⟨same, v.property⟩⟩, b), rfl⟩
  have relations :
      (L ∪ {.single galoisElement 1} ∪ tieRelations (J.erase P₀) x i) ∪ tieRelations {P₀} x i =
        L ∪ tieRelations J x i ∪ {.single galoisElement 1} := by
    rw [Set.union_assoc (L ∪ {_}), split_ties]
    ac_rfl
  have normalized :
      selmerModule (twistAtPoint (fun j : J ↦ (x j).1.h) (1 : J → ↑O) (RingHom.id _) ρ)
        (unionWithConj S J)
        (mapRel (RingHom.id _) ''
          ((L ∪ {.single galoisElement 1} ∪ tieRelations (J.erase P₀) x i) ∪ tieRelations {P₀} x i))
        (QuotSpan (ℓ ^ M : ↑O)) =
      selmerModule ρ (unionWithConj S J)
        (L ∪ tieRelations J x i ∪ {.single galoisElement 1}) (QuotSpan (ℓ ^ M : ↑O)) := by
    exact (selmerModule_twistAtPoint_one (fun j : J ↦ (x j).1.h) ρ _ _).trans
      (congrArg (fun L ↦ selmerModule ρ (unionWithConj S J) L (QuotSpan (ℓ ^ M : ↑O)))
        relations)
  erw [normalized] at combined
  have determinant_sum :
      (∑ p : ({P₀} : Finset (FinPlace E)) × Bool,
        addVal ↑O ((1 : ↑O) • (ρ (idOrConjInv p.2 z)).map (RingHom.id ↑O) - 1).det) =
        ∑ side : Bool, addVal ↑O (ρ (idOrConjInv side z) - 1).det := by
    rw [Fintype.sum_prod_type]
    simp only [one_smul, sum_const, card_univ, Fintype.card_coe, card_singleton]
    apply Finset.sum_congr rfl
    intro side _
    have mapped : (ρ (idOrConjInv side z)).map (RingHom.id ↑O) =
        ρ (idOrConjInv side z) := rfl
    rw [mapped]
  erw [determinant_sum] at combined
  exact combined

omit hS hz in
private lemma normLength_eval₂_le {O R : CoeffRing ℓ} {J : Type}
    (h : O ≤ R) (y : J → ↑O) (P : MvPolynomial J ↑O) {bound : ℝ≥0∞}
    (estimate : ellVal (eval y P).val ≤ bound) :
    R.normLength (addVal ↑R (eval₂Hom (inclusion h).toRingHom ((inclusion h).toRingHom ∘ y) P)) ≤
        bound := by
  have evaluation : eval₂Hom (inclusion h).toRingHom ((inclusion h).toRingHom ∘ y) P =
      (inclusion h).toRingHom (eval y P) := by
    symm
    simpa only [RingHom.comp_id, eval₂_id, coe_eval₂Hom] using
      eval₂_comp_left (inclusion h).toRingHom (RingHom.id _) y P
  rw [normLength_addVal, evaluation]
  exact estimate

omit hS hz in
private lemma aux_pointChar_isFromU1 {J : Finset (FinPlace E)} {q : ℕ} [NeZero q]
    (data : J → AuxPrimeData E q)
    (auxiliary : ∀ j : J, IsAnticyclotomicAt (placesDividing E ℓ) j.val (data j))
    {I : Set (FinPlace E)} {y : J → PadicAlgCl ℓ} (hy : ∀ j, y j ^ q = 1)
    (outside : ∀ j : J, j.val ∉ I → y j = 1) :
    IsFromU1 (placesDividing E ℓ) I (pointChar (fun j ↦ (data j).h) y hy) := by
  let θ (j : J) := (data j).h
  choose φ hφ hfinite hchar using fun j : J ↦ (auxiliary j).exists_ideleChar
  use (LocallyConstant.unflip (⟨θ ·, (auxiliary _).isLocallyConstant⟩)).isLocallyConstant.comp
      (pointChar (Pi.evalMonoidHom _) y hy), pointChar φ y hy, by simp [hφ],
    fun u hu k ↦ prod_eq_one _ fun j ↦ by
      by_cases member : j.val ∈ I <;> simp +contextual [*],
    (by simp [hchar _ · · ·])

/-- Let ρ_i be balanced up to β_i, val_k families, z inertial at S₀ off ℓ, v(μ(z) − 1) ≤ c, β_i + v
det(ρ_i z − 1) + v det(ρ_i z^{−c} − 1) ≤ B_i < ∞, η > 0. Some I, ψ make ψ^d, 1 ≤ d ≤ m, twists
(`IsAuxTwist`) raising v(val_k) by ≤ 8c + η, with ψ^dρ_i of Selmer length ≤ B_i + η.

One anticyclotomic twist makes all Selmer groups short. -/
lemma exists_anticyclotomic_twist {κ T : Type} [Finite κ] [Finite T] {O : CoeffRing ℓ} {ρ : ∀ i,
  _ →* Matrix _ (n i) O} {μ : κ → T → _} {L : ∀ _, _} {B : ι → _} (hρ : ∀ i, IsBalanced ℓ S (ρ i)
  (L i) (γ i) (β i) M) {val : κ → _} (hf : ∀ k, IsFamily S₀ (μ k) (val k)) (hB : ∀ i, B i ≠ ⊤) (hβ :
  ∀ i, O.normLength (β i + ∑ b, addVal _ (ρ i (idOrConjInv b z) - 1).det) ≤ B i) {c η : ℝ≥0} (hc :
  ∀ k t, ellVal ((μ k t z).val - 1) ≤ c) (hη : 0 < η) m : ∃ I ψ, ∀ d ∈ Set.Icc 1 m,
  (∀ k, ellVal (val k I (ψ ^ d)) ≤ ellVal (val k ∅ 1) + 8 * c + η) ∧ IsAuxTwist S₀ I (ψ ^ d) η ∧
  ∀ i, ∀ᶠ O' in atTop, ∃ hO : O ≤ O', ∃ ψ', (∀ g, (ψ' g).val = (ψ ^ d) g) ∧
  O'.normLength (length O' (selmerModule (twistRep (inclusion hO).toRingHom ψ' (ρ i))
      (unionWithConj S I)
  (mapRel (inclusion hO).toRingHom '' (L i ∪ {.single (γ i) 1})) (QuotSpan (ℓ ^ M : ↑O')))) ≤ B i +
  η := by
  choose J₀ hJ using exists_isPencil hS hz hρ ((Eventually.all fun k ↦ .all fun t ↦
    ((IsUltrametricDist.isClosed_ball ..).preimage (Units.continuous_val.comp
        ((hf _).continuous_unitary
    _))).compl_mem_nhds (ellVal_le_iff.1 (hc k t)).not_gt).and (.all fun i ↦ (((hρ
    i).isLocallyConstant.comp_continuous continuous_conjGal.inv).prodMk
    (hρ i).isLocallyConstant).eventually_eq z)) dvd_rfl
  choose δ hδ small_delta using exists_pos_mul_lt hη (J₀ * 8 + 2)
  let B' : ι ⊕ κ → ℝ≥0∞ := B ⊕ᵥ fun k ↦ ellVal (val k ∅ 1) + 8 * c
  have finite_bound : ∀ s, B' s ≠ ⊤ := by
    intro s
    cases s with
    | inl i => exact hB i
    | inr k =>
      have finite_val : ellVal (val k ∅ 1) ≠ ⊤ := by simp [ellVal, (hf k).val_empty_ne_zero]
      exact ENNReal.add_ne_top.2 ⟨finite_val, ENNReal.mul_ne_top (by norm_num) (by simp)⟩
  let b (s : ι ⊕ κ) : ℝ≥0 := (B' s).toNNReal
  have W : (fun s ↦ (b s : ℝ≥0∞)) = B' := funext fun s ↦ ENNReal.coe_toNNReal (finite_bound s)
  choose k hk using (exists_roots_of_unity_ellVal_le hδ 1 _ 1 _ b).exists
  choose N hN l using ((exists_roots_of_unity_ellVal_le hδ m _ _ J₀ (δ + b · + J₀ * 8 * δ)).and
    (Ici_mem_atTop _)).exists
  choose P₀ J x hp hJ hl using hJ N
  let θ (j : J) := (x j).1.h
  obtain ⟨A, o, q, a⟩ := hp.auxiliary, hp.helper_mem, J.erase_subset P₀,
      fun j : J ↦ hp.anticyclotomic _ j.property
  have Q {y hy I} (outside : ∀ j, ↑j ∉ I → y j = (1 : PadicAlgCl ℓ) :=
      by simp +contextual [t]) :
      IsFromU1 (placesDividing E ℓ) I (pointChar θ y hy) :=
    aux_pointChar_isFromU1 (I := I) (fun j : J ↦ (x j).1) a hy outside
  have U {I} : I ⊆ J → IsAuxiliary S₀ I := by clear * - A; grind
  have K {k} I (v : J) s :=
      ((hf k).val_insert_le I v · (U s) · · _ _ (a v).isPlaceOver (a v).isFrob)
  choose O' hN hk hO hm V hV using (hN.and (hk.and (.and (Ici_mem_atTop O) (.and (.all fun p :
    (κ × T) × J × ℤˣ ↦
    eventually_mem (norm_eq_one_of_continuous ((hf p.1.1).continuous_unitary p.1.2) ((x
    p.2.1).1.φ ^ p.2.2.val)).le) (.all fun p : κ × Set.Iic J ↦ (
    let ⟨_, _, g, c, a, b⟩ := (hf p.1).exists_interp _ (U p.2.property);
    .mono (.all (eventually_mem <| a ·)) fun O H ↦
    ⟨∑ i, C ⟨_, H i⟩ * ∏ j, X j ^ (θ j (g i)).toAdd.val, by simp [b]⟩ : ∀ᶠ O : CoeffRing ℓ in _,
    ∃ F, ∀ {y} hy, (eval y F : O.val).val = val p.1 p.2 (pointChar θ (y ·) hy))))))).exists
  let e := (inclusion hO).toRingHom
  have r i := hp.length_le_of_drop_ties i (by simp [reduceModPow,
    (hρ i).unramified · <| ·.imp fun _ ↦ by gcongr]) k l fun _ ↦ id
  let t (s : ι ⊕ κ) (j : J) := ite (↑j = P₀) 1 (s.elim (e ∘ (x j).2) 0)
  choose G g g' using fun i ↦ exists_sharp_fitting_poly (.id _) (unionWithConj S J)
    (a · |>.isLocallyConstant) (hρ i).isLocallyConstant (L i ∪ {.single (γ i) 1} ∪ tieRelations
        (J.erase P₀) x i) 1
  -- First along a line.
  let probes : (J × ι × Bool) ⊕ ((κ × T) × J × ℤˣ) → Polynomial ↑O' :=
    (fun (v, i, side) ↦ ((ρ i (idOrConjInv side (x v).1.φ)⁻¹).map e).charpoly) ⊕ᵥ
      (fun probe ↦ Polynomial.X - Polynomial.C ⟨_, hm probe⟩)
  let line (s : (ι ⊕ κ) × Set.Icc (1 : ℕ) 1) : MvPolynomial (Fin 1) ↑O' :=
    eval₂ C (fun j ↦ 1 + C (t s.1 j) * (X 0 - 1))
      (s.1.elim (.map e ∘ G) (V ⟨·, {P₀}, by simpa⟩))
  have monic (probe) : (probes probe).Monic := by
    cases probe with
    | inl j => exact Matrix.charpoly_monic _
    | inr j => exact Polynomial.monic_X_sub_C _
  let degree_per_prime := (∑ i, Fintype.card (n i) * 2) +
    Fintype.card κ * Fintype.card T * Fintype.card ℤˣ
  have degree : ∑ probe, (probes probe).natDegree ≤ J₀ * degree_per_prime := by
    have sum_eq : ∑ probe, (probes probe).natDegree = #J * degree_per_prime := by
      simp [degree_per_prime, probes, Fintype.sum_sum_type, ↓sum_prod_type]
      ring_nf
    rw [sum_eq]
    exact Nat.mul_le_mul_right _ hJ
  have line_bound (s : (ι ⊕ κ) × Set.Icc (1 : ℕ) 1) :
      ellVal ((line s).eval 1).val ≤ b s.1 := by
    have evaluated : (line s).eval 1 =
        eval 1 (s.1.elim (.map e ∘ G) (V ⟨·, {P₀}, by simpa⟩)) :=
      eval_line_at_one (t s.1) _
    rw [evaluated]
    obtain ⟨i | k', _⟩ := s
    · change ellVal (eval 1 (MvPolynomial.map e (G i))).val ≤ b (.inl i)
      rw [← eval₂_eq_eval_map]
      have evaluation : eval₂ e (1 : J → ↑O') (G i) = e (eval 1 (G i)) := by
        rw [← MvPolynomial.eval₂_id, MvPolynomial.eval₂_comp_left]
        simp only [RingHom.comp_id]
        apply congrArg (fun y ↦ eval₂ e y (G i))
        funext j
        simp
      rw [evaluation]
      simp only [congrFun W, B', Sum.elim_inl]
      have fixed : ellVal (e (eval 1 (G i))).val = O.normLength (addVal ↑O (eval 1 (G i))) :=
        calc
          _ = ellVal (eval 1 (G i)).val := rfl
          _ = _ := (normLength_addVal (O := O) (eval 1 (G i))).symm
      rw [fixed]
      have reduction := r i (↑O) (RingHom.id _) (u := 1) (one_pow _) {P₀}
        (idOrConjInv ·.2 z) (by simpa) (by simp) (by simpa using! hp.helper_near.2 i)
        (S := unionWithConj S J)
        (L := L i ∪ {.single (γ i) 1} ∪ tieRelations (J.erase P₀) x i)
      have combined := addVal_eval_one_le_of_drop_tie o i x (ρ i) (γ i) (L i)
        (G i) (g i) reduction
      exact (normLength_mono (O := O) (combined.trans (add_le_add (hl i) le_rfl))).trans (hβ i)
    · change ellVal (eval 1 (V ⟨k', {P₀}, by simpa⟩)).val ≤ b (.inr k')
      have values : ∀ j : J, ((1 : J → ↑O') j).val ^ ℓ ^ N = 1 := fun _ ↦ one_pow _
      rw [hV _ values]
      simp only [congrFun W, B', Sum.elim_inr]
      convert! K ∅ ⟨_, o⟩ (by simpa) nofun 1 ⟨.const _, 1, by simp⟩ c (by
        simpa [ellVal_le_iff, dist_eq_norm'] using hp.helper_near.1 k')
      ext
      simp
  obtain ⟨u, f₃, root_bounds⟩ := hk (Fin 1) _ le_rfl probes line 1 monic degree (by simp) line_bound
  have p j := (root_bounds j).1
  have s j := (root_bounds j).2
  choose F f ϕ using fun i ↦ exists_sharp_fitting_poly e (unionWithConj S J)
    (a · |>.isLocallyConstant) (hρ i).isLocallyConstant (L i ∪ {.single (γ i) 1})
      (fun j ↦ 1 + t (.inl i) j * (u 0 - 1))
  have line_value (v : ι ⊕ κ) :
      ellVal (eval (fun j ↦ 1 + t v j * (u 0 - 1))
        (v.elim (.map e ∘ G) (V ⟨·, {P₀}, by simpa⟩))).val ≤ ↑δ + ↑(b v) := by
    simpa only [line, pow_one, eval_line, ENNReal.coe_add] using f₃ ⟨v, 1, by simp⟩
  have left_value i :
      ellVal (eval₂Hom e (fun j ↦ 1 + t (.inl i) j * (u 0 - 1)) (G i)).val ≤
        ↑δ + ↑(b (.inl i)) := by
    simpa only [Sum.elim_inl, Function.comp_apply, ← eval₂_eq_eval_map, coe_eval₂Hom] using
      line_value (.inl i)
  have right_value k' :
      ellVal (eval (fun j ↦ 1 + t (.inr k') j * (u 0 - 1)) (V ⟨k', {P₀}, by simpa⟩)).val ≤
        ↑δ + ↑(b (.inr k')) := by
    simpa only [Sum.elim_inr] using line_value (.inr k')
  -- Then to common roots of unity.
  choose ζ f hζ w using hN J (Set.Icc 1 m) (by simpa) _ (·.1.elim F (V ⟨·, J, by simp⟩)) _
    (Polynomial.monic_X_pow_sub_C 1 <| ne_of_gt ·.property.1) (by simp [-map_one]; rfl) (fun s j ↦
    (dvd_one_add_mul_pow_sub_one (t s.1 j) (p 0) 0 .refl).1) (by
    rintro ⟨i | k', _⟩
    · simp only [Sum.elim_inl, ENNReal.coe_add, ENNReal.coe_mul, coe_natCast, coe_ofNat]
      grw (transparency := default) [← normLength_addVal, (f i).trans (r i _ e (p 0) _ _ q (by simp)
        fun _ ↦ rfl), g' i _ e, map_add, normLength_addVal, left_value i, map_sum,
        sum_le_sum fun z _ ↦
        normLength_addVal _ ▸ (ellVal_le_ellVal ((dvd_iff_norm_le ..).1 ⟨det _, by
          erw [eval_charpoly, ← det_mul, sub_one_mul]; congr
          simp [← Matrix.map_mul, ← map_mul, smul_one_eq_diagonal]⟩)).trans
        (s 0 (.inl (⟨_, q z.1.property⟩, i, z.2))), ← hJ]
      simp only [sum_const, card_univ, mem_erase, ne_eq, card_prod, card_coe, card_bool,
        nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, add_eq_top, coe_ne_top, or_self, not_false_eq_true,
        add_le_add_iff_right_of_ne_top]
      gcongr
      norm_num
    simp only [Sum.elim_inr, ENNReal.coe_add, ENNReal.coe_mul, coe_natCast, coe_ofNat]
    have y j : (1 + t (.inr k') j * (u 0 - 1)).val ^ ℓ ^ N = 1 := mod_cast l.dest.choose_spec ▸ by
      simp [pow_add, pow_mul, t, add_ite, *]
    grw [← right_value k', hV _ y, hV _ y, ← hJ, ← q,
      ← @Finset.induction_on' _ (fun I ↦ ellVal (val k' (insert
      P₀ I) (pointChar θ _ y)) ≤ _ + #I * 8 * _) _ _ (by simp) fun v I a b w i ↦ ?_, insert_erase o]
    lift v to J using q a
    have different : (v : FinPlace E) ≠ P₀ := (mem_erase.1 a).1
    grw [I.insert_comm, K _ v (by grw [b]; simp [*]) (by simp [*]) _ Q δ fun z t ↦ (ellVal_le_ellVal
      ((hp.pointChar_idOrConjInv y v true).2 different ▸ by fin_cases t <;> simp [t, probes,
      (isUnit_iff_norm_eq_one _).1 (.of_pow_eq_one (p 0) out),
      norm_eq_one_of_continuous, (hf _).continuous_unitary, sub_div', inv_eq_one_div,
      norm_pos_iff.1, norm_sub_rev,
      mul_comm (u 0).val, mul_one_div, -one_div])).trans (s 0 (.inr ((k', z), v, -t))), i]
    simp [w, add_mul, add_assoc])
  replace f s := (f s).trans (.trans_eq (coe_le_coe.2 (by linarith)) congr($W _ + η))
  have hd d j : (ζ j ^ d).val ^ ℓ ^ N = 1 := mod_cast by simp [pow_right_comm _ d, hζ]
  use J, pointChar θ _ (hd 1), fun d e ↦ ?_
  rw [show _ ^ d = pointChar θ _ (hd d) by ext; simp [← prod_pow, pow_right_comm]]
  refine ⟨(hV .. ▸ f ⟨.inr ·, d, e⟩ :), ⟨A, Q, _, fun v ↦
    ⟨(a v).notMem, map_one _, _, _, (a v).tame_gen.2.2⟩, ?_⟩, ?_⟩
  · refine (sum_le_card_nsmul _ _ ↑δ fun v _ ↦
      (hp.pointChar_idOrConjInv (hd d) v true).1 ▸ by simpa using w v ⟨d, e⟩).trans ?_
    have aux : (J₀ : ℝ≥0) ≤ J₀ * 8 + 2 := by
      have twice : (J₀ : ℝ≥0) * 1 ≤ J₀ * 8 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      simpa only [mul_one] using twice.trans (le_add_of_nonneg_right zero_le_two)
    have delta_bound : (J₀ : ℝ≥0) * δ ≤ η :=
      (mul_le_mul_of_nonneg_right aux (by positivity)).trans small_delta.le
    calc
      _ ≤ (J₀ : ℝ≥0∞) * δ := by
        simp only [nsmul_eq_mul]
        gcongr
        simpa only [Finset.card_univ, Fintype.card_coe] using hJ
      _ ≤ (η : ℝ≥0∞) := by exact_mod_cast delta_bound
  · intro i
    refine mem_atTop_sets.2 ⟨O', fun R h ↦ ⟨hO.trans h,
      pointChar θ (inclusion h ∘ ζ ^ d) (Subtype.ext <| hd d ·), by simp, ?_⟩⟩
    let point : J → ↑R := (inclusion h).toRingHom ∘ ζ ^ d
    have length_bound := ϕ i (↑R) (inclusion h).toRingHom point
    have eval_bound := normLength_eval₂_le h (ζ ^ d) (F i) (f ⟨.inl i, d, e⟩)
    exact (normLength_mono (O := R) length_bound).trans eval_bound

end GRH
