/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cyclotomic.OddSha.OddShaBound
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.TiltingLemma

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Triangular Taylor–Wiles primes controlling the even classes (see
New.Selmer.TrianglePrimes).

This file: A value of an even class vanishes if all its cyclic images vanish. Odd Kummer-type maps
with reciprocity law against even classes, primitive, with prescribed zeros. -/

@[expose] public section

namespace GRH

/-- Let c lie in `evenClasses` for the twist −e modulo ℓ^r. If b is killed by every additive
map u to ℤ/ℓ^r for which u∘c is a continuous cocycle for cyc^{−e}, then b = 0. -/
lemma eq_zero_of_mem_evenClasses {ℓ} [ThePrime ℓ] {E} [Field E] [UnramCMField E] {O S r e b c} (k :
  c ∈ evenClasses (E := E) O S r e) (h : ∀ u : _ →+ ZMod (ℓ ^ r),
  (u <| c ·) ∈ Z1 (charRep _ (cycCharMod Ω (ℓ ^ r) ^ e)⁻¹) → u b = 0) : b = 0 :=
  QZ.eq_zero_of_forall_hom_eq_zero ((QZ.bijective_ofZMod_comp (funext <| nsmul_quot_eq_zero ∘' ·)
  ).2.forall.2 fun u ↦ by simp [h u ⟨(k.1.2.comp _).continuous, by simp [tateTwist, cycInv, charRep,
  CharP.cast_eq_zero, ↓← map_pow, ← map_inv, mem_selmerModule_iff.1 k.1, map_cycChar_smul u r]⟩])

open Finset Function NumberField selmerZ1 Subgroup IsCMField
variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [UnramCMField E] (r : ℕ) (w : FinPlace E)

/-- A triple (w, A, σ): w a place of prime norm not above ℓ, A a place of Ω over w, σ a
geometric Frobenius at A fixing μ_{ℓ^r}. -/
def IsSplitPlace (x : FrobeniusDatum E) := ↑ℓ ∉ x.w.asIdeal ∧ cycCharMod Ω (ℓ ^ r) x.frob = 1

/-- The prime of the maximal real subfield E⁺ below w. -/
noncomputable abbrev primeBelowPlus := w.below (maximalRealSubfield E)

/-- A locally constant z with values in ℤ/ℓ^r, on the kernel of cyc mod ℓ^r an odd homomorphism
of twist e + 1, with a reciprocity law off the finite set T bounding the ramification of
even cocycles of twist −e that vanish on Φ. -/
structure IsLaw e (Φ : Set _) (T : Finset _) (z : Gal(Ω/E) → ZMod (ℓ ^ r)) where
  isLocallyConstant : IsLocallyConstant z
  map_conj_mul g a b : cycCharMod Ω (ℓ ^ r) a = 1 → cycCharMod Ω (ℓ ^ r) b = 1 →
    z (g * a * g⁻¹ * b) = cycCharMod Ω (ℓ ^ r) g ^ (e + 1) * z a + z b
  odd b : cycCharMod Ω (ℓ ^ r) b = 1 → z (conjGal b) = -z b
  reciprocity {J : Type} [Fintype J] (x : J → _) : Injective (primeBelowPlus <| x · |>.w) → (∀ j,
    IsSplitPlace r (x j) ∧ primeBelowPlus (x j).w ∉ T) → ∀ j, (∀ i ≠ j, z (x i).frob = 0) → ∀ O,
    ∀ c ∈ evenClasses O (.range (x · |>.w)) r e,
    (∀ g ∈ Φ, c g = 0) → ∀ n : ℕ, 2 * z (x j).frob ∣ n → n • c (x j).isPlaceOver.tameGenerator = 0

lemma primeBelowPlus_star : primeBelowPlus (star w) = primeBelowPlus w := by
  ext x; exact congr($(Subtype.ext (mem_maximalRealSubfield_iff_star_eq.1 x.val.property)) ∈
      w.asIdeal)

private lemma card_killed_cocycles {r : ℕ} {I : Type*} {ι : Type} {k q : ℕ}
    [Fintype I] [fintypePlaces : Fintype ι]
    [nonzeroLevel : NeZero q] (hf : 4 ≤ Fintype.card (InfinitePlace E)) (hI : k ≤ Fintype.card I)
    {x : I → FrobeniusDatum E} (hx : ∀ i, IsSplitPlace r (x i))
    (i : Injective fun j ↦ primeBelowPlus (x j).w)
    (p : Gal(Ω/maximalRealSubfield E) → Gal(Ω/E))
    (c₀ : Gal(Ω/maximalRealSubfield E))
    (o : ∀ g, let res := (AlgEquiv.restrictScalarsHom (maximalRealSubfield E) : Gal(Ω/E) →* _);
      res (p g) = if g ∈ res.range then g else g * c₀)
    (κ : Gal(Ω/maximalRealSubfield E) →* ℤ_[ℓ]ˣ)
    (κ_eq : ∀ g, κ g = cycChar Ω ℓ (p g)) (continuous_character : Continuous (cycChar Ω ℓ ∘ p))
    {V : OpenNormalSubgroup Gal(Ω/maximalRealSubfield E)}
    (U : ∀ s : Gal(Ω/E), cycCharMod Ω (ℓ ^ r) s = 1 →
      AlgEquiv.restrictScalarsHom (maximalRealSubfield E) s⁻¹ ∈ V)
    (cyclic : ∀ g ∈ V, cycCharMod Ω (ℓ ^ r) g = 1) (hm : ℓ ∣ ℓ ^ r)
    {S : Finset (FinPlace (maximalRealSubfield E))}
    (hS : ∀ a, a ∈ S ↔ a ∈ placesDividing (maximalRealSubfield E) ℓ ∪
      Set.range (primeBelowPlus <| x · |>.w))
    (P : FinPlace (maximalRealSubfield E) → ClosurePlace) (hP : ∀ u, IsPlaceOver (P u) u)
    (A : DiscreteModule (ZMod (ℓ ^ r)) Gal(Ω/maximalRealSubfield E)) [finiteModule : Finite A]
    (kernel_card : Nat.card ((ℓ • LinearMap.id : A →ₗ[ZMod (ℓ ^ r)] A).ker) = ℓ)
    (trivial : ∀ g ∈ V, A.ρ g = 1)
    (L : ∀ (B : DiscreteModule (ZMod (ℓ ^ r)) Gal(Ω/maximalRealSubfield E)),
      (∀ {g}, A.ρ g = 1 → B.ρ g = 1) → ∀ u ∈ S,
      (d0 (B.restrictTo (decompGroup _ (P u))).ρ).range ≤
        .pi {g | ↑ℓ ∈ u.asIdeal → κ g = 1} ⊥)
    (hu' : ∀ g ∈ inertiaAbove (↑S)ᶜ, A.ρ g = 1)
    (C : ∀ c, IsComplexConj c → A.ρ c = 1)
    {I₁ : Set Gal(Ω/maximalRealSubfield E)} (s : SplitPlaces (ℓ ^ r) q I₁ V ι)
    (hT : ∀ v ∈ S, ↑q ∈ v.asIdeal) (d : s.FrobeniiDetectRoots) :
    let Y := selmerZ1 A (↑S) P fun u ↦ .pi {g | ↑ℓ ∈ u.asIdeal → κ g = 1} ⊥
    let Z := (smulAddHom ℕ (Y (.range s.v)) ℓ).ker
    Nat.card Z * ℓ ^ (k + 1) ≤ ℓ ^ Fintype.card ι := by
  intro Y Z
  have continuous_κ : Continuous κ := (continuous_congr κ_eq).2 continuous_character
  let K := maximalRealSubfield E
  have l : 1 ≤ ℓ := NeZero.one_le
  let W := A.submodule (ℓ • LinearMap.id).ker fun g a h ↦ by simpa using congr(A.ρ g $h)
  let _ : Finite W := Finite.of_injective ((↑) : W → A) Subtype.val_injective
  have hM : Nat.card W = ℓ := kernel_card
  have r {g} (h : A.ρ g = 1) : W.ρ g = 1 := by ext; simp [W, h]
  let ψ := ((DistribMulAction.toAddAut _ W).comp W.ρ.asGroupHom).prod (cycCharMod Ω ℓ)
  have u : V ≤ ψ.ker
    | _, h => Prod.ext (by ext; exact congr($(r (trivial _ h)) _))
      (cycCharMod_eq_one_of_dvd hm (cyclic _ h))
  let O := OpenNormalSubgroup.mk ⟨_, isOpen_mono u V.toOpenSubgroup.isOpen'⟩
  have G {D : Subgroup _} [IsClosed (SetLike.coe D)] := exists_procyclic_generator (κ.domRestrict
    D) (continuous_κ.comp continuous_subtypeVal)
    (fun g ↦ κ_eq g ▸ four_dvd_cycChar_sub_one (p g))
  obtain ⟨γ, hγ⟩ := @G _ O.isClosed
  choose v n _ B R φ Q X _ using fun g : O × _ ↦
      chebotarev (V.toOpenSubgroup.isOpen'.preimage (continuous_const_mul
    g.1.val)) ⟨g.1⁻¹, by simp⟩ (((finite_natCast_mem q).union (Set.finite_range s.v)).insert g.2)
  let t := (cond · (γ, Classical.ofNonempty)
    (dite _ (⟨c₀, ·⟩) fun _ ↦ 1, v (γ, Classical.ofNonempty)))
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, not_or,
    not_exists] at n
  let places := Sum.elim s.v (v ∘ t)
  let inertia := inertiaAbove {w | ↑q ∉ w.asIdeal ∧ w ∉ Set.range places}
  let s' : SplitPlaces ℓ q inertia O _ := ⟨fun _ h ↦ congr($(h).2), hm.trans s.dvd_level, places,
    s.v_injective.sumElim (Bool.injective_iff.2 (n (t _)).1) (by simp [n]),
    (Sum.rec s.level_notMem fun b ↦ (n (t b)).2.1),
    Sum.rec s.valRing (B ∘ t),
    Sum.rec s.isPlaceOver (R ∘' t), Sum.rec s.φ (φ ∘ t), Sum.rec (s.isFrob · |>.imp id (u ·))
    fun _ ↦ ⟨X _, (mul_mem_cancel_left (by simp)).1 (u (Q _))⟩, (by
      intro g
      constructor
      · rintro ⟨w, ⟨hq, hw⟩, A, hA, hg⟩
        exact ⟨w, hq, hw, A, hA, hg⟩
      · rintro ⟨w, hq, hw, A, hA, hg⟩
        exact ⟨w, ⟨hq, hw⟩, A, hA, hg⟩), (s.inertiaGroup_le
    · · |>.trans u), fun F _ h ↦ s.principal_sup_idelesUnitOff F (@h · · <| inclusion u ·)⟩
  have c : W.FiniteKilledFixedInj ℓ O 1 0 := ⟨‹_›, by simp [← hM], fun _ h ↦ (congr($(h).1 ·)),
    fun _ _ ↦ by simp⟩
  let target := selmerZ1 W S P (fun u ↦
    .pi {g : decompGroup Gal(Ω/K) (P u) | ↑ℓ ∈ u.asIdeal → κ g = 1} ⊥) (Set.range places)
  have finite_target : Finite target :=
    (finite_unramified_cocycles W (S := ↑S ∪ Set.range places)
      (S.finite_toSet.union (Set.finite_range places))).subset
      (fun _ (h : _ ∈ target) ↦ h.1)
  let into : Z → target := fun x ↦ ⟨fun g ↦ ⟨_, congr($(x.property).val g)⟩,
    x.val.property.imp (.imp (.imp (·.subtype_mk _) (Subtype.ext <| · · ·)) fun b ↦
      (Subtype.ext <| b · <| ·.imp (by simp +contextual [places]))) (.imp
      (Subtype.ext <| · · · · ·) (Subtype.ext <| · · ·))⟩
  have injective_into : Injective into := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (funext fun g ↦ congrArg (fun z : target ↦ (z.val g).val) eq))
  have card_le : Nat.card Z ≤ Nat.card target := Nat.card_le_card_of_injective into injective_into
  have B := (card_mul_pow_le (r <| hu' · ·) hP _ (L W r) (r <| C _ ·) s'
    (s'.card_trivialised_of_isHigmanProjective c (c.isHigmanProjective_of_coprime (.of_dvd_right
    (index_ker ψ ▸ card_subgroup_dvd_card _) (by simp [← sq, l, ← Nat.card_congr
    (MulAutMultiplicative W).toEquiv, Nat.totient_prime Fact.out,
    (hM ▸ (isCyclic_of_prime_card (α :=
    Multiplicative W) hM).card_mulAut :)]))) fun y m f ↦ by
    let F := MulAction.stabilizer Gal(Ω/K) y.toMul
    have H : V ≤ F := d y (hm.choose_spec ▸ mul_nsmul y .. ▸ nsmul_mem (m.imp id (· <|
      inclusion u ·)) _) (f <| .inl ·)
    have e j := (mul_mem_cancel_right (f (.inr j))).1 (H (Q _))
    simpa using! hγ (F.subgroupOf _) (fun g (a : κ g = 1) ↦ by
      have trivial_char : cycChar Ω ℓ (p g) = 1 := (κ_eq g).symm.trans a
      have b := o g ▸ U (p g)⁻¹ (by simp [trivial_char, cycCharMod_prime_pow_eq])
      split at b; exacts [H b, (F.mul_mem_cancel_right (by
        simpa [t, (mul_mem_cancel_left g.property).1 (u b)] using e false)).1 (H b)]) (isOpen_mono H
      V.toOpenSubgroup.isOpen').preimage_val (e true)).1 hT).trans' (mul_le_mul_left card_le _)
  grw [S.prod_le_prod (g := fun v ↦ ite (↑ℓ ∉ v.asIdeal) 1 (.card W)) fun v _ ↦ ?_, hM,
    card_infinitePlace_eq_card_infinitePlace, ← hf, ← S.card_filter_add_card_filter_not (↑ℓ ∉
    ·.asIdeal), ← hI.trans (card_le_card_of_injOn _ ?_ i.injOn)] at B
  · have positive : 0 < ℓ := NeZero.pos _
    let count := (S.filter fun w ↦ ¬ ↑ℓ ∉ w.asIdeal).card
    rw [prod_ite, prod_const, prod_const, one_pow, one_mul, Fintype.card_sum,
      Fintype.card_bool] at B
    have upper_form : ℓ ^ (Fintype.card ι + 2 + 1) * ℓ ^ count =
        ℓ ^ Fintype.card ι * ℓ ^ (count + 3) := by
      calc
        _ = ℓ ^ (Fintype.card ι + 2 + 1 + count) := (pow_add ..).symm
        _ = _ := by
          rw [show Fintype.card ι + 2 + 1 + count = Fintype.card ι + (count + 3) by omega,
            pow_add]
    have lower_form : Nat.card Z * ℓ ^ (k + count + 4) =
        Nat.card Z * ℓ ^ (k + 1) * ℓ ^ (count + 3) := by
      rw [mul_assoc, ← pow_add]
      exact congrArg (fun exponent : ℕ ↦ Nat.card Z * ℓ ^ exponent) (by omega)
    change Nat.card Z * ℓ ^ (k + count + 4) ≤ ℓ ^ (Fintype.card ι + 2 + 1) * ℓ ^ count at B
    rw [lower_form, upper_form] at B
    exact le_of_mul_le_mul_right B (pow_pos positive _)
  · simp [hS, (hx _).1]
  · split
    · simp [Pi.bot_def, *]
    exact G.elim fun γ hγ ↦ Nat.card_le_card_of_injective _ (.of_ker
      ((LinearMap.proj γ).domRestrict _) fun ⟨_, x⟩ ↦ Subtype.ext ∘ funext ∘
      hγ (cocycleKer (W.restrictTo _).ρ x.2.2) (x.left · ∘ const _) (x.2.1.isOpen_preimage {0} (by
      simp)))

private lemma section_mul_or_conj {H G : Type*} [Group H] [Group G]
    (res : H →* G) (p : G → H) (c : G) (conj : H → H)
    (injective : Injective res) (index_two : res.range.index = 2) (involution : c * c = 1)
    (section_apply : ∀ g, res (p g) = if g ∈ res.range then g else g * c)
    (conj_apply : ∀ h, res (conj h) = c * res h * c) (g h : G) :
    p (g * h) = p g * p h ∨ p (g * h) = p g * conj (p h) := by
  have twice (a : G) : c * (c * a) = a := by rw [← mul_assoc, involution, one_mul]
  by_cases hg : g ∈ res.range <;> by_cases hh : h ∈ res.range <;>
    simp [← injective.eq_iff, map_mul, conj_apply, section_apply,
      mul_mem_iff_of_index_two index_two, hg, hh, mul_assoc, involution, twice]


private lemma pull_cyclotomic_cocycle {r e : ℕ}
    (p : Gal(Ω/maximalRealSubfield E) → Gal(Ω/E)) (cp : Continuous p)
    (κ : Gal(Ω/maximalRealSubfield E) →* ℤ_[ℓ]ˣ)
    (κ_eq : ∀ g, κ g = cycChar Ω ℓ (p g))
    (product : ∀ g h, p (g * h) = p g * p h ∨ p (g * h) = p g * conjGal (p h))
    (f : Gal(Ω/E) → ZMod (ℓ ^ r))
    (hf : f ∈ Z1 (charRep _ (cycCharMod Ω (ℓ ^ r) ^ e)⁻¹))
    (even : ∀ g, f (conjGal g) = f g) :
    let ρ := (Units.map (PadicInt.toZModPow r).toMonoidHom).comp κ
    f ∘ p ∈ Z1 (charRep _ (ρ ^ e)⁻¹) := by
  intro ρ
  obtain ⟨continuous_f, cocycle⟩ := hf
  refine ⟨continuous_f.comp cp, fun g h ↦ ?_⟩
  have character : ρ g = cycCharMod Ω (ℓ ^ r) (p g) := by simp [ρ, κ_eq, cycCharMod_prime_pow_eq]
  rcases product g h with direct | reflected
  · simpa [direct, charRep, character] using cocycle (p g) (p h)
  · have equal_char : cycCharMod Ω (ℓ ^ r) (conjGal (p h)) =
        cycCharMod Ω (ℓ ^ r) (p h) := by simp [cycCharMod_prime_pow_eq, cycChar_conjGal]
    simpa [reflected, charRep, character, even, equal_char] using cocycle (p g) (conjGal (p h))

private lemma retraction_mem_inertiaAbove
    (p : Gal(Ω/maximalRealSubfield E) → Gal(Ω/E)) :
    let res : Gal(Ω/E) →* _ := AlgEquiv.restrictScalarsHom (maximalRealSubfield E)
    let c₀ : Gal(Ω/maximalRealSubfield E) := .ofCommutes cmConj.toRingEquiv fun x ↦
      (mem_maximalRealSubfield_iff_star_eq.1 x.property ▸ cmConj_algebraMap x.val :)
    (∀ g, res (p g) = if g ∈ res.range then g else g * c₀) →
      ∀ W g, g ∈ inertiaAbove W → p g ∈ inertiaAbove (primeBelowPlus ⁻¹' W) := by
  intro res c₀ o W g
  rintro ⟨v, a, A, hA, h⟩
  obtain ⟨⟨w, hw, rfl⟩, e⟩ := hA.exists_above (L := E), o g
  split at e
  · exact ⟨w, a, A, hw, (e ▸ h :)⟩
  cases StablyUnram.exists_isUnit_sub_star.elim fun y u ↦ w.asIdeal.notMem_of_isUnit u ((hw _).1 (by
    simpa [← (by simpa [res, c₀] using congr($e (algebraMap E Ω y)) :)] using
      h.2 _ (A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A (star y)⟩)))

private lemma continuous_section_index_two {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    (res : H →* G) (inducing : Topology.IsInducing res) (injective : Injective res)
    (index_two : res.range.index = 2) (range_open : IsOpen (Set.range res))
    (range_closed : IsClosed (Set.range res))
    (c : G) (outside : c ∉ res.range) :
    ∃ p : G → H, (∀ g, res (p g) = if g ∈ res.range then g else g * c) ∧
      Continuous p ∧ ∀ h, p (res h) = h := by
  choose p hp using fun g ↦ show ite (g ∈ res.range) g (g * c) ∈ res.range by
    split
    · assumption
    · rename_i hm
      exact (mul_mem_iff_of_index_two index_two).2 (iff_of_false hm outside)
  have frontier_empty : frontier (Set.range res) = ∅ := by
    rw [range_open.frontier_eq, range_closed.closure_eq, Set.sdiff_self]
  have continuous_p : Continuous p := inducing.continuous_iff.2 ((continuous_congr hp).2
    (continuous_id.if (frontier_empty ▸ by simp) (by fun_prop)))
  have right_inverse h : p (res h) = h := injective ((hp _).trans (ite_eq_left ⟨h, rfl⟩))
  exact ⟨p, hp, continuous_p, right_inverse⟩

/-- Let E be stably unramified with ≥ 4 infinite places, r ≥ 1. Given Frobenii x_i fixing μ_{ℓ^r},
at degree-one places off ℓ over distinct primes of E⁺, and at most as many y_i, some function z with
`IsLaw` kills all y_i and takes a unit value on an element fixing μ_{ℓ^r}. -/
lemma exists_isLaw {r} e (hr : 0 < r) (hf : 4 ≤ Fintype.card (InfinitePlace E)) {I k}
  [Fintype I] (hI : k ≤ Fintype.card I) {x : I → FrobeniusDatum E} (hx : ∀ i, IsSplitPlace r (x i))
    (i : Injective (primeBelowPlus <| x · |>.w)) (y : Fin k → _) : ∃ z T, IsLaw r e (.range
  (x · |>.frob)) T z ∧ (∀ i, z (y i) = 0) ∧ ∃ g, IsUnit (z g) ∧ cycCharMod Ω (ℓ ^ r) g = 1 := by
  let K := maximalRealSubfield E
  let res : Gal(Ω/E) →* _ := AlgEquiv.restrictScalarsHom (maximalRealSubfield E)
  let c₀ : Gal(Ω/maximalRealSubfield E) := .ofCommutes cmConj.toRingEquiv fun x ↦
    (mem_maximalRealSubfield_iff_star_eq.1 x.property ▸ cmConj_algebraMap x.val :)
  obtain ⟨⟨⟨⟨ce, ij⟩, cl⟩, -, ix⟩, cs : IsComplexConj c₀, -, op⟩ :=
      (@is_quadratic E _ _ _).finrank_eq_two' ▸
    isClosedEmbedding_galois_restrict res, isComplexConj_cmConj,
    isOpenEmbedding_galois_restrict res (by tauto)
  have N c (h : IsComplexConj c) :
    c ∉ res.range | ⟨s, e⟩ => (e ▸ h).false_of_isTotallyComplex (c := s)
  obtain ⟨p, o, cp, p1⟩ := continuous_section_index_two res ce ij ix op cl c₀ (N c₀ cs)
  let _ : res.range.Normal := normal_of_index_eq_two ix
  have μ g h := section_mul_or_conj res p c₀ conjGal ij ix cs.mul_self o
    (fun _ ↦ rfl) g h
  have u W g := retraction_mem_inertiaAbove p o W g
  let κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ := MonoidHom.mk' (fun g ↦ cycChar Ω ℓ (p g)) fun g h ↦ by
    rcases μ g h with direct | reflected
    · simp [direct]
    · simp [reflected, cycChar_conjGal]
  have κ_apply g : κ g = cycChar Ω ℓ (p g) := rfl
  have hu g h : κ g = 1 :=
    cycChar_eq_one_of_mem_inertiaAbove (by simpa using! u (placesDividing _ ℓ)ᶜ g h)
  let ρ := (Units.map (PadicInt.toZModPow r).toMonoidHom).comp κ
  let V := OpenNormalSubgroup.mk ⟨res.range ⊓ (cycCharMod Ω (ℓ ^ r)).ker,
    op.inter isOpen_ker_cycCharMod.out⟩
  have U s (h : cycCharMod Ω (ℓ ^ r) s = 1) : res s⁻¹ ∈ V := ⟨⟨_, rfl⟩, by simpa⟩
  have v : V ≤ ρ.ker | _, ⟨⟨s, rfl⟩, h⟩ => by simpa [ρ, κ, *, cycCharMod_prime_pow_eq] using! h
  have D (x : FrobeniusDatum E) : IsFrob x.valRing (primeBelowPlus x.w).q (res x.frob⁻¹) :=
    ((x.prime_q.pow_eq_iff.1 ((primeBelowPlus x.w).asIdeal.absNorm_pow_inertiaDeg _)).1 ▸
        x.isFrob :)
  obtain ⟨⟨S, hS⟩, hm, l, w⟩ := (placesDividing _ ℓ ∪ .range (primeBelowPlus <| x
    · |>.w)).toFinite.exists_finset, dvd_pow_self ℓ hr.ne', @NeZero.one_le ℓ _,
    isOpen_mono v V.toOpenSubgroup.isOpen'
  choose P hP η Φ using fun u : FinPlace _ ↦ show ∃ A, IsPlaceOver A u ∧ (u ∈ S → u ∉ placesDividing
    _ ℓ → ∃ i, IsFrob A u.q (res (x i).frob⁻¹)) from if h : ∃ i, primeBelowPlus (x i).w =
    u then h.rec fun i e ↦ e ▸ ⟨_, (x i).isPlaceOver.isPlaceOver_below, by tauto⟩ else ⟨_,
    u.isPlaceOver_placeOver, by simp +contextual [*]⟩
  let M := DiscreteModule.of (charRep (ZMod (ℓ ^ r)) (ρ ^ e)⁻¹)
    (((Continuous.of_isOpen_ker _ w).pow e).inv.fst'.smul continuous_snd)
  generalize m : M = A
  have t {g} (h : ρ g = 1) : A.ρ g = 1 := m ▸ by ext; simp [M, charRep, h]
  have t' {g} (h : κ g = 1) := @t g (by simp [ρ, h])
  have L (B := A) (r : ∀ {g}, A.ρ g = 1 → B.ρ g = 1) u (h : u ∈ S) : (d0 (B.restrictTo (decompGroup
    _ (P u))).ρ).range ≤ .pi {g | ↑ℓ ∈ u.asIdeal → κ g = 1} ⊥ := fun _ ⟨m, J⟩ ↦ J ▸ fun g a ↦
    sub_eq_zero.2 congr($(r (if b : _ then t' (a b) else t ((hP _).decompGroup_le (Φ u h b) w
    (by simp [ρ, hu · ⟨u, b, _, hP u, ·⟩]) (v (U _ (hx _).2)) g.property))) m)
  have hu' g (h : g ∈ inertiaAbove Sᶜ) := t' (hu g (h.imp (by simp +contextual [hS, K])))
  have C c (h : IsComplexConj c) := t' (by simp [IsComplexConj.cycChar_eq_neg_one, *] :
    cycChar Ω ℓ (res (p c)) = 1)
  have c := exists_split_primes_relations hu' hP _ (L A id) @C A V (congr($(t <|
    @v · ·) ·)) (fun _ ↦ (·.2)) (N _ · ·.1)
  extract_lets Y at c
  choose q ι inertiaIndex Q finitePlaces s γ π T hT hST hπ _ d H using c
  let Z := (smulAddHom _ (Y (.range s.v)) ℓ).ker
  -- the count of the `ℓ`-torsion cocycles; for it the module `A = M` is kept abstract
  have finiteA : Finite A := m ▸ inferInstanceAs (Finite (ZMod (ℓ ^ r)))
  have kernel_card : Nat.card ((ℓ • LinearMap.id : A →ₗ[ZMod (ℓ ^ r)] A).ker) = ℓ := by
    subst m
    exact (IsAddCyclic.card_nsmulAddMonoidHom_ker ..).trans (by simp [M, Nat.gcd_eq_right hm])
  have cyclic_V (g : Gal(Ω/K)) (hg : g ∈ V) : cycCharMod Ω (ℓ ^ r) g = 1 := hg.2
  have trivial_V (g : Gal(Ω/K)) (hg : g ∈ V) : A.ρ g = 1 := t (v hg)
  have count_bound := card_killed_cocycles (ℓ := ℓ) (E := E) (r := r) (I := I) (ι := ι)
    (k := k) (q := q) (x := x) hf hI hx i p c₀ o κ κ_apply ((continuous_cycChar ℓ).comp cp)
    (V := V) U cyclic_V hm (S := S) hS P hP A (finiteModule := finiteA)
    kernel_card trivial_V (fun B r ↦ L B r) hu' C
    (I₁ := inertiaIndex) (nonzeroLevel := Q) (fintypePlaces := finitePlaces) s hT d
  have B : .card Z * ℓ ^ (k + 1) ≤ ℓ ^ Fintype.card ι := count_bound
  subst m
  choose n a n2 j β using exists_primitive_relation (.mk' (·.val ∘ γ) (by intro a b; rfl))
    (π ∘ res ∘ y⁻¹) hr B ((finite_unramified_cocycles M).subset inf_le_left)
  obtain ⟨α, ad, law⟩ := H (.mulRight <| n ·) (a ⟨·, ·⟩)
  exact ⟨(n <| π <| res ·⁻¹), T, ⟨(hπ.comp n).comp_continuous (by fun_prop), fun g a b h h' ↦ by
    simpa [M, charRep, ρ, ↓map_inv, κ, *, cycCharMod_prime_pow_eq, pow_succ', add_comm] using!
      ad (res g) _ (U b h') _ (U a h) 1, fun b h ↦ by
    simpa [by simpa using (ad 1 1 · 1 · 1), *, cs.cycCharMod_eq_neg_one, ← map_inv
      conjGal, -map_inv, inv_eq_iff_mul_eq_one.2 cs.mul_self] using! (ad c₀ 1 V.one_mem _ (U b
      h) 1), fun w i h j z O c Z φ _ ⟨y, b⟩ ↦ eq_zero_of_mem_evenClasses Z fun f ⟨l, fs⟩ ↦ by
    obtain ⟨⟨⟨h1, h2, -⟩, h3, h4⟩, F⟩ := Z.imp mem_selmerModule_iff.1 id,
      (w · |>.isPlaceOver.isPlaceOver_below (K := K))
    choose δ hδ using exists_isTameGeneratorFor Gal(Ω/K) (ℓ ^ r) ∘' F
    let X : Z1 M.ρ := ⟨_, pull_cyclotomic_cocycle p cp κ κ_apply μ (f <| c ·)
      ⟨l, fs⟩ (fun g ↦ congrArg f (h3 g))⟩
    have x4 g a : (X + X).val g = 0 := h2 _ ((u (placesDividing _ ℓ ∪ .range (primeBelowPlus <|
      w · |>.w))ᶜ g a).imp fun _ ↦ .imp (mt (by
      clear * -; simp [placesDividing]; grind only [primeBelowPlus_star])) id) |> (by simp [X, ·])
    choose m hm using (hδ j).exists_apply_eq_nsmul (F j) (by
    simp [(w j).w.isPrime.pow_mem_iff_mem, *,
               (h j).1.1]) (τ := res _) (w j).isPlaceOver.tameGenerator.property X.val
               (X.property.1.isOpen_preimage · ⟨⟩)
      (by simp [X.property.2, t' <| hu · ⟨_, by simp [placesDividing, (h j).1.1], _, F j, ·⟩])
    have := (law _ _ _ δ i (⟨(h _).2, F _, hδ ·, D _, U _ (h _).1.2⟩) _ ⟨⟨(X + X).property, (x4 · <|
      ·.imp (by simp +contextual [hS, K]))⟩, fun u a ⟨g, d⟩ b ↦ if c : _ then by
      simpa [X, t' (b c), h4 (p (g * g)) ⟨_, (hP u).valuation_natCast_lt_one_iff.2 c,
        ((o _).trans (ite_eq_left (mul_self_mem_of_index_two ix g)) ▸ mul_mem d d :),
          κ.ker.mul_mem (b c)
        (b c)⟩] using (X.property.2 g g).symm else DiscreteModule.Z1.eq_zero_on_decompGroup _ (hP u)
        (Φ u a
      c) (x4 · ⟨u, (·.elim c fun ⟨j, e⟩ ↦ (h j).2 (e ▸ hST a :)), _, hP u, ·⟩) (by simp [X, *,
      cocycle_apply_inv h1, -map_inv]) g d, fun g h ↦ by
      simpa [C g h, h.mul_self ▸ X.property.2 g g] using X.property.2 1 1⟩).symm.trans
      (Fintype.sum_eq_single j (by simp [z · ·, -map_inv]))
    simp [X, p1] at this hm; simp [↓map_nsmul, b, hm]
    linear_combination -m * y * this⟩, n2, (s.isFrob j).2.elim fun ⟨g, e⟩ a ↦
    ⟨g⁻¹, by simpa [e, β] using congr(IsUnit ($(α j) 1)), by simpa [← e] using! a⟩⟩

end GRH
