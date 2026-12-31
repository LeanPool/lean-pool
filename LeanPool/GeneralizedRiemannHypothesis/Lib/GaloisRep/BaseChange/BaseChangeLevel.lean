/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.BaseChangeWeight

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Tame levels; matching of unit functions at principal congruence level, keeping unramified
places maximal. -/

@[expose] public section

namespace GRH

open NumberField Matrix Set Valued Module Ideal Subtype


variable {E E' n : Type} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ} [hμ : IsStep (E := E) E' μ] {f : E →+* E}
attribute [local simp] ite_mem adeleMap_idem_placesAbove adeleMap_gal_pow
  Algebra.algebraMap_ofSubring idem_mul_self

/-- At every place u of E' above w, some element of Gal(E'/E) lies outside the inertia group of
u, and μ∘Nm is trivial on the local units at u. -/
def IsStepUnramifiedAt {F : Type} (L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] (μ : (𝔸f F)ˣ →* ℂˣ) (w : FinPlace F) :=
  ∀ u : FinPlace L, u.below F = w → (∃ σ, σ ∉ u.asIdeal.inertia Gal(L/F)) ∧
    ∀ x, v x.val = 1 → μ (locIdele _ (localNorm F u x)) = 1

/-- The ring homomorphism between the integral finite adeles of E and of E' induced by an
embedding f: E → E'. -/
noncomputable def intAdeleMap {F F' : Type} [Field F] [Field F'] [NumberField F]
    [NumberField F'] (f : F →+* F') := (adeleMap f).restrict _ _ fun _ ↦
  (adeleMap_mem_Ohat f).2

@[simp] lemma intAdeleMap_iterate i : ∀ x, (intAdeleMap f)^[i] x =
  (adeleMap f ^ i) x := by induction i <;> tauto

omit [CMType E] [CMType E'] in
lemma notMem_inertia_of_comap_ne {u : FinPlace E'} (h : u.comap σ ≠ u) : σ ∉ u.asIdeal.inertia _ :=
  fun a ↦ h (by ext x; simpa using! u.asIdeal.add_mem_iff_right (b := x) (a x))

include hσ hμ

lemma exists_isTameAtLevel_intAdeleMap : ∃ C ≠ 0, ∀ m : Ô E', intAdeleMap σ m = m →
  (∀ u, C.cast ∈ u.asIdeal → (∀ g, g ∈ u.asIdeal.inertia Gal(E'/E)) → reduceAt u m = 0) →
  IsTameAtLevel (intAdeleMap σ) (finrank E E') m := by
  obtain ⟨⟨e, _⟩, b, x, _⟩ := hμ.exists_trace_eq_one, bijective_pow_gal hσ,
    not_forall.1 (hσ ∘ IsGaloisGroup.faithful (𝓞 E) (B := 𝓞 E').eq_of_smul_eq_smul)
  refine ⟨(span {σ • x - x}).absNorm, by simpa, fun m a h ↦ ⟨a, ⟨algebraMap _ _ e, 0, val_injective
    (by simp [b.sum_comp (· e), *, Finset.sum_range, ← map_sum, ← trace_eq_sum_automorphisms,
    -AlgEquiv.coe_pow])⟩, by ext; simp [↓adeleMap_pow_finrank_eq_one], finrank_pos,
    fun i l P _ hP ↦ ?_⟩⟩
  have H : ∀ g, g ∈ (P.under (𝓞 E')).inertia _ := (bijective_pow_gal ((@b.1 ⟨i, l.2⟩ 0).mt (by
    grind))).2.forall.2 (pow_mem (fun _ ↦ by
      simp only [AddSubgroup.mem_mk, Submodule.mem_toAddSubmonoid, mem_comap, map_sub]
      convert hP _
      simp [← coe_inj, algebraMap.smul'])
      ·)
  exact map_le_of_le_comap (fun _ ↦ algebraMap_ResField_eq_zero.1) ((map_under_Ô (by simpa) (I :=
    RingHom.ker (reduceAt ⟨_, inferInstance, by simpa ∘ (·.le (H ..))⟩))
    (algebraMap_ResField_eq_zero.2
    (H ..))).ge (h _ ((span_singleton_le_iff_mem _).2 (H ..) (absNorm_mem _)) H))

omit hσ [CMType E'] in
private lemma normKer_near_level (A : Set (FinPlace E'))
    (normTrivial : ∀ {u}, u ∈ A → ∀ x, v x.val = 1 →
      μ (locIdele _ (localNorm E u x)) = 1) :
    ∀ᶠ x in nhds (0 : 𝔸f E'), ∀ p ∈ (Ô E' : Set (𝔸f E')) ×ˢ
      (((idelesUnitOff (K := E') ∅).carrier : Set (𝔸f E')ˣ) \ (normKer E' μ).carrier),
      p.2.val - (x + idem A * (1 - x)) * p.1 ∈ ({1} : Set (𝔸f E'))ᶜ := by
  let F x := x + idem A * (1 - x)
  refine IsCompact.eventually_forall_mem
    (isCompact_Ô.prod (isCompact_idelesUnitOff_empty.diff hμ.isClopen_normKer.2))
    (fun x p ↦ p.2.val - F x * p.1) {1}ᶜ ?_
  intro z hz
  obtain ⟨_, a, b⟩ := hz
  refine isOpen_ne.mem_nhds fun e ↦ b (mem_of_locIdele_mem hμ.isClopen_normKer.1 fun u ↦ ?_)
  refine congr(μ $(adeleNorm_locIdele ..)).trans
    (by_cases (normTrivial · _ (mem_idelesUnitOff.1 a u id)) fun c ↦ ?_)
  simp [(Units.ext (by simpa [F, c, ideleAt] using congr($e u)) : ideleAt u _ = 1)]

omit hσ [CMType E'] in
private lemma compactLevel_near_level {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    (S₀ : Finset (FinPlace E)) (hS : Kf E n ⊓ Gf.trivialOn n (↑S₀) ≤ H)
    (A : Set (FinPlace E')) (hA : ∀ u : FinPlace E', u.below E ∈ S₀ → u ∉ A) :
    ∀ᶠ x in nhds (0 : 𝔸f E'), ∀ p ∈ (Ô E' : Set (𝔸f E')).matrix ×ˢ
      ((Kf E n : Set (Gf E n)) \ (H : Set (Gf E n))),
      p.2.val.val.map (finAdeleIncl E E') - (x + idem A * (1 - x)) • p.1 ∈
        ({1} : Set (Matrix n n (𝔸f E')))ᶜ := by
  let F x := x + idem A * (1 - x)
  refine IsCompact.eventually_forall_mem (isCompact_Ô.matrix.prod (isCompact_Kf.diff hH))
    (fun x p ↦ p.2.val.val.map (finAdeleIncl E E') - F x • p.1) {1}ᶜ ?_
  intro z hz
  obtain ⟨_, a, b⟩ := hz
  refine isOpen_ne.mem_nhds fun e ↦ b (hS ⟨a, Gf.mem_trivialOn.2 ?_⟩)
  refine (FinPlace.comap_surjective (algebraMap E E')).forall.2 fun u c ↦
    Units.ext (Matrix.ext fun i j ↦ ?_)
  apply (locMap (algebraMap E E') (w := u) rfl).injective
  exact congr($(eq_add_of_sub_eq e) i j u).trans (by
    have hu := hA u (by simpa using c)
    by_cases hij : i = j <;> simp [F, hu, hij])

/-- For a step, σ ≠ 1 and H open: there are levels K_u ≤ GL_n(O_u) over E', maximal above
`IsStepUnramifiedAt` places w with K_w ≤ H, pulling back into H; each level L above S is open,
σ-stable, satisfies `CocyclesSplit`, and its indicators form a `IsMatchingPairAbove`. -/
lemma exists_baseChange_level {H} (hH : H.IsOpen) : ∃ K, (∀ u, K u ≤ Kw n u) ∧
  (∀ S L, L = localLevel n (placesAbove _ S) K → L.IsOpen ∧ (∀ k, galoisGf σ k ∈ L ↔ k ∈ L) ∧
  CocyclesSplit (finrank E E') (idem (placesAbove _ S)) L (galoisGf σ) ∧ IsMatchingPairAbove σ μ S L
  (indicator L 1 ∘ baseChangeGf (E' := E')) (indicator L 1)) ∧ (localLevel n univ
  K).comap baseChangeGf ≤ H ∧ ∀ w, IsStepUnramifiedAt E' μ w → maxCompactAt n w ≤ H →
  ∀ u ∈ placesAbove _ {w}, K u = Kw n u := by
  obtain ⟨⟨C, C₀, t⟩, S₀, hS, hS'⟩ := exists_isTameAtLevel_intAdeleMap hσ,
    exists_inf_trivialOn_le hH
  let A := placesAbove E' {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀}
  have un {u} (h : u ∈ A) := h.elim (·.1 u rfl) (·.1 _ (below_star u) |>.imp (by
    simpa using fun σ x b ↦ ⟨σ, _, by convert b; ext; apply map_star_CM σ.toRingHom⟩) fun b y _ ↦ by
    simpa [↓star_mul, ↓← units_map_adeleNorm_star, adeleNorm_locIdele, star_locIdele, *] using
      (hμ.apply_norm_eq_one_iff _).2 ⟨1, locIdele u y, rfl⟩)
  let F x := x + idem A * (1 - x)
  have excluded (u : FinPlace E') (hu : u.below E ∈ S₀) : u ∉ A := by
    simp [A, placesAbove, hu]
  obtain ⟨N, N₀, U⟩ := mem_nhds_zero_finAdele_iff.1
    ((normKer_near_level A (un · |>.2)).and (compactLevel_near_level hH S₀ hS' A excluded))
  specialize U C (by simp); let m : Ô _ := N * C + ⟨_, idem_mem_Ô A⟩ * (1 - N * C)
  let k := F ((N * C)⁻¹ : E')
  have hk : m * k = 1 := by
    have cancel : (N * C : 𝔸f E') * ((N * C)⁻¹ : E') = 1 := by
      simpa only [map_mul, map_natCast, map_one] using
        congr(($(@mul_inv_cancel₀ E' _ (N * C) (by positivity)) : 𝔸f E'))
    simp only [m, k, F, AddMemClass.coe_add, MulMemClass.coe_mul, AddSubgroupClass.coe_sub,
      OneMemClass.coe_one, SubringClass.coe_natCast]
    linear_combination (1 - idem A) * cancel +
      (1 - (N * C : 𝔸f E')) * (1 - ((N * C)⁻¹ : E')) * idem_mul_self (S := A)
  have hK {u g} : g ∈ congruenceGL ((v.leSubmodule 1).comap (.mulLeft _ (k u))) id ↔ g ∈ Kw n u ∧
    ∀ i j, _ * _ ∈ LocInt u := .rfl
  refine ⟨_, fun _ _ ↦ (hK.1 · |>.1), fun S L hL ↦ ?_, fun g h ↦ by
    simp only [localLevel, mem_univ, id_eq, atPlace_sub_one_apply, forall_const, forall_and, ←
      mem_Kf_iff, Subgroup.mem_comap, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_ofPred_eq, baseChangeGf_mem_Kf, hK] at h
    exact by_contra (U.2 (k • _, g) ⟨fun _ _ ↦ mem_Ô.2 (h.2 · ..), h.1, ·⟩
      (by erw [smul_smul, hk, one_smul, sub_sub_self]; rfl)), fun w b c u hu ↦ by
    have member : w ∈ {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀} :=
      ⟨b, fun h ↦ h.elim (hS w c).1 (hS w c).2⟩
    have above : u ∈ A := by
      rcases hu with same | same
      · exact .inl ((show u.below E = w from same) ▸ member)
      · exact .inr (show star (u.below E) ∈ _ from (show star (u.below E) = w from same) ▸ member)
    ext; simp +contextual [↓hK, k, F, mem_intGL, sub_mem, above]⟩
  have hL' g : g ∈ L ↔ ∀ a b, idem (placesAbove _ S) * k * (g.val.val - 1) a b ∈ Ô _ := by
    simp only [*, mem_localLevel, mul_assoc, idem_mul_mem_Ô, finAdele_mul_apply,
      ← atPlace_sub_one_apply, forall_and, mem_intGL]
    rw [and_iff_right_of_imp fun H ↦ ?_]
    · tauto
    · have a := (mul_mem (mem_Ô.1 m.property _) <| H · · · ·)
      simp only [id_eq, Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg, ← mul_assoc, ←
        finAdele_mul_apply, hk, finAdele_one_apply, one_mul, neg_mem_iff, ite_mem, one_mem,
        implies_true, zero_mem, and_self, add_mem_cancel_right] at a
      exact ⟨a, fun w h i j ↦ (v_locMap_le_one ..).1 (g.atPlace_star rfl ▸ a _ (by simpa) ..)⟩
  refine have a g := ?_; ⟨(Set.ext hL').symm.subst isOpen_Ô.matrix.preimage_of_continuous, a,
      isMatchingPair_congruence_level ⟨_, idem_mem_Ô _⟩ isProfiniteRing_intAdeles (t 0 ?_ ?_) ?_
      (((map_sub ..).trans (congrArg _ ?_)).subst (exists_isUnit_sub_star_Ohat.choose_spec.map
      (intAdeleMap (algebraMap E _)))) ?_ (t (_ * m) ?_ fun u c b ↦ by
    simp [m, by simpa using algebraMap_ResField_eq_zero.2 c, un.mt, b]) ?_
    ⟨(star_mul' ·.val)⟩ (Subring.isIntegrallyClosedIn_iff.2 fun _ h ↦ mem_Ô.2 fun u ↦
    ((Valuation.integer.integers (v.comap (evalAt u))).mem_of_integral (h.map_of_comp_eq
    (Subring.inclusion (iInf_le ..)) 1 rfl) :)) _ rfl ?_ ?_ ((mul_mul_mul_comm ..).trans (by
    simp [*])) ?_ (hL' · |>.trans ⟨fun h ↦ ⟨(⟨_, h · ·⟩), rfl⟩, (congrFun₂ ·.choose_spec · ·
    |>.subst (prop _))⟩) fun y z _ ↦ by_contra (U.1 (_, _)
        ⟨y.property, by simp [coe_idelesUnitOff_empty,
      mul_mem, add_mem, Submonoid.mem_units_iff], ·⟩ (add_sub_cancel_right ..))⟩
  · simp +zetaDelta [hL', ↓← adeleMap_mem_Ohat σ.toRingHom (x := _ * (g.val.val - 1) _ _)]
    rfl
  all_goals simp +zetaDelta [a, intAdeleMap, ← coe_inj, star_idem, preimage,
    adeleMap_star, mem_range_finAdeleIncl_iff.1, ← mul_assoc]

end GRH
