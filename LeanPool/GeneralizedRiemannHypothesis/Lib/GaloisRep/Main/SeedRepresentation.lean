/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.Division.MultiplicityFreeSum
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Transfer.PELDataExistence
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.PointClass.GaloisRep
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.IntegralModel.ModelExistence
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.HodgeTateCocharacter.HodgeTateCocharacter

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Galois representation from geometry for odd-rank forms of cuspidal type and free
weights. -/

@[expose] public section

namespace GRH

open IsLocalization Subgroup

attribute [local grind =] mem_star_place star_natCast star_star below_star

attribute [local simp] Function.uncurry mul_assoc starRingEnd_apply

private lemma exists_local_orbit_operator {E n V : Type} [Field E] [CMType E] [Fintype n]
    [AddCommGroup V] [Module ℂ V] {N : NumberField.RingOfIntegers E}
    (ξ : Representation ℂ (GL n E) V) (f : Gf E n → V)
    (w : SplitFinPlace E) (hw : N ∉ (star w.val).asIdeal) (x : GL n (𝔸f E)) :
    let Q (p : GL n E × Gf E n) : GL n (𝔸f E) ⧸ levelGU n N :=
      ⟦toFinGL p.1 * invTransposeGL p.2.val⟧
    let φ := Q.extend (fun (y, u) ↦ ξ y (f u)) 0
    (∀ y u, φ (Q (y, u)) = ξ y (f u)) →
    ∃ L : (Gf E n → V) →ₗ[ℂ] V, ∀ y g,
      φ ⟦toFinGL y * (x * conjAtSplit w g)⟧ =
        ξ y (L (rightRegular ℂ _ _ (atSplit w.property g) f)) := by
  intro Q φ agreement
  by_cases present : ∃ z k p, Q p = ⟦toFinGL z * (x * conjAtSplit w k)⟧
  · obtain ⟨z, k, p, equality⟩ := present
    rw [QuotientGroup.eq] at equality
    have component := conjAtSplit_dualComponent (w := w) hw equality
    generalize dualComponent (n := n) w _ = c at component
    exact ⟨ξ _ ∘ₗ .proj _, fun y g ↦ (congrArg φ (QuotientGroup.eq.2 (by simpa using!
      (inv_mul_eq_of_eq_mul (component.2 (k⁻¹ * g)) ▸
        mul_mem (inv_mem component.1) equality :)))).symm.trans
      ((agreement (y * (z⁻¹ * _)) (_ * atSplit w.property (c * k⁻¹) * _)).trans
        congr($(map_mul ξ ..) _))⟩
  · refine ⟨0, fun y g ↦ ?_⟩
    have outside : ¬∃ p, Q p = ⟦toFinGL y * (x * conjAtSplit w g)⟧ :=
      fun ⟨p, hp⟩ ↦ present ⟨y, g, p, hp⟩
    dsimp only [φ]
    rw [Function.extend_apply' _ _ _ outside, LinearMap.zero_apply, LinearMap.map_zero]
    rfl

private lemma quadratic_restriction_eq {ℓ E d} [ThePrime ℓ] [PadicIso ℓ] [Field E]
    [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    {ε : Ω →+* PadicAlgCl ℓ} {v w₀ w : FinPlace E}
    (place : placeOfEmb (ε.comp (algebraMap E Ω)) = v)
    (below : v.below (QuadField d) = w₀.below (QuadField d))
    {level : NumberField.RingOfIntegers E}
    (safe : IsSafe level w) (ramified : level ∈ w₀.asIdeal)
    (s : E →+* ℂ) (induced : inducedPrime s = w) :
    s.comp (algebraMap (QuadField d) E) =
      (ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E Ω))).comp (algebraMap (QuadField d) E) :=
  (NumberField.InfinitePlace.mk_eq_iff.1 (by subsingleton)).resolve_right fun h ↦
    safe.2.2 w₀ (by
      ext
      simpa [← below, ← induced, ← place, map_star_CM, -starRingEnd_apply] using
        (congr(‖ιℓ ($h _)‖ < 1)).symm) ramified

private lemma covering_level_places {ℓ E d} [ThePrime ℓ] [Field E]
    [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E] {S : Finset (FinPlace E)}
    {w₀ v w' w₁ : FinPlace E} {ε : Ω →+* PadicAlgCl ℓ}
    (hu : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    (hσ : placeOfEmb (ε.comp (algebraMap E Ω)) = v) :
    let B := insert w₁ {w ∈ S ∪ S.image star |
      star (w.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]}
    ∀ w ∈ insert w₁ S, w ∈ B ∨ star w ∈ B := by
  have {n : ℕ} (w : FinPlace E) : ↑n ∈ w.asIdeal ↔ ↑n ∈ (w.below (QuadField d)).asIdeal := by simp
  grind [IsSplitPrimeToDisc.star_ne_and_prime_norm, natCast_mem_placeOfEmb]

private lemma safe_level_membership {E d} [Field E] [CMType E] [HasQuadSubfield d E]
    {S B : Finset (FinPlace E)} {w₀ w₁ : FinPlace E} {N : ℕ+}
    {level : NumberField.RingOfIntegers E}
    (covered : ∀ w ∈ insert w₁ S, w ∈ B ∨ star w ∈ B)
    (levelMembership : ∀ w : FinPlace E, level ∈ w.asIdeal ↔ ↑(↑N : ℕ) ∈ w.asIdeal ∨ w ∈ B)
    (atSeed : w₀ ∈ S) (awayFromConjugate : level ∉ (star w₀).asIdeal)
    (w : FinPlace E) (safe : IsSafe (d₀ := d) level w) :
    level ∈ w₀.asIdeal ∧ w ∉ S ∧ star w ∉ S := by
  have atPlace (u : FinPlace E) (member : u ∈ B) : level ∈ u.asIdeal :=
    (levelMembership u).2 (.inr member)
  have notOpposite : level ∉ (star w).asIdeal := safe.2.2 _ (below_star ..)
  refine ⟨atPlace _ ((covered _ (Finset.mem_insert_of_mem atSeed)).resolve_right
    (fun h ↦ awayFromConjugate (atPlace _ h))), ?_, ?_⟩
  · intro member
    exact (covered _ (Finset.mem_insert_of_mem member)).elim
      (fun h ↦ safe.2.1 (atPlace _ h)) (fun h ↦ notOpposite (atPlace _ h))
  · intro member
    exact (covered _ (Finset.mem_insert_of_mem member)).elim
      (fun h ↦ notOpposite (atPlace _ h)) (fun h ↦ safe.2.1 (atPlace _ (star_star w ▸ h)))

-- Modulo a degree-one prime coprime to `d`, the element `QuadField.c₀ d` is a multiple of `d`.
private lemma split_below_frobenius {E d} [Field E] [EmbeddedNumberField E]
    [HasQuadSubfield d E] (y : FrobeniusDatum E) (primeToDiscriminant : ↑d ∉ y.w.asIdeal) :
    IsSplitPrimeToDisc (y.w.below (QuadField d)) :=
  (mem_zmultiples_of_prime_card (hp :=
    ⟨y.prime_q⟩) (by rw [← Ideal.absNorm_eq_natCard])
    (Ideal.Quotient.eq_zero_iff_mem.1.mt primeToDiscriminant)).elim fun a e ↦ ⟨a * d, by
    simpa using Ideal.Quotient.eq.1 e.symm, 1 - 2 * a * QuadField.sqrtNegDInt d, 2 * a *
    QuadField.sqrtNegDInt d + 1, by clear * -; simp; grind [QuadField.sqrtNegDInt_sq d]⟩

private lemma safe_of_avoids_projected_places {E d} [Field E] [CMType E] [HasQuadSubfield d E]
    {S B : Finset (FinPlace E)} {w₁ w : FinPlace E} {N : ℕ+} {level : NumberField.RingOfIntegers E}
    (support : B ⊆ insert w₁ (S ∪ S.image star))
    (hB : ∀ v : FinPlace E, level ∈ v.asIdeal ↔ ↑(↑N : ℕ) ∈ v.asIdeal ∨ v ∈ B)
    (split : IsSplitPrimeToDisc (w.below (QuadField d)))
    (k : w.below (QuadField d) ∉ (insert w₁ S).image (.below (QuadField d)) ∧
      star (w.below (QuadField d)) ∉ (insert w₁ S).image (.below (QuadField d)) ∧
      ↑(↑N : ℕ) ∉ (w.below (QuadField d)).asIdeal) :
    IsSafe (d₀ := d) level w := by
  have {n : ℕ} (w : FinPlace E) : ↑n ∈ w.asIdeal ↔ ↑n ∈ (w.below (QuadField d)).asIdeal := by simp
  have absent (w : FinPlace E) (below : w.below (QuadField d) ∉
      (insert w₁ S).image (.below (QuadField d)))
      (conjugate : star (w.below (QuadField d)) ∉
        (insert w₁ S).image (.below (QuadField d))) : w ∉ B := by
    intro member
    have direct : w ∉ insert w₁ S := fun h ↦ below (Finset.mem_image_of_mem _ h)
    have opposite : star w ∉ S := by
      intro member
      have inInsert : star w ∈ insert w₁ S := Finset.mem_insert_of_mem member
      have inImage := Finset.mem_image_of_mem (FinPlace.below (QuadField d)) inInsert
      rw [below_star] at inImage
      exact conjugate inImage
    have onSupport := support member
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at onSupport
    rcases onSupport with equality | membership
    · exact direct (Finset.mem_insert.2 (.inl equality))
    rcases membership with inside | ⟨v, inside, rfl⟩
    · exact direct (Finset.mem_insert_of_mem inside)
    · exact opposite (by simpa using inside)
  refine ⟨split, fun hn ↦ ((hB _).1 hn).elim (k.2.2 ∘ (this _).1)
    (absent _ k.1 k.2.1), fun v hv hn ↦ ((hB _).1 hn).elim ?_ ?_⟩
  · intro hn
    have conjugateMembership : ↑(↑N : ℕ) ∈ (star v).asIdeal := by
      simpa [mem_star_place, star_natCast] using hn
    have belowConjugate : (star v).below (QuadField d) = w.below (QuadField d) := by
      rw [below_star, hv, star_star]
    have membership := (this (star v)).1 conjugateMembership
    rw [belowConjugate] at membership
    exact k.2.2 membership
  · have directMissing : v.below (QuadField d) ∉
        (insert w₁ S).image (.below (QuadField d)) := by
      rw [hv]
      exact k.2.1
    have conjugateMissing : star (v.below (QuadField d)) ∉
        (insert w₁ S).image (.below (QuadField d)) := by
      rw [hv, star_star]
      exact k.1
    exact absent v directMissing conjugateMissing

private lemma exists_rep_for_embedding {ℓ E a d} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E]
  [EmbeddedNumberField E] [HasQuadSubfield d E] [StablyUnram E] (ha : Odd a) {κ f} (hf :
  f ∈ (stdSpace E (Fin a)).forms κ) {S P} (hP : IsSphericalOff S f P) {w₀ v}
  (hS : w₀ ∈ S) (hu : IsSplitPrimeToDisc (w₀.below _)) {χ} (hty : IsCuspidalType
  (localCongruence _ _ 0) χ) (hχ : ∀ j, rightRegular ℂ _ _ (atSplit hu.star_ne j.val) f =
  χ j • f) (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below _)
  {ε : Ω →+* PadicAlgCl ℓ} (hσ : placeOfEmb (ε.comp (algebraMap ..)) = v) w' (hw' :
  IsSplitPrimeToDisc (w'.below (QuadField d)) ∧ (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) =
  w₀.below _))
  (τ₀ : E →+* ℂ) :
  let F := pure v ⊔ Filter.principal {w | w' = w ∧ w' ∉ S ∧ star w' ∉ S}
  ∃ ρ : PadicRep Gal(Ω/E) ℓ, Continuous ρ.rep ∧
    ∀ᶠ w in (mostFrobenii E).map (·.w) ⊔ F,
      SphericalClause ρ.rep OccursIn (Set.indicator {τ₀} (jumps κ a)) w ((P w).map ιℓ) := by
  intro F
  let s₀ := (ιℓ.symm.toRingHom.comp (ε.comp (algebraMap ..))).comp (algebraMap (QuadField d) E)
  have _ := NeZero.of_pos ha.pos
  have {n : ℕ} (w : FinPlace E) : ↑n ∈ w.asIdeal ↔ ↑n ∈ (w.below (QuadField d)).asIdeal := by simp
  obtain ⟨⟨ξ, μ, n, A₀, hμ, hξ, hz, hl⟩, Ψ, ⟨hv₀, hΨ⟩, N, h, model⟩ :=
    exists_occursInWeight ha (algebraMap ..) s₀ κ, exists_pel a _ {w₀, w'}
  have ev w := (eventually_notMem_star_notMem d S).and ((tendsto_place_comap_cofinite (algebraMap
    ..)).eventually (eventually_notMem_star_notMem N ((insert w S).image (.below (QuadField d)))))
  obtain ⟨w₁, g₁, ⟨⟨k₁, k₂, -⟩, hw⟩, nt⟩ := ((frequently_prime_q.mono fun _ ↦
    isSplit_of_q_prime).and_eventually ((ev w').and (eventually_isNeat (n := Fin a)))).exists
  let B :=
    insert w₁ {w ∈ S ∪ S.image star | star (w.below (QuadField d)) ∉ [w₀.below _, w'.below _]}
  have cv : ∀ w ∈ insert w₁ S, w ∈ B ∨ star w ∈ B :=
    covering_level_places hu hw' hv hσ
  choose 𝔑 h𝔑 hB hlev using exists_levelGU_conj_le (⟨rightStab f,
    hf.1⟩ ⊓ (.comap _ (Gf.continuous_atPlace w₀) ⟨localCongruence _ _ 0, isOpen_localCongruence⟩ ⊓
    .comap _ (Gf.continuous_atPlace w₁) ⟨_, isOpen_proIwahori⟩) : OpenSubgroup _).isOpen' (fun k h ↦
    ⟨congrFun (hP.2.1 k (h.imp_right (by simp))), by simp [Gf.mem_trivialOn.1 h.2, *]⟩) cv N
  obtain ⟨gv, k₃⟩ : F.Eventually (IsSafe 𝔑) ∧ 𝔑 ∉ (star w₀).asIdeal ∧ 𝔑 ∈ w₁.asIdeal ∧
      𝔑 ∉ (star w₁).asIdeal := by
    clear * - F B hB hu hv hw' hS h hw g₁ this
    simp [F, IsSafe, hB, B]; grind -ring -linarith
  have gS := safe_level_membership (d := d) cv hB hS k₃.1
  choose t ht ht' using fun w : SafePlace 𝔑 ↦ ((gS _ w.property).2.elim (hP.2.2 _ w.val.property)).2
  have η := nt 𝔑 (by simp [·] at k₃) k₃.2.1
  obtain ⟨⟨D, rfl, rfl, T, V⟩, _, -⟩ := model 𝔑 η.1 h𝔑, trace_definiteForms ξ η 1 1
  have O (u : Gf E D.Index) : IsSignedFrameFor (invTransposeGL u.val) .. :=
    isSignedFrameFor_one (entryConj u)
  let Q (p : _ × Gf ..) : _ ⧸ levelGU D.Index D.𝔑 := ⟦toFinGL p.1 * invTransposeGL p.2.val⟧
  let φ := Q.extend (fun (y, u) ↦ ξ y (f u)) 0
  have hφ o : φ (Q o) = _ := Function.FactorsThrough.extend_apply (fun ⟨z, t⟩ ⟨y, u⟩ e ↦ by
    obtain ⟨⟨y, rfl⟩, e⟩ := mul_left_surjective z y, QuotientGroup.eq.1 e
    have := hf.2 (entryConj ⟨y, ((O u).conj_eq_smul (O t)
      (by simpa [-IsScalarFrame] using levelGU.isScalarFrame_inv_one e)).trans (by simp)⟩) u
    rw [← mul_inv_cancel_left t (_ * u), (hlev _ ?_).1] at this
    · simp [*]
    · simp only [Gf.coe_mul, Gf.coe_inv, map_mul, map_inv]
      erw [stdSpace_embFin]
      simpa using! e) ..
  choose L H using fun w hw x ↦
    exists_local_orbit_operator (N := D.𝔑) ξ f w hw x (fun y u ↦ hφ (y, u))
  let s := @centralScalar E _ _ _ D.Index
  have hc x g : g * s x = s x * g := commute_scalar_GL ..
  have mem : cyclicSpan ((rightRegular ..).comp s) (φ ⟦·⟧) ≤ definiteForms D.𝔑 ξ :=
    Submodule.span_le.2 fun _ ⟨x, e⟩ ↦ e ▸ ⟨⟨fun y z ↦ H ⟨_, hu.star_ne⟩ k₃.1 |>
    fun G ↦ by simpa [← (by simpa using G · 1 1)] using G _ y 1,
      fun z ↦ (dite_eq_right fun ⟨p, e⟩ ↦ · (by
    simpa [s, ratConj] using IsSignedFrame.mul ⟨_, O p.2⟩ p.1 (mul_mem (QuotientGroup.eq.1 e).1
      (inv_mem (centralScalar_mem_GU x).1))))⟩, by simp [funext_iff, hc, ← mul_assoc]⟩
  choose ω ψ hψ' hψ cen using @exists_eigencharacter ℂ _ _ _ _ _ _ (.of_fg (.of_le .of_finite mem))
    _ _ _ apply_mem_cyclicSpan
    (hP.1 <| by ext1; simpa using (hφ (1, _)).symm.trans congr($(· self_mem_cyclicSpan) _))
  obtain ⟨hF, c, h₃⟩ := mem hψ', Finsupp.mem_span_range_iff_exists_finsupp.1 hψ'
  have hω' x h : x ∈ ω.toHomUnits.ker := Units.ext ((smul_left_inj hψ).1 (cen x ▸ hF.2 ⟨_, h⟩ :))
  have orbitEvaluate w hw g x : φ ⟦x * conjAtSplit w g⟧ =
      L w hw x (rightRegular ℂ _ _ (atSplit w.property g) f) := by
    simpa only [map_one, one_mul, one_apply_eq_self] using H w hw x 1 g
  let L w h := c.sum fun x r ↦ r • LinearMap.pi (L w h <| s x * ·)
  have hL w h g : rightRegular ℂ _ _ (conjAtSplit w g) ψ =
    L w h ((rightRegular ℂ ..).comp (atSplit w.property) g f) := by
    simp [funext_iff, ← h₃, L, Finsupp.sum, ← mul_assoc, hc, orbitEvaluate w h g]
  replace h₃ := (by simpa using hL · · 1 |>.symm)
  obtain ⟨hs, hω⟩ : IsTestVector _ (rightRegular ..) ψ ⟨_, hu.star_ne⟩ ⟨_, g₁⟩ χ ∧ (ω.toHomUnits,
    .ofAdd A₀) ∈ algHeckeChars _ := by refine ⟨⟨⟨hS.ne_of_notMem k₁, k₃⟩, ⟨fun g h ↦ by simpa using
    (hlev _ h).2.1, fun _ ↦ (·.1)⟩, hty, fun _ h ↦ by simpa using (hlev _ h).2.2, hψ, ?_, ?_⟩,
    isOpen_mono (hω' · ⟨(centralScalar_mem_GU _).1,
    mem_comap.1 ·⟩) ((isOpen_congruenceGL_span η.1).preimage (.of_coeHom_comp <| .matrix_diagonal <|
    by
      simp only [Pi.constRingHom_eq_algebraMap, RingHom.toMonoidHom_eq_coe, Units.coe_map,
        MonoidHom.coe_ofClass, RingHom.coe_comp, Function.comp_apply, starRingEnd_apply,
        algebraMap_star_comm, continuous_fun_star_iff]
      fun_prop)), fun x ↦ (smul_left_inj hψ).1 (cen _ ▸ funext fun y ↦ congr(ψ $((hc
    ..).trans ?_)).trans ((hF.1.1 _ y).trans (congr($(hz x) _).trans ?_)))⟩ <;> simp +contextual [s,
    h₃, k₃, ↓hL, Units.ext_iff, ↓hχ, ↓by simpa [mem_sphericalAt_iff g₁] using (hP.2.2 _ g₁ k₁ k₂).1]
  let M := ⨅ w, ⨅ _ : IsSafe D.𝔑 w, w.asIdeal.primeCompl
  have hM w : Disjoint M.carrier w.asIdeal ↔ IsSafe D.𝔑 w := by
    have ⟨y, _, e, _⟩ := exists_levelGU_conj_le (n := Unit) isOpen_univ le_top (S := {w}) (fun _ ↦
      .inl) 1
    clear * - e; simp_all [M, Set.disjoint_left, Ideal.one_notMem]; grind
  have z : M ≤ _ := iInf₂_le_of_le v gv.1 v.asIdeal.primeCompl_le_nonZeroDivisors
  choose ρ hρ H₁ using (exists_model (nonempty_universalFamily z fun m k ↦ V _ ((hM ⟨_, .comap _,
    (bot_lt_under_prime M (Localization.subalgebra E M z) z m (m.bot_lt_of_maximal
    (Ring.not_isField_of_ne_of_ne (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
    ((map_algebraMap_ne_top_iff_disjoint ..).2 ((hM v).2 gv.1)))).ne').ne'⟩).1 ((disjoint_under_iff
    ..).2 k.out.1))).some η T V _).some.exists_galois_rep η M iInf₂_le (fun w ↦
    t w * ((ω (unifNorm w.val))⁻¹ ^ ·))
    (.filter (fun _ ↦ τ₀.comp (algebraMap ..) = s₀) ((jumps κ _ τ₀).map (· + ↑μ))) fun u hu ↦ by
    obtain ⟨⟨u, o, rfl⟩, e⟩ := by simpa using hu
    refine (hl _ e u o).imp_right (· hv₀ hΨ η hs hF fun w j ↦ ?_)
    erw [asAlgebraHom_tau (w, j) hF.2, ← h₃ _ (w.property.2.2 _ (below_star ..)),
      ← map_heckeFun _ (isBiInvariant_basicDoubleCoset
      j).1 fun g ↦ by erw [h₃, hL], ht', map_smul, h₃, map_smul, cen]; simp [smul_smul]
  refine (exists_twist_algHeckeChar (.baseChange ⟨_, hω⟩) μ hρ).imp fun _ ⟨c, H₂⟩ ↦ ⟨c,
    .mono ⟨eventually_mostFrobenii (ev w₁) fun y ⟨a, k⟩ ↦ ?_, gv⟩ fun w g A hA ↦ ?_⟩
  · have g : IsSplitPrimeToDisc (y.w.below (QuadField d)) := split_below_frobenius y a.2.2
    exact safe_of_avoids_projected_places
      (Finset.insert_subset_insert w₁ (Finset.filter_subset _ _)) hB g k
  · have K s (e : inducedPrime s = w) : s.comp (algebraMap ..) = s₀ :=
      quadratic_restriction_eq hσ hv.2.2 g (gS w g).1 s e
    refine ht ⟨⟨w, g.1.star_ne⟩, g⟩ ▸ Fintype.card_fin _ ▸ (H₂ w ?_ (fun x r ↦
      hω' _ (mem_levelGU_of_local (centralScalar_mem_GU _).1
      (by simpa [s, mem_intGL, ← map_inv, ite_mem, Matrix.diagonal, star_eq_adeleMap] using!
      (coe_idelesUnitOff_empty.le (locIdele_mem_idelesUnitOff
      r)).imp adeleNorm_mem_Ohat adeleNorm_mem_Ohat) fun v h ↦
      ⟨1, by simpa using! evalAt_centralScalar_of_ne (g.2.2 v · h) x⟩)) (H₁ ⟨⟨w, _⟩,
      g⟩) hA).imp_right (.imp_left (·.congr hA ?_))
    · intro σ placeAtW
      change A₀ (σ.comp (algebraMap (QuadField d) E)) = (μ : ℤ)
      rw [K σ placeAtW]
      exact hμ
    · intro τ placeAtW
      by_cases isSelected : τ = τ₀
      · subst τ
        simp [AlgHeckeChar.baseChange, RingHom.algebraMap_toAlgebra, hv₀, K τ₀ placeAtW, hμ]
      · simp [RingHom.algebraMap_toAlgebra, hv₀, isSelected, Ne.symm isSelected]

/-- Let E ⊃ ℚ(√−d) be stably unramified, f of odd rank with polynomials P off S, of cuspidal type
at w₀ ∈ S above ℓ, with free jumps at v ∉ S ∪ SBar over w₀'s split prime u; let w' lie over a split
prime, u if w' ∣ ℓ. Some continuous r has characteristic polynomial ιP_w at most Frobenii,
and `SphericalClause` at w' if w', wBar' ∉ S. -/
lemma exists_rep_of_cuspidal_type {ℓ E a d} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E]
  [EmbeddedNumberField E] [HasQuadSubfield d E] [StablyUnram E] (ha : Odd a) {κ f} (hf :
  f ∈ (stdSpace E (Fin a)).forms κ) {S P} (hP : IsSphericalOff S f P) {w₀ v}
  (hS : w₀ ∈ S) (hu : IsSplitPrimeToDisc (w₀.below _)) {χ} (hty : IsCuspidalType
  (localCongruence _ _ 0) χ) (hχ : ∀ j, rightRegular ℂ _ _ (atSplit hu.star_ne j.val) f =
  χ j • f) (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below _)
  {ε : Ω →+* PadicAlgCl ℓ} (hσ : placeOfEmb (ε.comp (algebraMap ..)) = v) {e : Fin a → ℤ}
  (he : FreeInts e) (he' : ∀ i, e i ∈ jumps κ a (.comp ιℓ.symm (ε.comp (algebraMap ..)))) w' (hw' :
  IsSplitPrimeToDisc (w'.below (QuadField d)) ∧ (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) =
  w₀.below _)) :
  ∃ r : GalRep ℓ E (Fin a), Continuous r ∧ (∀ᶠ y in mostFrobenii E, (r y.frob).val.charpoly = (P
  y.w).map ιℓ) ∧ (w' ∉ S ∧ star w' ∉ S → SphericalClause r Eq (jumps κ a) w' ((P w').map ιℓ)) := by
  let F : Filter (FinPlace E) := pure v ⊔ Filter.principal {w | w' = w ∧ w' ∉ S ∧ star w' ∉ S}
  let allPlaces : Filter (FinPlace E) := (mostFrobenii E).map (·.w) ⊔ F
  let localPolynomials (w : FinPlace E) : Polynomial (PadicAlgCl ℓ) := (P w).map ιℓ
  let weights : (E →+* ℂ) → Multiset ℤ := jumps κ a
  have perEmbedding (τ : E →+* ℂ) :
      ∃ ρ : PadicRep Gal(Ω/E) ℓ, Continuous ρ.rep ∧
        ∀ᶠ w in allPlaces,
          SphericalClause ρ.rep OccursIn (Set.indicator {τ} weights) w (localPolynomials w) :=
    exists_rep_for_embedding (ℓ := ℓ) (E := E) (a := a) (d := d) (ε := ε)
      ha hf hP hS hu hty hχ hv hσ w' hw' τ
  obtain ⟨b, r, hr, hd, spherical⟩ := exists_rep_span_diagonal (ℓ := ℓ) (E := E)
    allPlaces weights localPolynomials perEmbedding
  obtain ⟨h₁, atSpecifiedPlaces⟩ := Filter.eventually_sup.1 spherical
  obtain ⟨gv, gc⟩ := Filter.eventually_sup.1 atSpecifiedPlaces
  have _ := NeZero.of_pos ha.pos
  obtain ⟨⟨j, hj⟩, z, q, -⟩ := exists_inducesPlace E Gal(Ω/E) (ι := ε) rfl,
    gv (hσ ▸ isPlaceOver_placeOfEmb ε)
  let := PadicPlaceEmbedding.mk (toOverGp := ⟨_, ⟨hj.2.1.isOpen_range⟩⟩) _ hj
  choose T k hT hk _ using
    z.2.isPotCrys.exists_isHodgeTateFrame (Pi.basisFun ..) (IsScalarTower.toAlgHom ..)
  obtain ⟨rfl, u⟩ := by simpa using (rank_eq_and_charpoly_eq r hr hd (.mp h₁ <|
    eventually_mostFrobenii (eventually_notMem_star_notMem ℓ S)
    fun y ⟨o, p, l⟩ g ↦ ⟨((g y.isPlaceOver).2.2 _ y.isFrob).1
    (y.isPlaceOver.valuation_natCast_eq_one_iff.2 l), ((hP.2.2 _ (isSplit_of_q_prime
    y.prime_q) o p).isMonicOfDegree hP.1).rec (⟨by simp [localPolynomials, ·], ·.map _⟩)⟩)
    T⁻¹ k he (fun n ↦ by simpa
    [List.count_eq_zero] using (hk _ ▸ q (g := 1) (by tauto) _ (by simpa using! he' n) :)) fun F h ↦
    by convert aeval_cocharacter_eq_zero (k ·.1) T⁻¹.val.uncurry F (nhds_one_le_map_nearOne _ (hT.mp
      (nearOne_eq_nhds_one hj.2.1 ▸ .mono (continuousAt_subtypeVal h) fun g h f ↦ .trans (by
      congr!; erw [← inv_mul_apply_of_isHodgeTateFrame f]; simp [Matrix.mul_apply]) h)))
       simp)
  use r, hr, u, fun p A h ↦ (gc ⟨rfl, p⟩ h).rec fun u ↦ (⟨u, ·.imp_left fun k o γ τ t x ↦ ?_⟩)
  choose K c d using u.2.isPotCrys.exists_hasJumps γ
  rw [d, Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (κ.nodup_jumps ..)).2
    (by simpa [d _, OccursIn] using! k t ·)) (by simp [c, jumps])]

end GRH
