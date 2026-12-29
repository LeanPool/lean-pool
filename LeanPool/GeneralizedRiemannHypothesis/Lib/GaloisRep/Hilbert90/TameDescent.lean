/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Divisibility.Prod
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.ValuedMatrix
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdeleIdempotent

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Hilbert 90 for GL_n and norm surjectivity on units, for a cyclic action at
congruence level. The results are stated over Artinian, finite or profinite rings, and also for
finite ideles. The action need only be free away from an invariant element m and have an element of
trace one modulo m, and the cocycles, coboundaries and units are congruent to 1 modulo m. Source: A.
Speiser 1919; J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison,
A. Rosenberg, Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the
norm on O[γ], P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Lemma 2.2. -/

@[expose] public section

namespace GRH

open Algebra Nat Quotient Filter Finset Function Ideal Matrix MulEquiv Subgroup Ideal.Quotient

attribute [local simp] map_smul' RingHom.ext_iff add_assoc mul_assoc

variable {R n B V} [CommRing R] [CommRing B] [Fintype n] {σ p} {m x : R} (o :
  IsProfiniteRing R) {θ : B →+* B} (t : IsTameAtLevel σ p m) (h : IsArtinianRing R ∨
  IsProfiniteRing R) [AddCommGroup V] [Module R V] (τ : V →ₛₗ[σ] V)

@[to_additive fixed_sum] lemma isFixedPt_prod_range {M} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
  (hp : a p = a 0) (ha : ∀ i, a (i + 1) = τ (a i) := by simp [↓iterate_succ']) : τ ((range p).prod
  a) = (range p).prod a := by cases p with simp_all [↓map_prod, prod_range_add, prod_range_succ' a]

lemma iterate_mul_apply : ∀ x, (m * σ ·)^[p] x = (range p).prod (σ ^ · <| m) * (σ ^ p) x := by
  induction p <;> simp [*, prod_range_add]

/-- If Gal(L/K) is finite, every K-automorphism σ of the field L is tame (`IsTameAtLevel`) at level
1, with exponent the order of σ. -/
lemma isTameAtLevel_gal {K L} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) [Finite Gal(L/K)] :
    @IsTameAtLevel L _ σ (orderOf σ) 1 := by
  have power (i : ℕ) : (σ.toRingHom ^ i : L →+* L) = (σ ^ i).toRingHom := by
    ext x
    simp [RingHom.coe_pow, ← AlgEquiv.coe_pow]
  refine ⟨map_one _, ⟨0, one_dvd _⟩, ?_, orderOf_pos σ, ?_⟩
  · change σ.toRingHom ^ orderOf σ = 1
    rw [power, pow_orderOf_eq_one]
    rfl
  · intro i hi P _ pointwise
    have bot : P = ⊥ := eq_bot_of_prime P
    have eq : σ ^ i = 1 := by
      ext x
      have h : (σ.toRingHom ^ i) x - x ∈ P := pointwise x
      rw [power, bot, Ideal.mem_bot, sub_eq_zero] at h
      exact h
    exact (pow_ne_one_of_lt_orderOf (ne_of_gt hi.1) hi.2 eq).elim

lemma isTameAtLevel_one : IsTameAtLevel 1 1 m := ⟨rfl, ⟨1, by simp⟩, by aesop⟩

/-- If a ring endomorphism σ of a commutative ring R has σ² = 1, some x − σ(x) is a unit, and
σ(m) = m, then σ acts tamely at level m with p = 2 (`IsTameAtLevel`). -/
lemma IsTameAtLevel.of_skew (h : σ ^ 2 = 1) (u : IsUnit (x - σ x)) : σ m = m → IsTameAtLevel σ 2
  m := (⟨·, u.exists_right_inv.imp' (x * ·) fun z e ↦ ⟨0, by simp_all [range]; grind [map_one σ]⟩,
  h, by simp, fun 1 _ _ _ H ↦ mem_of_dvd _ (neg_sub x _ ▸ u.neg.dvd) (H x)⟩)

lemma isFixedPt_norm (e : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) :=
  isFixedPt_prod_range _ _ congr($e x)

/-- The ring of integral finite adeles of a number field E satisfies the profiniteness condition
`IsProfiniteRing`. -/
lemma isProfiniteRing_intAdeles {E} [Field E] [NumberField E] : IsProfiniteRing (Ô E) := fun x ↦ by
  convert @existsUnique_eq' _ ((hyperfilter _).map x).lim
  erw [@Ultrafilter.lim_eq_iff_le_nhds _ _ _ isCompact_Ô.compactSpace, ← Tendsto,
    tendsto_subtype_rng, ← tendsto_sub_nhds_zero_iff,
    (⟨by simp [mem_nhds_zero_finAdele_iff]; tauto⟩ :
    HasBasis _ (· ≠ 0) fun N ↦ (N • ·) '' Ô E).tendsto_right_iff]
  simp [dvd_def, Subtype.ext_iff, eq_comm]

lemma IsProfiniteRing.of_retract (o : IsProfiniteRing R) (i : B →+ R) (r : _ →+ B) (e : ∀ x, r (i
  x) = x) : IsProfiniteRing B := fun x ↦ (o (i ∘ x)).imp' r fun L ⟨a, u⟩ ↦ ⟨(a · · |>.mono fun N ↦
  .imp' r (by simp +contextual [← nsmul_eq_mul, ← map_nsmul, eq_comm, e])), fun y k ↦ u (i y)
  (k · · |>.mono (by simp +contextual [dvd_def, ← map_sub, ← nsmul_eq_mul])) ▸ (e y).symm⟩

omit [Fintype n] in
lemma IsProfiniteRing.of_addEquiv_pi [Finite n] (o : IsProfiniteRing R) (b : B ≃+ (n → R)) :
    IsProfiniteRing B := by
  let := Fintype.ofFinite n
  refine of_retract (R := n → R) ?_ b b.symm b.toEquiv.left_inv
  intro x
  choose L _ using forall_existsUnique_iff.1 (o <| swap x ·)
  simp_all [pi_dvd_iff, @forall_comm _ n, ← funext_iff]

/-- If σ^p = 1, some element of R has σ-trace 1 and R is profinite (`IsProfiniteRing`), then the
subring fixed by σ is profinite. -/
lemma IsProfiniteRing.eqLocus (o : IsProfiniteRing R) : IsTameAtLevel σ p 0 →
  IsProfiniteRing (σ.eqLocus 1) := fun ⟨_, ⟨e, _⟩, h, _⟩ ↦
  o.of_retract (.mk' (↑) (by simp)) (.mk' (fun x ↦ ⟨_, fixed_sum σ (σ^[·] (e * x)) congr($h _)⟩)
  (by simp [mul_add])) (by simp_all [iterate_fixed ·.property, ← sum_mul])

namespace IsTameAtLevel

include t

lemma of_map (f : R →+* B) (hf : Semiconj f σ θ) : θ ^ p = 1 → IsTameAtLevel θ p (f m) :=
    (⟨by rw [← hf, t.1], t.2.1.imp' f fun _ ↦ (by simpa [hf.iterate_right ..] using map_dvd f ·), ·,
    t.2.2.2.imp_right (fun P _ _ ↦ · · · (P.comap f) (by simp_all [hf.iterate_right ..]))⟩)

/-- For R profinite (`IsProfiniteRing`) and σ tame at level m, each R/N! is finite and the
endomorphism induced by σ is tame there; some R-algebra map ∏_N R/N! → R intertwines the induced
endomorphisms with σ. -/
lemma exists_algHom_of_finite_quotients (o : IsProfiniteRing R) : let I N := span {↑N}
  let q N := quotientMap (I N) σ (by aesop)
  ∃ Λ : _ →ₐ[R] R, Semiconj Λ (Pi.map (q · !)) σ ∧ ∀ N, Finite (R ⧸ I N !) ∧
    IsTameAtLevel (q N !) p m := by
   intro I q
   simp only [IsProfiniteRing, ← eq_zero_iff_dvd] at o
   choose Λ a u using fun x : ∀ N, R ⧸ I N ! ↦ o (out ∘' x)
   have H {F} (G : ∀ M, _) (e : ∀ {M}, Semiconj₂ (mk _) F (G M))
     x y : Λ (fun N ↦ G _ (x N) (y N)) = F (Λ x) (Λ y) := .symm (u _ _ fun M h ↦ by
     filter_upwards [a x M h, a y M h, hyperfilter_le_atTop (mem_atTop M)] with N d d' l
     simp only [map_sub, sub_eq_zero] at d d' ⊢
     grw [e.eq, ← d, ← d', ← e.eq, mk_span_eq_iff_dvd_sub, dvd_factorial (by lia) l]
     rw [← eq_zero_iff_dvd, _root_.map_sub, sub_eq_zero]
     change (Ideal.Quotient.mk (I (N !))) (out (G (N !) (x N) (y N))) =
       (Ideal.Quotient.mk (I (N !))) (F (out (x N)) (out (y N)))
     rw [Ideal.Quotient.mk_out, (e (M := N !)).eq, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out])
   have c a := H (fun _ _ _ ↦ mk _ a) (by tauto) 0 0
   use { RingHom.mk' ⟨⟨Λ, c 1⟩, H _ (map_mul _)⟩ (H _ (map_add _)) with commutes' := c },
     (H (const _ <| q ·) (by tauto) 0 :),
     fun N ↦ ⟨.of_not_infinite fun i ↦ ((Set.toFinite {_}).preimage_embedding _).notMem_hyperfilter
     (by simpa using! (o (out ∘ i.natEmbedding _)).choose_spec.1 N ! (by simp)), t.of_map _
     (by tauto) (by ext x; apply IsPeriodicPt.map congr($(t.2.2.1) x); tauto)⟩

/-- Galois descent at a prime: if σ is tame at level m and τ is σ-semilinear on V with τ^p = 1,
then for each prime P not containing m some r ∉ P multiplies V into the span of the τ-fixed
vectors. -/
lemma exists_smul_mem_span_fixedPoints (hτ : ∀ v, τ^[p] v = v) P [i : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v, r • v ∈ Submodule.span R (fixedPoints τ) := by
  choose! u w using (not_forall.1 <| hm ∘ t.2.2.2.2 · · P)
  refine ⟨_, ?_, fun v ↦ ((∑ z ∈ range p, (LinearMap.proj z).smulRight (τ^[z] v)).map_span_le ..).2
    ?_ ⟨_, (adjoin_eq_span ..).le (prod_mem (by aesop) : ∏ x ∈ Ioo 0 p, ((σ ^ x) (u x) • 1 - (σ ^ ·
    <| u x)) ∈ adjoin R (RingHom.pi (σ ^ ·)).range), (LinearMap.sum_apply ..).trans (sum_eq_single 0
    (by simp_all [prod_eq_zero (i := ·), pos_iff_ne_zero]) ?_)⟩⟩
  · simp_all only [IsTameAtLevel, RingHom.coe_pow, RingHom.ext_iff, RingHom.coe_one, id_eq,
      Set.mem_Ioo, and_imp, LinearMap.coe_proj, Function.eval, Finset.prod_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, iterate_zero, i.prod_mem_iff, mem_Ioo,
      not_exists, not_and, not_false_eq_true, implies_true]
  · simp_all only [IsTameAtLevel, RingHom.coe_pow, RingHom.ext_iff, RingHom.coe_one, id_eq,
      Set.mem_Ioo, and_imp, RingHom.coe_range, MonoidHom.mclosure_range, MonoidHom.coe_mrange,
      Set.mem_range, LinearMap.coe_sum, LinearMap.coe_smulRight, LinearMap.coe_proj,
      Function.eval, Finset.sum_apply, forall_exists_index, forall_apply_eq_imp_iff,
      RingHom.pi_apply]
    exact fun _ ↦ Submodule.subset_span (fixed_sum (τ : V →+ V) _ (by aesop))
  · simp_all only [IsTameAtLevel, RingHom.coe_pow, RingHom.ext_iff, RingHom.coe_one, id_eq,
      Set.mem_Ioo, and_imp, mem_range, not_true_eq_false, iterate_zero, Ioo_eq_empty, prod_empty,
      LinearMap.coe_smulRight, LinearMap.coe_proj, Function.eval, Pi.one_apply, one_smul,
      IsEmpty.forall_iff]

/-- Hilbert 90 for GL_n at level m: if R is Artinian or profinite, σ^p = 1 with p > 0 and σ is
tame at m, every invertible c ≡ 1 mod m with cσ(c)⋯σ^{p−1}(c) = 1 is kσ(k)⁻¹ for an
invertible k ≡ 1 mod m.

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence
level. -/
lemma hilbert90_gl (h : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y} (hY :
  c.val = 1 + m • Y)
  (hc : twistedNorm (.map σ) p c = 1) : ∃ k : GL n R, ∃ W, c * k.val.map σ = k ∧ k.val = 1 +
      m • W := by
  wlog f : IsArtinianRing R
  · choose Λ H _ T using t.exists_algHom_of_finite_quotients (by lia); choose k W a b using fun N ↦
      this (T N) (by tauto) (.map
      _ c) (by ext; simp [hY]; rfl) (by rw [← map_twistedNorm, hc] <;> bound) inferInstance
    let L := Λ.mapMatrix.comp
      (piAlgEquiv (n := n) (β := fun N ↦ R ⧸ span {(↑(N !) : R)}) R).symm.toAlgHom
    exact ⟨(piUnits.symm k).map L, _, by convert ← map_mul L .. ▸ congrArg L (funext
      a) <;> bound [Λ.commutes'], by simpa using! congrArg L (funext b : _ = 1 + m • W)⟩
  let τ := .mulLeft R c.val ∘ₛₗ σ.toSemilinearMap.mapMatrix
  have ⟨_, ⟨e, w, trace_eq⟩, hσ, _, _⟩ := t
  choose hτ _ using fun i v ↦
    (by induction i with simp_all [τ, ↓twistedNorm_succ', twistedNorm, ↓iterate_succ', map_add] :
    τ^[i] v = twistedNorm (.map σ) i c * v.map (σ ^ i) ∧ τ^[i] 1 = 1 + m • (Y + τ ·)^[i] 0)
  have ⟨g, ⟨hg, W, hW⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun g : Matrix n n R ↦ τ g = g ∧ ∃ W,
    g = 1 + m • W) (det · ∉ MaximalSpectrum.asIdeal ·) ⟨_, fixed_sum (p := p) τ (τ^[·] (e • 1))
    (by aesop), w • 1 + ∑ x ∈ range p, (σ ^ x) e • (Y + τ ·)^[x] 0, by
      simp_all [← sum_smul, sub_eq_iff_eq_add', ← smul_sum, smul_comm _ m,
        one_classical, add_smul, mul_smul, one_smul, add_assoc]⟩
  use .mk'' g (by_contra (exists_max_ideal_of_mem_nonunits · |>.elim fun M ⟨i, H⟩ ↦ ?_)), W, hg, hW
  choose _ y e using f.exists_pow_succ_smul_dvd g.det 1
  let N := (range p).prod (σ ^ · <| (1 - g.det) * (1 - g.det * y))
  have D : _ ∣ N := dvd_prod_of_mem _ (by simpa)
  have : mk M N = 1 := (MonoidHom.mker _).prod_mem fun i _ ↦ by erw [← iterate_fixed hg i, hτ,
    det_mul, unit_mul_mem_iff_mem _ (by simp), ← RingHom.map_det, ← eq_zero_iff_mem] at H; simp_all
  choose _ k using (by simp [hW, ← eq_zero_iff_dvd, det_one_add_smul m] : m ∣ _).trans D
  choose _ _ E using
    t.exists_smul_mem_span_fixedPoints τ (by aesop) M (by simp_all [eq_zero_iff_mem.2 ·])
  choose _ _ G E using Submodule.mem_span_set'.1 (E 1)
  apply mt congr($Eᵀ.det ∈ M).mp (by simp_all [← eq_zero_iff_mem])
  erw [transpose_sum, det, sum_fn, MultilinearMap.map_sum]
  refine sum_mem fun _ _ ↦ (det_mul_column ..).symm.subst (M.smul_mem' _ (by_contra ((fun v (o : τ
    v = v) (j : vᵀ.det ∉ M) ↦ @hmax (g - N • (g - v)) ⟨by
      rw [map_sub, LinearMap.map_smulₛₗ, map_sub, hg, o]
      erw [isFixedPt_norm hσ],
    _, by rw [hW, k, mul_smul, smul_sub m, add_sub]⟩ (fun ⟨m, _⟩ j ↦ have := (by
    simpa [by simpa [pow_succ, mt eq_zero_iff_mem.1 j] using congr(mk m $e)] using map_dvd (mk m)
      D); ?_) ⟨M, i⟩ ?_ H) _ (ext (congrFun₂ (G _).property · ·))))) <;>
    simpa [← eq_zero_iff_mem, RingHom.map_det, g.map_sub, this] using j

include h in
/-- Hilbert 90 for units at level m: if R is Artinian or profinite, σ^p = 1 with p > 0 and σ is
tame at m, every unit x ≡ 1 mod m of norm 1 is g/σ(g) for a unit g ≡ 1 mod m. -/
lemma hilbert90_unit (u : IsUnit x) (h₁ : m ∣ x - 1) (hc : ∏ i ∈ range p, (σ ^ i) x = 1) : ∃ g :
    Rˣ, m ∣ g - 1 ∧ x * σ g = g := .imp' (·.det) (by simp_all [← ext_iff]) (t.hilbert90_gl h
    (diagGL fun () ↦ u.unit) (by ext; simpa using eq_add_of_sub_eq' h₁.choose_spec) (by aesop))

/-- If R is finite or profinite, σ^p = 1 with p > 0 and σ is tame at m, every σ-fixed unit x ≡ 1
mod m is the norm zσ(z)⋯σ^{p−1}(z) of a unit z with z, z⁻¹ ≡ 1 mod m.

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence
level. -/
lemma exists_norm (h : Finite R ∨ IsProfiniteRing R) (hu : IsUnit x) (hf : σ x = x) (h₁ :
  m ∣ x - 1) : ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  wlog f : Finite R
  · choose Λ H F T using t.exists_algHom_of_finite_quotients (by lia); choose z d d' e using fun N ↦
      this (T N) (by grind) (hu.map _) (hf ▸ quotientMap_mk) (map_dvd _ h₁) (F N)
    have D {y} := Λ.commutes m ▸ map_dvd Λ ∘ pi_dvd_iff (y := y - 1).2
    refine ⟨(piUnits.symm z).map Λ, ?_, ?_, ?_⟩
    · simpa [map_sub, MulEquiv.piUnits] using D d
    · simpa [map_sub, MulEquiv.piUnits] using D d'
    · simpa [← H.iterate_right .., ← prod_fn] using! congr(Λ $(funext e)).trans (Λ.commutes' x)
  let H := ofDiv {x : Rˣ | m ∣ x - 1} ⟨1, by simp⟩ fun x h y k ↦ by
    simpa [sub_mul] using! (h.sub k).mul_right ↑y⁻¹
  let s i : H →* H := (Units.map ↑(σ ^ i)).restrict fun _ ↦
    (by simpa [iterate_fixed t.1] using! map_dvd (σ ^ i) ·)
  choose z hz using (eq_of_le_of_card_ge (fun | _, ⟨z, rfl⟩ => div_eq_one.2 (by
    ext; simpa using! (isFixedPt_norm t.2.2.1).symm)) (index_ker ((range p).prod s) ▸
    index_range (f := s 0 / s 1).ge.trans (index_antitone fun c hc ↦ (t.hilbert90_unit (by tauto)
    (by simp) c.property (by simpa using! congr($(hc).val.val))).elim fun a e ↦ ⟨⟨a,
        e.1⟩, div_eq_of_eq_mul''
    (by ext; tauto)⟩))).ge (x := ⟨hu.unit, h₁⟩) (div_eq_one.2 (by ext; tauto))
  use z, z.property, z⁻¹.property, by simpa using! congr($(hz).val.val)

end IsTameAtLevel

end GRH
