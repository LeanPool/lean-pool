/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.BezoutDefs

/-! Lifting algebraically independent coordinates across a strict inclusion of prime ideals. -/

@[expose] public section

namespace Thresholds.Quad

open MvPolynomial

variable {K σ : Type*} [Field K]

open scoped Classical in
/-- An element killed by the quotient map cannot be algebraic over a set
of coordinates whose images remain algebraically independent. -/
private theorem transcendental_of_killed {A B ι : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra K A] [Algebra K B] (π : A →ₐ[K] B) (x : ι → A)
    (h : AlgebraicIndependent K (π ∘ x)) {y : A} (hy : y ≠ 0) (hπ : π y = 0) :
    Transcendental (Algebra.adjoin K (Set.range x)) y := by
  intro halg
  obtain ⟨r, hr, t, ht⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hy)
  have hz : π (r : A) = 0 := by
    change π (algebraMap (Algebra.adjoin K (Set.range x)) A r) = 0
    rw [ht, map_mul, hπ, zero_mul]
  have hx := AlgebraicIndependent.of_comp π h
  have hz' : hx.repr r = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    rw [map_zero]
    change aeval (fun i ↦ π (x i)) (hx.repr r) = 0
    rw [← comp_aeval, AlgHom.comp_apply, hx.aeval_repr, hz]
  apply hr
  apply Subtype.ext
  rw [← hx.aeval_repr r, hz', map_zero]
  rfl

open scoped Classical in
private theorem algebraic_of_coordinates {p : Ideal (MvPolynomial σ K)} [p.IsPrime]
    (R : Subalgebra K (MvPolynomial σ K ⧸ p))
    (hall : ∀ i, IsAlgebraic R (Ideal.Quotient.mk p (X i))) (f : MvPolynomial σ K) :
    IsAlgebraic R (Ideal.Quotient.mk p f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact isAlgebraic_algebraMap (⟨_, R.algebraMap_mem c⟩ : R)
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul]; exact hf.mul (hall i)

open scoped Classical in
/-- For a strict inclusion from a prime ideal, one more coordinate can be added to
the independent coordinates inherited from the larger ideal. -/
theorem coordinate_jump {p q : Ideal (MvPolynomial σ K)}
    (hp : p.IsPrime) (hlt : p < q) {u : ℕ} (c : Fin u → σ)
    (h : AlgebraicIndependent K (fun i ↦ Ideal.Quotient.mk q (X (c i)))) :
    ∃ d : Fin (u + 1) → σ, AlgebraicIndependent K (fun i ↦ Ideal.Quotient.mk p (X (d i))) := by
  let x (i : Fin u) := Ideal.Quotient.mk p (X (c i))
  let π := Ideal.Quotient.factorₐ K hlt.le
  have hind : AlgebraicIndependent K (π ∘ x) := h
  have hx := AlgebraicIndependent.of_comp π hind
  obtain ⟨f, hfq, hfp⟩ := exists_mem_notMem_of_lt hlt
  have hf := transcendental_of_killed π x hind
    (y := Ideal.Quotient.mk p f) (mt Ideal.Quotient.eq_zero_iff_mem.mp hfp)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hfq)
  have hex : ∃ i, Transcendental (Algebra.adjoin K (Set.range x)) (Ideal.Quotient.mk p (X i)) := by
    by_contra! hall
    apply hf
    exact algebraic_of_coordinates _ hall f
  obtain ⟨i, hi⟩ := hex
  let d (o : Option (Fin u)) := o.elim i c
  have hd : AlgebraicIndependent K (fun o ↦ Ideal.Quotient.mk p (X (d o))) := by
    have he : (fun o ↦ Ideal.Quotient.mk p (X (d o))) =
        (fun o : Option (Fin u) ↦ o.elim (Ideal.Quotient.mk p (X i)) x) := by
      funext o
      cases o <;> rfl
    rw [he]
    exact (hx.option_iff_transcendental _).mpr hi
  exact ⟨d ∘ _root_.finSuccEquiv u, hd.comp _ (_root_.finSuccEquiv u).injective⟩

end Thresholds.Quad

namespace Thresholds.Quad
open MvPolynomial

variable {K σ : Type*} [Field K] {A : Set (σ → K)} {u : ℕ}

open scoped Classical in
/-- Each strict inclusion contributes one independent coordinate. The initial
prime may lie below the preimage of the first prime of the chain. -/
theorem chain_coords
    {I : Ideal (MvPolynomial σ K)} (s : LTSeries (PrimeSpectrum (MvPolynomial σ K ⧸ I)))
    {p : Ideal (MvPolynomial σ K)} (hp : p.IsPrime)
    (hle : p ≤ s.head.asIdeal.comap (Ideal.Quotient.mk I)) :
    ∃ c : Fin s.length → σ, AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (c i))) := by
  induction s using RelSeries.inductionOn generalizing p with
  | singleton x =>
    rw [RelSeries.singleton_length]
    exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | cons s x hx ih =>
    let q := s.head.asIdeal.comap (Ideal.Quotient.mk I)
    have hq : q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨c, hc⟩ := ih hq le_rfl
    rw [RelSeries.head_cons] at hle
    have hlt : x.asIdeal.comap (Ideal.Quotient.mk I) < q :=
      (Ideal.orderEmbeddingOfSurjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective).strictMono (show x.asIdeal < s.head.asIdeal from hx)
    rw [RelSeries.cons_length]
    exact coordinate_jump hp (hle.trans_lt hlt) c hc

end Thresholds.Quad

open MvPolynomial

noncomputable section
namespace Thresholds

variable {K σ ι τ : Type*} [Field K]

open scoped Classical in
/-- The ideal of polynomials vanishing at the specified point. -/
def pointIdeal (p : σ → K) : Ideal (MvPolynomial σ K) := RingHom.ker (eval p)

@[simp] theorem mem_pointIdeal {p : σ → K} {f : MvPolynomial σ K} :
    f ∈ pointIdeal p ↔ eval p f = 0 := RingHom.mem_ker

open scoped Classical in
instance pointIdeal_isMaximal (p : σ → K) : (pointIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (eval p) fun a => ⟨C a, eval_C a⟩

open scoped Classical in
/-- Freeze only the variables in `S`. All other variables remain indeterminates. -/
private def freezeAt (p : σ → K) (S : Finset σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => if i ∈ S then C (p i) else X i

open scoped Classical in
private instance freezeAt_ker_isPrime (p : σ → K) (S : Finset σ) :
    (RingHom.ker (freezeAt p S).toRingHom).IsPrime := RingHom.ker_isPrime _

open scoped Classical in
private theorem freezeAt_ker_mono (p : σ → K) {S T : Finset σ} (h : S ⊆ T) :
    RingHom.ker (freezeAt p S).toRingHom ≤ RingHom.ker (freezeAt p T).toRingHom := by
  have hcomp : (freezeAt p T).comp (freezeAt p S) = freezeAt p T := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i ∈ S
    · simp [freezeAt, hi, h hi]
    · simp [freezeAt, hi]
  intro f hf
  have hzero : freezeAt p S f = 0 := RingHom.mem_ker.mp hf
  refine RingHom.mem_ker.mpr (show freezeAt p T f = 0 from ?_)
  rw [← hcomp, AlgHom.comp_apply, hzero, map_zero]

open scoped Classical in
private theorem freezeAt_ker_lt_insert (p : σ → K) {S : Finset σ} {i : σ} (hi : i ∉ S) :
    RingHom.ker (freezeAt p S).toRingHom < RingHom.ker (freezeAt p (insert i S)).toRingHom := by
  refine lt_of_le_not_ge (freezeAt_ker_mono p (Finset.subset_insert i S)) ?_
  intro h
  have hfixed : X i - C (p i) ∈ RingHom.ker (freezeAt p (insert i S)).toRingHom := by
    exact RingHom.mem_ker.mpr (show freezeAt p (insert i S) (X i - C (p i)) = 0 by
      simp [freezeAt])
  have hfree : freezeAt p S (X i - C (p i)) = 0 := RingHom.mem_ker.mp (h hfixed)
  have hcontra := congrArg (eval fun j => p j + 1) hfree
  simp [freezeAt, hi] at hcontra

open scoped Classical in
private theorem card_le_height_freezeAt (p : σ → K) (S : Finset σ) :
    (S.card : ℕ∞) ≤ (RingHom.ker (freezeAt p S).toRingHom).height := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (freezeAt_ker_lt_insert p hi))

open scoped Classical in
/-- Specializing one coordinate at a time gives a chain of primes inside the point ideal. -/
theorem card_le_height_pointIdeal [Fintype σ] (p : σ → K) :
    (Fintype.card σ : ℕ∞) ≤ (pointIdeal p).height := by
  rw [← Finset.card_univ]
  refine (card_le_height_freezeAt p Finset.univ).trans (Ideal.height_mono ?_)
  have hcomp : (aeval (R := K) p).comp (freezeAt p Finset.univ) = aeval p := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [freezeAt]
  intro f hf
  have hzero : freezeAt p Finset.univ f = 0 := RingHom.mem_ker.mp hf
  rw [mem_pointIdeal, ← aeval_eq_eval, ← hcomp, AlgHom.comp_apply, hzero, map_zero]

end Thresholds
end

/-! A lower bound for the number of independent coordinates on each affine component. -/

namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
  {I s : Ideal (MvPolynomial σ K)} {a : ℕ}

open scoped Classical in
omit [Fintype σ] in
/-- At a point off the other components, every prime between the equations and
that point contains the chosen minimal prime. -/
private theorem point_on_component [Finite σ] (hs : s ∈ I.minimalPrimes) :
    ∃ x : σ → K, I ≤ pointIdeal x ∧
      ∀ q : Ideal (MvPolynomial σ K), q.IsPrime → I ≤ q → q ≤ pointIdeal x → s ≤ q := by
  let _ := Fintype.ofFinite σ
  obtain ⟨b, hb, hother⟩ := minimal_separator hs
  have : s.IsPrime := hs.1.1
  have hn : b ∉ vanishingIdeal K (zeroLocus K s) := by
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  rw [mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨x, hx, hbx⟩ := hn
  have hm : s ≤ pointIdeal x := by
    intro f hf
    rw [mem_pointIdeal, ← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hx f hf
  refine ⟨x, hs.1.2.trans hm, ?_⟩
  intro q hq hIq hqm
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hIq
  by_cases he : p = s
  · exact he ▸ hpq
  rw [aeval_eq_eval] at hbx
  exact (hbx (mem_pointIdeal.mp (hqm (hpq (hother p hp he))))).elim

omit [IsAlgClosed K] in
open scoped Classical in
private theorem quotient_height (hg : generated I a) {x : σ → K} (hm : I ≤ pointIdeal x) :
    ((Fintype.card σ - a : ℕ) : ℕ∞) ≤ ((pointIdeal x).map (Ideal.Quotient.mk I)).height := by
  obtain ⟨G, hG, rfl⟩ := hg
  rw [ENat.natCast_sub, tsub_le_iff_right]
  have h := Ideal.height_le_height_add_encard_of_subset (G : Set (MvPolynomial σ K))
    (Ideal.span_le.mp hm)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact (card_le_height_pointIdeal x).trans (h.trans (add_le_add le_rfl (Nat.cast_le.mpr hG)))

open scoped Classical in
/-- A chain below the chosen point in the quotient by the equations pulls back
to a chain above the chosen component. -/
theorem min_coords (hg : generated I a) (hs : s ∈ I.minimalPrimes) :
    ∃ c : Fin (Fintype.card σ - a) → σ,
      AlgebraicIndependent K (fun i => Ideal.Quotient.mk s (X (c i))) := by
  obtain ⟨x, hm, hlocal⟩ := point_on_component hs
  let m : PrimeSpectrum (MvPolynomial σ K ⧸ I) :=
    ⟨(pointIdeal x).map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hm⟩
  have hheight : ((Fintype.card σ - a : ℕ) : ℕ∞) ≤ Order.height m := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact quotient_height hg hm
  obtain ⟨T, hlast, hlen⟩ := Order.exists_series_of_le_height m hheight
  rw [← hlen]
  refine Quad.chain_coords T hs.1.1 ?_
  refine hlocal _ (Ideal.comap_isPrime _ _) (Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)) ?_
  have hle : T.head.asIdeal ≤ (pointIdeal x).map (Ideal.Quotient.mk I) :=
    T.head_le_last.trans_eq hlast
  refine (Ideal.comap_mono hle).trans_eq ?_
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hm]

end Thresholds.Bezout

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K]

open scoped Classical in
private theorem pointIdeal_injective : Function.Injective (pointIdeal (σ := σ) (K := K)) := by
  intro x y h
  funext i
  have hm : X i - C (y i) ∈ pointIdeal x := by rw [h]; simp
  simpa [sub_eq_zero] using mem_pointIdeal.mp hm

open scoped Classical in
private theorem minimal_eq_image (J : Ideal (MvPolynomial σ K))
    (h : ∀ p ∈ J.minimalPrimes, ∃ x : σ → K, p = pointIdeal x) :
    J.minimalPrimes = pointIdeal '' zeroLocus K J := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, rfl⟩ := h p hp
    refine ⟨x, mem_zeroLocus_iff.mpr ?_, rfl⟩
    intro f hf
    rw [aeval_eq_eval]
    exact mem_pointIdeal.mp (hp.1.2 hf)
  · rintro ⟨x, hx, rfl⟩
    have hJ : J ≤ pointIdeal x := by
      intro f hf
      rw [mem_pointIdeal, ← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hx f hf
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le hJ
    obtain ⟨y, rfl⟩ := h q hq
    exact (pointIdeal_isMaximal y).eq_of_le (pointIdeal_isMaximal x).ne_top hqx ▸ hq

variable [Finite σ]

open scoped Classical in
theorem finite_of_point_minimal (J : Ideal (MvPolynomial σ K))
    (h : ∀ p ∈ J.minimalPrimes, ∃ x : σ → K, p = pointIdeal x) :
    (zeroLocus K J).Finite := by
  let _ := Fintype.ofFinite σ
  have hm := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  rw [minimal_eq_image J h] at hm
  exact hm.of_finite_image pointIdeal_injective.injOn

variable [IsAlgClosed K]

open scoped Classical in
theorem point_minimal_of_finite (J : Ideal (MvPolynomial σ K))
    (hf : (zeroLocus K J).Finite) :
    ∀ p ∈ J.minimalPrimes, ∃ x : σ → K, p = pointIdeal x := by
  let _ := Fintype.ofFinite σ
  intro p hp
  have hle : hf.toFinset.inf pointIdeal ≤ p := by
    refine le_trans ?_ (hp.1.1.radical_le_iff.mpr hp.1.2)
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro f h
    refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
    rw [aeval_eq_eval]
    exact mem_pointIdeal.mp ((Finset.inf_le (f := pointIdeal) (hf.mem_toFinset.mpr hx)) h)
  obtain ⟨x, _, hx⟩ := hp.1.1.inf_le'.mp hle
  exact ⟨x, ((pointIdeal_isMaximal x).eq_of_le hp.1.1.ne_top hx).symm⟩

open scoped Classical in
theorem ncard_minimal_eq (J : Ideal (MvPolynomial σ K)) (hf : (zeroLocus K J).Finite) :
    J.minimalPrimes.ncard = (zeroLocus K J).ncard := by
  rw [minimal_eq_image J (point_minimal_of_finite J hf)]
  exact Set.ncard_image_of_injective _ pointIdeal_injective

open scoped Classical in
theorem zeros_le_minimal (J : Ideal (MvPolynomial σ K)) (hf : (zeroLocus K J).Finite) :
    (zeroLocus K J).ncard ≤ J.minimalPrimes.ncard :=
  (ncard_minimal_eq J hf).ge

end Thresholds.Bezout
end
