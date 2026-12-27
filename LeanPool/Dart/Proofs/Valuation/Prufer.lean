/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.PicardGroup

/-!
# Prüfer domains: dual bases for projective ideals, and the local characterization

Both directions of the
classical local characterization

> a domain has every finitely generated ideal projective **iff** every localization at a maximal
> ideal is a valuation ring

(Gilmer, *Multiplicative Ideal Theory*, Thm. 22.1) are proved here.

The `⟹` direction (used by `T343`) comes out of a *dual basis* observation:

* `Ideal.trace_eq_one_of_projective` — a **nonzero projective ideal of a domain has trace ideal
  `R`**: there are finitely many functionals `ψ k : I →ₗ[R] R` and elements `i k : I` with
  `∑ k, ψ k (i k) = 1`.
* `valuationRing_localization_atPrime` — a **Prüfer domain localizes to a valuation ring** at
  every prime.

The engine in both cases is `Ideal.mul_apply_comm`: a functional on an ideal of a *commutative*
ring behaves like multiplication by a fixed element of the fraction field.

The `←` direction (used by `T404` and `T491`) is

* `projective_of_fg_of_localization_valuationRing` — a **domain that is locally a valuation ring
  has every finitely generated ideal projective**, proved by showing the ideal is invertible as a
  submodule of the fraction field and appealing to `Submodule.projective_of_isUnit`.

The file also carries one lemma about domains that has nothing to do with Prüfer domains but is
what `T343` (and, via the trace ideal, `T344`/`T517`) ultimately bottoms out in:

* `exists_dual_ne_zero_of_finite_faithful` — a **finitely generated faithful module over a
  commutative domain admits a nonzero functional to `R`**.
-/

@[expose] public section

universe u v

open scoped nonZeroDivisors

namespace DartLean

variable {R : Type u} [CommRing R]

/-- A linear functional on an ideal of a commutative ring satisfies `φ i * j = φ j * i`
(both sides compute `φ (i * j)`).  This is the elementary substitute for "an ideal functional is
multiplication by an element of the fraction field". -/
theorem Ideal.mul_apply_comm (I : Ideal R) (φ : I →ₗ[R] R) (i j : I) :
    φ i * (j : R) = φ j * (i : R) := by
  have h : ((j : R) • i) = ((i : R) • j) := by
    apply Subtype.ext
    simp [mul_comm]
  have := congrArg φ h
  rw [map_smul, map_smul] at this
  simpa [mul_comm] using this

section Domain

variable [IsDomain R]

/-- **A nonzero projective ideal of a domain has trace ideal `R`.**

Given the dual basis `s` of a projective `I` and any `x ≠ 0` in `I`, the finite sum
`e = ∑ j ∈ (s x).support, (s j) j` of "diagonal" dual-basis coefficients satisfies `e * x = x`,
hence `e = 1` because `R` is a domain.  This is the classical "a f.g. projective ideal is
invertible, so its trace ideal is the unit ideal" packaged without any invertible-ideal theory. -/
theorem Ideal.trace_eq_one_of_projective (I : Ideal R) [Module.Projective R I]
    (x : I) (hx : (x : R) ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → (I →ₗ[R] R)) (i : Fin n → I), ∑ k, ψ k (i k) = 1 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R I)
  -- `hs` says `∑ j ∈ (s i).support, (s i) j • j = i` for every `i : I`.
  have hsum : ∀ i : I, ∑ j ∈ (s i).support, (s i) j • (j : I) = i := fun i => by
    have := congrArg (fun f => f i) hs
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  -- the functional picking out the `j`-th dual-basis coefficient
  set ψ : I → (I →ₗ[R] R) := fun j => (FunLike.evalLinearMap R (I →₀ R) j).comp s with hψ
  have hψ_apply : ∀ j i : I, ψ j i = (s i) j := fun _ _ => rfl
  -- the finite "diagonal" sum
  set t : Finset I := (s x).support with ht
  set e : R := ∑ j ∈ t, ψ j j with he
  have hex : e * (x : R) = (x : R) := by
    have h1 : ∀ j : I, ψ j j * (x : R) = ψ j x * (j : R) := fun j =>
      Ideal.mul_apply_comm I (ψ j) j x
    calc e * (x : R) = ∑ j ∈ t, ψ j j * (x : R) := by rw [he, Finset.sum_mul]
      _ = ∑ j ∈ t, ψ j x * (j : R) := Finset.sum_congr rfl fun j _ => h1 j
      _ = ((∑ j ∈ t, (s x) j • (j : I) : I) : R) := by
            push_cast [hψ_apply]
            exact (Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]).symm
      _ = (x : R) := by rw [hsum x]
  have he1 : e = 1 := by
    have : (e - 1) * (x : R) = 0 := by rw [sub_mul, hex, one_mul, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hx
  -- repackage the `Finset`-indexed sum as a `Fin n`-indexed one
  refine ⟨t.card, fun k => ψ (t.equivFin.symm k), fun k => (t.equivFin.symm k : I), ?_⟩
  have h2 : ∑ k : Fin t.card, ψ (t.equivFin.symm k : I) (t.equivFin.symm k : I)
      = ∑ j : t, ψ (j : I) (j : I) :=
    Fintype.sum_equiv t.equivFin.symm _ _ (fun _ => rfl)
  rw [h2, ← he1, he]
  exact Finset.sum_coe_sort t (fun j => ψ j j)

/-- The two-generator dual basis of a Prüfer domain, in coordinates.

For `I = (x, y)` with `x ≠ 0`, the splitting of `R² ↠ I` gives `a b c d : R` with
`a + d = 1`, `a * y = c * x` and `b * y = d * x`.  Since `a + d = 1`, at least one of `a`, `d`
avoids any given prime, and the corresponding relation then says that `x ∣ y` or `y ∣ x` after
localizing there. -/
theorem exists_dualBasis_pair (h : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (x y : R) (hx : x ≠ 0) :
    ∃ a b c d : R, a + d = 1 ∧ a * y = c * x ∧ b * y = d * x := by
  set I : Ideal R := Ideal.span {x, y} with hI
  have hxI : x ∈ I := Ideal.subset_span (by simp)
  have hyI : y ∈ I := Ideal.subset_span (by simp)
  have hIfg : I.FG := by rw [hI]; exact Submodule.fg_span (Set.toFinite _)
  have : Module.Projective R I := h I hIfg
  -- the tautological surjection `R² ↠ I`
  let f : (R × R) →ₗ[R] I :=
    { toFun := fun p => ⟨p.1 * x + p.2 * y,
        I.add_mem (I.mul_mem_left _ hxI) (I.mul_mem_left _ hyI)⟩
      map_add' := by intro p q; apply Subtype.ext; simp; ring
      map_smul' := by intro r p; apply Subtype.ext; simp [smul_eq_mul]; ring }
  have hf : Function.Surjective f := by
    rintro ⟨i, hi⟩
    rw [hI, Ideal.span_insert, Submodule.mem_sup] at hi
    obtain ⟨u, hu, v, hv, huv⟩ := hi
    obtain ⟨cx, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨cy, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    exact ⟨(cx, cy), Subtype.ext (by simpa [f] using huv)⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f (LinearMap.id (R := R) (M := I)) hf
  have hgf : ∀ i : I, (g i).1 * x + (g i).2 * y = (i : R) := fun i => by
    have := congrArg (fun (F : I →ₗ[R] I) => (F i : R)) hg
    simpa [f] using this
  set φ₁ : I →ₗ[R] R := (LinearMap.fst R R R).comp g with hφ₁
  set φ₂ : I →ₗ[R] R := (LinearMap.snd R R R).comp g with hφ₂
  refine ⟨φ₁ ⟨x, hxI⟩, φ₂ ⟨x, hxI⟩, φ₁ ⟨y, hyI⟩, φ₂ ⟨y, hyI⟩, ?_, ?_, ?_⟩
  · -- `a + d = 1`, cancelling the nonzero `x`
    have h1 : φ₁ ⟨x, hxI⟩ * x + φ₂ ⟨x, hxI⟩ * y = x := hgf ⟨x, hxI⟩
    have h4 : φ₂ ⟨x, hxI⟩ * y = φ₂ ⟨y, hyI⟩ * x := Ideal.mul_apply_comm I φ₂ ⟨x, hxI⟩ ⟨y, hyI⟩
    have hz : (φ₁ ⟨x, hxI⟩ + φ₂ ⟨y, hyI⟩ - 1) * x = 0 := by linear_combination h1 - h4
    rcases mul_eq_zero.mp hz with hz' | hz'
    · linear_combination hz'
    · exact absurd hz' hx
  · exact Ideal.mul_apply_comm I φ₁ ⟨x, hxI⟩ ⟨y, hyI⟩
  · exact Ideal.mul_apply_comm I φ₂ ⟨x, hxI⟩ ⟨y, hyI⟩

/-- **A Prüfer domain localizes to a valuation ring at every prime.**

This feeds
`Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal`.  Note Mathlib's
`ValuationRing` is domain-only, which is fine here: `Localization.AtPrime P` of a domain is a
domain. -/
theorem valuationRing_localization_atPrime
    (h : ∀ I : Ideal R, I.FG → Module.Projective R I) (P : Ideal R) [hP : P.IsPrime] :
    ValuationRing (Localization.AtPrime P) := by
  have hdom : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  set S := Localization.AtPrime P
  -- divisibility is total on the image of `R`
  have key : ∀ x y : R,
      (algebraMap R S x ∣ algebraMap R S y) ∨ (algebraMap R S y ∣ algebraMap R S x) := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · exact Or.inr ⟨0, by simp⟩
    obtain ⟨a, b, c, d, had, hay, hby⟩ := exists_dualBasis_pair h x y hx
    -- `a + d = 1` forces `a ∉ P` or `d ∉ P`
    have hor : a ∉ P ∨ d ∉ P := by
      by_contra hcon
      push Not at hcon
      exact hP.ne_top (Ideal.eq_top_iff_one P |>.mpr (had ▸ P.add_mem hcon.1 hcon.2))
    have hunit : ∀ r : R, r ∉ P → IsUnit (algebraMap R S r) := fun r hr =>
      (IsLocalization.AtPrime.isUnit_to_map_iff S P r).mpr hr
    -- from `u * v = w * z` with `u` a unit, `z ∣ v`
    have step : ∀ u v w z : R, u ∉ P → u * v = w * z →
        algebraMap R S z ∣ algebraMap R S v := by
      intro u v w z hu huv
      obtain ⟨U, hU⟩ := hunit u hu
      refine ⟨(↑U⁻¹ : S) * algebraMap R S w, ?_⟩
      have h' : (U : S) * algebraMap R S v = algebraMap R S w * algebraMap R S z := by
        rw [hU, ← map_mul, ← map_mul, huv]
      calc algebraMap R S v = (↑U⁻¹ : S) * ((U : S) * algebraMap R S v) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = algebraMap R S z * ((↑U⁻¹ : S) * algebraMap R S w) := by rw [h']; ring
    rcases hor with ha | hd
    · exact Or.inl (step a y c x ha hay)
    · exact Or.inr (step d x b y hd (by rw [← hby]))
  -- transfer to arbitrary elements, which differ from images by units
  rw [ValuationRing.iff_dvd_total]
  constructor
  intro α β
  obtain ⟨⟨x, s⟩, hxs0⟩ := IsLocalization.mk'_surjective (S := S) P.primeCompl α
  obtain ⟨⟨y, t⟩, hyt0⟩ := IsLocalization.mk'_surjective (S := S) P.primeCompl β
  have hxs : IsLocalization.mk' S x s = α := hxs0
  have hyt : IsLocalization.mk' S y t = β := hyt0
  have hmk : ∀ (z : R) (w : P.primeCompl),
      IsLocalization.mk' S z w = IsLocalization.mk' S 1 w * algebraMap R S z := by
    intro z w; rw [IsLocalization.mk'_eq_mul_mk'_one]; ring
  have hone : ∀ w : P.primeCompl, IsUnit (IsLocalization.mk' S (1 : R) w) := fun w =>
    IsUnit.of_mul_eq_one (algebraMap R S w) (by rw [IsLocalization.mk'_spec]; exact map_one _)
  have hmul : ∀ (u v p q : S), IsUnit u → IsUnit v → p ∣ q → u * p ∣ v * q := by
    rintro u v p q ⟨U, rfl⟩ hv ⟨k, rfl⟩
    refine ⟨(↑U⁻¹ : S) * v * k, ?_⟩
    calc v * (p * k) = ((U : S) * (↑U⁻¹ : S)) * (v * (p * k)) := by
          rw [Units.mul_inv, one_mul]
      _ = (U : S) * p * ((↑U⁻¹ : S) * v * k) := by ring
  rw [← hxs, ← hyt, hmk x s, hmk y t]
  rcases key x y with hk | hk
  · exact Or.inl (hmul _ _ _ _ (hone s) (hone t) hk)
  · exact Or.inr (hmul _ _ _ _ (hone t) (hone s) hk)

/-! ### The converse: locally a valuation ring ⟹ finitely generated ideals are projective

This is the other half of the Prüfer-domain characterization (Gilmer, *Multiplicative Ideal
Theory*, Thm. 22.1): a domain all of whose localizations at maximal ideals are valuation rings
has every finitely generated ideal projective.

The Lean-obvious route (`Module.Flat` from the valuation-ring localizations, then
`Module.Flat.projective_of_finitePresentation`) is blocked: turning a finitely generated ideal of a
non-Noetherian domain into a finitely *presented* module would need coherence of `R`, and
coherence is not a local property, so the valuation-ring localizations do not supply it. Instead
    we run the classical invertible-ideal argument, which needs
no finiteness of presentation at all:

* view `I` inside `K = FractionRing R` as `I' = I.map (Algebra.linearMap R K)`;
* show `I' * (1 / I') = 1` in the multiplicative monoid `Submodule R K`, by proving that the
  ideal `(I' * (1 / I')) ∩ R` of `R` lies in no maximal ideal `𝔪`: localizing at `𝔪` makes one
  generator `k` of `I` divide all the others (`exists_dvd_forall_of_valuationRing`), and clearing
  the finitely many denominators produces `u ∉ 𝔪` with `u / k ∈ 1 / I'`, whence
  `u = k * (u / k) ∈ I' * (1 / I')`;
* conclude with `Submodule.projective_of_isUnit` (`Mathlib/RingTheory/PicardGroup.lean`), which
  is exactly "an invertible submodule of an algebra is projective".
-/

/-- In a valuation ring, one of finitely many elements divides all the others: divisibility is a
total preorder, so a nonempty finite family has a `∣`-least element. -/
theorem exists_dvd_forall_of_valuationRing {A : Type v} [CommRing A] [IsDomain A]
    [ValuationRing A]
    {ι : Type*} (s : Finset ι) (g : ι → A) :
    s.Nonempty → ∃ k ∈ s, ∀ i ∈ s, g k ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; simp at h
  | @insert a t ha ih =>
    intro _
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, by simp, by simp⟩
    obtain ⟨k, hk, hk'⟩ := ih ht
    rcases ValuationRing.dvd_total (g a) (g k) with hd | hd
    · refine ⟨a, Finset.mem_insert_self _ _, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact dvd_rfl
      · exact hd.trans (hk' i hi)
    · refine ⟨k, Finset.mem_insert_of_mem hk, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hd
      · exact hk' i hi

/-- **A domain that localizes to a valuation ring at every maximal ideal is a Prüfer domain**:
every finitely generated ideal is projective.

This is the converse of `valuationRing_localization_atPrime`, and the missing step in DART's
`LOG_000404` (almost Dedekind ⟹ Prüfer) and `LOG_000491` (arithmetical domain ⟹ Prüfer). The
hypothesis is deliberately `ValuationRing`, not `IsDiscreteValuationRing`, so that both callers
can use it. -/
theorem projective_of_fg_of_localization_valuationRing
    (hloc : ∀ (𝔪 : Ideal R) (_ : 𝔪.IsMaximal), ValuationRing (Localization.AtPrime 𝔪))
    (I : Ideal R) (hIfg : I.FG) : Module.Projective R I := by
  classical
  rcases eq_or_ne I ⊥ with rfl | hI0
  · infer_instance
  obtain ⟨s, hs⟩ := hIfg
  let K := FractionRing R
  let f : R →ₗ[R] K := Algebra.linearMap R K
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  set I' : Submodule R K := Submodule.map f I with hI'
  have hspan : I' = Submodule.span R (algebraMap R K '' (s : Set R)) := by
    rw [hI', ← hs, Ideal.span, Submodule.map_span]
    rfl
  have hmemI' : ∀ i ∈ s, algebraMap R K i ∈ I' := fun i hi => by
    rw [hspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hsne : s.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro hsempty
    subst s
    exact hI0 (by simpa using hs.symm)
  -- The heart of the proof: `1 ∈ I' * (1 / I')`, checked maximal ideal by maximal ideal.
  have hone : (1 : K) ∈ I' * (1 / I') := by
    have hT : Submodule.comap f (I' * (1 / I')) = ⊤ := by
      by_contra hT
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ hT
      have : 𝔪.IsPrime := hm.isPrime
      have : ValuationRing (Localization.AtPrime 𝔪) := hloc 𝔪 hm
      let S := Localization.AtPrime 𝔪
      have hSinj : Function.Injective (algebraMap R S) :=
        IsLocalization.injective S 𝔪.primeCompl_le_nonZeroDivisors
      obtain ⟨k, hk, hkdvd⟩ :=
        exists_dvd_forall_of_valuationRing (A := S) s (fun i => algebraMap R S i) hsne
      have hk0 : k ≠ 0 := by
        rintro rfl
        refine hI0 ?_
        rw [← hs, Ideal.span_eq_bot]
        intro i hi
        exact hSinj (by simpa using (zero_dvd_iff.mp (by simpa using hkdvd i hi)))
      -- localize each generator against `k`, recording the denominator
      have key : ∀ i : R, ∃ wv : 𝔪.primeCompl × R, i ∈ s → i * (wv.1 : R) = k * wv.2 := by
        intro i
        by_cases hi : i ∈ s
        · obtain ⟨c, hc⟩ := hkdvd i hi
          obtain ⟨⟨r, w⟩, hrw⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl c
          refine ⟨(w, r), fun _ => hSinj ?_⟩
          rw [map_mul, map_mul, hc, ← hrw, mul_assoc, IsLocalization.mk'_spec]
        · exact ⟨(1, 0), fun h => absurd h hi⟩
      choose wv hwv using key
      -- one denominator clearing them all at once
      set u : R := ∏ i ∈ s, ((wv i).1 : R) with hu
      have hu𝔪 : u ∈ 𝔪.primeCompl := Submonoid.prod_mem _ fun i _ => (wv i).1.property
      have hdvd : ∀ i ∈ s, ∃ v : R, i * u = k * v := by
        intro i hi
        refine ⟨(wv i).2 * ∏ j ∈ s.erase i, ((wv j).1 : R), ?_⟩
        have h1 : u = ((wv i).1 : R) * ∏ j ∈ s.erase i, ((wv j).1 : R) := by
          rw [hu]; exact (Finset.mul_prod_erase s _ hi).symm
        rw [h1, ← mul_assoc, hwv i hi, mul_assoc]
      have hkK : algebraMap R K k ≠ 0 := fun h => hk0 (hinj (by simpa using h))
      set x : K := algebraMap R K u * (algebraMap R K k)⁻¹ with hx
      have hxdiv : x ∈ (1 : Submodule R K) / I' := by
        rw [Submodule.mem_div_iff_forall_mul_mem]
        have hle' : I' ≤ Submodule.comap (LinearMap.mulLeft R x) (1 : Submodule R K) := by
          rw [hspan, Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          obtain ⟨v, hv⟩ := hdvd i hi
          have hxi : x * algebraMap R K i = algebraMap R K v := by
            rw [hx, mul_comm (algebraMap R K u), mul_assoc, inv_mul_eq_div, eq_comm,
              eq_div_iff hkK, ← map_mul, ← map_mul, mul_comm v k, ← hv, mul_comm]
          simp [hxi, Submodule.algebraMap_mem (A := K) v]
        intro y hy
        exact hle' hy
      have hfu : algebraMap R K u ∈ I' * (1 / I') := by
        have h2 : algebraMap R K k * x ∈ I' * (1 / I') :=
          Submodule.mul_mem_mul (hmemI' k hk) hxdiv
        rwa [show algebraMap R K k * x = algebraMap R K u by
          rw [hx, ← mul_assoc, mul_comm (algebraMap R K k), mul_assoc,
            mul_inv_cancel₀ hkK, mul_one]] at h2
      exact hu𝔪 (hle (show u ∈ Submodule.comap f (I' * (1 / I')) by simpa [f] using hfu))
    have h1 : (1 : R) ∈ Submodule.comap f (I' * (1 / I')) := hT ▸ Submodule.mem_top
    simpa [f] using h1
  have hunit : IsUnit I' := by
    rw [isUnit_iff_exists_inv]
    exact ⟨1 / I', le_antisymm Submodule.mul_one_div_le_one (Submodule.one_le.mpr hone)⟩
  have : Module.Projective R I' := Submodule.projective_of_isUnit hunit
  exact Module.Projective.of_equiv' (Submodule.equivMapOfInjective f hinj I).symm

/-! ### Nonzero functionals on faithful modules

Not a Prüfer statement: this only needs `R` to be a commutative domain.  It is the last input
`T343` needs, and it is what the trace-ideal arguments of `T344`/`T517` bottom out in as well.
`Mathlib/LinearAlgebra/FreeModule/PID` gets a f.g. torsion-free
module into a free one only over a **PID**, and that restriction is exactly what has to be avoided
here.  The proof below sidesteps embedding-in-a-free-module entirely: it produces a single
functional by localizing at `R⁰`, taking a functional over the fraction field, and clearing
denominators on a finite generating set.
-/

/-- **A finitely generated faithful module over a domain has an element with zero annihilator.**

If every element of `M` were killed by some nonzero scalar, the product of the killers of a finite
generating set would be a nonzero scalar killing all of `M`, contradicting faithfulness. -/
theorem exists_ann_eq_zero {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [FaithfulSMul R M] : ∃ m₀ : M, ∀ r : R, r • m₀ = 0 → r = 0 := by
  classical
  by_contra h
  push Not at h
  choose r hr hr0 using h
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  set c : R := ∏ x ∈ s, r x with hc
  have hcne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hr0 x
  -- `c` annihilates every generator, hence all of `M`
  have hker : (⊤ : Submodule R M) ≤ LinearMap.ker (LinearMap.lsmul R M c) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.lsmul_apply]
    have hx' : c = (∏ y ∈ s.erase x, r y) * r x := (Finset.prod_erase_mul s r hx).symm
    rw [hx', mul_smul, hr x, smul_zero]
  refine hcne (eq_of_smul_eq_smul (α := M) fun m => ?_)
  have := hker (Submodule.mem_top (x := m))
  simpa using this

/-- **A finitely generated faithful module over a commutative domain admits a nonzero functional
to `R`.**

Proof: faithfulness plus finite generation gives an `m₀` with zero annihilator
(`exists_ann_eq_zero`), so `m₀` survives in the localization `V = M[R⁰⁻¹]`, a vector space over
`K = FractionRing R`.  Over a field every module is projective, so
`Module.Projective.exists_dual_eq_one` supplies `f : V →ₗ[K] K` with `f m₀ = 1`; restricting
scalars gives `ψ : M →ₗ[R] K` with `ψ m₀ = 1`.  Since `M` is finitely generated,
`IsLocalization.exist_integer_multiples` produces one `b ∈ R⁰` clearing the denominators of the
images of a generating set at once, so `b • ψ` lands in the image of `R` in `K` on all of `M`; that
image is `R`-linearly isomorphic to `R` because `R → K` is injective. -/
theorem exists_dual_ne_zero_of_finite_faithful (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [FaithfulSMul R M] :
    ∃ (φ : M →ₗ[R] R) (m₀ : M), φ m₀ ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_ann_eq_zero (R := R) (M := M)
  set K := FractionRing R with hK
  set ι : M →ₗ[R] LocalizedModule R⁰ M := LocalizedModule.mkLinearMap R⁰ M with hιdef
  -- `m₀` has zero annihilator, so it is nonzero in the localized module
  have hne : ι m₀ ≠ 0 := by
    intro hcon
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff R⁰ ι).mp hcon
    exact nonZeroDivisors.coe_ne_zero t (hm₀ t ht)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (V := LocalizedModule R⁰ M) K hne
  set ψ : M →ₗ[R] K := (f.restrictScalars R).comp ι with hψ
  have hψm : ψ m₀ = 1 := hf
  -- clear all denominators at once on a finite generating set
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples R⁰ (S := K) s (fun m => ψ m)
  set N : Submodule R K := LinearMap.range (Algebra.linearMap R K) with hN
  set χ : M →ₗ[R] K := (b : R) • ψ with hχ
  have hmem : ∀ m : M, χ m ∈ N := by
    have hle : (⊤ : Submodule R M) ≤ Submodule.comap χ N := by
      rw [← hs, Submodule.span_le]
      intro x hx
      obtain ⟨y, hy⟩ := hb x hx
      exact ⟨y, hy⟩
    intro m
    exact hle (Submodule.mem_top (x := m))
  have hinj : Function.Injective (Algebra.linearMap R K) := IsFractionRing.injective R K
  refine ⟨(LinearEquiv.ofInjective (Algebra.linearMap R K) hinj).symm.toLinearMap.comp
    (χ.codRestrict N hmem), m₀, ?_⟩
  intro hcon
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcon
  have h1 : (χ.codRestrict N hmem) m₀ = 0 := by
    have := congrArg (LinearEquiv.ofInjective (Algebra.linearMap R K) hinj) hcon
    simpa using this
  have h2 : χ m₀ = 0 := congrArg Subtype.val h1
  rw [hχ] at h2
  simp only [LinearMap.smul_apply, hψm] at h2
  -- `h2 : (b : R) • (1 : K) = 0` with `b` a nonzerodivisor: contradiction
  simp [Algebra.smul_def] at h2

end Domain

end DartLean
