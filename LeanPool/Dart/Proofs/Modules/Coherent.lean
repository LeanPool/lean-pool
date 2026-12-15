/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.BassTheoremP
public import Mathlib.RingTheory.Noetherian.OfPrime
public import TauCeti.RingTheory.Coherent.Basic

/-! # Coherent rings

TauCeti's `TauCeti.IsCoherentRing` supplies the general API.
This file supplies the noncommutative consequences that are needed to use DART's `PROP_000087`
("every finitely generated ideal is finitely presented") as a *hypothesis*:

* `IsLeftCoherentRing`, definitionally `P87.left`, and `isLeftCoherentRing_iff` bridging it to
  `TauCeti.IsCoherentRing`;
* `fg_leftAnnihilator_singleton_of_coherent`: over a coherent ring the annihilator of a single
  element is finitely generated (the standard first consequence of coherence: `bR ≅ R ⧸ ann(b)`
  is finitely presented, so its relation module `ann(b)` is finitely generated);
* the minimal condition attached to Bass's DCC on principal right ideals
  (`exists_minimal_of_isDCCPrincipalRight`);
* **the main theorem** `isArtinianRing_of_coherent_of_perfect`: a *commutative* coherent perfect
  ring is Artinian (through the weaker `isArtinianRing_of_fg_annihilator_of_perfect`, which only
  needs annihilators of single elements to be finitely generated).  This is the converse half of
    DART's `LOG_000335`, and is the step for which
  coherence is genuinely needed: `k[x₀, x₁, …] ⧸ (x₀, x₁, …)²` is commutative and perfect
  (`J² = 0`, `R ⧸ J = k`) but not Artinian, and it fails to be coherent precisely because
  `ann(x₀) = J` is not finitely generated.
-/

@[expose] public section

namespace DartLean

universe u



section Def

variable (R : Type u) [Ring R]

/-- A ring is **left coherent** if every finitely generated left ideal is finitely presented.
This is definitionally `P87.left R`. -/
def IsLeftCoherentRing : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

/-- Bridge to TauCeti's `TauCeti.IsCoherentRing`. -/
theorem isLeftCoherentRing_iff : IsLeftCoherentRing R ↔ TauCeti.IsCoherentRing R :=
  ⟨fun h => ⟨fun _ hI => h _ hI⟩, fun h _ hI => h.finitePresentation_of_fg hI⟩

end Def

section Annihilator

variable {R : Type u} [CommRing R]

/-- **Over a coherent ring, the annihilator of an element is finitely generated.**

The principal ideal `bR` is finitely generated, hence finitely presented by coherence; the
surjection `R ↠ bR`, `r ↦ r * b`, then has finitely generated kernel
(`Module.FinitePresentation.fg_ker`), and that kernel is exactly `ann(b)`. -/
theorem fg_leftAnnihilator_singleton_of_coherent (h : IsLeftCoherentRing R) (b : R) :
    (leftAnnihilator ({b} : Set R)).FG := by
  have hI : (Ideal.span ({b} : Set R)).FG := ⟨{b}, by simp⟩
  have hfp : Module.FinitePresentation R (Ideal.span ({b} : Set R)) := h _ hI
  set f : R →ₗ[R] (Ideal.span ({b} : Set R)) :=
    LinearMap.codRestrict (Ideal.span ({b} : Set R)) (LinearMap.toSpanSingleton R R b)
      (fun r => by
        simpa [LinearMap.toSpanSingleton_apply, smul_eq_mul] using
          Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩) with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨a, by ext; simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
  have hker : (LinearMap.ker f).FG := Module.FinitePresentation.fg_ker f hsurj
  have : LinearMap.ker f = leftAnnihilator ({b} : Set R) := by
    ext r
    simp [hf, LinearMap.ker_codRestrict, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      smul_eq_mul]
  rwa [this] at hker

end Annihilator

section DCC

variable {R : Type u} [Ring R]

/-- The **minimal condition** attached to the descending chain condition on principal right
ideals: every nonempty set `S` of ring elements contains an element `b` whose principal right
ideal is minimal among `{cR : c ∈ S}` — i.e. any `c ∈ S` with `cR ⊆ bR` has `bR ⊆ cR`.

Proof: otherwise dependent choice produces a strictly descending chain of principal right
ideals, contradicting `IsDCCPrincipalRight`. -/
theorem exists_minimal_of_isDCCPrincipalRight (h : IsDCCPrincipalRight R) {S : Set R}
    (hS : S.Nonempty) :
    ∃ b ∈ S, ∀ c ∈ S, (∃ t : R, c = b * t) → ∃ t : R, b = c * t := by
  by_contra hcon
  push Not at hcon
  have key : ∀ b : S, ∃ c : S, (∃ t : R, (c : R) = (b : R) * t) ∧ ¬ ∃ t : R, (b : R) = (c : R) * t
    := by
    rintro ⟨b, hb⟩
    obtain ⟨c, hcS, hc1, hc2⟩ := hcon b hb
    exact ⟨⟨c, hcS⟩, hc1, not_exists.mpr hc2⟩
  choose g hg1 hg2 using key
  obtain ⟨a, ha⟩ := hS
  set seq : ℕ → S := fun n => g^[n] ⟨a, ha⟩ with hseq
  have hstep : ∀ n, ((seq (n + 1) : S) : R) = ((seq n : S) : R) * (hg1 (seq n)).choose := by
    intro n
    have : seq (n + 1) = g (seq n) := by
      simp [hseq, Function.iterate_succ_apply']
    rw [this]
    exact (hg1 (seq n)).choose_spec
  obtain ⟨n, hn⟩ := h (fun k => ((seq k : S) : R)) fun n => ⟨_, hstep n⟩
  obtain ⟨r, hr⟩ := hn (n + 1) (Nat.le_succ n)
  refine hg2 (seq n) ⟨r, ?_⟩
  have : seq (n + 1) = g (seq n) := by simp [hseq, Function.iterate_succ_apply']
  rw [← this]
  exact hr

end DCC

section Main

variable {R : Type u} [CommRing R]

/-- **Every maximal ideal of a commutative perfect ring with finitely generated element
annihilators is finitely generated.**

Fix a maximal ideal `m`.  Bass's DCC on principal ideals (`IsLeftPerfectRing.isDCCPrincipalRight`)
supplies:

* a `c ∉ m` with `cR` minimal among principal ideals not contained in `m` — in the product
  decomposition of a commutative perfect ring, `cR` is the direct factor "at `m`";
* inside `cR`, a nonzero `b` with `bR` minimal among the nonzero principal subideals of `cR`, i.e.
  a simple submodule of that factor.

Then `m • b = 0`: if `x ∈ m` had `x * b ≠ 0`, minimality of `b` gives `b = x * b * t`, so
`y := 1 - x * t` satisfies `b * y = 0` and `y ∉ m`; as `m` is prime, `c * y ∉ m`, so minimality of
`c` gives `c = c * y * u`, whence `b = b * y * u = 0`, a contradiction.

So `m ≤ ann(b) ≠ ⊤`, hence `m = ann(b)`, which is finitely generated by hypothesis (over a
coherent ring, by `fg_leftAnnihilator_singleton_of_coherent`). -/
theorem fg_of_isMaximal_of_fg_annihilator (hfga : ∀ b : R, (leftAnnihilator ({b} : Set R)).FG)
    (hperf : IsLeftPerfectRing R) {m : Ideal R} (hm : m.IsMaximal) : m.FG := by
  have hdcc := hperf.isDCCPrincipalRight
  have : m.IsPrime := hm.isPrime
  -- Step 1: a minimal principal ideal not contained in `m`.
  obtain ⟨c, hcm, hcmin⟩ := exists_minimal_of_isDCCPrincipalRight hdcc
    (S := {x : R | x ∉ m}) ⟨1, fun h1 => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)⟩
  simp only [Set.mem_ofPred_eq] at hcm
  have hc0 : c ≠ 0 := fun h => hcm (h ▸ m.zero_mem)
  -- Step 2: a minimal nonzero principal ideal inside `cR`.
  obtain ⟨b, ⟨hb0, s₀, hbs⟩, hbmin⟩ := exists_minimal_of_isDCCPrincipalRight hdcc
    (S := {x : R | x ≠ 0 ∧ ∃ s : R, x = c * s}) ⟨c, hc0, 1, (mul_one c).symm⟩
  -- Step 3: `m` annihilates `b`.
  have hkill : ∀ x ∈ m, x * b = 0 := by
    intro x hx
    by_contra hxb
    obtain ⟨t, ht⟩ := hbmin (x * b) ⟨hxb, s₀ * x, by rw [hbs]; ring⟩ ⟨x, by ring⟩
    have hby : b * (1 - x * t) = 0 := by linear_combination ht
    have hy : (1 - x * t) ∉ m := by
      intro hmem
      refine hm.ne_top (m.eq_top_of_isUnit_mem ?_ isUnit_one)
      have : (1 : R) = (1 - x * t) + x * t := by ring
      rw [this]
      exact m.add_mem hmem (m.mul_mem_right t hx)
    have hcy : c * (1 - x * t) ∉ m := fun hmem =>
      (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance |>.mp hmem).elim hcm hy
    obtain ⟨u, hu⟩ := hcmin (c * (1 - x * t)) hcy ⟨1 - x * t, rfl⟩
    apply hb0
    calc b = c * s₀ := hbs
      _ = (c * (1 - x * t) * u) * s₀ := by rw [← hu]
      _ = (b * (1 - x * t)) * u := by rw [hbs]; ring
      _ = 0 := by rw [hby, zero_mul]
  -- Step 4: `m = ann(b)`, and `ann(b)` is finitely generated by coherence.
  have hle : m ≤ leftAnnihilator ({b} : Set R) := fun x hx => by
    simpa using hkill x hx
  have hne : leftAnnihilator ({b} : Set R) ≠ ⊤ := by
    intro htop
    refine hb0 ?_
    have : (1 : R) ∈ leftAnnihilator ({b} : Set R) := htop ▸ Submodule.mem_top
    simpa using this
  rw [hm.eq_of_le hne hle]
  exact hfga b

/-- A commutative ring whose Jacobson radical is nil and whose semisimple quotient is Artinian has
Krull dimension `0`: every prime contains `J(R)` (nil elements lie in every prime) and becomes a
prime, hence maximal, ideal of the Artinian ring `R ⧸ J(R)`. -/
theorem krullDimLE_zero_of_isArtinianRing_quotient (hart : IsArtinianRing (R ⧸ Ring.jacobson R))
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a) : Ring.KrullDimLE 0 R := by
  refine Ring.KrullDimLE.mk₀ fun P hP => ?_
  have := hP
  have hJP : Ring.jacobson R ≤ P := fun a ha =>
    nilradical_le_prime P (mem_nilradical.mpr (hnil a ha))
  have : (P.map (Ideal.Quotient.mk (Ring.jacobson R))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hQ : (P.map (Ideal.Quotient.mk (Ring.jacobson R))).IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal _).mp inferInstance
  have hcomap : (P.map (Ideal.Quotient.mk (Ring.jacobson R))).comap
      (Ideal.Quotient.mk (Ring.jacobson R)) = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (Ideal.Quotient.mk (Ring.jacobson R)) ⊥ = Ring.jacobson R from Ideal.mk_ker]
    exact sup_eq_left.mpr hJP
  rw [← hcomap]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- **A commutative perfect ring all of whose element annihilators are finitely generated is
Artinian.**  This is the working form of the converse half of DART's `LOG_000335`, and it is
strictly weaker than assuming coherence (Chase: a commutative ring is coherent iff every `ann(b)`
is finitely generated *and* the intersection of two finitely generated ideals is finitely
generated — only the first half is used here).

`J(R)` is T-nilpotent, hence nil, so every prime of `R` is a prime of the Artinian ring
`R ⧸ J(R)`, hence maximal: `R` has Krull dimension `0`.  Every maximal ideal is finitely generated
by `fg_of_isMaximal_of_fg_annihilator`, so every prime is, and Cohen's theorem
(`IsNoetherianRing.of_prime`) makes `R` Noetherian.  Noetherian of dimension `0` is Artinian. -/
theorem isArtinianRing_of_fg_annihilator_of_perfect
    (hfga : ∀ b : R, (leftAnnihilator ({b} : Set R)).FG)
    (hart : IsArtinianRing (R ⧸ Ring.jacobson R)) (hT : IsLeftTNilpotent (Ring.jacobson R)) :
    IsArtinianRing R := by
  have hperf : IsLeftPerfectRing R := isLeftPerfectRing_iff_isArtinianRing.mpr ⟨hart, hT⟩
  have : Ring.KrullDimLE 0 R :=
    krullDimLE_zero_of_isArtinianRing_quotient hart fun _ ha => hT.isNilpotent ha
  have : IsNoetherianRing R := IsNoetherianRing.of_prime fun P hP =>
    fg_of_isMaximal_of_fg_annihilator hfga hperf (hP.isMaximal' (R := R))
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- **A commutative coherent perfect ring is Artinian** — the converse half of DART's
`LOG_000335`.

Coherence enters only through `fg_leftAnnihilator_singleton_of_coherent`, so the strictly weaker
`isArtinianRing_of_fg_annihilator_of_perfect` (only annihilators of *single elements* are asked to
be finitely generated) is what actually does the work; see the note there. -/
theorem isArtinianRing_of_coherent_of_perfect (hcoh : IsLeftCoherentRing R)
    (hart : IsArtinianRing (R ⧸ Ring.jacobson R)) (hT : IsLeftTNilpotent (Ring.jacobson R)) :
    IsArtinianRing R :=
  isArtinianRing_of_fg_annihilator_of_perfect
    (fun b => fg_leftAnnihilator_singleton_of_coherent hcoh b) hart hT

end Main

end DartLean
