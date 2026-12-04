/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.CSContinuous.CSHalving
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

/-! # Abelian idempotents and the type-II halving of a regular left CS ring

Structure theory of von Neumann regular left self-injective (more generally: regular, left CS)
rings in the sense of Kaplansky's type decomposition (K. R. Goodearl and A. K. Boyle, *Dimension
theory for nonsingular injective modules*, Mem. AMS 177 (1976); K. R. Goodearl, *Von Neumann
Regular Rings*, Ch. 10), in the elementwise form needed by Faith–Page, *FPF Ring Theory*,
LMS LN 88 (1984), 3.11A–F.

* `IsAbelianIdem e` — `e` is an **abelian idempotent**: every idempotent of the corner `eRe` is
  central in `eRe`.  (`IsAbelianAt` of `CentralCover.lean` is the different notion "every
  idempotent of `R` under `e` is central in `R`", which only makes sense for central `e`.)
* `exists_mul_eq_of_orthogonal'` — over a left self-injective ring a single element realises
  prescribed values on an *arbitrary* (not just `ℕ`-indexed) orthogonal family of idempotents.
* `exists_halving` — **Goodearl `VNRR` 13.15 for a non-central idempotent** `u` lying under a
  central idempotent `d` with no nonzero abelian idempotent below it ("type II part"):
  `u = e₁ + e₂ + e₃` with `R e₁ ≅ R e₂`, `R e₃ ≲ R e₁`; packaged as an injection
  `R e₁ ⊕ R e₁ ↪ R u` plus `u ∈ R e₁ R`.
* `exists_copies` — iterating the halving: `2ᵏ` independent copies of a nonzero `R f` inside
  `R d`, with `f` faithful in `R d`.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- `e` is an **abelian idempotent**: every idempotent `f` of the corner `eRe` commutes with every
element `e s e` of the corner. -/
def IsAbelianIdem (e : R) : Prop :=
  ∀ f : R, IsIdempotentElem f → e * f = f → f * e = f → ∀ s : R, f * (e * s * e) = e * s * e * f

/-! ### Goodearl 13.15 for a non-central idempotent of a type II part -/

/-- Inside a nonzero left ideal `M ≤ R u` of a regular ring with no nonzero abelian idempotent
under `d ≥ u`, there is a nonzero square-zero `p ∈ M` with a quasi-inverse `p'` and `p p' u = p p'`
(indeed `p ∈ ε R ε` for an idempotent `ε ∈ M ∩ u R u`). -/
theorem exists_sqZero_mem_of_no_abelian (hreg : IsVonNeumannRegular R) {d u : R}
    (hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0)
    (hu : IsIdempotentElem u) (hud : u * d = u) {M : Ideal R} (hM : M ≤ Ideal.span {u})
    (hM0 : M ≠ ⊥) :
    ∃ p p' : R, p ∈ M ∧ p ≠ 0 ∧ p * p = 0 ∧ p * p' * p = p ∧ p * p' * u = p * p' := by
  classical
  obtain ⟨x, hxM, hx0⟩ := (Submodule.ne_bot_iff M).mp hM0
  obtain ⟨ε₀, hε₀, hxε₀, hε₀mem, -⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
  have hε₀M : ε₀ ∈ M := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxM)) hε₀mem
  have hε₀u : ε₀ * u = ε₀ := (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (hM hε₀M)
  set ε : R := u * ε₀ with hεdef
  have hεM : ε ∈ M := M.smul_mem u hε₀M
  have hεu : ε * u = ε := by rw [hεdef, mul_assoc, hε₀u]
  have huε : u * ε = ε := by rw [hεdef, ← mul_assoc, hu.eq]
  have hε : IsIdempotentElem ε := by
    change ε * ε = ε
    rw [hεdef, show u * ε₀ * (u * ε₀) = u * (ε₀ * u) * ε₀ by noncomm_ring, hε₀u, mul_assoc,
      hε₀.eq]
  have hε0 : ε ≠ 0 := by
    intro h
    have : ε₀ = ε₀ * ε := by
      rw [hεdef, ← mul_assoc, hε₀u, hε₀.eq]
    exact hx0 (by rw [← hxε₀, this, h, mul_zero, mul_zero])
  have hεd : ε * d = ε := by rw [← hεu, mul_assoc, hud]
  have hnab : ¬ IsAbelianIdem ε := fun h => hε0 (hno ε hε hεd h)
  unfold IsAbelianIdem at hnab
  push Not at hnab
  obtain ⟨g, hg, hεg, hgε, s, hgs⟩ := hnab
  set t : R := ε * s * ε with htdef
  have hεt : ε * t = t := by
    rw [htdef, show ε * (ε * s * ε) = ε * ε * s * ε by noncomm_ring, hε.eq]
  have htε : t * ε = t := by rw [htdef, mul_assoc, hε.eq]
  have hgM : g ∈ M := by rw [← hgε]; exact M.smul_mem g hεM
  have hgεg : g * (ε - g) = 0 := by rw [mul_sub, hgε, hg.eq, sub_self]
  have hεgg : (ε - g) * g = 0 := by rw [sub_mul, hεg, hg.eq, sub_self]
  -- one of the two off-diagonal Peirce pieces of `t` is nonzero
  obtain ⟨p, hpM, hp0, hp2, hεp, hpε⟩ : ∃ p : R, p ∈ M ∧ p ≠ 0 ∧ p * p = 0 ∧ ε * p = p ∧
      p * ε = p := by
    by_cases hA : (ε - g) * t * g = 0
    · refine ⟨g * t * (ε - g), ?_, ?_, ?_, ?_, ?_⟩
      · exact M.smul_mem (g * t) (M.sub_mem hεM hgM)
      · intro hB
        apply hgs
        have h1 : t * g = ε * t * g := by rw [hεt]
        have h2 : g * t = g * t * ε := by rw [mul_assoc, htε]
        calc g * t = g * t * ε := h2
          _ = g * t * (ε - g) + g * t * g := by noncomm_ring
          _ = (ε - g) * t * g + g * t * g := by rw [hB, hA]
          _ = ε * t * g := by noncomm_ring
          _ = t * g := h1.symm
      · rw [show g * t * (ε - g) * (g * t * (ε - g)) = g * t * ((ε - g) * g) * t * (ε - g) by
          noncomm_ring, hεgg, mul_zero, zero_mul, zero_mul]
      · rw [← mul_assoc, ← mul_assoc, hεg]
      · rw [mul_assoc, sub_mul, hε.eq, hgε]
    · refine ⟨(ε - g) * t * g, ?_, hA, ?_, ?_, ?_⟩
      · exact M.smul_mem _ hgM
      · rw [show (ε - g) * t * g * ((ε - g) * t * g) = (ε - g) * t * (g * (ε - g)) * t * g by
          noncomm_ring, hgεg, mul_zero, zero_mul, zero_mul]
      · rw [← mul_assoc, ← mul_assoc, mul_sub, hε.eq, hεg]
      · rw [mul_assoc, hgε]
  obtain ⟨q, hq⟩ := hreg p
  refine ⟨p, ε * q * ε, hpM, hp0, hp2, ?_, ?_⟩
  · calc p * (ε * q * ε) * p = (p * ε) * q * (ε * p) := by noncomm_ring
      _ = p := by rw [hpε, hεp, ← hq]
  · rw [mul_assoc, mul_assoc, hεu]

/-- **Goodearl `VNRR` 13.15 under a non-central idempotent ("halving" in the type II part).**

Let `R` be regular, left CS and left nonsingular, and let `d` be a central idempotent with no
nonzero abelian idempotent under it.  Then every idempotent `u ≤ d` splits as
`u = e₁ + e₂ + e₃` (orthogonal, all under `u`) with `R e₁ ≅ R e₂` (via `a b = e₁`, `b a = e₂`)
and `R e₃ ≲ R e₁`; consequently `u ∈ R e₁ R`: every `r` with `r R e₁ = 0` kills `u`.

This is `CSHalving.lean`'s `exists_sqZero_sum_of_no_abelian_central_summand` decomposition with
`w` no longer central: the first exhaustion and the closures are unchanged (after moving the
closure idempotents under `u` on the left), and the second exhaustion uses
`exists_sqZero_mem_of_no_abelian` in place of the central square-zero lemma. -/
theorem exists_halving (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {d : R}
    (hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0)
    {u : R} (hu : IsIdempotentElem u) (hud : u * d = u) :
    ∃ e₁ e₂ a b : R, IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧
      u * e₁ = e₁ ∧ e₁ * u = e₁ ∧ u * e₂ = e₂ ∧ e₂ * u = e₂ ∧
      e₁ * a = a ∧ a * e₂ = a ∧ e₂ * b = b ∧ b * e₁ = b ∧ a * b = e₁ ∧ b * a = e₂ ∧
      ∀ r : R, (∀ s : R, r * s * e₁ = 0) → r * u = 0 := by
  classical
  -- **First exhaustion** and closures, moved under `u` on the left.
  obtain ⟨G, hGmax⟩ := exists_maximal_good (Ideal.span {u} : Ideal R) (Ideal.span {u})
  obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hc21, hc₁u, hc₂u, hessc1, hessc2⟩ :=
    exists_closure_pair hreg hcs hns hu hu hGmax.1
  have hmove : ∀ {c : R}, IsIdempotentElem c → c * u = c →
      IsIdempotentElem (u * c) ∧ (Ideal.span {u * c} : Ideal R) = Ideal.span {c} ∧
        u * (u * c) = u * c ∧ u * c * u = u * c := by
    intro c hc hcu
    refine ⟨?_, ?_, by rw [← mul_assoc, hu.eq], by rw [mul_assoc, hcu]⟩
    · change u * c * (u * c) = u * c
      rw [show u * c * (u * c) = u * (c * u) * c by noncomm_ring, hcu, mul_assoc, hc.eq]
    · refine le_antisymm (span_singleton_le_of_mul_eq hc (by rw [mul_assoc, hc.eq])) ?_
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← mul_assoc, hcu, hc.eq]⟩
  obtain ⟨he₁, hsp1, hue₁, he₁u⟩ := hmove hc₁ hc₁u
  obtain ⟨he₂, hsp2, hue₂, he₂u⟩ := hmove hc₂ hc₂u
  have h12 : u * c₁ * (u * c₂) = 0 := by
    rw [show u * c₁ * (u * c₂) = u * (c₁ * u * c₂) by noncomm_ring, hc₁u, hc12, mul_zero]
  have h21 : u * c₂ * (u * c₁) = 0 := by
    rw [show u * c₂ * (u * c₁) = u * (c₂ * u * c₁) by noncomm_ring, hc₂u, hc21, mul_zero]
  rw [← hsp1] at hessc1
  rw [← hsp2] at hessc2
  generalize u * c₁ = e₁ at he₁ hue₁ he₁u h12 h21 hessc1
  generalize u * c₂ = e₂ at he₂ hue₂ he₂u h12 h21 hessc2
  have hess1 : IsEssentialIn (proj1 G) (Ideal.span {e₁}) := hessc1
  have hess2 : IsEssentialIn (proj2 G) (Ideal.span {e₂}) := hessc2
  obtain ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hGmax.1 he₁ he₂ h12 h21 hess1 hess2
  -- the complementary summand
  set e₃ : R := u - e₁ - e₂ with he₃def
  have he₃ : IsIdempotentElem e₃ := by
    change e₃ * e₃ = e₃
    rw [he₃def, show (u - e₁ - e₂) * (u - e₁ - e₂)
        = u * u - u * e₁ - u * e₂ - e₁ * u + e₁ * e₁ + e₁ * e₂ - e₂ * u + e₂ * e₁ + e₂ * e₂ by
      noncomm_ring, hu.eq, hue₁, hue₂, he₁u, he₂u, he₁.eq, he₂.eq, h12, h21]
    abel
  have h31 : e₃ * e₁ = 0 := by
    rw [he₃def, show (u - e₁ - e₂) * e₁ = u * e₁ - e₁ * e₁ - e₂ * e₁ by noncomm_ring,
      hue₁, he₁.eq, h21]
    abel
  have h32 : e₃ * e₂ = 0 := by
    rw [he₃def, show (u - e₁ - e₂) * e₂ = u * e₂ - e₁ * e₂ - e₂ * e₂ by noncomm_ring,
      hue₂, he₂.eq, h12]
    abel
  have h13 : e₁ * e₃ = 0 := by
    rw [he₃def, show e₁ * (u - e₁ - e₂) = e₁ * u - e₁ * e₁ - e₁ * e₂ by noncomm_ring,
      he₁u, he₁.eq, h12]
    abel
  have h23 : e₂ * e₃ = 0 := by
    rw [he₃def, show e₂ * (u - e₁ - e₂) = e₂ * u - e₂ * e₁ - e₂ * e₂ by noncomm_ring,
      he₂u, he₂.eq, h21]
    abel
  have h3u : e₃ * u = e₃ := by
    rw [he₃def, show (u - e₁ - e₂) * u = u * u - e₁ * u - e₂ * u by noncomm_ring,
      hu.eq, he₁u, he₂u]
  have hsplit : ∀ z : R, z * u = z → z * e₁ + z * e₂ + z * e₃ = z := by
    intro z hz
    rw [he₃def, show z * e₁ + z * e₂ + z * (u - e₁ - e₂) = z * u by noncomm_ring, hz]
  have hnogood : ∀ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₃}) H → H = ⊥ :=
    no_good_inside hGmax hess1.le hess2.le he₁ he₂ he₃ hu h31 h32 h13 h23 h21 h3u
  have h3d : e₃ * d = e₃ := by rw [← h3u, mul_assoc, hud]
  have hsq : ∀ M : Ideal R, M ≤ Ideal.span {e₃} → M ≠ ⊥ →
      ∃ p p' : R, p ∈ M ∧ p ≠ 0 ∧ p * p = 0 ∧ p * p' * p = p ∧ p * p' * u = p * p' := by
    intro M hM hM0
    obtain ⟨p, p', hpM, hp0, hp2, hppp, hpu⟩ :=
      exists_sqZero_mem_of_no_abelian hreg hno he₃ h3d hM hM0
    refine ⟨p, p', hpM, hp0, hp2, hppp, ?_⟩
    calc p * p' * u = p * p' * e₃ * u := by rw [hpu]
      _ = p * p' := by rw [mul_assoc (p * p'), h3u, hpu]
  -- **Second exhaustion**: `R e₃ ≲ R e₁`.
  have hstep : ∀ M : Ideal R, M ≤ Ideal.span {e₃} → M ≠ ⊥ →
      ∃ H' : Submodule R (R × R),
        Good (Ideal.span {e₃}) (Ideal.span {e₁}) H' ∧ H' ≠ ⊥ ∧ proj1 H' ≤ M :=
    fun M hM hM0 => exists_good_into_of_ne_bot' hreg he₁ he₂ he₃ h13 hsplit hbe hba
      hnogood hsq hM hM0
  obtain ⟨H, hHmax⟩ := exists_maximal_good (Ideal.span {e₃} : Ideal R) (Ideal.span {e₁})
  have hessH : IsEssentialIn (proj1 H) (Ideal.span {e₃}) :=
    isEssentialIn_proj1_of_maximal hHmax he₁ he₃ h13 hstep hnogood
  obtain ⟨f₁, f₂, -, hf₂, -, -, -, hf₂e₁, -, hessf2⟩ :=
    exists_closure_pair hreg hcs hns he₃ he₁ hHmax.1
  have hf₂e₃ : f₂ * e₃ = 0 := by rw [← hf₂e₁, mul_assoc, h13, mul_zero]
  set f : R := (1 - e₃) * f₂ with hfdef
  have hff₂ : f * f₂ = f := by
    rw [hfdef, show (1 - e₃) * f₂ * f₂ = (1 - e₃) * (f₂ * f₂) by noncomm_ring, hf₂.eq]
  have hf₂f : f₂ * f = f₂ := by
    rw [hfdef, show f₂ * ((1 - e₃) * f₂) = f₂ * f₂ - f₂ * e₃ * f₂ by noncomm_ring, hf₂e₃,
      hf₂.eq, zero_mul, sub_zero]
  have hf : IsIdempotentElem f := by
    change f * f = f
    nth_rewrite 1 [hfdef]
    rw [show (1 - e₃) * f₂ * f = (1 - e₃) * (f₂ * f) by noncomm_ring, hf₂f, ← hfdef]
  have hspanf : (Ideal.span {f} : Ideal R) = Ideal.span {f₂} :=
    le_antisymm (span_singleton_le_of_mul_eq hf₂ hff₂) (span_singleton_le_of_mul_eq hf hf₂f)
  have h3f : e₃ * f = 0 := by
    rw [hfdef, show e₃ * ((1 - e₃) * f₂) = (e₃ - e₃ * e₃) * f₂ by noncomm_ring, he₃.eq,
      sub_self, zero_mul]
  have hf3 : f * e₃ = 0 := by
    rw [hfdef, show (1 - e₃) * f₂ * e₃ = (1 - e₃) * (f₂ * e₃) by noncomm_ring, hf₂e₃, mul_zero]
  have hfe₁ : f * e₁ = f := by
    nth_rewrite 1 [hfdef]
    rw [show (1 - e₃) * f₂ * e₁ = (1 - e₃) * (f₂ * e₁) by noncomm_ring, hf₂e₁, ← hfdef]
  have hessf : IsEssentialIn (proj2 H) (Ideal.span {f}) := by rw [hspanf]; exact hessf2
  obtain ⟨a₃, b₃, -, h3af, -, -, h3ab, -⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hHmax.1 he₃ hf h3f hf3 hessH hessf
  refine ⟨e₁, e₂, a, b, he₁, he₂, h12, h21, hue₁, he₁u, hue₂, he₂u, hea, haf, hfb, hbe, hab, hba,
    fun r hr => ?_⟩
  have hr1 : r * e₁ = 0 := by simpa using hr 1
  have hr2 : r * e₂ = 0 := by rw [← hba, ← hbe, ← mul_assoc, ← mul_assoc, hr b, zero_mul]
  have hr3 : r * e₃ = 0 := by
    rw [← h3ab, ← h3af, ← hfe₁, show r * (a₃ * (f * e₁) * b₃) = r * (a₃ * f) * e₁ * b₃ by
      noncomm_ring, hr, zero_mul]
  rw [← hsplit (r * u) (by rw [mul_assoc, hu.eq]), mul_assoc, mul_assoc, mul_assoc, hue₁, hue₂,
    show u * e₃ = e₃ by
      rw [he₃def, show u * (u - e₁ - e₂) = u * u - u * e₁ - u * e₂ by noncomm_ring, hu.eq, hue₁,
        hue₂], hr1, hr2, hr3, add_zero, add_zero]

/-! ### Iterated halving: many copies of a small faithful summand -/

/-- Two copies: if `e₁, e₂ ≤ u` are orthogonal and `R e₁ ≅ R e₂` (`a b = e₁`, `b a = e₂`), then
`(x₀, x₁) ↦ x₀ + x₁ a` embeds `R e₁ ⊕ R e₁` into `R u`. -/
theorem exists_injective_two_copies {u e₁ e₂ a b : R} (hu : IsIdempotentElem u)
    (he₁ : IsIdempotentElem e₁) (h21 : e₂ * e₁ = 0) (he₁u : e₁ * u = e₁)
    (he₂u : e₂ * u = e₂) (haf : a * e₂ = a) (hab : a * b = e₁) :
    ∃ φ : (Fin 2 → ↥(Ideal.span {e₁} : Ideal R)) →ₗ[R] ↥(Ideal.span {u} : Ideal R),
      Function.Injective φ := by
  set L : (Fin 2 → ↥(Ideal.span {e₁} : Ideal R)) →ₗ[R] R :=
    (Ideal.span {e₁} : Ideal R).subtype.comp (LinearMap.proj 0) +
      (LinearMap.toSpanSingleton R R a).comp
        ((Ideal.span {e₁} : Ideal R).subtype.comp (LinearMap.proj 1)) with hLdef
  have hL : ∀ v, L v = (v 0 : R) + (v 1 : R) * a := fun v => by
    simp [hLdef, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hmem : ∀ v, L v ∈ (Ideal.span {u} : Ideal R) := by
    intro v
    rw [hL, TauCeti.mem_span_singleton_iff_mul_eq_self hu, add_mul,
      (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (span_singleton_le_of_mul_eq hu he₁u (v
        0).property), mul_assoc,
      show a * u = a by rw [← haf, mul_assoc, he₂u]]
  refine ⟨L.codRestrict _ hmem, fun v w hvw => ?_⟩
  have hvw' : L (v - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hvw
  rw [hL] at hvw'
  have hae₁ : a * e₁ = 0 := by rw [← haf, mul_assoc, h21, mul_zero]
  have hx0 : ((v - w) 0 : R) = 0 := by
    have h := congrArg (· * e₁) hvw'
    simp only [add_mul, zero_mul, mul_assoc, hae₁, mul_zero, add_zero] at h
    rwa [(TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp ((v - w) 0).property] at h
  have hx1 : ((v - w) 1 : R) = 0 := by
    rw [hx0, zero_add] at hvw'
    set x : R := ((v - w) 1 : R)
    have hx : x * e₁ = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp ((v - w) 1).property
    rw [← hx, ← hab, ← mul_assoc, hvw', zero_mul]
  rw [← sub_eq_zero]
  funext i
  fin_cases i
  · exact Subtype.ext hx0
  · exact Subtype.ext hx1

/-- **Iterated halving in a type II part.**  Let `R` be regular, left CS and left nonsingular, and
`d ≠ 0` a central idempotent with no nonzero abelian idempotent under it.  For every `k` there is a
nonzero idempotent `f ≤ d`, faithful in `R d` (`r R f = 0 ⟹ r d = 0`), with `2ᵏ` independent
copies of `R f` inside `R d`. -/
theorem exists_copies (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {d : R} (hd : IsIdempotentElem d) (hd0 : d ≠ 0)
    (hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0) (k : ℕ) :
    ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * d = f ∧
      (∀ r : R, (∀ s : R, r * s * f = 0) → r * d = 0) ∧
      ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ k ∧
        ∃ φ : (ι → ↥(Ideal.span {f} : Ideal R)) →ₗ[R] ↥(Ideal.span {d} : Ideal R),
          Function.Injective φ := by
  classical
  induction k with
  | zero =>
    refine ⟨d, hd, hd0, hd.eq, fun r hr => by simpa using hr 1, Unit, inferInstance, rfl,
      LinearMap.proj (), fun v w h => funext fun i => ?_⟩
    cases i; exact h
  | succ k ih =>
    obtain ⟨u, hu, hu0, hud, hfaith, ι, _, hcard, φ, hφ⟩ := ih
    obtain ⟨e₁, e₂, a, b, he₁, he₂, h12, h21, hue₁, he₁u, hue₂, he₂u, hea, haf, hfb, hbe, hab,
      hba, hfaith'⟩ := exists_halving hreg hcs hns hno hu hud
    obtain ⟨κ, hκ⟩ := exists_injective_two_copies hu he₁ h21 he₁u he₂u haf hab
    have hfaith₁ : ∀ r : R, (∀ s : R, r * s * e₁ = 0) → r * d = 0 := fun r hr =>
      hfaith r fun s' => hfaith' (r * s') fun s => by rw [mul_assoc r]; exact hr _
    refine ⟨e₁, he₁, fun h => hu0 ?_, by rw [← he₁u, mul_assoc, hud], hfaith₁, ι × Fin 2,
      inferInstance, by rw [Fintype.card_prod, hcard, Fintype.card_fin, pow_succ], ?_⟩
    · have := hfaith' 1 fun s => by rw [h, mul_zero]
      rwa [one_mul] at this
    refine ⟨φ.comp ((LinearMap.pi fun i => κ.comp (LinearMap.proj i)).comp
      (LinearEquiv.curry R _ ι (Fin 2)).toLinearMap), fun v w hvw => ?_⟩
    have h1 := hφ hvw
    apply (LinearEquiv.curry R _ ι (Fin 2)).injective
    funext i
    exact hκ (congrFun h1 i)

/-! ### Orthogonal sums and direct finiteness -/

/-- `OrthogonalShift.exists_mul_eq_of_orthogonal` for an **arbitrary** index type: over a left
self-injective (Baer) ring, pairwise orthogonal `h i` and targets `c i ∈ h i R` are realised by
one element `m`, `h i * m = c i`. -/
theorem exists_mul_eq_of_orthogonal' {ι : Type*} (hbaer : Module.Baer R R) {h c : ι → R}
    (horth : ∀ i j, i ≠ j → h i * h j = 0) (hc : ∀ i, h i * c i = c i) :
    ∃ m : R, ∀ i, h i * m = c i := by
  classical
  have hcross : ∀ i j, i ≠ j → h i * c j = 0 := fun i j hij => by
    rw [← hc j, ← mul_assoc, horth i j hij, zero_mul]
  set α : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R h with hαdef
  set β : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R c with hβdef
  have hker : LinearMap.ker α ≤ LinearMap.ker β := by
    intro a ha
    rw [LinearMap.mem_ker, hαdef, Finsupp.linearCombination_apply, Finsupp.sum] at ha
    rw [LinearMap.mem_ker, hβdef, Finsupp.linearCombination_apply, Finsupp.sum]
    have key : ∀ i ∈ a.support, a i • c i = (a i • h i) * ∑ j ∈ a.support, c j := by
      intro i hi
      rw [smul_eq_mul, smul_eq_mul, mul_assoc, Finset.mul_sum,
        Finset.sum_eq_single i (fun j _ hji => hcross i j (Ne.symm hji))
          (fun hni => absurd hi hni), hc i]
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ha, zero_mul]
  set φ : ↥(LinearMap.range α) →ₗ[R] R :=
    (Submodule.liftQ _ β hker).comp α.quotKerEquivRange.symm.toLinearMap with hφdef
  have hφ : ∀ (x : ι →₀ R) (hx : α x ∈ LinearMap.range α), φ ⟨α x, hx⟩ = β x := by
    intro x hx
    simp [hφdef]
  obtain ⟨g', hg'⟩ := hbaer (LinearMap.range α) φ
  refine ⟨g' 1, fun i => ?_⟩
  have hsingle : α (Finsupp.single i 1) = h i := by simp [hαdef]
  have hmem : h i ∈ LinearMap.range α := ⟨Finsupp.single i 1, hsingle⟩
  have hlin : g' (h i) = h i * g' 1 := by
    conv_lhs => rw [← mul_one (h i), ← smul_eq_mul]
    rw [map_smul, smul_eq_mul]
  have hsub : (⟨h i, hmem⟩ : ↥(LinearMap.range α)) = ⟨α (Finsupp.single i 1), hsingle ▸ hmem⟩ :=
    Subtype.ext hsingle.symm
  rw [← hlin, hg' (h i) hmem, hsub, hφ, hβdef]
  simp

/-- **Direct finiteness of `R e`.**  In a regular Dedekind-finite ring every injective
endomorphism of a principal left ideal `R e` (`e` idempotent) is surjective. -/
theorem surjective_of_injective_of_isDedekindFinite (hreg : IsVonNeumannRegular R)
    [IsDedekindFiniteMonoid R] {e : R} (he : IsIdempotentElem e)
    (ψ : ↥(Ideal.span {e} : Ideal R) →ₗ[R] ↥(Ideal.span {e} : Ideal R))
    (hψ : Function.Injective ψ) : Function.Surjective ψ := by
  have hemem : e ∈ (Ideal.span {e} : Ideal R) := Ideal.mem_span_singleton_self e
  set y : R := (ψ ⟨e, hemem⟩ : R) with hydef
  have hψx : ∀ x (hx : x ∈ (Ideal.span {e} : Ideal R)), (ψ ⟨x, hx⟩ : R) = x * y := by
    intro x hx
    have : (⟨x, hx⟩ : ↥(Ideal.span {e} : Ideal R)) = x • ⟨e, hemem⟩ :=
      Subtype.ext (by
        change x = x * e
        exact ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx).symm)
    rw [this, map_smul]
    rfl
  have hye : y * e = y := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (ψ ⟨e, hemem⟩).property
  have hey : e * y = y := by rw [← hψx e hemem]
  obtain ⟨w, hw⟩ := hreg y
  set z : R := e * w * e with hzdef
  have hze : z * e = z := by rw [hzdef, mul_assoc, he.eq]
  have hez : e * z = z := by rw [hzdef, ← mul_assoc, ← mul_assoc, he.eq]
  have hyzy : y * z * y = y := by
    rw [hzdef, show y * (e * w * e) * y = (y * e) * w * (e * y) by noncomm_ring, hye, hey, ← hw]
  have hmem' : e - y * z ∈ (Ideal.span {e} : Ideal R) := by
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he, sub_mul, he.eq, mul_assoc, hze]
  have hyz : y * z = e := by
    have h0 : ψ ⟨e - y * z, hmem'⟩ = 0 := by
      apply Subtype.ext
      rw [hψx, sub_mul, hey, hyzy, sub_self]
      rfl
    have := hψ (h0.trans (map_zero ψ).symm)
    have := congrArg Subtype.val this
    exact (sub_eq_zero.mp this).symm
  have h1 : (y + (1 - e)) * (z + (1 - e)) = 1 := by
    rw [show (y + (1 - e)) * (z + (1 - e)) = y * z + (y - y * e) + (z - e * z) + (1 - e) - e * (1
      - e)
      by noncomm_ring, hyz, hye, hez, sub_self, sub_self, mul_sub, mul_one, he.eq, sub_self]
    abel
  have h2 := mul_eq_one_symm h1
  have hzy : z * y = e := by
    rw [show (z + (1 - e)) * (y + (1 - e)) = z * y + (z - z * e) + (y - e * y) + (1 - e) - e * (1
      - e)
      by noncomm_ring, hze, hey, sub_self, sub_self, mul_sub, mul_one, he.eq, sub_self] at h2
    rw [add_zero, add_zero, sub_zero] at h2
    calc z * y = z * y + (1 - e) - (1 - e) := by abel
      _ = e := by rw [h2]; abel
  intro x
  refine ⟨⟨(x : R) * z, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc,
    hze])⟩, ?_⟩
  apply Subtype.ext
  rw [hψx, mul_assoc, hzy]
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp x.property

/-! ### Idempotents as finite sums of abelian idempotents (Faith–Page 3.11G input) -/

/-- An idempotent `p = y z` with `y ∈ R G` and `z ∈ G R`, `z y` idempotent under an abelian `G`,
is abelian: `x ↦ z x y` embeds `p R p` multiplicatively into `G R G`. -/
theorem isAbelianIdem_of_factor {G p y z : R} (hGab : IsAbelianIdem G)
    (hyG : y * G = y) (hGz : G * z = z) (hp : p = y * z) (hyzy : y * z * y = y) :
    IsAbelianIdem p := by
  intro f' hf' hpf hfp s
  set φ : R → R := fun x => z * x * y with hφdef
  have hmul : ∀ a b : R, a * p = a → φ a * φ b = φ (a * b) := fun a b ha => by
    simp only [hφdef]
    rw [show z * a * y * (z * b * y) = z * (a * (y * z)) * b * y by noncomm_ring, ← hp, ha,
      mul_assoc z a b]
  have hinv : ∀ x : R, p * x = x → x * p = x → y * φ x * z = x := fun x h1 h2 => by
    simp only [hφdef]
    rw [show y * (z * x * y) * z = (y * z) * x * (y * z) by noncomm_ring, ← hp, h1, h2]
  have hGφ : ∀ x : R, G * φ x * G = φ x := fun x => by
    simp only [hφdef]
    rw [show G * (z * x * y) * G = (G * z) * x * (y * G) by noncomm_ring, hGz, hyG]
  have hφf : IsIdempotentElem (φ f') := by
    change φ f' * φ f' = φ f'
    rw [hmul f' f' hfp, hf'.eq]
  have hpp : p * p = p := by rw [hp, show y * z * (y * z) = y * z * y * z by noncomm_ring, hyzy]
  have key := hGab (φ f') hφf (by simp only [hφdef]; rw [← mul_assoc, ← mul_assoc, hGz])
    (by simp only [hφdef]; rw [mul_assoc, hyG]) (φ (p * s * p))
  rw [hGφ, hmul _ _ hfp, hmul _ _ (by rw [mul_assoc, hpp])] at key
  rw [← hinv (f' * (p * s * p)) (by rw [← mul_assoc, hpf]) (by rw [mul_assoc, mul_assoc, hpp]),
    key, hinv _ (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hpp]) (by rw [mul_assoc, hfp])]

/-- **Splitting off abelian pieces.**  Let `G` be an abelian idempotent of a regular ring and `f`
an idempotent such that right multiplications by `y₀, …, y_{k-1} ∈ R G` jointly embed `R f`
(`r ∈ R f`, `r yᵢ = 0 ∀ i ⟹ r = 0`, i.e. `R f ↪ (R G)ᵏ`).  Then `f` is a sum of `k` pairwise
orthogonal abelian idempotents in `f R f`.  (Each step splits off the support `p` of the first
coordinate, which is isomorphic to a summand of `R G`, hence abelian.) -/
theorem exists_orthogonal_abelian_sum_of_embedding (hreg : IsVonNeumannRegular R) {G : R}
    (hG : IsIdempotentElem G) (hGab : IsAbelianIdem G) :
    ∀ (k : ℕ) (f : R), IsIdempotentElem f → ∀ y : Fin k → R, (∀ i, y i * G = y i) →
      (∀ r : R, r * f = r → (∀ i, r * y i = 0) → r = 0) →
      ∃ g : Fin k → R, (∀ i, IsIdempotentElem (g i)) ∧ (∀ i, IsAbelianIdem (g i)) ∧
        (∀ i j, i ≠ j → g i * g j = 0) ∧ (∀ i, f * g i = g i ∧ g i * f = g i) ∧
        ∑ i, g i = f := by
  intro k
  induction k with
  | zero =>
    intro f hf y _ hinj
    have hf0 : f = 0 := hinj f hf.eq fun i => i.elim0
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩
    simp [hf0]
  | succ k ih =>
    intro f hf y hyG hinj
    set y₀ : R := f * y 0 with hy₀def
    have hy₀G : y₀ * G = y₀ := by rw [hy₀def, mul_assoc, hyG]
    have hfy₀ : f * y₀ = y₀ := by rw [hy₀def, ← mul_assoc, hf.eq]
    obtain ⟨w, hw⟩ := hreg y₀
    set z : R := G * w * f with hzdef
    have hGz : G * z = z := by rw [hzdef, ← mul_assoc, ← mul_assoc, hG.eq]
    have hzf : z * f = z := by rw [hzdef, mul_assoc, hf.eq]
    have hyzy : y₀ * z * y₀ = y₀ := by
      rw [hzdef, show y₀ * (G * w * f) * y₀ = (y₀ * G) * w * (f * y₀) by noncomm_ring, hy₀G, hfy₀,
        ← hw]
    set p : R := y₀ * z with hpdef
    have hp : IsIdempotentElem p := by
      change p * p = p
      rw [hpdef, show y₀ * z * (y₀ * z) = y₀ * z * y₀ * z by noncomm_ring, hyzy]
    have hfp : f * p = p := by rw [hpdef, ← mul_assoc, hfy₀]
    have hpf : p * f = p := by rw [hpdef, mul_assoc, hzf]
    have hpy₀ : p * y₀ = y₀ := hyzy
    have hpab : IsAbelianIdem p := isAbelianIdem_of_factor hGab hy₀G hGz rfl hyzy
    set q : R := f - p with hqdef
    have hq : IsIdempotentElem q := by
      change q * q = q
      rw [hqdef, show (f - p) * (f - p) = f * f - f * p - p * f + p * p by noncomm_ring, hf.eq,
        hfp, hpf, hp.eq]
      abel
    have hfq : f * q = q := by rw [hqdef, mul_sub, hf.eq, hfp]
    have hqf : q * f = q := by rw [hqdef, sub_mul, hf.eq, hpf]
    have hpq : p * q = 0 := by rw [hqdef, mul_sub, hpf, hp.eq, sub_self]
    have hqp : q * p = 0 := by rw [hqdef, sub_mul, hfp, hp.eq, sub_self]
    obtain ⟨g', hg'i, hg'ab, hg'o, hg'q, hg'sum⟩ := ih q hq (fun i => y i.succ)
      (fun i => hyG i.succ) (by
        intro r hrq hr
        have hrf : r * f = r := by rw [← hrq, mul_assoc, hqf]
        have hr0 : r * y 0 = 0 := by
          calc r * y 0 = r * f * y 0 := by rw [hrf]
            _ = r * q * y₀ := by rw [hrq, hy₀def, mul_assoc]
            _ = 0 := by rw [hqdef, mul_assoc, sub_mul, hfy₀, hpy₀, sub_self, mul_zero]
        exact hinj r hrf fun i => Fin.cases hr0 hr i)
    have hg'f : ∀ i, f * g' i = g' i ∧ g' i * f = g' i := fun i => by
      constructor
      · rw [← (hg'q i).1, ← mul_assoc, hfq]
      · rw [← (hg'q i).2, mul_assoc, hqf]
    refine ⟨Fin.cons p g', fun i => Fin.cases hp hg'i i, fun i => Fin.cases hpab hg'ab i,
      ?_, fun i => Fin.cases ⟨hfp, hpf⟩ hg'f i, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← (hg'q j).1, ← mul_assoc, hpq, zero_mul]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← (hg'q i).2, mul_assoc, hqp, mul_zero]
        | succ j =>
          simp only [Fin.cons_succ]
          exact hg'o i j fun h => hij (by rw [h])
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hg'sum, hqdef]
      abel

/-- **Every idempotent is a finite sum of orthogonal abelian idempotents** when there is a full
abelian idempotent `G` (`1 = ∑ aᵢ G bᵢ`).  This is the input of Faith–Page Lemma 3.11G ("each
idempotent of `Q` can be written as a finite sum of orthogonal abelian idempotents because `Q`
is a self-injective regular ring of bounded index"). -/
theorem exists_orthogonal_abelian_sum_of_full (hreg : IsVonNeumannRegular R) {G : R}
    (hG : IsIdempotentElem G) (hGab : IsAbelianIdem G) {n : ℕ} {a b : Fin n → R}
    (hfull : ∑ i, a i * G * b i = 1) {f : R} (hf : IsIdempotentElem f) :
    ∃ g : Fin n → R, (∀ i, IsIdempotentElem (g i)) ∧ (∀ i, IsAbelianIdem (g i)) ∧
      (∀ i j, i ≠ j → g i * g j = 0) ∧ (∀ i, f * g i = g i ∧ g i * f = g i) ∧
      ∑ i, g i = f := by
  refine exists_orthogonal_abelian_sum_of_embedding hreg hG hGab n f hf (fun i => a i * G)
    (fun i => by rw [mul_assoc, hG.eq]) fun r _ hr => ?_
  calc r = r * ∑ i, a i * G * b i := by rw [hfull, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, ← mul_assoc, mul_assoc r, hr i,
        zero_mul]

end DartLean
