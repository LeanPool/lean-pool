/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Matrix.CornerMorita
public import LeanPool.Dart.Proofs.Products.PiIdealLattice
public import LeanPool.Dart.Proofs.NCAdicCompletion.LinearlyCompact
public import LeanPool.Dart.Proofs.Rings.R1.ULift
public import LeanPool.Dart.Proofs.Completion.LinearCompact
public import Mathlib.Tactic.Positivity.Finset

/-! # Metaproperties of `P170` (linearly compact ring)

DART records two facts for `PROP_000170`, both **false**: `METAPROP_000003` (subrings, relation 1)
and `METAPROP_000012` (polynomial rings, relation 167).  This file adds the two **corner**
metaproperties, both DART-unrecorded and both **true**.

## Corners (`MP7`, `MP8`)

**DART-unrecorded (`METAPROP_000007` / `METAPROP_000008` have no record for `PROP_000170`).**

Linear compactness of `_R R` is inherited by *every* corner `eRe`, full or not — this is `MP7`,
and `MP8` is the free specialization.

Classically the statement is "linear compactness is Morita invariant, and a direct summand of a
linearly compact module is linearly compact" (Zelinsky, *Linearly compact modules and rings*,
Amer. J. Math. **75** (1953) 79–90; Müller, *Linear compactness and Morita duality*, J. Algebra
**16** (1970) 60–66; Xue, *Rings with Morita Duality*, LNM **1523**, §1) — the corner `eRe`
corresponds to the summand `Re` of `_R R`.  But the Lean proof needs **neither** the module
equivalence **nor** fullness: it is engine (2) through its two fullness-free halves.

Given a system of congruences `x ≡ c i (mod K i)` over `eRe` that is finitely solvable, push each
`K i` up to the left ideal `R·K i` of `R` (`Corner.spanIdeal`) and each `c i` to `(c i).val`.  The
pushed-up system is finitely solvable (a corner solution maps to one, since
`Corner.val_mem_spanIdeal` says `K i ⊆ R·K i` elementwise), so `P170 R` produces a global
solution `x : R`; the Peirce truncation `e x e` (`Corner.proj`) is then a global solution
downstairs, because `Corner.proj_mem_of_mem_spanIdeal` — the fullness-free half
`(R·K) ∩ eRe = K` of the ideal correspondence — sends `x − (c i).val ∈ R·K i` back into `K i`.

The `e = 0` case is harmless: the corner is the zero ring, where `x = 0` solves everything. -/

@[expose] public section

namespace DartLean

universe u



/-- **`MP7` for `PROP_000170` (linearly compact)** — DART-unrecorded.  Every
corner `eRe` of a left linearly compact ring is left linearly compact; no fullness hypothesis. -/
@[dart_metaproperty]
theorem MP7_P170 : MP7 P170 := by
  dsimp [MP7, P170, RingProperty.left]
  intro R _ e he hR ι K c hfin
  -- the pushed-up system over `R`
  have hfin' : ∀ s : Finset ι, ∃ x : R,
      ∀ i ∈ s, x - (c i).val ∈ Corner.spanIdeal he (K i) := by
    intro s
    obtain ⟨y, hy⟩ := hfin s
    refine ⟨y.val, fun i hi => ?_⟩
    have h := Corner.val_mem_spanIdeal he (K i) (hy i hi)
    exact h
  obtain ⟨x, hx⟩ := hR ι (fun i => Corner.spanIdeal he (K i)) (fun i => (c i).val) hfin'
  refine ⟨Corner.proj he x, fun i => ?_⟩
  -- the Peirce truncation of a solution upstairs is a solution downstairs
  have hmem : Corner.proj he (x - (c i).val) ∈ K i := by
    have h := Corner.proj_mem_of_mem_spanIdeal he (K i) (hx i) 1
    rwa [one_mul] at h
  have heq : Corner.proj he x - c i = Corner.proj he (x - (c i).val) := by
    refine Subtype.ext ?_
    change e * x * e - (c i).val = e * (x - (c i).val) * e
    rw [mul_sub, sub_mul, Corner.mul_val he (c i), Corner.val_mul he (c i)]
  rw [heq]
  exact hmem

/-! ### Finite products (`MP5`) — **TRUE**

DART-unrecorded (`METAPROP_000005` has no record for `PROP_000170`).

For a **finite** product every ideal splits as a product of its coordinate ideals
(`PiIdeal.pi_proj_eq`, `DartLean/Slop/Products/PiIdealLattice.lean`), so a system of congruences
    over
`∏ R i` is literally the tuple of its coordinate systems: projecting a partial solution shows each
coordinate system is finitely solvable, and reassembling the coordinate solutions gives a solution
of the original system, *because* `x - c k ∈ Ideal.pi (proj (I k)) = I k`.

This is exactly the step that fails for an infinite index type: `PiIdeal.pi_proj_eq` is false
there (the finitely supported elements of `∏_ℕ 𝔽₂` project onto every coordinate but are not
everything), so a coordinatewise solution need not lie in `I k`. -/
@[dart_metaproperty]
theorem MP5_P170 : MP5.{u} P170 := by
  dsimp [MP5, P170, RingProperty.left]
  intro ι _ _ R _ hR κ I c hfin
  have hfin' : ∀ i (s : Finset κ), ∃ y : R i, ∀ k ∈ s, y - c k i ∈ PiIdeal.proj (I k) i := by
    intro i s
    obtain ⟨x, hx⟩ := hfin s
    exact ⟨x i, fun k hk => PiIdeal.mem_proj_iff.mpr ⟨x - c k, hx k hk, rfl⟩⟩
  choose x hx using fun i => hR i κ (fun k => PiIdeal.proj (I k) i) (fun k => c k i) (hfin' i)
  refine ⟨x, fun k => ?_⟩
  rw [← PiIdeal.pi_proj_eq (I k)]
  exact (Ideal.mem_pi _ _).mpr fun i => hx i k

/-! ### A finite ring is linearly compact

Needed for `P174` ("almost maximal ring"), whose quotients by nonzero ideals are the rings that
have to be checked. -/

/-- **Every finite ring is linearly compact.**  The solution sets `X s = {x | ∀ k ∈ s, x - c k ∈ I
    k}`
of the finite subsystems are subsets of a finite set, all nonempty, and antitone in `s`.  Choose
`s₀` minimizing `(X s₀).ncard`; for any `k`, `X (insert k s₀) ⊆ X s₀` has cardinality at least that
of `X s₀`, hence equals it, so any `x ∈ X s₀` already solves the congruence at `k` as well.  (This
is the finite-intersection-property argument, with the compactness supplied by finiteness.) -/
theorem P170_of_finite {R : Type u} [Ring R] [Finite R] : P170.left R := by
  classical
  intro κ I c hfin
  set X : Finset κ → Set R := fun s => {x | ∀ k ∈ s, x - c k ∈ I k} with hX
  have hXne : ∀ s, (X s).Nonempty := fun s => hfin s
  have hmono : ∀ s t : Finset κ, s ⊆ t → X t ⊆ X s := fun _ _ hst _ hx k hk => hx k (hst hk)
  set s₀ := Function.argmin (fun s : Finset κ => (X s).ncard) with hs₀
  obtain ⟨x, hx⟩ := hXne s₀
  refine ⟨x, fun k => ?_⟩
  have hsub : X (insert k s₀) ⊆ X s₀ := hmono _ _ (Finset.subset_insert k s₀)
  have hle : (X s₀).ncard ≤ (X (insert k s₀)).ncard :=
    Function.argmin_le (fun s : Finset κ => (X s).ncard) (insert k s₀)
  have heq : X (insert k s₀) = X s₀ :=
    Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
  exact (heq ▸ hx : x ∈ X (insert k s₀)) k (Finset.mem_insert_self k s₀)

/-! ### `ℤ` is **not** linearly compact

The witness system: `x ≡ c k (mod 2^k)` where `c k = (4^k - 1)/3` is the `k`-th partial sum of the
`2`-adic expansion of `-1/3 = 1 + 4 + 4² + ⋯`.  It is finitely solvable (`c n` solves every
congruence with index `≤ n`) but a solution `x ∈ ℤ` would satisfy `2^k ∣ 3x + 1` for **all** `k`,
forcing `3x + 1 = 0`, which has no integer solution.

This is the ingredient that refutes `MP5` for `P174` ("almost maximal ring"): `ℤ` is almost
maximal (every proper quotient `ℤ ⧸ nℤ` is finite, hence linearly compact) but not maximal. -/

/-- `intPartialSum k = (4^k - 1)/3`, the `k`-th partial sum of `1 + 4 + 4² + ⋯`. -/
def intPartialSum : ℕ → ℤ
  | 0 => 0
  | k + 1 => 4 * intPartialSum k + 1

theorem three_mul_intPartialSum_add_one (k : ℕ) : 3 * intPartialSum k + 1 = 4 ^ k := by
  induction k with
  | zero => simp [intPartialSum]
  | succ n ih =>
      simp only [intPartialSum, pow_succ]
      linarith [ih]

theorem intPartialSum_sub_dvd {k n : ℕ} (h : k ≤ n) :
    (2 : ℤ) ^ k ∣ intPartialSum n - intPartialSum k := by
  induction n with
  | zero => simp_all
  | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
        have hstep : intPartialSum (m + 1) - intPartialSum m = 4 ^ m := by
          have := three_mul_intPartialSum_add_one m
          simp only [intPartialSum]
          linarith
        have hdvd : (2 : ℤ) ^ k ∣ 4 ^ m := by
          have : (4 : ℤ) ^ m = 2 ^ (2 * m) := by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [this]
          exact pow_dvd_pow 2 (by omega)
        have := dvd_add hdvd (ih hkm)
        rwa [show 4 ^ m + (intPartialSum m - intPartialSum k)
            = intPartialSum (m + 1) - intPartialSum k by rw [← hstep]; ring] at this
      · have : k = m + 1 := le_antisymm h hge
        simp [this]

/-- **`ℤ` is not linearly compact.**  The system `x ≡ intPartialSum k (mod 2^k)`, `k ∈ ℕ`, is
finitely solvable but has no integer solution. -/
theorem not_P170_intWitness : ¬ P170.left IntWitness.{u} := by
  intro h
  set e : IntWitness.{u} ≃+* ℤ := ULift.ringEquiv with he
  have he2 : e (2 : IntWitness.{u}) = 2 := rfl
  have hmem : ∀ (k : ℕ) (z : IntWitness.{u}),
      z ∈ Ideal.span {(2 : IntWitness.{u}) ^ k} ↔ (2 : ℤ) ^ k ∣ e z := by
    intro k z
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨e w, by rw [map_mul, map_pow, he2]⟩
    · rintro ⟨w, hw⟩
      refine ⟨e.symm w, ?_⟩
      apply e.injective
      rw [map_mul, map_pow, he2, hw, RingEquiv.apply_symm_apply]
  set N : Finset (ULift.{u} ℕ) → ℕ := fun s => s.sup (fun m => m.down) with hN
  have hsolv : ∀ s : Finset (ULift.{u} ℕ), ∃ x : IntWitness.{u},
      ∀ m ∈ s, x - (fun m : ULift.{u} ℕ => e.symm (intPartialSum m.down)) m
        ∈ (fun m : ULift.{u} ℕ => Ideal.span {(2 : IntWitness.{u}) ^ m.down}) m := by
    intro s
    refine ⟨e.symm (intPartialSum (N s)), fun m hm => ?_⟩
    rw [hmem]
    have hle : m.down ≤ N s := Finset.le_sup hm
    rw [map_sub, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact intPartialSum_sub_dvd hle
  obtain ⟨x, hx⟩ := h (ULift.{u} ℕ)
      (fun m => Ideal.span {(2 : IntWitness.{u}) ^ m.down})
      (fun m => e.symm (intPartialSum m.down)) hsolv
  set a := e x with ha
  have hdvd : ∀ k : ℕ, (2 : ℤ) ^ k ∣ a - intPartialSum k := by
    intro k
    have h1 := hx (ULift.up k)
    rw [hmem] at h1
    rw [map_sub, RingEquiv.apply_symm_apply] at h1
    exact h1
  have hkey : ∀ k : ℕ, (2 : ℤ) ^ k ∣ 3 * a + 1 := by
    intro k
    have h1 : (2 : ℤ) ^ k ∣ 3 * (a - intPartialSum k) := Dvd.dvd.mul_left (hdvd k) 3
    have h2 : (2 : ℤ) ^ k ∣ (4 : ℤ) ^ k := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact pow_dvd_pow 2 (by omega)
    have h3 : 3 * (a - intPartialSum k) + 4 ^ k = 3 * a + 1 := by
      have := three_mul_intPartialSum_add_one k
      linarith
    rw [← h3]
    exact dvd_add h1 h2
  have hne : 3 * a + 1 ≠ 0 := by omega
  set k := (3 * a + 1).natAbs with hk
  have hle : (2 : ℤ) ^ k ≤ |3 * a + 1| :=
    Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (hkey k))
  have habs : |3 * a + 1| = (k : ℤ) := by rw [hk, Int.abs_eq_natAbs]
  have hlt : (k : ℤ) < (2 : ℤ) ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  rw [habs] at hle
  exact absurd hle (not_le.mpr hlt)

/-! ### Matrix rings (`MP2`) and Morita invariance (`MP1`) — **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` has no record for `PROP_000170`).

Classically: linear compactness is a **Morita invariant** (B. J. Müller, *Linear compactness and
Morita duality*, J. Algebra **16** (1970) 60–66), which contains the matrix-ring statement as the
special case `R ∼ Mₙ(R)`; the module-theoretic input is Zelinsky's theorem that a **finite** direct
sum of linearly compact modules is linearly compact (D. Zelinsky, *Linearly compact modules and
rings*, Amer. J. Math. **75** (1953) 79–90, §2).

The Lean proof needs **neither** Morita theory **nor** the corner machinery of `MP7_P170`.  The
whole content is:

* `Mₙ(R)` is `Rⁿ²` as a left `R`-module (entrywise action), so it is linearly compact over `R` by
  the finite-direct-sum theorem — `IsLinearlyCompact.prod` / `.funFin` /`.matrixModule` in
  `DartLean/Slop/Completion/LinearCompact.lean`;
* every **left ideal** of `A = Mₙ(R)` is in particular an `R`-submodule of `A`, because
  `(r • M) * N = r • (M * N)` (`IsScalarTower R A A`).  So a system of congruences over `A` *is* a
  system of congruences over `R`, and `Submodule.restrictScalars` transports the solution back —
  `IsLinearlyCompact.of_restrictScalars`.

`MP1` is then free from the repo's generic bridge `MP1_of_MP2_and_MP8` (`DartLean/Slop/
Morita.lean`) together with `MP8 P170` (from `MP7_P170` via `MP8_of_MP7`): Morita
    equivalence factors as
"pass to a matrix ring, then cut by a full idempotent", and `P170` survives both moves.

Note this is consistent with the finite/infinite split: `MP5_P170` (finite products) is
**true** while `MP6 P170` (arbitrary products) is **false** (`not_MP6_P170`), and a matrix
    ring is a
*finite* construction — `Mₙ(R)` is a finite direct sum of copies of `R`, which is exactly the
hypothesis Zelinsky's §2 theorem needs and which fails for `∏_ℕ 𝔽₂`.  The hypothesis `0 < n` is not
used (`M₀(R)` is the zero ring, which is linearly compact). -/

/-- **`MP2` for `PROP_000170` (linearly compact)** — DART-unrecorded.  A matrix
ring over a left linearly compact ring is left linearly compact. -/
@[dart_metaproperty]
theorem MP2_P170 : MP2.{u} P170 := by
  dsimp [MP2, P170, RingProperty.left]
  intro R _ n _ hR
  exact IsLinearlyCompact.matrixSelf hR n

/-! ### Quotients (`MP4`) — **TRUE**

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000170`).

This is Zelinsky's Proposition 2 (a homomorphic image of a linearly compact module is linearly
compact) upgraded from modules to rings: linear compactness of `R` as a *ring* is linear
compactness of `R` as a module over itself, and along a **ring** surjection `f : R ↠ S` the two
readings agree because the left ideals of `S` pull back to left ideals of `R` (`Ideal.comap`) and
a solution upstairs pushes forward.  No closedness hypothesis on the kernel is needed: the ideal
topology of `S` is *defined* by images of ideals of `R`, and in the discrete setting every
congruence system over `S` is literally the image of one over `R`.

Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90, Prop. 2 and
the remark of §1; Leptin, *Linear kompakte Moduln und Ringe*, Math. Z. **62** (1955) 241–267.

`MP4`'s properness hypothesis `I ≠ ⊤` is not used — the zero ring solves every system. -/

/-- **Linear compactness of a ring descends along any surjective ring homomorphism.**

The module-level `IsLinearlyCompact.of_surjective` only gives `IsLinearlyCompact R S` (`S` as an
`R`-module); this version re-reads the conclusion over `S` itself, which is what `MP4` needs.
The pullback `(N i).comap f` of a left ideal of `S` is a left ideal of `R`, and `f` carries a
simultaneous solution of the pulled-back system to one of the original.

Reusable: the same statement covers `MP4` and any "quotient/homomorphic image" argument for
`P170`/`P171`. -/
theorem IsLinearlyCompact.ofRingHom_surjective {R S : Type u} [Ring R] [Ring S]
    (h : IsLinearlyCompact R R) (f : R →+* S) (hf : Function.Surjective f) :
    IsLinearlyCompact S S := by
  classical
  intro ι N c hfin
  choose c' hc' using fun i => hf (c i)
  have step : ∀ s : Finset ι, ∃ x : R, ∀ i ∈ s, x - c' i ∈ Ideal.comap f (N i) := by
    intro s
    obtain ⟨y, hy⟩ := hfin s
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨x, fun i hi => ?_⟩
    rw [Ideal.mem_comap, map_sub, hc' i]
    exact hy i hi
  obtain ⟨x, hx⟩ := h.system (fun i => Ideal.comap f (N i)) c' step
  refine ⟨f x, fun i => ?_⟩
  have hi := hx i
  rw [Ideal.mem_comap, map_sub, hc' i] at hi
  exact hi

/-- **`MP4` for `PROP_000170` (linearly compact) — TRUE.**  DART-unrecorded
(`METAPROP_000004` has no record for `PROP_000170`).

A quotient of a left linearly compact ring is left linearly compact; see the section docstring
above. -/
@[dart_metaproperty]
theorem MP4_P170 : MP4 P170 := by
  dsimp [MP4, P170, RingProperty.left]
  intro R _ I _ h
  exact IsLinearlyCompact.ofRingHom_surjective h I.ringCon.mk' I.ringCon.mk'_surjective

/-! ### `MP14` (power series rings) is **FALSE** for `P170` — REFUTED

**DART-unrecorded (`METAPROP_000014` has no record for `PROP_000170`).**  **Now formalized** as
    `not_MP14_P170` (`P170/MetaRefutations.lean`, engine
`DartLean/Slop/Rings/R100071/Def.lean`): linear compactness of the Hahn valuation
ring comes from `HahnMaximal.isMaximalCongruence`, and the ideal `𝔪·V⟦X⟧` below is replaced by
`(C c₀, C c₁, …)`, which only needs the chain `(c₀) ⊊ (c₀, c₁) ⊊ ⋯`.

**The natural guess is wrong in a specific, instructive way.**  `R⟦X⟧` is `X`-adically complete
and each truncation `R⟦X⟧ ⧸ (Xⁿ) ≅ Rⁿ` is linearly compact whenever `R` is
(`IsLinearlyCompact.funFin` + `IsLinearlyCompact.of_restrictScalars`, since every left ideal of
`R⟦X⟧` is in particular an `R`-submodule).  A Mittag-Leffler argument along the tower then solves
any finitely solvable system **modulo the `X`-adic closures** `⋂ₙ (Iᵢ + Xⁿ R⟦X⟧)` of its moduli.
So the *only* obstruction is whether the ideals of `R⟦X⟧` are `X`-adically closed — which is
Krull's theorem when `R` is Noetherian (this is why `LinearCompactComplete.lean`'s complete
Noetherian local case goes through), and which **fails as soon as `R` has a non-finitely-generated
ideal**.

**The counterexample.**  Let `V` be a *maximal* valuation domain whose value group is dense — e.g.
the Hahn/Malcev–Neumann series ring `k[[t^(ℚ≥0)]]`, value group `ℚ` — with maximal ideal `𝔪`.
Then:

* `V` is linearly compact, i.e. `P170.left V` holds: **Zelinsky, *Linearly compact modules and
  rings*, Amer. J. Math. 75 (1953) 79–90, Theorem 4** (Zelinsky 1953, §4): *a
  (generalized) valuation ring is linearly compact in the discrete topology iff it is maximal*,
  where maximal is Kaplansky's sense (*Maximal fields with valuations*, Duke Math. J. 9 (1942)
  303–321, Thm 4: every pseudo-convergent sequence has a limit).  Hahn series fields are maximally
  complete, so `V` qualifies.
* `V⟦X⟧` is **not** linearly compact.  Pick `cᵢ ∈ 𝔪` with `v(cᵢ) = 1/(i+1) ↓ 0` and set
  `f = Σᵢ cᵢ Xⁱ`, `fₙ = Σ_{i<n} cᵢ Xⁱ`.  Consider the system

    `x ≡ 0  (mod 𝔪·V⟦X⟧)`   and   `x ≡ fₙ  (mod Xⁿ V⟦X⟧)` for every `n`.

  Every finite subsystem is solved by the *polynomial* `f_N` for `N` large (a finite sum of terms
  `cᵢXⁱ` with `cᵢ ∈ 𝔪`, hence in `𝔪·V⟦X⟧`).  But a global solution is forced coefficientwise to
  be `f`, and `f ∉ 𝔪·V⟦X⟧`: an element of `𝔪·V⟦X⟧` is a *finite* sum `Σⱼ aⱼ gⱼ` with `aⱼ ∈ 𝔪`, so
  all of its coefficients lie in `aV` for the `aⱼ` of least valuation — whereas `v(cᵢ) → 0`
  admits no such uniform bound.

**Bulk rule extracted (new, worth reusing).**  `𝔪·R⟦X⟧` is `X`-adically closed only if `𝔪` is
"uniformly generated"; so for *any* property whose transfer to `R⟦X⟧` needs ideals of `R⟦X⟧` to be
`X`-adically closed, a non-Noetherian witness breaks it while the Noetherian case survives.  Here
the restricted positive statement **is** true and unrefuted: if `R` is a linearly compact
*Noetherian* ring — equivalently (Zelinsky Prop. 14 + Matlis) a finite product of complete
Noetherian local rings — then `R⟦X⟧` is again complete Noetherian local, hence linearly compact by
`DartLean/Slop/Completion/LinearCompactComplete.lean`.  `MP14` fails only off the Noetherian locus.

Consistent with DART's own `METAPROP_000012` record of `false` for this property, but for a
*different* reason: `R[X] = ⊕ℕ R` fails linear compactness already over a field (the system
`x ≡ Σ_{i<n} Xⁱ (mod (Xⁿ))` is finitely solvable with no polynomial solution), whereas `R⟦X⟧`
supplies exactly that missing limit and only fails one level up. -/

open _root_.NCAdicCompletion in
/-- **`I`-adic completions** (noncommutative `MP13`). A left linearly compact ring is
`I`-adically precomplete (`ofRingHom_surjective_of_P170`), so `R̂ ≅ R ⧸ ⋂ₙ Iⁿ`, a proper
quotient (`R̂ ↠ R ⧸ I ≠ 0`) of a linearly compact ring (`MP4_P170`). -/
@[dart_metaproperty]
theorem MP13_P170 : MP13 P170 := by
  intro R _ I _ hI hR
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial (NCAdicCompletion I R) := (evalOneRingHom_surjective I).nontrivial
  exact P170.well_defined
    (RingHom.quotientKerEquivOfSurjective (ofRingHom_surjective_of_P170 I hR))
    (left_quotient_of_MP4 MP4_P170 _ (RingHom.ker_ne_top _) hR)

end DartLean
