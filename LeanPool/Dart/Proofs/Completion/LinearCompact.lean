/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Data.Matrix.Basic
public import LeanPool.Dart.Proofs.RingProperties.P170.Def

/-!
# Linear compactness (Zelinsky's notion, discrete topology)

D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90,
§1, defines: a topological `R`-module `M` is **linearly compact** if every collection of
*closed linear varieties* (= cosets of closed submodules) with the finite intersection
property has nonempty intersection; a topological ring `R` is linearly compact if it is
linearly compact as a left `R`-module over itself.

DART's `PROP_000170` (and every ring-theoretic use of the phrase) takes `R` **discrete**, in
which case every submodule is closed and Zelinsky's definition becomes exactly

> every finitely solvable system of congruences `x ≡ c i [mod N i]` is solvable,

since a family of cosets has the finite intersection property iff every finite subsystem of
congruences has a solution.  That is the form used here, matching `P170`.

**Which notion this is, and which it is not.**  This is *linear compactness* in the weak
(Lefschetz–Zelinsky–Dieudonné) sense.  It is **not**:

* *strict* (or *strictly* / *stark*) linear compactness, which additionally demands that
  continuous surjections be open — Zelinsky explicitly flags the failure of openness in the
  Remark after his Proposition 2, and the two notions are inequivalent over general rings;
* the inverse-limit formulation "`M ≅ lim M/N` with all projections onto", which is
  *completeness* plus a chain condition; Zelinsky's Propositions 4–5 relate it to linear
  compactness but it is strictly stronger in general (he notes completeness + minimum
  condition modulo open submodules ⟹ linear compactness, not conversely);
* Hausdorff-completeness of the `J`-adic topology, which is what "complete local ring"-style
  arguments use.

Getting this wrong silently changes the theorem, so all downstream files should cite this
docstring.

This file develops linear compactness directly.
-/

@[expose] public section

universe u v w

namespace DartLean



/-- **Linear compactness** of a module in the discrete topology, in Zelinsky's sense: every
finitely solvable system of congruences is solvable.

A *system of congruences* is a family of cosets `c i + N i` (`N i` a submodule); a *solution*
is an `x` with `x - c i ∈ N i` for every `i`; the system is *finitely solvable* if every finite
subfamily has a solution.

The index type is restricted to `Type v`, the universe of `M`.  This is no loss of generality:
a system is determined by the *set* of cosets it comprises, and that set injects into
`Submodule R M × M : Type v`.  `IsLinearlyCompact.system` below removes the restriction. -/
def IsLinearlyCompact (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (ι : Type v) (N : ι → Submodule R M) (c : ι → M),
    (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ N i) → ∃ x, ∀ i, x - c i ∈ N i

variable {R : Type u} {M : Type v} {M' : Type w}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- `P170` (DART's "linearly compact", left-handed per this repo's convention) *is* linear
compactness of `R` as a left module over itself. -/
theorem p170_left_iff_isLinearlyCompact (R : Type u) [Ring R] :
    P170.left R ↔ IsLinearlyCompact R R := Iff.rfl

/-- Linear compactness for systems indexed by an **arbitrary** universe, not just `M`'s.

This is the workhorse form: the definition fixes `ι : Type v` only to keep `IsLinearlyCompact`
a `Prop` in a single universe. -/
theorem IsLinearlyCompact.system (h : IsLinearlyCompact R M) {ι : Type w}
    (N : ι → Submodule R M) (c : ι → M)
    (hfin : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ N i) : ∃ x, ∀ i, x - c i ∈ N i := by
  classical
  have key : ∀ p : Set.range (fun i => (N i, c i)), ∃ i, (N i, c i) = (p : Submodule R M × M) :=
    fun p => p.property
  choose g hg using key
  have step : ∀ s : Finset (Set.range fun i => (N i, c i)), ∃ x : M,
      ∀ p ∈ s, x - (p : Submodule R M × M).2 ∈ (p : Submodule R M × M).1 := by
    intro s
    obtain ⟨x, hx⟩ := hfin (s.image g)
    exact ⟨x, fun p hp => by simpa [← hg p] using hx _ (Finset.mem_image_of_mem _ hp)⟩
  obtain ⟨x, hx⟩ := h _ _ _ step
  exact ⟨x, fun i => hx ⟨(N i, c i), ⟨i, rfl⟩⟩⟩

/-- **Zelinsky, Proposition 2** (discrete case): a homomorphic image of a linearly compact
module is linearly compact. -/
theorem IsLinearlyCompact.of_surjective (h : IsLinearlyCompact R M) (f : M →ₗ[R] M')
    (hf : Function.Surjective f) : IsLinearlyCompact R M' := by
  classical
  intro ι N c hfin
  choose c' hc' using fun i => hf (c i)
  have step : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c' i ∈ (N i).comap f := by
    intro s
    obtain ⟨y, hy⟩ := hfin s
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, fun i hi => Submodule.mem_comap.mpr (by simpa [hc' i] using hy i hi)⟩
  obtain ⟨x, hx⟩ := h.system (fun i => (N i).comap f) c' step
  exact ⟨f x, fun i => by simpa [hc' i] using (Submodule.mem_comap.mp (hx i))⟩

/-- **Zelinsky, Proposition 3** (discrete case): a submodule of a linearly compact module is
linearly compact.  (In the discrete topology every submodule is closed.) -/
theorem IsLinearlyCompact.of_le (h : IsLinearlyCompact R M) (P : Submodule R M) :
    IsLinearlyCompact R P := by
  classical
  intro ι N c hfin
  -- Adjoin the single extra congruence `x ≡ 0 [mod P]`, forcing the solution into `P`.
  have step : ∀ s : Finset (Option ι), ∃ x : M, ∀ i ∈ s,
      x - (Option.elim i 0 fun i => (c i : M)) ∈ Option.elim i P fun i => (N i).map P.subtype := by
    intro s
    obtain ⟨y, hy⟩ := hfin (s.filterMap id (by rintro a a' _ h h'; simp_all))
    refine ⟨(y : M), ?_⟩
    rintro (_ | i) hi
    · simp
    · exact Submodule.mem_map.mpr
        ⟨y - c i, hy i (by simpa [Finset.mem_filterMap] using hi), by simp⟩
  obtain ⟨x, hx⟩ := h.system _ _ step
  have hxP : x ∈ P := by simpa using hx none
  refine ⟨⟨x, hxP⟩, fun i => ?_⟩
  obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp (hx (some i))
  have hxy : (⟨x, hxP⟩ - c i : P) = y := Subtype.ext (by simpa using hy'.symm)
  rw [hxy]; exact hy

/-- A finitely solvable system whose cosets are **downward directed** (every two cosets contain
a common third) is automatically finitely solvable, so linear compactness applies.  This is the
form used to feed Zorn's lemma: a *chain* of cosets has a common point. -/
theorem IsLinearlyCompact.of_directed (h : IsLinearlyCompact R M) {ι : Type w}
    (N : ι → Submodule R M) (c : ι → M)
    (hdir : ∀ i j : ι, ∃ k, (c k - c i ∈ N i ∧ N k ≤ N i) ∧ (c k - c j ∈ N j ∧ N k ≤ N j)) :
    ∃ x, ∀ i, x - c i ∈ N i := by
  classical
  -- `k ⊑ i` means the coset of `k` is contained in the coset of `i`.
  have key : ∀ s : Finset ι, s.Nonempty → ∃ k, ∀ i ∈ s, c k - c i ∈ N i ∧ N k ≤ N i := by
    intro s
    induction s using Finset.induction with
    | empty => rintro ⟨_, h⟩; simp at h
    | insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · obtain ⟨k, hk, -⟩ := hdir a a
        exact ⟨k, by simpa using hk⟩
      · obtain ⟨k, hk⟩ := ih hs
        obtain ⟨m, hma, hmk⟩ := hdir a k
        refine ⟨m, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hma
        · obtain ⟨hki, hki'⟩ := hk i hi
          refine ⟨?_, hmk.2.trans hki'⟩
          have hsum : c m - c i = (c m - c k) + (c k - c i) := by abel
          rw [hsum]
          exact add_mem (hki' hmk.1) hki
  refine h.system N c fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := key s hs
    exact ⟨c k, fun i hi => (hk i hi).1⟩

/-- **Zelinsky's elementary remark** (§1, after the definition) combined with Proposition 2:
a quotient of a linearly compact ring by a two-sided ideal is again a linearly compact ring.

The remark is that if `A` is a closed ideal with `A • M = 0` then the closed `R`-linear varieties
in `M` coincide with the closed `R ⧸ A`-linear varieties, so linear compactness over `R` and over
`R ⧸ A` are the same condition.  Here that is `Submodule.restrictScalars`. -/
theorem IsLinearlyCompact.quotient {R : Type u} [Ring R] (h : IsLinearlyCompact R R)
    (I : Ideal R) [I.IsTwoSided] : IsLinearlyCompact (R ⧸ I) (R ⧸ I) := by
  have h1 : IsLinearlyCompact R (R ⧸ I) := h.of_surjective I.mkQ (Submodule.mkQ_surjective I)
  have : IsScalarTower R (R ⧸ I) (R ⧸ I) := ⟨by
    rintro r ⟨x⟩ ⟨y⟩
    change Ideal.Quotient.mk I (r * x * y) = Ideal.Quotient.mk I (r * (x * y))
    rw [mul_assoc]⟩
  intro ι N c hfin
  exact h1.system (fun i => (N i).restrictScalars R) c hfin

/-! ## Finite direct sums, and matrix rings

Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90, §2: a **finite**
direct sum of linearly compact modules is linearly compact.  (The infinite product statement is
about the *product* topology and is false in the discrete setting used here — see
`not_MP6_P170`.)

Together with the observation that *every* left ideal of `Mₙ(R)` is in particular an
`R`-submodule of `Mₙ(R)` (`IsLinearlyCompact.of_restrictScalars`, using
`IsScalarTower R Mₙ(R) Mₙ(R)`), this gives linear compactness of matrix rings with no Morita
theory and no corner machinery. -/

/-- Linear compactness only gets *easier* when the ring of scalars grows: a system of congruences
over `S` is in particular one over the subring of scalars `R`, since `Submodule.restrictScalars`
does not change the underlying set. -/
theorem IsLinearlyCompact.of_restrictScalars {S : Type*} [Ring S] [Module S M] [SMul R S]
    [IsScalarTower R S M] (h : IsLinearlyCompact R M) : IsLinearlyCompact S M :=
  fun ι N c hfin => h ι (fun i => (N i).restrictScalars R) c hfin

/-- A subsingleton module is linearly compact: `x = 0` solves every system. -/
theorem IsLinearlyCompact.of_subsingleton [Subsingleton M] : IsLinearlyCompact R M :=
  fun _ N c _ => ⟨0, fun i => by
    rw [Subsingleton.elim (0 - c i) (0 : M)]; exact (N i).zero_mem⟩

/-- **Zelinsky, §2**: a *finite* direct sum of linearly compact modules is linearly compact.  This
is the binary case; `IsLinearlyCompact.funFin` iterates it.

Proof: replace the system `x ≡ c i (mod N i)` by the *directed* system indexed by `Finset ι`, with
moduli `P s = ⨅ i ∈ s, N i` and cosets `d s` a solution of the finite subsystem `s`.  Solve the
second coordinate first (pushing `P s` forward along `snd`), then, with `y` fixed, solve the first
coordinate (pulling `P s` back along `inl`); directedness in both steps is witnessed by `s ∪ t`. -/
theorem IsLinearlyCompact.prod (hM : IsLinearlyCompact R M) (hM' : IsLinearlyCompact R M') :
    IsLinearlyCompact R (M × M') := by
  classical
  intro ι N c hfin
  choose d hd using hfin
  set P : Finset ι → Submodule R (M × M') := fun s => ⨅ i ∈ s, N i with hPdef
  have hmemP : ∀ (s : Finset ι) (x : M × M'), x ∈ P s ↔ ∀ i ∈ s, x ∈ N i := by
    intro s x; simp [hPdef, Submodule.mem_iInf]
  have hPle : ∀ {s t : Finset ι}, s ⊆ t → P t ≤ P s := by
    intro s t hst x hx
    rw [hmemP] at hx ⊢
    exact fun i hi => hx i (hst hi)
  have hdd : ∀ {s t : Finset ι}, s ⊆ t → d t - d s ∈ P s := by
    intro s t hst
    rw [hmemP]
    intro i hi
    have he : d t - d s = (d t - c i) - (d s - c i) := by abel
    rw [he]
    exact sub_mem (hd t i (hst hi)) (hd s i hi)
  -- Second coordinate.
  have hdir2 : ∀ s t : Finset ι, ∃ k : Finset ι,
      ((d k).2 - (d s).2 ∈ (P s).map (LinearMap.snd R M M') ∧
        (P k).map (LinearMap.snd R M M') ≤ (P s).map (LinearMap.snd R M M')) ∧
      ((d k).2 - (d t).2 ∈ (P t).map (LinearMap.snd R M M') ∧
        (P k).map (LinearMap.snd R M M') ≤ (P t).map (LinearMap.snd R M M')) := by
    intro s t
    exact ⟨s ∪ t,
      ⟨⟨d (s ∪ t) - d s, hdd Finset.subset_union_left, rfl⟩,
        Submodule.map_mono (hPle Finset.subset_union_left)⟩,
      ⟨⟨d (s ∪ t) - d t, hdd Finset.subset_union_right, rfl⟩,
        Submodule.map_mono (hPle Finset.subset_union_right)⟩⟩
  obtain ⟨y, hy⟩ := hM'.of_directed _ _ hdir2
  have hex : ∀ s : Finset ι, ∃ q : M × M', q ∈ P s ∧ q.2 = y - (d s).2 := by
    intro s
    obtain ⟨q, hq, hq2⟩ := Submodule.mem_map.mp (hy s)
    exact ⟨q, hq, hq2⟩
  choose q hq hq2 using hex
  set a : Finset ι → M := fun s => (d s).1 + (q s).1 with hadef
  have hkey : ∀ s : Finset ι, ((a s, y) : M × M') - d s = q s := by
    intro s
    have h1 : (((a s, y) : M × M') - d s).1 = (q s).1 := by
      change (d s).1 + (q s).1 - (d s).1 = (q s).1
      abel
    have h2 : (((a s, y) : M × M') - d s).2 = (q s).2 := by
      change y - (d s).2 = (q s).2
      rw [hq2 s]
    exact Prod.ext h1 h2
  -- First coordinate.
  have hmain : ∀ {s t : Finset ι}, s ⊆ t →
      a t - a s ∈ (P s).comap (LinearMap.inl R M M') := by
    intro s t hst
    have h1 : ((a t, y) : M × M') - d t ∈ P t := by rw [hkey t]; exact hq t
    have h3 : ((a s, y) : M × M') - d s ∈ P s := by rw [hkey s]; exact hq s
    have heq : (LinearMap.inl R M M') (a t - a s)
        = (((a t, y) : M × M') - d t) + (d t - d s) - (((a s, y) : M × M') - d s) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [Submodule.mem_comap, heq]
    exact sub_mem (add_mem (hPle hst h1) (hdd hst)) h3
  have hdir1 : ∀ s t : Finset ι, ∃ k : Finset ι,
      (a k - a s ∈ (P s).comap (LinearMap.inl R M M') ∧
        (P k).comap (LinearMap.inl R M M') ≤ (P s).comap (LinearMap.inl R M M')) ∧
      (a k - a t ∈ (P t).comap (LinearMap.inl R M M') ∧
        (P k).comap (LinearMap.inl R M M') ≤ (P t).comap (LinearMap.inl R M M')) := by
    intro s t
    exact ⟨s ∪ t,
      ⟨hmain Finset.subset_union_left, Submodule.comap_mono (hPle Finset.subset_union_left)⟩,
      ⟨hmain Finset.subset_union_right, Submodule.comap_mono (hPle Finset.subset_union_right)⟩⟩
  obtain ⟨x, hx⟩ := hM.of_directed _ _ hdir1
  have hsol : ∀ s : Finset ι, ((x, y) : M × M') - d s ∈ P s := by
    intro s
    have h1 : (LinearMap.inl R M M') (x - a s) ∈ P s := hx s
    have h2 : ((a s, y) : M × M') - d s ∈ P s := by rw [hkey s]; exact hq s
    have heq : ((x, y) : M × M') - d s
        = (LinearMap.inl R M M') (x - a s) + (((a s, y) : M × M') - d s) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [heq]
    exact add_mem h1 h2
  refine ⟨(x, y), fun i => ?_⟩
  have h1 : ((x, y) : M × M') - d {i} ∈ N i :=
    (hmemP _ _).mp (hsol {i}) i (Finset.mem_singleton_self i)
  have h2 : d {i} - c i ∈ N i := hd {i} i (Finset.mem_singleton_self i)
  have heq : ((x, y) : M × M') - c i = (((x, y) : M × M') - d {i}) + (d {i} - c i) := by abel
  rw [heq]
  exact add_mem h1 h2

/-- A finite power of a linearly compact module is linearly compact (Zelinsky, §2), by induction
on `n` through `IsLinearlyCompact.prod` and `Fin.consLinearEquiv`. -/
theorem IsLinearlyCompact.funFin (h : IsLinearlyCompact R M) (n : ℕ) :
    IsLinearlyCompact R (Fin n → M) := by
  induction n with
  | zero => exact IsLinearlyCompact.of_subsingleton
  | succ n ih =>
      exact (h.prod ih).of_surjective
        (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => M)).toLinearMap
        (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => M)).surjective

/-- `Mₙ(R)` is linearly compact **as an `R`-module** whenever `R` is: it is a finite power of `R`
(Zelinsky, §2). -/
theorem IsLinearlyCompact.matrixModule {R : Type u} [Ring R] (h : IsLinearlyCompact R R) (n : ℕ) :
    IsLinearlyCompact R (Matrix (Fin n) (Fin n) R) :=
  ((h.funFin n).funFin n).of_surjective (Matrix.ofLinearEquiv R).toLinearMap
    (Matrix.ofLinearEquiv R).surjective

/-- **A matrix ring over a linearly compact ring is linearly compact.**

Classically this is "linear compactness is Morita invariant" (Müller, *Linear compactness and
Morita duality*, J. Algebra **16** (1970) 60–66), but no Morita theory is needed: every *left ideal*
of `A = Mₙ(R)` is in particular an `R`-submodule of `A` (`IsScalarTower R A A`, i.e.
`(r • M) * N = r • (M * N)`), so linear compactness of `A` as an `R`-module — which is Zelinsky's
finite-direct-sum theorem, `IsLinearlyCompact.matrixModule` — already implies linear compactness of
`A` over itself. -/
theorem IsLinearlyCompact.matrixSelf {R : Type u} [Ring R] (h : IsLinearlyCompact R R) (n : ℕ) :
    IsLinearlyCompact (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) :=
  (h.matrixModule n).of_restrictScalars

end DartLean
