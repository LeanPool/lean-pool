/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.NakayamaPermutation
public import LeanPool.Dart.Proofs.CSContinuous.QuasiContinuousSemiperfect
public import LeanPool.Dart.Proofs.ChainConditions.PFSymmetry

/-!
# The Nakayama permutation for semiperfect quasi-continuous rings (N&Y Lemma 4.11 (4))

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), **Lemma 4.11 (4)**:
a semiperfect, left continuous ring with essential left socle is **left Kasch**.  Everything
here is left-handed, so the right-Kasch instance used by `LOG_000198` / `LOG_000199` is this
theorem read in `Rᵐᵒᵖ`.

The counting argument is the same one as in `DartLean/Slop/Injectivity/NakayamaPermutation.lean` —
    which
proves the *self-injective* case — but the injective-hull input is replaced by two things that
`DartLean/Slop/CSContinuous/QuasiContinuousSemiperfect.lean` already provides for a left
    quasi-continuous
(`IsAnnSplitRing`) ring:

* `QuasiContinuousSemiperfect.not_disjoint_of_isPrimitiveIdempotent` — `Se` is **uniform** for a
    primitive idempotent `e`;
* `QuasiContinuousSemiperfect.exists_mul_eq_of_annSplit_principal` — the **principal relative
    injectivity** of N&Y Theorem
  1.33 / Mohamed–Müller Proposition 2.10.

Together with `J ⊆ Z(_SS)` (from N&Y Theorem 4.27, `isSemiperfectRing_and_jacobson_le_singular`)
these make the map `Se ↦ soc(Se)` injective on isomorphism classes of principal indecomposables
(`nonempty_quotTopKernel_equiv_of_socle`), which by finiteness is the Nakayama permutation.

The socles are produced from *semiartinianness*, which for a left perfect ring comes from the
T-nilpotency of `J` (`exists_isSimpleModule_le_of_isRightTNilpotent`).
-/

@[expose] public section



universe u v

namespace DartLean

namespace NakayamaKasch

/-! ### Semiartinianness from T-nilpotency of the radical -/

section TNilpotent

variable {A : Type u} [Ring A]

/-- `revProd a n = a n * a (n-1) * ⋯ * a 0`. -/
def revProd (a : ℕ → A) : ℕ → A
  | 0 => a 0
  | n + 1 => a (n + 1) * revProd a n

/-- **Right T-nilpotence** of an ideal, spelled with `revProd`: for every sequence `a` in `J`
some reversed initial product `a n * ⋯ * a 0` vanishes.  (`DartLean.IsLeftTNilpotent` is the
mirror statement, with the product taken in index order.) -/
def IsRightTNilpotent (J : Ideal A) : Prop :=
  ∀ a : ℕ → A, (∀ i, a i ∈ J) → ∃ n : ℕ, revProd a n = 0

/-- A module killed by `J` over a ring with `A ⧸ J` semisimple is a semisimple `A`-module, so a
nonzero such submodule contains a simple submodule. -/
theorem exists_isSimpleModule_le_of_jacobson_smul_eq_bot
    [IsSemisimpleRing (A ⧸ Ring.jacobson A)] {M : Type v} [AddCommGroup M] [Module A M]
    {N : Submodule A M} (hN : N ≠ ⊥) (hJN : (Ring.jacobson A) • N = ⊥) :
    ∃ S : Submodule A M, S ≤ N ∧ S ≠ ⊥ ∧ IsSimpleModule A ↥S := by
  have htor : Module.IsTorsionBySet A ↥N ((Ring.jacobson A : Ideal A) : Set A) := by
    intro y a
    have hmem : (a : A) • (y : M) ∈ (Ring.jacobson A) • N := Submodule.smul_mem_smul a.property
      y.property
    rw [hJN, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  let _ := htor.module
  have _hss : IsSemisimpleModule A ↥N :=
    (htor.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  have _hnt : Nontrivial ↥N := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨S₀, hS₀⟩ := IsSemisimpleModule.exists_simple_submodule A ↥N
  have hS₀0 : S₀ ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial A _)
  refine ⟨S₀.map N.subtype, Submodule.map_subtype_le N S₀, ?_, ?_⟩
  · intro hcon
    refine hS₀0 (Submodule.eq_bot_iff _ |>.mpr fun z hz => ?_)
    have hmem : ((z : ↥N) : M) ∈ S₀.map N.subtype := ⟨z, hz, rfl⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · exact IsSimpleModule.congr (Submodule.equivMapOfInjective N.subtype N.injective_subtype S₀).symm

/-- **Semiartinianness** (N&Y Lemma B.31 / Theorem B.32, (2) ⟹ (3)): if `A ⧸ J` is semisimple and
`J` is right T-nilpotent, then every nonzero submodule of every `A`-module contains a **simple**
submodule.

If `L` contained no simple submodule then no `0 ≠ v ∈ L` could be killed by `J` (otherwise `A v`
is a nonzero module over the semisimple `A ⧸ J`), so a sequence `a₀, a₁, … ∈ J` with
`aₙ ⋯ a₀ • v ≠ 0` for every `n` can be chosen, contradicting T-nilpotency. -/
theorem exists_isSimpleModule_le_of_isRightTNilpotent
    [IsSemisimpleRing (A ⧸ Ring.jacobson A)] (hT : IsRightTNilpotent (Ring.jacobson A))
    {M : Type v} [AddCommGroup M] [Module A M] {L : Submodule A M} (hL : L ≠ ⊥) :
    ∃ S : Submodule A M, S ≤ L ∧ S ≠ ⊥ ∧ IsSimpleModule A ↥S := by
  classical
  by_contra hcon
  push Not at hcon
  -- No nonzero element of `L` is killed by `J`.
  have hstep : ∀ v : M, v ∈ L → v ≠ 0 → ∃ a : A, a ∈ Ring.jacobson A ∧ a • v ≠ 0 := by
    intro v hvL hv0
    by_contra hno
    push Not at hno
    have hNL : Submodule.span A {v} ≤ L := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hvL
    have hvN : v ∈ Submodule.span A {v} := Submodule.mem_span_singleton_self v
    have hN0 : Submodule.span A {v} ≠ ⊥ := by
      intro h
      rw [h, Submodule.mem_bot] at hvN
      exact hv0 hvN
    have hJN : (Ring.jacobson A) • Submodule.span A {v} = ⊥ := by
      refine Submodule.eq_bot_iff _ |>.mpr fun x hx => ?_
      refine Submodule.smul_induction_on hx ?_ (fun y z hy hz => by rw [hy, hz, add_zero])
      intro b hb y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_smul]
      exact hno _ (Ideal.mul_mem_right _ _ hb)
    obtain ⟨S, hSN, hS0, hSs⟩ := exists_isSimpleModule_le_of_jacobson_smul_eq_bot hN0 hJN
    exact hcon S (hSN.trans hNL) hS0 hSs
  obtain ⟨v₀, hv₀L, hv₀0⟩ := (Submodule.ne_bot_iff L).mp hL
  -- A total choice function for the descent step.
  have hchoice : ∀ v : M, ∃ a : A, a ∈ Ring.jacobson A ∧ (v ∈ L → v ≠ 0 → a • v ≠ 0) := by
    intro v
    by_cases h : v ∈ L ∧ v ≠ 0
    · obtain ⟨a, ha, ha0⟩ := hstep v h.1 h.2
      exact ⟨a, ha, fun _ _ => ha0⟩
    · exact ⟨0, Submodule.zero_mem _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hgJ hg using hchoice
  -- `w n` is the `n`-th descendant of `v₀`.
  obtain ⟨w, hwz, hws0⟩ : ∃ w : ℕ → M, w 0 = v₀ ∧ ∀ n, w (n + 1) = g (w n) • w n :=
    ⟨fun n => Nat.rec v₀ (fun _ x => g x • x) n, rfl, fun _ => rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → A, ∀ k, a k = g (w k) := ⟨fun k => g (w k), fun _ => rfl⟩
  have hws : ∀ n, w (n + 1) = a n • w n := by intro n; rw [hadef]; exact hws0 n
  have hwL : ∀ n, w n ∈ L := by
    intro n
    induction n with
    | zero => rw [hwz]; exact hv₀L
    | succ n ih => rw [hws]; exact L.smul_mem _ ih
  have hw0 : ∀ n, w n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [hwz]; exact hv₀0
    | succ n ih => rw [hws, hadef]; exact hg (w n) (hwL n) ih
  have hprod : ∀ n, w (n + 1) = revProd a n • v₀ := by
    intro n
    induction n with
    | zero => rw [hws, hwz]; rfl
    | succ n ih =>
        have hstepr : revProd a (n + 1) • v₀ = a (n + 1) • (revProd a n • v₀) := by
          rw [show revProd a (n + 1) = a (n + 1) * revProd a n from rfl, mul_smul]
        rw [hstepr, ← ih]
        exact hws (n + 1)
  obtain ⟨n, hn⟩ := hT a (fun i => by rw [hadef]; exact hgJ _)
  exact hw0 (n + 1) (by rw [hprod n, hn, zero_smul])

/-- The forward product `g 0 * g 1 * ⋯ * g n`, the shape `IsLeftTNilpotent` uses. -/
def fwdProd (g : ℕ → A) : ℕ → A
  | 0 => g 0
  | n + 1 => fwdProd g n * g (n + 1)

theorem fwdProd_eq_prod (g : ℕ → A) (n : ℕ) :
    fwdProd g n = (List.ofFn (fun i : Fin (n + 1) => g i)).prod := by
  induction n with
  | zero => simp [fwdProd]
  | succ n ih =>
      rw [show fwdProd g (n + 1) = fwdProd g n * g (n + 1) from rfl, ih,
        List.ofFn_succ' (fun i : Fin (n + 2) => g (i : ℕ)), List.prod_concat]
      simp

end TNilpotent

section OpTNilpotent

variable {R : Type u} [Ring R]

/-- **T-nilpotence flips sides under `op`**: `J(R)` left T-nilpotent (`P82.left`'s second
component) makes `J(Rᵐᵒᵖ)` right T-nilpotent, which is what
`exists_isSimpleModule_le_of_isRightTNilpotent` consumes for *right* `R`-modules. -/
theorem isRightTNilpotent_op_of_isLeftTNilpotent (h : IsLeftTNilpotent (Ring.jacobson R)) :
    IsRightTNilpotent (Ring.jacobson (Rᵐᵒᵖ)) := by
  intro a ha
  have hgJ : ∀ i, (a i).unop ∈ Ring.jacobson R := fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using ha i)
  obtain ⟨n, hn⟩ := h (fun i => (a i).unop) hgJ
  refine ⟨n, ?_⟩
  have key : ∀ m : ℕ, revProd a m = MulOpposite.op (fwdProd (fun i => (a i).unop) m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        change a (m + 1) * revProd a m = _
        rw [ih, show fwdProd (fun i => (a i).unop) (m + 1)
              = fwdProd (fun i => (a i).unop) m * (a (m + 1)).unop from rfl,
          MulOpposite.op_mul]
        rfl
  rw [key n, fwdProd_eq_prod, hn, MulOpposite.op_zero]

end OpTNilpotent



/-! ### Local idempotents have maximal top kernels -/

section Counting

variable {S : Type u} [Ring S]

/-- For a **local** idempotent `e`, `Se/Je` is simple, i.e. `topKernel S e` is a maximal left
ideal (`IsLocalIdempotent.isAtom_span_quotient`). -/
theorem isMaximal_topKernel_of_isLocalIdempotent {e : S} (he : IsLocalIdempotent e) :
    (topKernel S e).IsMaximal :=
  isMaximal_topKernel (isSimpleModule_iff_isAtom.mpr he.isAtom_span_quotient)

/-- **`Se` has a simple essential socle** for a primitive idempotent `e` of a left
quasi-continuous ring in which every nonzero left ideal contains a simple one: `Se` is uniform
(`QuasiContinuousSemiperfect.not_disjoint_of_isPrimitiveIdempotent`), so any simple submodule is
    essential in it. -/
theorem exists_isSimpleModule_isEssentialIn_span (h : IsAnnSplitRing S) {e : S}
    (hp : TauCeti.IsPrimitiveIdempotent e)
    (hsoc : ∀ L : Ideal S, L ≠ ⊥ → ∃ N : Ideal S, N ≤ L ∧ N ≠ ⊥ ∧ IsSimpleModule S ↥N) :
    ∃ N : Ideal S, IsSimpleModule S ↥N ∧ IsEssentialIn N (Ideal.span {e}) := by
  have hne : (Ideal.span {e} : Ideal S) ≠ ⊥ := by
    intro hcon
    have hmem : e ∈ (Ideal.span {e} : Ideal S) := Ideal.subset_span rfl
    rw [hcon, Submodule.mem_bot] at hmem
    exact hp.ne_zero hmem
  obtain ⟨N, hNle, hN0, hNs⟩ := hsoc _ hne
  refine ⟨N, hNs, hNle, fun K hKle hK0 hcon => ?_⟩
  exact QuasiContinuousSemiperfect.not_disjoint_of_isPrimitiveIdempotent h hp hNle hKle hN0 hK0
    (disjoint_iff.mpr hcon)

/-- **The Nakayama step** (N&Y Lemma 4.11 (4), the injectivity half).  If the simple essential
socle `N` of `Se` is isomorphic to a simple left ideal `N' ≤ Sf` with `f e = 0`, then the *tops*
`Se/Je` and `Sf/Jf` are isomorphic.

The principal relative injectivity of a left quasi-continuous ring
(`QuasiContinuousSemiperfect.exists_mul_eq_of_annSplit_principal`) extends the isomorphism `N ≅
    N'` to right multiplication
by `u = e c f`; it is injective on `Se` because `N` is essential there, so `u ∉ J` (otherwise
`l(u)` would be essential and meet `Se`), and therefore `x ↦ x u` induces a nonzero — hence
bijective — map between the two simple tops. -/
theorem nonempty_quotTopKernel_equiv_of_socle (h : IsAnnSplitRing S)
    (hJZ : ∀ a ∈ Ring.jacobson S, IsEssential (leftAnnihilator {a}))
    {e f : S} (hei : IsIdempotentElem e) (hfi : IsIdempotentElem f) (he0 : e ≠ 0)
    (hfe : f * e = 0)
    (hemax : (topKernel S e).IsMaximal) (hfmax : (topKernel S f).IsMaximal)
    {N N' : Ideal S} (hNs : IsSimpleModule S ↥N) (hNe : IsEssentialIn N (Ideal.span {e}))
    (hN'le : N' ≤ Ideal.span {f}) (σ : ↥N ≃ₗ[S] ↥N') :
    Nonempty ((S ⧸ topKernel S e) ≃ₗ[S] (S ⧸ topKernel S f)) := by
  have hNatom : IsAtom N := isSimpleModule_iff_isAtom.mp hNs
  obtain ⟨k, hkN, hk0⟩ := (Submodule.ne_bot_iff N).mp hNatom.1
  have hke : k * e = k := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hNe.le hkN)
  set κ : ↥N := ⟨k, hkN⟩ with hκ
  set k' : S := ((σ κ : ↥N') : S) with hk'
  have hk'0 : k' ≠ 0 := by
    intro hcon
    have h1 : σ κ = 0 := Subtype.ext hcon
    have h2 : κ = 0 := by
      have := congrArg σ.symm h1
      simpa using this
    exact hk0 (congrArg Subtype.val h2)
  have hk'f : k' ∈ (Ideal.span {f} : Ideal S) := hN'le (σ κ).property
  have hk'e : k' * e = 0 := by
    have hff : k' * f = k' := (TauCeti.mem_span_singleton_iff_mul_eq_self hfi).mp hk'f
    rw [← hff, mul_assoc, hfe, mul_zero]
  have hann : ∀ s : S, s * k = 0 → s * k' = 0 := by
    intro s hs
    have h1 : s • κ = 0 := Subtype.ext (by simpa [hκ, smul_eq_mul] using hs)
    have h2 : s • (σ κ) = 0 := by rw [← map_smul, h1, map_zero]
    have := congrArg (Subtype.val) h2
    simpa [hk', smul_eq_mul] using this
  obtain ⟨c, hc⟩ := QuasiContinuousSemiperfect.exists_mul_eq_of_annSplit_principal h hei hke hk'e
    hann
  set u : S := e * c * f with hu
  have huf : u * f = u := by
    have h0 : u * f = e * c * (f * f) := by rw [hu]; noncomm_ring
    rw [h0, hfi.eq]
  have hku : k * u = k' := by
    have h1 : k * u = k * e * c * f := by rw [hu]; noncomm_ring
    rw [h1, hke, ← hc]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hfi).mp hk'f
  -- `l(u) ⊓ Se = 0`
  have hdisj : ∀ x : S, x * e = x → x * u = 0 → x = 0 := by
    intro x hxe hxu
    by_contra hx0
    have hspan : (Ideal.span {x} : Ideal S) ≤ Ideal.span {e} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mpr hxe
    have hspan0 : (Ideal.span {x} : Ideal S) ≠ ⊥ := by
      intro hcon
      have hmem : x ∈ (Ideal.span {x} : Ideal S) := Ideal.subset_span rfl
      rw [hcon, Submodule.mem_bot] at hmem
      exact hx0 hmem
    obtain ⟨y, ⟨hyN, hyx⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hNe.2 _ hspan hspan0)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hyx
    have hyu : y * u = 0 := by rw [← hs, mul_assoc, hxu, mul_zero]
    have hyspan : (Ideal.span {y} : Ideal S) = N := by
      by_contra hne'
      have hlt : (Ideal.span {y} : Ideal S) < N :=
        lt_of_le_of_ne (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hyN) hne'
      have hbot := hNatom.2 _ hlt
      have hmem : y ∈ (Ideal.span {y} : Ideal S) := Ideal.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact hy0 hmem
    have hkmem : k ∈ (Ideal.span {y} : Ideal S) := hyspan ▸ hkN
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hkmem
    have : k * u = 0 := by rw [← ht, mul_assoc, hyu, mul_zero]
    rw [hku] at this
    exact hk'0 this
  have hspane0 : (Ideal.span {e} : Ideal S) ≠ ⊥ := by
    intro hcon
    have hmem : e ∈ (Ideal.span {e} : Ideal S) := Ideal.subset_span rfl
    rw [hcon, Submodule.mem_bot] at hmem
    exact he0 hmem
  have huJ : u ∉ Ring.jacobson S := by
    intro hmem
    obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ :=
      (Submodule.ne_bot_iff _).mp (hJZ u hmem (Ideal.span {e}) hspane0)
    exact hx0 (hdisj x ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hx2)
      (mem_leftAnnihilator_singleton.mp hx1))
  -- the induced map on tops
  set θ : S →ₗ[S] (S ⧸ topKernel S f) :=
    (topKernel S f).mkQ ∘ₗ (LinearMap.toSpanSingleton S S u) with hθ
  have hθapp : ∀ x : S, θ x = Submodule.Quotient.mk (x * u) := by
    intro x; rfl
  have hfsimple : IsSimpleModule S (S ⧸ topKernel S f) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hfmax)
  have hθ1 : θ 1 ≠ 0 := by
    rw [hθapp, Ne, Submodule.Quotient.mk_eq_zero]
    intro hcon
    exact huJ (by simpa [huf] using mem_topKernel.mp hcon)
  have hle : topKernel S e ≤ LinearMap.ker θ := by
    intro x hx
    have hxe : x * e ∈ Ring.jacobson S := mem_topKernel.mp hx
    rw [LinearMap.mem_ker, hθapp, Submodule.Quotient.mk_eq_zero, mem_topKernel]
    have : x * u * f = (x * e) * (c * f * f) := by rw [hu]; noncomm_ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hxe
  have hkerne : LinearMap.ker θ ≠ ⊤ := by
    intro hcon
    exact hθ1 (by
      have : (1 : S) ∈ LinearMap.ker θ := hcon ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp this)
  have hker : LinearMap.ker θ = topKernel S e := (hemax.eq_of_le hkerne hle).symm
  have hrange : LinearMap.range θ = ⊤ := by
    have := hfsimple
    rcases eq_bot_or_eq_top (LinearMap.range θ) with hb | ht
    · exact absurd (by
        have : θ 1 ∈ LinearMap.range θ := ⟨1, rfl⟩
        rw [hb, Submodule.mem_bot] at this
        exact this) hθ1
    · exact ht
  exact ⟨hker ▸ LinearMap.quotKerEquivOfSurjective θ (LinearMap.range_eq_top.mp hrange)⟩

/-! ### The Nakayama permutation and the Kasch condition -/

/-- The **principal indecomposable decomposition** of a left quasi-continuous, I-finite ring in
which monomorphisms `_SS → _SS` are epic: `1 = ∑ eᵢ` with the `eᵢ` orthogonal *primitive* (hence,
by N&Y Lemma 4.26, *local*) idempotents, so each `S eᵢ` has a simple top. -/
theorem exists_completeOrthogonalIdempotents_primitive (h : IsAnnSplitRing S)
    (hfin : OrthogonallyFinite S) (hco : P83.left S) :
    ∃ (n : ℕ) (e : Fin n → S), CompleteOrthogonalIdempotents e ∧
      (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧ (∀ i, (topKernel S (e i)).IsMaximal) := by
  classical
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one hfin
  refine ⟨l.length, fun i => l.get i, ?_, fun i => hprim _ (l.get_mem i), fun i => ?_⟩
  · refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_get.mp hpw i j hlt).1
      · exact (List.pairwise_iff_get.mp hpw j i hgt).2
    · have hs : ∑ i, l.get i = l.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      rw [hs, hsum]
  · exact isMaximal_topKernel_of_isLocalIdempotent
      (QuasiContinuousSemiperfect.isLocalIdempotent_of_isPrimitiveIdempotent_of_p83 h hco (hprim _
        (l.get_mem i)))

/-- **A semiperfect ring has only finitely many simple left modules**, listed as the tops
`S ⧸ topKernel S (e i)` of the principal indecomposables. -/
theorem exists_finite_simple_classification (h : IsAnnSplitRing S)
    (hfin : OrthogonallyFinite S) (hco : P83.left S) :
    ∃ (n : ℕ) (m : Fin n → Ideal S), ∀ (M : Type u) [AddCommGroup M] [Module S M],
      IsSimpleModule S M → ∃ i, Nonempty ((S ⧸ m i) ≃ₗ[S] M) := by
  obtain ⟨n, e, hcoi, -, hmax⟩ := exists_completeOrthogonalIdempotents_primitive h hfin hco
  exact ⟨n, fun i => topKernel S (e i), fun M _ _ hM =>
    exists_linearEquiv_quotient_topKernel hcoi hmax M⟩

/-- **Nicholson–Yousif, Lemma 4.11 (4)** (left-handed): a **left quasi-continuous**, **I-finite**
ring in which monomorphisms `_SS → _SS` are epic and every nonzero left ideal contains a simple
one is **left Kasch**.

By N&Y Theorem 4.27 the ring is semiperfect with `J ⊆ Z(_SS)`, so `1 = ∑ eᵢ` splits into local
idempotents with `S eᵢ` uniform; the socle `Sᵢ = soc(S eᵢ)` is therefore simple and essential in
`S eᵢ`.  Every simple module is a top `S eᵢ / J eᵢ`, so `Sᵢ ≅ S ⧸ topKernel S (e (φ i))` for some
`φ i`, and `nonempty_quotTopKernel_equiv_of_socle` shows `φ` is injective on isomorphism classes
of tops.  Finiteness (`exists_rel_of_finite`) upgrades that to surjectivity: **every** simple
left module is isomorphic to one of the socles `Sᵢ ≤ _SS`, which is the Kasch condition. -/
theorem p81_left_of_annSplit (h : IsAnnSplitRing S) (hfin : OrthogonallyFinite S)
    (hco : P83.left S)
    (hsoc : ∀ L : Ideal S, L ≠ ⊥ → ∃ N : Ideal S, N ≤ L ∧ N ≠ ⊥ ∧ IsSimpleModule S ↥N) :
    P81.left S := by
  classical
  obtain ⟨-, -, hJZ⟩ :=
    QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular h hfin hco
  obtain ⟨n, e, hcoi, hprimi, hmax⟩ := exists_completeOrthogonalIdempotents_primitive h hfin hco
  choose N hNs hNe using fun i => exists_isSimpleModule_isEssentialIn_span h (hprimi i) hsoc
  have hφex : ∀ i, ∃ k, Nonempty ((S ⧸ topKernel S (e k)) ≃ₗ[S] ↥(N i)) := by
    intro i
    have := hNs i
    exact exists_linearEquiv_quotient_topKernel hcoi hmax ↥(N i)
  choose φ hφ using hφex
  set r : Fin n → Fin n → Prop := fun i j =>
    Nonempty ((S ⧸ topKernel S (e i)) ≃ₗ[S] (S ⧸ topKernel S (e j))) with hrdef
  have hr : Equivalence r :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨t⟩ => ⟨t.symm⟩, fun ⟨t⟩ ⟨t'⟩ => ⟨t.trans t'⟩⟩
  have hkey : ∀ i j, r (φ i) (φ j) → r i j := by
    intro i j hrij
    by_cases hij : i = j
    · subst hij; exact hr.refl i
    · obtain ⟨fi⟩ := hφ i
      obtain ⟨fj⟩ := hφ j
      obtain ⟨t⟩ := hrij
      exact nonempty_quotTopKernel_equiv_of_socle h hJZ (hcoi.idem i) (hcoi.idem j)
        (hprimi i).ne_zero (hcoi.ortho (Ne.symm hij)) (hmax i) (hmax j)
        (hNs i) (hNe i) (hNe j).le (fi.symm.trans (t.trans fj))
  refine p81_left_of_forall_isMaximal_ann ?_
  intro m hm
  have hmsimple : IsSimpleModule S (S ⧸ m) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm)
  obtain ⟨k, ⟨fk⟩⟩ := exists_linearEquiv_quotient_topKernel hcoi hmax (S ⧸ m)
  obtain ⟨i, ⟨g⟩⟩ := exists_rel_of_finite hr φ hkey k
  obtain ⟨fi⟩ := hφ i
  set F : (S ⧸ m) ≃ₗ[S] ↥(N i) := fk.symm.trans (g.symm.trans fi) with hF
  refine ⟨(F (Submodule.Quotient.mk 1) : S), ?_, fun x hx => ?_⟩
  · intro hc
    have h0 : F (Submodule.Quotient.mk (1 : S)) = 0 := Subtype.ext hc
    have h1 : (Submodule.Quotient.mk (1 : S) : S ⧸ m) = 0 := by
      have h2 : F (Submodule.Quotient.mk (1 : S)) = F 0 := by rw [h0, map_zero]
      exact F.injective h2
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  · have hxm : x • (Submodule.Quotient.mk (1 : S) : S ⧸ m) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact hx
    have h2 : F (x • (Submodule.Quotient.mk (1 : S) : S ⧸ m)) = 0 := by rw [hxm, map_zero]
    rw [map_smul] at h2
    have h3 := congrArg (Subtype.val) h2
    simpa using h3

end Counting

end NakayamaKasch

end DartLean
