/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P75.Def

/-! # Database of Ring Theory logic entry 000172 -/

@[expose] public section

universe u

namespace DartLean


variable {R : Type u} [Ring R]

/-- DART `LOG_000172`: *"ring is commutative AND ring is von Neumann regular ↔ ring is V ring on
the left and right AND ring is commutative"*.

`P1` is commutativity, `P14` is von Neumann regularity (`∀ x, ∃ y, x = x * y * x`), `P75` is the
V-ring condition "the Jacobson radical of every module is zero", spelled as
`sInf {N : Submodule R M | IsCoatom N} = ⊥`.

Since commutativity appears on *both* sides, the content is the classical fact that a commutative
ring is von Neumann regular iff it is a V ring (Kaplansky; see e.g. Lam, *Lectures on Modules and
Rings*, §3).

* `→` (commutative vNr ⟹ V ring). Let `M` be a module and `0 ≠ x ∈ M`. The annihilator of `x` is
  a proper ideal, so it sits inside a maximal ideal `m`. Von Neumann regularity gives
  `x ∉ m • ⊤` (`notMem_smul_top_of_isVonNeumannRegularOn`), and Zorn then produces a maximal
  submodule missing `x` (`exists_isCoatom_notMem_of_notMem_smul_top`). Both lemmas live in
  `DartLean/Slop/Regular/VonNeumannRegular.lean`. So no nonzero `x` lies in every coatom.
* `←` (commutative V ring ⟹ vNr). Apply the V-ring condition to `M := R ⧸ (x * x)`. Every coatom
  of that module is `J / (x * x)` for a maximal — hence prime — ideal `J ∋ x * x`, so `x ∈ J`;
  therefore `x` maps into every coatom, i.e. into `⊥`, giving `x ∈ (x * x)` and `x = x * y * x`.

Only the *left* V-ring condition is proved here; the combined `T172` below adds the right-handed
half (`P75.right R`) for free via `RingProperty.right_of_isMulCommutative`, since `R` is
commutative throughout. The universe restriction is already baked into `P75` (see its
docstring). -/
private theorem T172_left : (P1 R ∧ P14 R) ↔ (P75.left R ∧ P1 R) := by
  dsimp [P1, P14, P75]
  constructor
  · rintro ⟨hcomm, hvnr⟩
    refine ⟨?_, hcomm⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro M _ _
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    -- the annihilator of `x` is a proper ideal
    set I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x) with hI
    have hIne : I ≠ ⊤ := by
      intro h
      apply hx0
      have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
      simpa [hI, LinearMap.toSpanSingleton, LinearMap.mem_ker] using h1
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hIne
    have hann : ∀ r : R, r • x = 0 → r ∈ m := by
      intro r hr
      refine hIm ?_
      simpa [hI, LinearMap.toSpanSingleton, LinearMap.mem_ker] using hr
    obtain ⟨N, hN, hxN⟩ :=
      exists_isCoatom_notMem_of_notMem_smul_top hm
        (notMem_smul_top_of_isVonNeumannRegularOn (fun a b => mul_comm a b)
          (isVonNeumannRegularOn_of_forall_mul_mul_self
            (fun a => (hvnr a).imp fun _ h => h.symm)) hm hann)
    exact hxN (Submodule.mem_sInf.mp hx N hN)
  · rintro ⟨hV, hcomm⟩
    refine ⟨hcomm, ?_⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro x
    set I : Ideal R := Ideal.span {x * x} with hI
    have hbot := hV (R ⧸ I)
    have hmem : I.mkQ x ∈ sInf {N : Submodule R (R ⧸ I) | IsCoatom N} := by
      rw [Submodule.mem_sInf]
      intro N hN
      have hJ : IsCoatom (Submodule.comap I.mkQ N) :=
        (Submodule.isCoatom_comap_iff I.mkQ_surjective).mpr hN
      have hJmax : Ideal.IsMaximal (Submodule.comap I.mkQ N) := Ideal.isMaximal_def.mpr hJ
      have hle : I ≤ Submodule.comap I.mkQ N := by
        intro y hy
        have h0 : I.mkQ y = 0 := by
          rw [Submodule.mkQ_apply]
          exact (Submodule.Quotient.mk_eq_zero I).mpr hy
        change I.mkQ y ∈ N
        rw [h0]
        exact N.zero_mem
      have hxx : x * x ∈ Submodule.comap I.mkQ N :=
        hle (Ideal.subset_span (Set.mem_singleton _))
      exact (hJmax.isPrime.mem_or_mem hxx).elim id id
    rw [hbot] at hmem
    have hxI : x ∈ I := by
      have h0 : I.mkQ x = 0 := (Submodule.mem_bot R).mp hmem
      rw [Submodule.mkQ_apply] at h0
      exact (Submodule.Quotient.mk_eq_zero I).mp h0
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hxI
    refine ⟨y, ?_⟩
    rw [show x * y * x = y * (x * x) from by ring, hy]

/-- DART `LOG_000172` in full: the `T172_left` iff, with the conclusion's V-ring conjunct
strengthened to both sides. `R` is commutative throughout (`hcomm`), so the right-handed V-ring
condition follows from the left-handed one for free via `RingProperty.right_of_isMulCommutative`,
and conversely the left-handed condition alone is all `T172_left` needs. -/
@[dart_ring_theorem]
theorem T172 : (P1 R ∧ P14 R) ↔ (P75.left R ∧ P75.right R) ∧ P1 R := by
  constructor
  · intro h
    obtain ⟨hV, hcomm⟩ := T172_left.mp h
    exact ⟨⟨hV, RingProperty.right_of_isMulCommutative hcomm hV⟩, hcomm⟩
  · rintro ⟨⟨hV, -⟩, hcomm⟩
    exact T172_left.mpr ⟨hV, hcomm⟩

end DartLean
