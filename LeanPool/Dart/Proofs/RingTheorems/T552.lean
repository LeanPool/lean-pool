/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.RingProperties.P177.Def

/-! # Database of Ring Theory logic entry 000552 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000552`: "ring is semi-Artinian on the right ===> ring is essential socle on
the right".

Both `P177` ("semi-Artinian") and `P101` ("essential socle") are plain (non-symmetric)
`RingProperty`s; DART's side code `3` ("on the right") on both is this repo's `.right` directly
(`.right := toPred Rᵐᵒᵖ`; see the corrected note in `T417`'s docstring), giving `P177.right R →
P101.right R`. The left-handed core is proved as `T552_mirror` below; `T552` is that core read at
`Rᵐᵒᵖ`.

The proof is the standard argument.  Let `K` be a nonzero left ideal and pick `0 ≠ x ∈ K`.
Multiplication by `x` is the linear map `f = toSpanSingleton R R x : R →ₗ[R] R`, whose kernel
`N` is a proper left ideal (`1 ∉ N` because `x ≠ 0`).  Semi-Artinianity supplies `M ⊋ N` with
`M/N` minimal in the interval `[N, M]`.  Then `S := f '' M = M · x` is contained in `K`, is
nonzero (any `m ∈ M \ N` gives `m·x ≠ 0`) and is *simple*: for `P < S` the pullback
`M ⊓ f⁻¹(P)` lies between `N` and `M`, and the two possibilities force `P = ⊥` resp.
contradict `P < S`.  A simple left ideal lies in the socle by definition, so
`socle R ⊓ K ≥ S ≠ ⊥`. -/
theorem T552_mirror : P177.left R → P101.left R := by
  dsimp [P177, P101]
  intro h K hK
  obtain ⟨x, hxK, hx0⟩ : ∃ x ∈ K, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hK (le_bot_iff.mp fun y hy => hc y hy)
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R x with hf
  have hfapp : ∀ a : R, f a = a * x := by
    intro a; simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  set N : Ideal R := LinearMap.ker f with hN
  have hNtop : N ≠ ⊤ := by
    intro hc
    have h1 : (1 : R) ∈ N := hc ▸ Submodule.mem_top
    rw [hN, LinearMap.mem_ker, hfapp, one_mul] at h1
    exact hx0 h1
  obtain ⟨M, hNM, hMne, hmin⟩ := h N hNtop
  set S : Submodule R R := Submodule.map f M with hS
  have hSmem : ∀ y : R, y ∈ S ↔ ∃ m ∈ M, f m = y := by
    intro y; rw [hS]; exact Submodule.mem_map
  -- `S` is nonzero.
  have hSne : S ≠ ⊥ := by
    obtain ⟨m, hmM, hmN⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hNM (Ne.symm hMne))
    have hfm : f m ≠ 0 := fun hc => hmN (by rw [hN, LinearMap.mem_ker]; exact hc)
    have hmemS : f m ∈ S := (hSmem _).mpr ⟨m, hmM, rfl⟩
    intro hc
    rw [hc] at hmemS
    exact hfm (by simpa using hmemS)
  -- `S ≤ K`.
  have hSK : S ≤ K := by
    intro y hy
    obtain ⟨m, -, rfl⟩ := (hSmem y).mp hy
    rw [hfapp]
    exact K.smul_mem m hxK
  -- `S` is a simple module, i.e. an atom of the ideal lattice.
  have hSatom : IsAtom S := by
    refine ⟨hSne, fun P hP => ?_⟩
    set M' : Ideal R := M ⊓ Submodule.comap f P with hM'
    have hNM' : N ≤ M' := le_inf hNM (fun n hn => by
      simp only [Submodule.mem_comap]
      rw [hN, LinearMap.mem_ker] at hn
      rw [hn]
      exact P.zero_mem)
    have hM'M : M' ≤ M := inf_le_left
    rcases hmin M' hNM' hM'M with hc | hc
    · -- `M' = N`, so `P = f '' M' = ⊥`.
      refine le_bot_iff.mp fun p hp => ?_
      obtain ⟨m, hmM, hfm⟩ := (hSmem p).mp (hP.le hp)
      have hmM' : m ∈ M' := ⟨hmM, Submodule.mem_comap.mpr (by rw [hfm]; exact hp)⟩
      rw [hc, hN, LinearMap.mem_ker] at hmM'
      simp only [Submodule.mem_bot]
      rw [← hfm, hmM']
    · -- `M' = M` forces `S ≤ P`, contradicting `P < S`.
      refine absurd (fun s hs => ?_) (not_le_of_gt hP)
      obtain ⟨m, hmM, hfm⟩ := (hSmem s).mp hs
      have hmem : m ∈ M' := hc ▸ hmM
      have h2 := Submodule.mem_comap.mp hmem.2
      rw [← hfm]
      exact h2
  have hSsocle : S ≤ Ring.socle R :=
    TauCeti.le_socle (show IsSimpleModule R S from isSimpleModule_iff_isAtom.mpr hSatom)
  intro hc
  exact hSne (le_bot_iff.mp (le_trans (le_inf hSsocle hSK) hc.le))

@[dart_ring_theorem]
theorem T552 : P177.right R → P101.right R := T552_mirror (R := Rᵐᵒᵖ)

end DartLean
