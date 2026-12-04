/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def

/-! # Database of Ring Theory logic entry 000257 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Auxiliary left-handed half of `T257`, kept as its own declaration so that it can be
instantiated at the universe of the goal in `T257` below.

Given a commutative semiprimary ring `R` and a simple module `M ≃ₗ R ⧸ m` (`m` maximal), the
proof produces a *minimal* ideal isomorphic to `R ⧸ m`, i.e. a nonzero `a` with `m * a = 0`:

* `J = J(R) ≤ m`, and `R ⧸ J` is semisimple, so the ideal `m/J` has a complement `C ≠ 0` there;
* lifting `0 ≠ cBar ∈ C` to `c ∈ R` gives `m * (c) ≤ J`, because `π(x) cBar ∈ (m/J) ⊓ C = 0`;
* `c ^ s ≠ 0` (else `c` is nilpotent, hence in `J`, contradicting `cBar ≠ 0`), while
  `m ^ s * (c ^ s) = (m * (c)) ^ s ≤ J ^ s = 0`, where `J ^ s = 0` is semiprimarity;
* so there is a last `t` with `m ^ t * (c ^ s) ≠ 0`; any nonzero `a` in it has `m * a = 0`, hence
  `ann(a) = m` by maximality, and `R ⧸ m ≃ₗ R ∙ a`.

(This is the "commutative semiprimary rings have nonzero socle at every maximal ideal" argument;
`T252` handles the local case from a socle hypothesis, but the semilocal case here needs the
complement in `R ⧸ J` to isolate the component at `m`, so `T252` is not reused.) -/
theorem T257_left : P1 R ∧ P20 R → P81.left R := by
  rintro ⟨hcomm, hsemi⟩
  have hcomm' : IsMulCommutative R := hcomm
  have hsp : IsSemiprimaryRing R := hsemi
  · let : CommRing R := IsMulCommutative.instCommRing
    dsimp [P81, RingProperty.left]
    intro M _ _ hM
    obtain ⟨m, hmax, ⟨eM⟩⟩ := isSimpleModule_iff_quot_maximal.mp hM
    have : m.IsMaximal := hmax
    obtain ⟨s, hs⟩ := hsp.isNilpotent
    have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hsp.isSemisimpleRing
    have hJm : Ring.jacobson R ≤ m := by
      rw [← Ideal.jacobson_bot]
      exact sInf_le ⟨bot_le, hmax⟩
    -- Step 1: a complement `C` of `m/J` in the semisimple ring `R/J` is nonzero.
    set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
    obtain ⟨C, hC⟩ := exists_isCompl (Ideal.map π m)
    have hmapne : Ideal.map π m ≠ ⊤ := by
      intro htop
      have hcm := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective m
      rw [htop, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, hπ, Ideal.mk_ker,
        sup_eq_left.mpr hJm] at hcm
      exact hmax.ne_top hcm.symm
    have hCne : C ≠ ⊥ := by
      intro hbot
      exact hmapne (by simpa [hbot] using hC.sup_eq_top)
    obtain ⟨cbar, hcC, hcne⟩ := (Submodule.ne_bot_iff C).mp hCne
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cbar
    -- Step 2: `m * (c) ≤ J`.
    have hmc : m * Ideal.span {c} ≤ Ring.jacobson R := by
      rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      have hxr : x * (r * c) = (x * r) * c := by ring
      rw [hxr, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      have h1 : π (x * r) * π c ∈ Ideal.map π m :=
        Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem π (Ideal.mul_mem_right _ _ hx))
      have h2 : π (x * r) * π c ∈ C := Ideal.mul_mem_left _ _ hcC
      have := hC.inf_eq_bot
      rw [Submodule.eq_bot_iff] at this
      exact this _ ⟨h1, h2⟩
    -- Step 3: `b = c ^ s` is nonzero and killed by `m ^ s`.
    have hb0 : c ^ s ≠ 0 := by
      intro h
      have hnil : c ∈ Ring.jacobson R := by
        rw [← Ideal.jacobson_bot]
        exact Ideal.radical_le_jacobson (⟨s, h⟩ : c ∈ (⊥ : Ideal R).radical)
      exact hcne (Ideal.Quotient.eq_zero_iff_mem.mpr hnil)
    have hmb : m ^ s * Ideal.span {c ^ s} = ⊥ := by
      rw [← Ideal.span_singleton_pow, ← mul_pow]
      refine le_bot_iff.mp ?_
      have hpow : ∀ n : ℕ, (m * Ideal.span {c}) ^ n ≤ Ring.jacobson R ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hmc
      calc (m * Ideal.span {c}) ^ s ≤ Ring.jacobson R ^ s := hpow s
        _ = ⊥ := by simpa using hs
    -- Step 4: pick the last nonvanishing step of `m ^ t * (b)`.
    have hex : ∃ t : ℕ, m ^ t * Ideal.span {c ^ s} = ⊥ := ⟨s, hmb⟩
    have ht₀ := Nat.find_spec hex
    have ht₀0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, pow_zero, Ideal.one_eq_top, Ideal.top_mul, Ideal.span_singleton_eq_bot] at ht₀
      exact hb0 ht₀
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 :=
      ⟨Nat.find hex - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero ht₀0)).symm⟩
    have hne : m ^ t * Ideal.span {c ^ s} ≠ ⊥ := Nat.find_min hex (by omega)
    rw [ht] at ht₀
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hkill : ∀ x ∈ m, x * a = 0 := by
      intro x hx
      have : x * a ∈ m ^ (t + 1) * Ideal.span {c ^ s} := by
        rw [pow_succ', mul_assoc]
        exact Ideal.mul_mem_mul hx ha
      rw [ht₀] at this
      simpa using this
    -- Step 5: `(a) ≅ R ⧸ m` is a minimal ideal isomorphic to `M`.
    set f := LinearMap.toSpanSingleton R R a with hf
    have hk : LinearMap.ker f = m := by
      refine (hmax.eq_of_le ?_ ?_).symm
      · intro htop
        have : (1 : R) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
        simp only [hf, LinearMap.toSpanSingleton, LinearMap.mem_ker, LinearMap.coe_smulRight,
          LinearMap.id_coe, id_eq, smul_eq_mul, one_mul] at this
        exact ha0 this
      · intro x hx
        simp only [LinearMap.mem_ker, hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]
        exact hkill x hx
    have e2 : (R ⧸ m) ≃ₗ[R] ↥(LinearMap.range f) := by
      rw [← hk]; exact f.quotKerEquivRange
    exact ⟨LinearMap.range f, isSimpleModule_iff_quot_maximal.mpr ⟨m, hmax, ⟨e2.symm⟩⟩,
      ⟨eM.trans e2⟩⟩

/-- DART `LOG_000257`: "ring is commutative AND ring is semiprimary ===> ring is Kasch on the
left and right".

`P1` (commutative) and `P20` (semiprimary, = Mathlib's `IsSemiprimaryRing`) are symmetric;
`PROP_000081` (Kasch) carries side code 1 ("on the left and right"), formalized as
`P81.left R ∧ P81.right R`. Since `P1` forces commutativity the right-handed half is immediate
from the left-handed one by `RingProperty.right_of_isMulCommutative`, so all the content is in
`T257_left` above. The zero ring is fine,
since it has no simple modules at all and the Kasch condition is vacuous there. -/
@[dart_ring_theorem]
theorem T257 : P1 R ∧ P20 R → P81.left R ∧ P81.right R := fun h =>
  ⟨T257_left h, RingProperty.right_of_isMulCommutative h.1 (T257_left h)⟩

end DartLean
