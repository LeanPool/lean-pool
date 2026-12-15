/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.CosetGap
public import LeanPool.SharpSingularity.Section2.KernelBound

/-!
# The twisted group `Γ_k` and its bicharacter

For a modulus `q` and `k ∈ ℕ`, the `k`th twist of (3) uses the group

  `Γ_k = ⟨u, v : q v = 0, q u = 2k v⟩`,  `⟨u,u⟩ = 2k/q²`, `⟨u,v⟩ = 1/q`, `⟨v,v⟩ = 0`.

We realize it as `ℤ² / ker F`, where `F(x,y) = (q y + 2k x mod q², x mod q)`; the kernel is the
lattice spanned by `(q, -2k)` and `(0, q)`. The bicharacter descends from
`W((x,y),(x',y')) = e_{q²}(2k x x' + q(x y' + x' y))` on `ℤ²` and is symmetric and
nondegenerate (`isBichar_twW`). The labels `ZMod q × ZMod q` are in bijection with `Γ_k` via
`(x,y) ↦ x u + y v`, and on labels `W` is `φ(a,b) φ(b,a)` with the half weight
`φ((x,y),(x',y')) = e_q(y x') e_{q²}(k x x')` that appears in `T_k`.

Self-dual subgroups are isotropic, and isotropy alone pins down coordinates: at a prime
`ℓ ∣ q` with `ℓ ∤ 2k` every element of an isotropic subgroup has `x ≡ 0 (mod ℓ)`, and for
`k = 0` each odd prime `ℓ ∣ q` kills either all `x` or all `y` coordinates.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

/-! ### Integer exponentials -/

/-- `e_m(Z)` for an integer `Z`. -/
noncomputable def ex (m : ℕ) [NeZero m] (Z : ℤ) : ℂ := eM m (Z : ZMod m)

section ex

variable {m : ℕ} [NeZero m]

theorem ex_add (Z Z' : ℤ) : ex m (Z + Z') = ex m Z * ex m Z' := by
  unfold ex
  rw [Int.cast_add, AddChar.map_add_eq_mul]

theorem norm_ex (Z : ℤ) : ‖ex m Z‖ = 1 := norm_eM _

theorem ex_eq_one_iff (Z : ℤ) : ex m Z = 1 ↔ (m : ℤ) ∣ Z := by
  unfold ex
  rw [← (eM m).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem ex_eq_of_dvd {Z Z' : ℤ} (h : (m : ℤ) ∣ Z' - Z) : ex m Z = ex m Z' := by
  unfold ex
  rw [(ZMod.intCast_eq_intCast_iff_dvd_sub Z Z' m).mpr h]

theorem eM_eq_ex (z : ZMod m) (Z : ℤ) (hZ : (Z : ZMod m) = z) : eM m z = ex m Z := by
  rw [← hZ]; rfl

/-- `e_q(z) = e_{q²}(q Z)` for any integer lift `Z` of `z`. -/
theorem eM_eq_ex_sq {q : ℕ} [NeZero q] (z : ZMod q) (Z : ℤ) (hZ : (Z : ZMod q) = z) :
    eM q z = ex (q ^ 2) (q * Z) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [← hZ]
  unfold ex
  simp only [eM, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

end ex

/-! ### The group -/

variable (q : ℕ) [NeZero q] (k : ℕ)

/-- `F(x,y) = (q y + 2k x mod q², x mod q)`. -/
def twistHom : ℤ × ℤ →+ ZMod (q ^ 2) × ZMod q where
  toFun a := ((((q : ℤ) * a.2 + 2 * k * a.1 : ℤ) : ZMod (q ^ 2)), (a.1 : ZMod q))
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_add]
      push_cast
      ring
    · simp only [Prod.fst_add, Int.cast_add, Prod.snd_add]

/-- The group `Γ_k = ℤ² / ker F`. -/
abbrev TwistGroup := (ℤ × ℤ) ⧸ (twistHom q k).ker

instance : Finite (TwistGroup q k) :=
  Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange (twistHom q k)).symm.toEquiv

noncomputable instance : Fintype (TwistGroup q k) := Fintype.ofFinite _

omit [NeZero q] in
theorem mem_ker_twistHom {l : ℤ × ℤ} :
    l ∈ (twistHom q k).ker ↔ (q : ℤ) ^ 2 ∣ q * l.2 + 2 * k * l.1 ∧ (q : ℤ) ∣ l.1 := by
  rw [AddMonoidHom.mem_ker]
  change ((((q : ℤ) * l.2 + 2 * k * l.1 : ℤ) : ZMod (q ^ 2)), (l.1 : ZMod q)) = 0 ↔ _
  rw [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- The exponent `2k x x' + q (x y' + x' y)`. -/
def twExp (a b : ℤ × ℤ) : ℤ := 2 * k * a.1 * b.1 + q * (a.1 * b.2 + b.1 * a.2)

omit [NeZero q] in
theorem twExp_symm (a b : ℤ × ℤ) : twExp q k a b = twExp q k b a := by
  unfold twExp; ring

omit [NeZero q] in
theorem twExp_add_left (a a' b : ℤ × ℤ) :
    twExp q k (a + a') b = twExp q k a b + twExp q k a' b := by
  unfold twExp; simp only [Prod.fst_add, Prod.snd_add]; ring

omit [NeZero q] in
theorem twExp_ker {l : ℤ × ℤ} (hl : l ∈ (twistHom q k).ker) (b : ℤ × ℤ) :
    (q : ℤ) ^ 2 ∣ twExp q k l b := by
  obtain ⟨h1, h2⟩ := (mem_ker_twistHom q k).mp hl
  obtain ⟨c, hc⟩ := h2
  have e : twExp q k l b = b.1 * (q * l.2 + 2 * k * l.1) + q ^ 2 * (c * b.2) := by
    unfold twExp; rw [hc]; ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_right _ _)

/-- The bicharacter on `ℤ²`. -/
noncomputable def twW0 (a b : ℤ × ℤ) : ℂ := ex (q ^ 2) (twExp q k a b)

theorem twW0_congr {a1 b1 a2 b2 : ℤ × ℤ} (ha : -a1 + a2 ∈ (twistHom q k).ker)
    (hb : -b1 + b2 ∈ (twistHom q k).ker) : twW0 q k a1 b1 = twW0 q k a2 b2 := by
  unfold twW0
  apply ex_eq_of_dvd
  push_cast
  have e : twExp q k a2 b2 - twExp q k a1 b1 =
      twExp q k (-a1 + a2) b2 + twExp q k (-b1 + b2) a1 := by
    unfold twExp; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring
  rw [e]
  exact dvd_add (twExp_ker q k ha b2) (twExp_ker q k hb a1)

/-- The bicharacter `W` on `Γ_k`. -/
noncomputable def twW : TwistGroup q k → TwistGroup q k → ℂ :=
  Quotient.lift₂ (twW0 q k) (fun _ _ _ _ ha hb =>
    twW0_congr q k (QuotientAddGroup.leftRel_apply.mp ha) (QuotientAddGroup.leftRel_apply.mp hb))

theorem twW_mk (a b : ℤ × ℤ) :
    twW q k (a : TwistGroup q k) (b : TwistGroup q k) = twW0 q k a b := rfl

theorem isBichar_twW : IsBichar (twW q k) where
  norm_eq a b := by
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact norm_ex _
  symm a b := by
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    rw [twW_mk, twW_mk]
    unfold twW0
    rw [twExp_symm]
  add_left a a' b := by
    induction a using QuotientAddGroup.induction_on
    induction a' using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    rw [← QuotientAddGroup.mk_add, twW_mk, twW_mk, twW_mk]
    unfold twW0
    rw [twExp_add_left, ex_add]
  nondeg a h := by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    have h1 := h (((0 : ℤ), (1 : ℤ)) : ℤ × ℤ)
    have h2 := h (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ)
    rw [twW_mk] at h1 h2
    unfold twW0 at h1 h2
    rw [ex_eq_one_iff] at h1 h2
    unfold twExp at h1 h2
    simp only [mul_zero, mul_one, zero_mul, zero_add, add_zero] at h1 h2
    push_cast at h1 h2
    rw [QuotientAddGroup.eq_zero_iff, mem_ker_twistHom]
    refine ⟨by rw [add_comm]; simpa [mul_comm] using h2, ?_⟩
    rw [sq] at h1
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (NeZero.ne q))).mp h1

/-! ### Labels -/

/-- The label `(x, y) ↦ x u + y v`. -/
def twEmb (t : ZMod q × ZMod q) : TwistGroup q k :=
  (((t.1.val : ℤ), (t.2.val : ℤ)) : ℤ × ℤ)

theorem twEmb_injective : Function.Injective (twEmb q k) := by
  intro a b hab
  unfold twEmb at hab
  rw [QuotientAddGroup.eq, mem_ker_twistHom] at hab
  obtain ⟨h1, h2⟩ := hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2
  have hx : a.1 = b.1 := by
    have : ((a.1.val : ℤ) : ZMod q) = ((b.1.val : ℤ) : ZMod q) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, sub_eq_neg_add]
      exact h2
    simpa using this
  rw [hx, neg_add_cancel, mul_zero, add_zero] at h1
  have hy : a.2 = b.2 := by
    have h3 : (q : ℤ) ∣ -(a.2.val : ℤ) + b.2.val := by
      rw [sq] at h1
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (NeZero.ne q))).mp h1
    have : ((a.2.val : ℤ) : ZMod q) = ((b.2.val : ℤ) : ZMod q) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, sub_eq_neg_add]
      exact h3
    simpa using this
  exact Prod.ext hx hy

theorem twEmb_surjective : Function.Surjective (twEmb q k) := by
  intro g
  induction g using QuotientAddGroup.induction_on with
  | H a =>
  obtain ⟨X, Y⟩ := a
  refine ⟨((X : ZMod q), ((Y + 2 * k * (X / q) : ℤ) : ZMod q)), ?_⟩
  unfold twEmb
  rw [QuotientAddGroup.eq, mem_ker_twistHom]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
  have hxv : ((X : ZMod q).val : ℤ) = X % q := ZMod.val_intCast X
  have hyv : (((Y + 2 * k * (X / q) : ℤ) : ZMod q).val : ℤ) = (Y + 2 * k * (X / q)) % q :=
    ZMod.val_intCast _
  rw [hxv, hyv]
  have hX : X = q * (X / q) + X % q := by have := Int.mul_ediv_add_emod X q; linarith
  have hY : Y + 2 * k * (X / q) = q * ((Y + 2 * k * (X / q)) / q) + (Y + 2 * k * (X / q)) % q := by
    have := Int.mul_ediv_add_emod (Y + 2 * k * (X / q)) q; linarith
  refine ⟨⟨(Y + 2 * k * (X / q)) / q, ?_⟩, ⟨X / q, ?_⟩⟩
  · linear_combination (q : ℤ) * hY + (2 * k : ℤ) * hX
  · linear_combination hX

theorem twEmb_bijective : Function.Bijective (twEmb q k) :=
  ⟨twEmb_injective q k, twEmb_surjective q k⟩

/-- The half weight `φ((x,y),(x',y')) = e_q(y x') e_{q²}(k x x')` of `T_k`. -/
noncomputable def twPhi (t s : ZMod q × ZMod q) : ℂ :=
  eM q (t.2 * s.1) * eM (q ^ 2) (((k : ℤ) * t.1.val * s.1.val : ℤ) : ZMod (q ^ 2))

/-- On labels, `W = φ(a,b) φ(b,a)`. -/
theorem twW_emb (a b : ZMod q × ZMod q) :
    twW q k (twEmb q k a) (twEmb q k b) = twPhi q k a b * twPhi q k b a := by
  unfold twEmb twPhi
  rw [twW_mk]
  unfold twW0 twExp
  rw [eM_eq_ex_sq (a.2 * b.1) ((a.2.val : ℤ) * b.1.val) (by push_cast; simp),
    eM_eq_ex_sq (b.2 * a.1) ((b.2.val : ℤ) * a.1.val) (by push_cast; simp)]
  rw [show eM (q ^ 2) (((k : ℤ) * a.1.val * b.1.val : ℤ) : ZMod (q ^ 2)) =
      ex (q ^ 2) ((k : ℤ) * a.1.val * b.1.val) from rfl,
    show eM (q ^ 2) (((k : ℤ) * b.1.val * a.1.val : ℤ) : ZMod (q ^ 2)) =
      ex (q ^ 2) ((k : ℤ) * b.1.val * a.1.val) from rfl]
  rw [← ex_add, ← ex_add, ← ex_add]
  congr 1
  simp only
  ring

/-! ### Coordinates and isotropy -/

/-- The coordinate `x mod q`, a homomorphism on `Γ_k`. -/
def twX : TwistGroup q k →+ ZMod q :=
  QuotientAddGroup.lift (twistHom q k).ker
    ((Int.castAddHom (ZMod q)).comp (AddMonoidHom.fst ℤ ℤ)) (fun l hl => by
      obtain ⟨_, h2⟩ := (mem_ker_twistHom q k).mp hl
      rw [AddMonoidHom.mem_ker]
      change ((l.1 : ℤ) : ZMod q) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2)

omit [NeZero q] in
theorem twX_mk (a : ℤ × ℤ) : twX q k (a : TwistGroup q k) = (a.1 : ZMod q) := rfl

theorem twX_emb (t : ZMod q × ZMod q) : twX q k (twEmb q k t) = t.1 := by
  unfold twEmb; rw [twX_mk]; simp

/-- At a prime `ℓ ∣ q` with `ℓ ∤ 2k`, an isotropic element has `x ≡ 0 (mod ℓ)`. -/
theorem twX_cast_eq_zero {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ∣ q) (hℓk : ¬ ℓ ∣ 2 * k)
    {g : TwistGroup q k} (hg : twW q k g g = 1) :
    ZMod.castHom hℓq (ZMod ℓ) (twX q k g) = 0 := by
  have := Fact.mk hℓ
  induction g using QuotientAddGroup.induction_on with
  | H a =>
  obtain ⟨X, Y⟩ := a
  rw [twW_mk] at hg
  unfold twW0 at hg
  rw [ex_eq_one_iff] at hg
  unfold twExp at hg
  simp only at hg
  rw [twX_mk, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hg
  have h1 : (q : ℤ) ∣ 2 * k * X * X := by
    have : (q : ℤ) ∣ (q : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
    have h3 := dvd_trans this hg
    have h4 : (q : ℤ) ∣ q * (X * Y + X * Y) := dvd_mul_right _ _
    have := dvd_sub h3 h4
    simpa using this
  have h2 : (ℓ : ℤ) ∣ 2 * k * X * X := dvd_trans (Int.natCast_dvd_natCast.mpr hℓq) h1
  rcases Int.Prime.dvd_mul' hℓ h2 with h | h
  · rcases Int.Prime.dvd_mul' hℓ h with h | h
    · exact absurd (by exact_mod_cast h) hℓk
    · exact h
  · exact h

/-- The coordinate `y mod q` on the untwisted group `Γ_0`. -/
def twY0 : TwistGroup q 0 →+ ZMod q :=
  QuotientAddGroup.lift (twistHom q 0).ker
    ((Int.castAddHom (ZMod q)).comp (AddMonoidHom.snd ℤ ℤ)) (fun l hl => by
    obtain ⟨h1, _⟩ := (mem_ker_twistHom q 0).mp hl
    rw [AddMonoidHom.mem_ker]
    change ((l.2 : ℤ) : ZMod q) = 0
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h1
    rw [sq] at h1
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (NeZero.ne q))).mp h1)

theorem twY0_mk (a : ℤ × ℤ) : twY0 q (a : TwistGroup q 0) = (a.2 : ZMod q) := rfl

theorem twY0_emb (t : ZMod q × ZMod q) : twY0 q (twEmb q 0 t) = t.2 := by
  unfold twEmb; rw [twY0_mk]; simp

/-- For `k = 0`, at an odd prime `ℓ ∣ q`, an isotropic element has `x y ≡ 0 (mod ℓ)`. -/
theorem twXY0_mul_eq_zero {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓq : ℓ ∣ q)
    {g : TwistGroup q 0} (hg : twW q 0 g g = 1) :
    ZMod.castHom hℓq (ZMod ℓ) (twX q 0 g) * ZMod.castHom hℓq (ZMod ℓ) (twY0 q g) = 0 := by
  have := Fact.mk hℓ
  induction g using QuotientAddGroup.induction_on with
  | H a =>
  obtain ⟨X, Y⟩ := a
  rw [twW_mk] at hg
  unfold twW0 at hg
  rw [ex_eq_one_iff] at hg
  unfold twExp at hg
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hg
  rw [twX_mk, twY0_mk, map_intCast, map_intCast, ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hg
  have h1 : (q : ℤ) ∣ 2 * (X * Y) := by
    rw [sq, show (q : ℤ) * (X * Y + X * Y) = q * (2 * (X * Y)) by ring] at hg
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (NeZero.ne q))).mp hg
  have h2 : (ℓ : ℤ) ∣ 2 * (X * Y) := dvd_trans (Int.natCast_dvd_natCast.mpr hℓq) h1
  rcases Int.Prime.dvd_mul' hℓ h2 with h | h
  · exfalso
    have : ℓ ∣ 2 := by exact_mod_cast h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
  · exact h

/-- For `k = 0`, at an odd prime `ℓ ∣ q`, an isotropic subgroup kills all `x` or all `y`
coordinates modulo `ℓ`. -/
theorem twX_or_twY0 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓq : ℓ ∣ q)
    {H : AddSubgroup (TwistGroup q 0)} (hiso : ∀ h ∈ H, twW q 0 h h = 1) :
    (∀ h ∈ H, ZMod.castHom hℓq (ZMod ℓ) (twX q 0 h) = 0) ∨
      (∀ h ∈ H, ZMod.castHom hℓq (ZMod ℓ) (twY0 q h) = 0) := by
  have := Fact.mk hℓ
  by_contra hc
  push Not at hc
  obtain ⟨⟨h1, hh1, hx1⟩, ⟨h2, hh2, hy2⟩⟩ := hc
  have e1 := twXY0_mul_eq_zero q hℓ hℓ2 hℓq (hiso h1 hh1)
  have e2 := twXY0_mul_eq_zero q hℓ hℓ2 hℓq (hiso h2 hh2)
  have e3 := twXY0_mul_eq_zero q hℓ hℓ2 hℓq (hiso (h1 + h2) (H.add_mem hh1 hh2))
  have hy1 : ZMod.castHom hℓq (ZMod ℓ) (twY0 q h1) = 0 :=
    (mul_eq_zero.mp e1).resolve_left hx1
  have hx2 : ZMod.castHom hℓq (ZMod ℓ) (twX q 0 h2) = 0 :=
    (mul_eq_zero.mp e2).resolve_right hy2
  rw [map_add, map_add, map_add, map_add, hy1, hx2, add_zero, zero_add] at e3
  exact (mul_ne_zero hx1 hy2) e3

end SharpSingularity
