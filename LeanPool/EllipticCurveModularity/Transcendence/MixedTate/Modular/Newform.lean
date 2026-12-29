/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.LSeries.Basic
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Basic
import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Elliptic.FD
import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Elliptic.SL

/-!
# Newforms

Definitions for weight-two newforms and their modular L-values.

We use Mathlib's `CuspForm`, the Hecke eigenform condition in its
q-expansion formulation (all Hecke operators and diamonds) and the
trace kernel formulation of the new subspace.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- Weight-two cusp forms for `Γ₁(N)`. -/
abbrev Forms (N : ℕ) := CuspForm (Gamma1 N) 2

/-- Coefficients using width one. -/
def coeff (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

/-- The group `GL(2, ℚ)`. -/
abbrev G := GL (Fin 2) ℚ
/-- The inclusion of `GL(2, ℚ)` into `GL(2, ℝ)`. -/
abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

/-- Rational matrix if invertible; one otherwise. -/
def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

/-- The Fricke matrix with rows `(0, -1)` and `(N, 0)`. -/
def W (N : ℕ) : G := gl !![0, -1; N, 0]

/-- Fricke transform at level `N`: the slash includes determinant. -/
def fricke (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[(2:ℤ)] toReal (W N)

/-- A convenient way to say "trace to Γ₁(K) is zero": some nonempty finite
sum of translates under this group vanishes. (One can take coset representatives
for the level of `f`.) -/
def TraceZero (K : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
    ∑ i, f ∣[(2:ℤ)] γ i = 0

/-- New subspace via the two trace kernels at each prime dividing the level. -/
def IsNew (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N →
    TraceZero (N / p) f ∧ TraceZero (N / p) (fricke N f)

/-- Diamond eigenform. -/
def HasCharacter {N : ℕ} (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[(2:ℤ)] γ = ε (γ 1 1) • f

/-- Eigenform condition for all the Hecke operators, stated for normalized
forms via q-expansion. -/
def Hecke {N : ℕ} (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
    ∑ d ∈ (m.gcd n).divisors, (d : ℂ) * ε d * a (m / d * (n / d))

/-- Normalized cuspidal weight-two newform (arbitrary level and nebentypus).
We include all, not orbit representatives. -/
structure Newform where
  /-- The level of the newform. -/
  level : ℕ
  positive : 0 < level
  /-- The underlying weight-two cusp form. -/
  form : Forms level
  /-- The nebentypus character. -/
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter form eps
  hecke : Hecke eps (coeff form)
  isNew : IsNew level form

namespace Newform

instance (f : Newform) : NeZero f.level := ⟨f.positive.ne'⟩
instance : CoeFun Newform (fun _ => ℍ → ℂ) := ⟨fun f => f.form⟩

/-- Coefficients. -/
abbrev a (f : Newform) : ℕ → ℂ := coeff f

/-- Value at an integer in the absolutely convergent range (`n ≥ 2`).
Classical, not unitary, normalization. -/
def L (f : Newform) (n : ℕ) : ℂ := LSeries f.a n

/-- Root number via the Fricke scalar. -/
def w (f : Newform) : ℂ := -coeff (fricke f.level f) 1

end Newform

/-! ### Basic q-expansion API -/

open Function.Periodic ModularFormClass

section Expansion

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ}

theorem qSum (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (f : CuspForm Γ k) (z : ℍ) :
    HasSum (fun m : ℕ => (qExpansion h f).coeff m * qParam h z ^ m) (f z) :=
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  hasSum_qExpansion hh (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (holo f) (bdd_at_infty f) z

/-- The linear map taking a cusp form to the `n`-th coefficient of its q-expansion of width `h`. -/
def qLinear [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (n : ℕ) :
    CuspForm Γ k →ₗ[ℂ] ℂ where
  toFun f := (qExpansion h f).coeff n
  map_add' f g := by rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add]
  map_smul' z f := by
    change (qExpansion h (z • (f : ℍ → ℂ))).coeff n = z • _
    rw [ModularForm.qExpansion_smul hh hΓ, map_smul]

theorem q_ext (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {f g : CuspForm Γ k}
    (he : ∀ m, (qExpansion h f).coeff m = (qExpansion h g).coeff m) : f = g := by
  refine CuspForm.ext (fun z => (qSum hh hΓ f z).unique ?_)
  simp_rw [he]
  exact qSum hh hΓ g z

end Expansion

theorem one_period (N : ℕ) :
    1 ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

/-- The linear map taking a weight-two form of level `N` to its `n`-th q-expansion coefficient. -/
def coeffLinear (N n : ℕ) : Forms N →ₗ[ℂ] ℂ := qLinear one_pos (one_period N) n

variable {N : ℕ}

theorem coeff_zero (f : Forms N) : coeff f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (one_period N)

theorem coeff_ext {f g : Forms N} (he : ∀ n, 0 < n → coeff f n = coeff g n) : f = g := by
  apply q_ext one_pos (one_period N)
  rintro (_ | n)
  · exact (coeff_zero f).trans (coeff_zero g).symm
  · exact he _ (Nat.succ_pos n)

namespace Newform

theorem a_zero (f : Newform) : f.a 0 = 0 := coeff_zero _
theorem a_one (f : Newform) : f.a 1 = 1 := f.normalized

theorem hasSum (f : Newform) (z : ℍ) :
    HasSum (fun m : ℕ => f.a m * qParam 1 z ^ m) (f z) :=
  qSum one_pos (one_period _) f.form z

theorem ne_zero (f : Newform) : (f : ℍ → ℂ) ≠ 0 := by
  intro h
  have : coeff f 1 = 0 := by rw [h, coeff, qExpansion_zero, map_zero]
  exact one_ne_zero (f.normalized.symm.trans this)

end Newform

/-! ### Uniqueness at a given level -/

open Matrix

theorem diamond_lift (d : ZMod N) (hd : IsUnit d) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ (γ 1 1 : ZMod N) = d := by
  obtain ⟨u, rfl⟩ := hd
  let s : SL(2, ZMod N) := ⟨!![↑u⁻¹, 0; 0, ↑u], by simp⟩
  obtain ⟨γ, hγ⟩ := Elliptic.SL2_surjective_mod N s
  exact ⟨γ, Gamma0_mem.mpr (congrArg (fun t : SL(2, ZMod N) => t 1 0) hγ),
    congrArg (fun t : SL(2, ZMod N) => t 1 1) hγ⟩

theorem HasCharacter.unique {f : ℍ → ℂ} {ε ε' : DirichletCharacter ℂ N} (h : HasCharacter f ε)
    (hf : f ≠ 0) (h' : HasCharacter f ε') : ε = ε' := by
  ext u
  obtain ⟨γ, hγ, e⟩ := diamond_lift (u : ZMod N) u.isUnit
  apply smul_left_injective ℂ hf
  rw [← e]
  exact (h γ hγ).symm.trans (h' γ hγ)

theorem Newform.ext {f g : Newform} (hl : f.level = g.level)
    (he : ∀ n, 0 < n → f.a n = g.a n) : f = g := by
  have h := f.diamond
  have h' := g.diamond
  have hf := f.ne_zero
  rcases f with ⟨N, hN, f, ε, _⟩
  rcases g with ⟨M, hM, g, ε', _⟩
  change N = M at hl
  subst M
  have : f = g := coeff_ext he
  subst g
  have : ε = ε' := h.unique hf h'
  subst ε'
  rfl

/-! ### Linear independence and finiteness -/

/-- Independence via separating Hecke eigenvalues, using just stability of
the relation module. -/
theorem linearIndependent_of_scaling
    {ι α V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (a : ι → α → ℂ) (ha : Function.Injective a)
    (h : ∀ (s : Finset ι) (b : ι → ℂ), ∑ i ∈ s, b i • v i = 0 →
      ∀ t, ∑ i ∈ s, (b i * a i t) • v i = 0) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro b hb
    have aux (j) (hj : j ∈ s) : b j = 0 := by
      have : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨t, ht⟩ := Function.ne_iff.mp (ha.ne this)
      let c k := b k * (a k t - a i t)
      have ci : c i = 0 := by simp [c]
      have hc : ∑ k ∈ insert i s, c k • v k = 0 := by
        simp only [c, mul_sub, sub_smul, Finset.sum_sub_distrib, h _ _ hb]
        simp_rw [mul_comm _ (a i t), mul_smul]
        rw [← Finset.smul_sum, hb, smul_zero, sub_self]
      rw [Finset.sum_insert hi, ci, zero_smul, zero_add] at hc
      exact (mul_eq_zero.mp (ih c hc j hj)).resolve_right (sub_ne_zero.mpr ht)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun k hk => by rw [aux k hk, zero_smul]),
        add_zero] at hb
      exact (smul_eq_zero.mp hb).resolve_right (hv _)
    · exact aux j hj

/-- The linear inclusion of cusp forms into functions on the upper half-plane. -/
def coeLinear (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) :
    CuspForm Γ k →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Stable

variable {ι : Type*} (f : ι → Forms N) (ε : ι → DirichletCharacter ℂ N)
    (s : Finset ι) (b : ι → ℂ) (hb : ∑ i ∈ s, b i • f i = 0)

include hb

theorem sum_coeff_eq_zero (n : ℕ) :
    ∑ i ∈ s, b i * coeff (f i) n = 0 := by
  have h := congrArg (coeffLinear N n) hb
  simp only [map_sum, map_smul, map_zero] at h
  exact h

theorem sum_eps_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i)) (d : ZMod N) :
    ∑ i ∈ s, (b i * ε i d) • f i = 0 := by
  by_cases hd : IsUnit d
  · obtain ⟨γ, hγ, rfl⟩ := diamond_lift d hd
    let L := coeLinear (Gamma1 N) 2
    have linj : Function.Injective L := DFunLike.coe_injective
    apply linj
    have h := congrArg (fun v => L v ∣[(2:ℤ)] γ) hb
    beta_reduce at h
    simp only [map_sum, map_smul, map_zero, SlashAction.sum_slash, SL_smul_slash,
      SlashAction.zero_slash] at h ⊢
    have h' (i) : L (f i) ∣[(2:ℤ)] γ = ε i _ • L (f i) := hε i γ hγ
    simpa only [h', ← mul_smul] using h
  · simp [MulChar.map_nonunit _ hd]

theorem sum_hecke_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i))
    (h : ∀ i, Hecke (ε i) (coeff (f i))) (m : ℕ) :
    ∑ i ∈ s, (b i * coeff (f i) m) • f i = 0 := by
  obtain rfl|hm := Nat.eq_zero_or_pos m
  · simp [coeff_zero]
  refine coeff_ext (fun n hn => ?_)
  change coeffLinear N n _ = coeffLinear N n 0
  simp only [map_sum, map_zero, map_smul]
  change ∑ i ∈ s, b i * coeff (f i) m * coeff (f i) n = 0
  simp only [mul_assoc, fun i => h i m n hm hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  have h' := sum_eps_eq_zero f ε s b hb hε d
  have h'' := sum_coeff_eq_zero f s _ h' (m / d * (n / d))
  rw [← mul_zero (d : ℂ), ← h'', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end Stable

namespace Newform

/-- With a level equality, the same function bundled at that level. -/
def atLevel (f : Newform) (e : f.level = N) : Forms N :=
  Eq.mp (congrArg Forms e) f.form

theorem coe_atLevel (f : Newform) (e : f.level = N) : ⇑(f.atLevel e) = ⇑f := by subst N; rfl

variable {ι : Type*} (f : ι → Newform) (hf : Function.Injective f)
    (e : ∀ i, (f i).level = N)

include hf

theorem linearIndependent_atLevel :
    LinearIndependent ℂ (fun i => (f i).atLevel (e i)) := by
  have aux (g : Newform) (eg : g.level = N) :
      ∃ ε : DirichletCharacter ℂ N,
          HasCharacter (g.atLevel eg) ε ∧ Hecke ε (coeff (g.atLevel eg)) := by
    subst N
    exact ⟨_, g.diamond, g.hecke⟩
  choose ε hε h using fun i => aux (f i) (e i)
  refine linearIndependent_of_scaling _ ?_ (fun i => coeff ((f i).atLevel (e i))) ?_
    (fun s b hb => sum_hecke_eq_zero _ ε s b hb hε h)
  · exact fun i h => (f i).ne_zero (((f i).coe_atLevel (e i)).symm.trans (congrArg DFunLike.coe h))
  · intro i j h
    refine hf (Newform.ext ((e i).trans (e j).symm) ?_)
    beta_reduce at h
    rw [coe_atLevel, coe_atLevel] at h
    exact fun n _ => congrFun h n

include e

theorem linearIndependent :
    LinearIndependent ℂ (fun i => (f i : ℍ → ℂ)) := by
  have h := (linearIndependent_atLevel f hf e).map' (coeLinear _ _)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  change LinearIndependent ℂ (fun i => ⇑((f i).atLevel (e i))) at h
  simpa only [coe_atLevel] using h

end Newform

end OAI.NumberTheory.Transcendence.MixedTate.Modular
