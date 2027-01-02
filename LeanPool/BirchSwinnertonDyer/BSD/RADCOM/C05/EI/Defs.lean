/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Q

/-! # Sides, cross payments and the EI inequality -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {B : Blocks} {v : Dims B} {ι : Type*}

namespace Energy

/-- A test form and charge coefficients. -/
abbrev Side (v : Dims B) (ι : Type*) := Form v × (ι → ℝ)

/-- Positive two-by-two coefficient matrices with diagonal entries a,b
and off-diagonal entries z. -/
structure Coeff (a b z : ι → ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  sq : ∀ i, z i ^ 2 ≤ a i * b i

/-- A comparison for EI: either ordinary (pure) or mixed for two probes,
with positive two-by-two charges. In the mixed case of different blocks,
the correction term vanishes by definition of `Probe.k`. -/
inductive Compatible : Side v ι → Side v ι → Side v ι → ℝ → Prop
  | pure {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : Compatible a b 0 0
  | mixed (p q : Probe v) {a b z : ι → ℝ} (h : Coeff a b z) :
      Compatible (p.sq, a) (q.sq, b) (p.xy q, z) (p.k q)

variable [Fintype ι]

/-- Cross payment for abstract data (degrees of charging flags, pairings
between charging flags). -/
def payment (e : Euler v) (m : ι → Form v) (g : ι → ι → ℝ) :
    Side v ι →ₗ[ℝ] Side v ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b =>
    e a.1 b.1 +
      (∑ i, a.2 i * b.1.dot (m i)) +
      (∑ i, b.2 i * a.1.dot (m i)) +
      ∑ i, ∑ j, a.2 i * b.2 j * g i j)
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib]; abel)
    (by
      intro c a b
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
        LinearMap.smul_apply, smul_apply, smul_eq_mul,
        mul_add, Finset.mul_sum]
      simp only [mul_assoc, mul_left_comm c])
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib]; abel)
    (by
      intro c a b
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul,
        mul_add, Finset.mul_sum]
      simp only [mul_assoc, mul_left_comm c])

theorem payment_apply (e : Euler v) (m : ι → Form v) (g : ι → ι → ℝ)
    (a b : Side v ι) :
    payment e m g a b =
      e a.1 b.1 +
      (∑ i, a.2 i * b.1.dot (m i)) +
      (∑ i, b.2 i * a.1.dot (m i)) +
      ∑ i, ∑ j, a.2 i * b.2 j * g i j := rfl

end Energy

namespace Deg

variable {L : Type*} (d : Deg L (Form v))

/-- The scalar degree obtained from `d` by pairing its values with the test form `X`. -/
def test (X : Form v) : Deg L ℝ := d.map (X.dot)

variable [RankLat L]

section
variable [Fintype ι]

/-- The degree tested at the form of side `a`, charged by the flags `f` with the amounts of `a`. -/
def side (f : ι → F L) (a : Side v ι) : Deg L ℝ :=
  (d.test a.1).charges f a.2

/-- The bilinear payment on sides from the Euler form, the flag degrees and the pairings of the
flags. -/
def cross (e : Euler v) (f : ι → F L) : Side v ι →ₗ[ℝ] Side v ι →ₗ[ℝ] ℝ :=
  payment e (fun i => d.fd (f i)) (fun i j => pair (f i) (f j))

/-- The cross term of `a`, `b` for `e` minus `k` times the cross term of `z` with itself for the
zero Euler form. -/
def adjust (e : Euler v) (f : ι → F L) (a b z : Side v ι) (k : ℝ) : ℝ :=
  d.cross e f a b - k * d.cross 0 f z z

end

/-- The EI inequality: energy of side `a` plus the adjustment is at most the energy of side `a + b`,
for compatible sides. -/
def Ineq (e : Euler v) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : ι → F L}, (∀ i, d.FinReg (f i)) →
    ∀ {a b z : Side v ι} {k : ℝ}, Compatible a b z k →
      (d.side f a).energy + (d.adjust e f a b z k : EReal) ≤ (d.side f (a+b)).energy

/-- An energy base satisfying the growth condition. -/
structure EGrowth : Prop extends d.EBase where
  growth : d.Growth

/-- An energy growth system that is also closed. -/
structure ESystem : Prop extends d.EGrowth where
  closed : d.EClosed

/-- The degree `d` satisfies growth and the EI inequality for the symmetric Euler form `e`. -/
structure EI (e : Euler v) : Prop extends d.EGrowth where
  symm : e.IsSymm
  ineq : d.Ineq e

/-- A degree satisfying both the EI condition for `e` and the energy system conditions. -/
structure EIGood (e : Euler v) : Prop extends d.EI e, d.ESystem

/-- Optimizer bound on probe pairs. We allow an existential witness; in
fact any optimizer works and in particular the canonical `opt`, under
the base and growth hypotheses. -/
def ProbeOpt (e : Euler v) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : ι → F L}, (∀ i, d.FinReg (f i)) →
    ∀ (p q : Probe v) {a b z : ι → ℝ}, Coeff a b z →
      ∃ u : F L, d.Adm u ∧ (d.side f (p.sq, a)).IsOpt u ∧
        d.adjust e f (p.sq, a) (q.sq, b) (p.xy q, z) (p.k q) ≤
          (d.side f (q.sq, b)).fd u

/-- Updated Euler form after charging by one flag `f` with coefficient `m`. -/
def chargeEuler (e : Euler v) (f : F L) (m : Form v) : Euler v :=
  e + (2:ℝ) • m.Q (d.fd f) + size f ^ 2 • m.Q m

/-- Updated Euler form after charging by flags `f` with coefficients `m`. -/
def chargesEuler [Fintype ι] (e : Euler v) (f : ι → F L) (m : ι → Form v) : Euler v :=
  e + (∑ i, (2:ℝ) • (m i).Q (d.fd (f i))) +
    ∑ i, ∑ j, pair (f i) (f j) • (m i).Q (m j)

end Deg
end OAI.NumberTheory.BSD.RADCOM
