/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Limits
public import LeanPool.OrdinaryChowla.LocalLift.Projected
public import LeanPool.OrdinaryChowla.Pair.Realize
public import LeanPool.OrdinaryChowla.Pair.Lattice
public import LeanPool.OrdinaryChowla.Freeze.Model

/-! # One finite branch for a subgroup avoiding the kernel line

The subgroup is given by a small rational spanning family. The fixed
native model it determines supplies simultaneous projection bounds
and the initial lattice for every subsequent refinement. The global
pair list is selected before the local factorization is known.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (progression Quality cap cap_upper)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q t C : ℕ} {p q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- Exponent bounding the lattice cost of the child problems. -/
def latticeExponent (s : ℕ) := Classical.choose (lattice_children s)

lemma latticeExponent_two (s : ℕ) : 2 ≤ latticeExponent s :=
  (Classical.choose_spec (lattice_children s)).1

/-- Stage budgets specialized to the movement, affine and lattice exponents. -/
abbrev Table (hs : 1 ≤ s) (C : ℕ) (p q : ℝ) :=
  Limits s C (moveExponent hs) (affineExponent s) (latticeExponent s) p q

variable {hs : 1 ≤ s}

lemma Table.wy' (b : Table hs C p q) : b.w ≤ b.y :=
  (le_add_of_nonneg_right zero_le_one).trans b.wy

lemma Table.uz (b : Table hs C p q) : b.u ≤ b.z :=
  ((b.uw.trans (Table.wy' b)).trans b.yz)

lemma Table.uf (b : Table hs C p q) : b.u ≤ b.f :=
  ((Table.uz b).trans b.zj).trans b.jf

lemma Table.ux (b : Table hs C p q) : b.u ≤ b.x :=
  ((Table.uf b).trans b.fl).trans b.lx

lemma Table.wq (b : Table hs C p q) : b.w ≤ q :=
  (((((((Table.wy' b).trans b.yz).trans b.zj).trans b.jf).trans b.fl).trans b.lx).trans b.xq.le)

lemma Table.scales (b : Table hs C p q) (sc : Scales P H₀ H p) (hr : exp q ≤ H₀) :
    2 ≤ H ∧ 0 < P ∧ exp b.x < P := by
  have h₂ := (sc.ge.trans b.start).trans (Table.ux b)
  have h₀ : (2 : ℝ) ≤ H₀ := by linarith [Real.add_one_le_exp q, b.xq]
  have hm : 2 ≤ H₀ := by exact_mod_cast h₀
  have hn : H₀ ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans sc.prime
  exact ⟨hm.trans sc.length, by omega, ((exp_lt_exp.mpr b.xq).trans_le hr).trans_le
    (Nat.cast_le.mpr hn)⟩

theorem subgroup_branch (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k + 1) b.u)
    (hQ : 1 ≤ Q) (hq : (Q : ℝ) ≤ exp b.u) (ht : (t : ℝ) ≤ exp b.z)
    (hε : 0 ≤ ε) (g : Paths B.filtration)
    (K : LieSubalgebra ℚ L) {v : L} (hK : StepDrop.Small D K b.w)
    (hv : v ∉ K) (hπ : π v = 0) :
    let l := progression B.filtration.realification
    (A.orbit.problem l g (P * H) Q).Branch P (P * H) ε t 1
      (cap (moveExponent hs) b.j * ⌈exp b.x⌉₊) (Ranked s k P H q)
      (A.orbit.factors l g (P * H) Q (subgroupPaths D K)
        (Quality D.filtration D.basis H ⌈exp b.w⌉₊)) := by
  have hu := sc.ge.trans b.start
  have hu₁ : 1 ≤ b.u := by linarith
  have hu₀ := zero_le_one.trans hu₁
  have hw := hu₀.trans b.uw
  have hy := hw.trans (Table.wy' b)
  have hz := hy.trans b.yz
  have hj := hz.trans b.zj
  have hf := hj.trans b.jf
  have hx := hf.trans (b.fl.trans b.lx)
  have hzf := b.zj.trans b.jf
  have hyf := b.yz.trans hzf
  have hfx := b.fl.trans b.lx
  have hyx := hyf.trans hfx
  obtain ⟨hH, hP, hroom⟩ := Table.scales b sc hr
  have hH' : 0 < H := by omega
  have hh : 0 < (H : ℝ) := Nat.cast_pos.mpr hH'
  have hX : (⌈exp b.w⌉₊:ℝ) ≤ exp b.z :=
    (ceil_exp_le_exp_add_one hw).trans (exp_le_exp.mpr (b.wy.trans b.yz))
  have hbase : (cap (mapExponent s) b.z : ℝ) ≤ exp b.j :=
    (cap_upper (mapExponent s) hz).trans (exp_le_exp.mpr b.image)
  have hmove : (cap (moveExponent hs) b.j : ℝ) ≤ exp b.f :=
    (cap_upper (moveExponent hs) hj).trans (exp_le_exp.mpr b.move)
  have hadj : (cap (productExponent s) (pushedHeight s b.f) : ℝ) ≤ exp b.l :=
    (cap_upper (productExponent s) (hf.trans (pushedHeight_ge s hf))).trans
      (exp_le_exp.mpr b.correction)
  have hc : exp (power (moveExponent hs) b.j) ≤ H₀ :=
    (exp_le_exp.mpr ((((le_add_of_nonneg_right zero_le_one).trans b.move).trans
      hfx).trans b.xq.le)).trans hr
  obtain ⟨w, hs', hw'⟩ := hK
  obtain ⟨E, hfil, _, hE, he⟩ := Freeze.restricted_model D K w hs' hw
    (A.source.mono _ b.uw) hw'
  obtain ⟨F, eb, el, eg, em, ep, ei, eo⟩ := E
  change F = _ at hfil
  subst F
  let E : RationalFilteredNilmanifold K s (Module.finrank ℚ K) :=
    ⟨D.filtration.restrictLieSubalgebra K, eb, el, eg, em, ep, ei, eo⟩
  have hE' : E.GeometryComplexityLE b.y := hE.mono _ b.model
  have he' (i j) : rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ b.y :=
    (he i j).trans b.wy
  let A₀ := A.mono le_rfl (b.uw.trans (Table.wy' b))
  let A' := (A₀.restrict hy K hv hπ E rfl hE' he').mono le_rfl b.restriction
  let A₁ := A.mono le_rfl (Table.uz b)
  let A₂ := A₁.mono le_rfl hzf
  have hi : ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j :=
    fun _ _ h => h
  have comp : A.orbit.π.comp (subgroupPaths D K) =
      Direct.projectOrbit E.filtration B.filtration (π.comp K.incl) A'.layers :=
    projection_comp E.filtration D.filtration B.filtration K.incl π hi A.layers A'.layers
      (fun _ => rfl)
  have hctrl := Data.controlled hs (A'.mono le_rfl b.zj) sc.length sc.lower hc
    (ht.trans (exp_le_exp.mpr b.zj)) hbase
  rw [← comp] at hctrl
  have hcorrect := A₂.adjusts (A'.mono le_rfl hzf) (fun i j => (he' i j).trans hyf)
    hi hh (hX.trans (exp_le_exp.mpr hzf)) hmove
  refine Orbit.factor_branch (D := A.orbit) (ι := subgroupPaths D K) hctrl
    (fun _ _ h => quality_project A₁.source A₁.target (fun i j => A₁.height j i)
      A.layers hh.le hX h) hcorrect ?_
  intro z hout hz'
  have hrz := realizes_global A₂ (hu₁.trans (Table.uf b)) b.fl b.lift b.extend b.lx
    hH' hroom hmove hadj z hout
  exact (Classical.choose_spec (lattice_children s)).2 (A₂.mono le_rfl hfx)
    (hu₁.trans (Table.ux b)) hP hH' hQ (hq.trans (exp_le_exp.mpr (Table.ux b))) hε
    K hv hπ E rfl (hE'.mono _ hyx) (fun i j => (he' i j).trans hyx) g z hz'
    _ hrz q b.lattice

end Chowla.LocalLift
