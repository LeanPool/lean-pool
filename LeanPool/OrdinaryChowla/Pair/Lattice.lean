/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Pullbacks
public import LeanPool.OrdinaryChowla.LocalLift.Changes
public import LeanPool.OrdinaryChowla.Pair.Children
public import LeanPool.OrdinaryChowla.Transport.ReverseAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lattice -/

@[expose] public section
noncomputable section

/-! ## Lattice Model -/

section

open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- The source of the child trajectories is specified by its filtration.
The readout, metric and lattice come from E and are allowed to vary. -/
theorem lattice_of_model (A : Data D B π (k + 1) u)
    (K : LieSubalgebra ℚ L) [TopologicalSpace (ℝ ⊗[ℚ] K)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)]
    [T2Space (ℝ ⊗[ℚ] K)]
    (F : NilpotentLieFiltration K s)
    (hF : ∀ j, ∀ x ∈ F.layer j, K.incl x ∈ D.filtration.layer j)
    (E : RationalFilteredNilmanifold K s n) (he : E.filtration = F)
    (R : Data E B (π.comp K.incl) k q)
    (g : Paths B.filtration)
    (hg : g ∈ (A.orbit.π.comp (Direct.projectOrbit F D.filtration K.incl hF)).range)
    (hQ' : 1 ≤ Q') (hq' : (Q' : ℝ) ≤ Real.exp q) {t W : ℕ}
    (ht : 0 < t) (ht' : Q * t ≤ Q') (hW : Q * (W + 1) ≤ Q')
    (hpull : ∀ hι : ∀ j x, x ∈ E.filtration.layer j → K.incl x ∈ D.filtration.layer j,
      ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P * H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Freeze.Pullback E D K.incl hι (P * H) t W a r) :
    LatticeChild A (Direct.projectOrbit F D.filtration K.incl hF) g P H Q Q' m q := by
  subst F
  let ι := Direct.projectOrbit E.filtration D.filtration K.incl hF
  have hπ : A.orbit.π.comp ι = R.orbit.π :=
    projection_comp E.filtration D.filtration B.filtration K.incl π
      hF A.layers R.layers (fun _ => rfl)
  have hr : g ∈ R.orbit.π.range := by rw [← hπ]; exact hg
  refine ⟨E.Space, R.orbit, ?_, ?_, .native R hQ' hq' hr, ?_⟩
  · exact fun x => (DFunLike.congr_fun hπ x).symm
  · intro p b x
    refine ⟨Transport.reverse E.filtration.realification p b x, ?_, ?_⟩
    · change progression D.filtration.realification p b
        (Direct.projectOrbit E.filtration D.filtration K.incl hF
          (Transport.reverse E.filtration.realification p b x)) = _
      rw [← Direct.projectOrbit_progression, Transport.progression_reverse]
    · intro i
      rw [← R.progression_read, Transport.progression_reverse]
  · intro a r hs hgrid
    exact ⟨t, W, ht, ht', hW, hpull hF a r hs hgrid⟩

theorem lattice_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      let v := (u + c) ^ c
      u + v + 2 ≤ (u + C) ^ C ∧ (v + 2) ^ 4 ≤ (u + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    (X + V + 2 + (V + 2) ^ 4)
  refine ⟨C, hC, fun u hu => ?_⟩
  let v := (u + c) ^ c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have h₁ : u + v + 2 + (v + 2) ^ 4 ≤ (u + C) ^ C := by
    simpa [X, V, v, Polynomial.eval₂_pow] using h u hu₀
  have hv : 0 ≤ v := by unfold v; positivity
  exact ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ (v + 2) ^ 4)).trans h₁,
    (le_add_of_nonneg_left (by positivity : 0 ≤ u + v + 2)).trans h₁⟩

theorem lattice_size {v : ℝ} (hv : 0 ≤ v) (hQ : (Q : ℝ) ≤ Real.exp u)
    {y : ℕ} (hy : (y : ℝ) ≤ Real.exp v) :
    Q * (y + 1) ≤ ⌈Real.exp (u + v + 1)⌉₊ := by
  have h₁ : (y : ℝ) + 1 ≤ Real.exp v * Real.exp 1 := by
    calc
      _ ≤ Real.exp v * 2 := by linarith [Real.one_le_exp hv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1])
        (Real.exp_pos _).le
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add, Real.exp_add, mul_assoc]
  exact mul_le_mul hQ h₁ (by positivity) (Real.exp_pos _).le

end Chowla.LocalLift

end

open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)

/-- Lattice children of a subgroup comparison. The denominator range
is chosen once from u, independent of the prime, test and row data.
The same logarithmic budget q suffices for every child. -/
theorem lattice_children (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e n k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      {u : ℝ} (A : Data D B π (k + 1) u), 1 ≤ u →
      ∀ {P H Q : ℕ} {ε : ℝ}, 0 < P → 0 < H → 1 ≤ Q → (Q : ℝ) ≤ Real.exp u → 0 ≤ ε →
      ∀ (K : LieSubalgebra ℚ L) {v : L}, v ∉ K → π v = 0 →
      ∀ (E : RationalFilteredNilmanifold K s n),
        E.filtration = D.filtration.restrictLieSubalgebra K → E.GeometryComplexityLE u →
        (∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ u) →
      ∀ (g : Paths B.filtration) (z : Paths B.filtration × Paths B.filtration),
        rem g z ∈ (A.orbit.π.comp (subgroupPaths D K)).range →
      ∀ new : Transport.Bound (Paths D.filtration), Realizes A P H new z →
      ∀ q : ℝ, (u + C) ^ C ≤ q →
        A.orbit.Children (progression B.filtration.realification) g (P * H) Q P
          (subgroupPaths D K) new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  obtain ⟨c, hc, hpull⟩ := Freeze.exists_pullbacks.{0, 0} s
  obtain ⟨C, hC, hbudget⟩ := lattice_budget c
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ d e n k D B π u A hu P H Q ε hP hH hQ hQ' hε
    K v hv hπ E hf hE he g z hg new hr q hq
  let w := (u + c) ^ c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have huw : u ≤ w := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u + c) (by omega : c ≠ 0))
  have hw := hu₀.trans huw
  obtain ⟨h₁, h₂⟩ := hbudget u hu
  let Q' := ⌈Real.exp (u + w + 1)⌉₊
  have hQ₁ : 1 ≤ Q' := one_le_ceil_exp _
  have hQ₂ : (Q' : ℝ) ≤ Real.exp q := by
    apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ u + w + 1)).trans
    apply Real.exp_le_exp.mpr
    rw [show u + w + 1 + 1 = u + w + 2 by ring]
    exact h₁.trans hq
  have hN := Nat.mul_pos hP hH
  refine children_of_denominators (Q':=Q') A _ g z new hε hN hr ?_
  intro m hm hm'
  let : FiniteDimensional ℚ K := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := native_t2 E
  obtain ⟨E', hfil, hbasis, hgeom, t, W, ht, ht', hW, hfun⟩ :=
    hpull E D K.incl u hu hE A.source (fun i j => he j i) m hm hm'
  have hfil' := hfil.trans hf
  have hmap (i j) : rationalLogHeight (D.basis.repr (K.incl (E'.basis i)) j) ≤ w := by
    rw [hbasis]
    exact (he i j).trans huw
  have R := ((A.mono le_rfl huw).restrict hw K hv hπ E' hfil' hgeom hmap).mono
    le_rfl (h₂.trans hq)
  have ht₁ : Q * t ≤ Q' :=
    (Nat.mul_le_mul_left Q (Nat.le_succ t)).trans (lattice_size hw hQ' ht')
  have hW₁ : Q * (W + 1) ≤ Q' := lattice_size hw hQ' hW
  exact lattice_of_model A K (D.filtration.restrictLieSubalgebra K) (fun _ _ h => h)
    E' hfil' R (rem g z) hg hQ₁ hQ₂ ht ht₁ hW₁ (fun hι => hfun hι _ hN)

end Chowla.LocalLift
