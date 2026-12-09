/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiniteStrictKMSLocality.C113IsingTheoremOne
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalIsingRightUpper
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalIsingUpper
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalWidthInjectivity
public import LeanPool.FiniteStrictKMSLocality.SolutionAppendixF
public import LeanPool.FiniteStrictKMSLocality.SolutionBR12
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_physical_ising_sharp_jump_width_minima :
    ∀ {n : ℕ},
      2 ≤ n + 1 →
        ∀ (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ),
          (∀ (s : Fin (n + 1)), 0 < h s) →
            (∀ (s : Fin n), 0 < J s) →
              0 < β →
                have M := C113.KMSCovariance.gibbsWeight β (C113.JW.physicalHamiltonian h J);
                InfSet.sInf (C113.physicalNoiseWidths M) = (n + 1) / 2 + 1 ∧
                  InfSet.sInf (C113.physicalPrimitiveWidths M) = (n + 1) / 2 + 1 :=
  _root_.C113.physical_ising_sharp_jump_width_minima

public theorem problem_physical_forward_tail_injective :
    ∀ {n a k : ℕ} {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ} {β : ℝ},
      (∀ (s : Fin (n + 1)), 0 < h s) →
        (∀ (s : Fin n), 0 < J s) →
          0 < β →
            2 * k ≤ n + 1 →
              a + k ≤ n + 1 →
                ∀ (X : C113.JW.SpinMatrix (n + 1)),
                  Membership.mem (γ :=
                      Submodule ℂ (Matrix (C113.SpinConfig (n + 1)) (C113.SpinConfig (n + 1)) ℂ))
                      (C113.spinLocalSubspace (C113.spinInterval (n + 1) a (a + k))) X →
                    Matrix.trace X = 0 →
                      (have M := NormedSpace.exp ((-β / 2) • C113.JW.physicalHamiltonian h J);
                        C113.spinForbiddenTailZero k (M * X * M⁻¹)) →
                        X = 0 :=
  _root_.C113.physical_forward_tail_injective

public theorem problem_exists_physical_ising_primitive_boundary.{u_1} :
    ∀ {n k : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ),
      (∀ (i : Fin (n + 1)), 0 < h i) →
        (∀ (i : Fin n), 0 < J i) →
          0 < β →
            k ≤ n + 1 →
              n + 1 < 2 * k →
                ∃ (L : C113.JW.SpinMatrix (n + 1)) (B : C113.JW.SpinMatrix (n + 1)) (v :
                  Fin (2 * n + 1 + 1) → ℂ),
                  have M := NormedSpace.exp ((-β / 2) • C113.JW.physicalHamiltonian h J);
                  have jumps : PUnit.{u_1 + 1} → C113.JW.SpinMatrix (n + 1) :=
                    fun (_x : PUnit.{u_1 + 1}) ↦ L;
                  L = C113.JW.majoranaCombination (C113.JW.physicalMajorana n) v ∧
                    (∀ (i : Fin (2 * n + 1 + 1)), 2 * k ≤ (↑i : ℕ) → v i = 0) ∧
                      L ≠ 0 ∧
                        Membership.mem (γ :=
                            Submodule ℂ
                              (Matrix (C113.SpinConfig (n + 1)) (C113.SpinConfig (n + 1)) ℂ))
                            (C113.spinLocalSubspace (C113.spinInterval (n + 1) 0 k)) L ∧
                          Matrix.trace L = 0 ∧
                            √((Matrix.conjTranspose L * L).trace.re / 2 ^ (n + 1)) = 1 ∧
                              L * Matrix.conjTranspose L + Matrix.conjTranspose L * L = (2 :
                                ℂ) • 1 ∧
                                Norm.norm (self :=
                                      NormedRing.toNorm (self := Matrix.instL2OpNormedRing)) L ≤
                                    √2 ∧
                                  M * Matrix.conjTranspose L = L * M ∧
                                    Matrix.IsHermitian B ∧
                                      B * M + M * B =
                                          (Complex.I / 2) •
                                            (C113.jumpIntensity jumps * M -
                                              M * C113.jumpIntensity jumps) ∧
                                        (∀
                                            (X :
                                              Matrix (C113.SpinConfig (n + 1))
                                                (C113.SpinConfig (n + 1)) ℂ),
                                            C113.generator B jumps (C113.gamma M X) =
                                              C113.gamma M (C113.generatorAdjoint B jumps X)) ∧
                                          C113.generator B jumps (M * M) = 0 ∧
                                            ∀ (Y : C113.JW.SpinMatrix (n + 1)),
                                              Matrix.trace Y = 1 →
                                                Filter.Tendsto
                                                  (fun (t : ℝ) ↦
                                                    (NormedSpace.exp
                                                          ((↑t : ℂ) •
                                                            C113.stateGeneratorVecCoordinate B
                                                              jumps)).mulVec
                                                      (Matrix.vec Y))
                                                  Filter.atTop
                                                  (nhds ((M * M).trace⁻¹ • (M * M)).vec) :=
  _root_.C113.JW.exists_physical_ising_primitive_boundary

public theorem problem_exists_physical_ising_primitive_right_boundary.{u_1} :
    ∀ {n k : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ),
      (∀ (i : Fin (n + 1)), 0 < h i) →
        (∀ (i : Fin n), 0 < J i) →
          0 < β →
            k ≤ n + 1 →
              n + 1 < 2 * k →
                ∃ (v : Fin (2 * n + 1 + 1) → ℂ) (B : C113.JW.SpinMatrix (n + 1)),
                  have L := C113.JW.majoranaCombination (C113.JW.rightPhysicalMajorana n) v;
                  have M := NormedSpace.exp ((-β / 2) • C113.JW.physicalHamiltonian h J);
                  have jumps : PUnit.{u_1 + 1} → C113.JW.SpinMatrix (n + 1) :=
                    fun (_x : PUnit.{u_1 + 1}) ↦ L;
                  (∀ (i : Fin (2 * n + 1 + 1)), 2 * k ≤ (↑i : ℕ) → v i = 0) ∧
                    L ≠ 0 ∧
                      Membership.mem (γ :=
                          Submodule ℂ
                            (Matrix (C113.SpinConfig (n + 1)) (C113.SpinConfig (n + 1)) ℂ))
                          (C113.spinLocalSubspace (C113.spinInterval (n + 1) (n + 1 - k) (n + 1)))
                          L ∧
                        Matrix.trace L = 0 ∧
                          √((Matrix.conjTranspose L * L).trace.re / 2 ^ (n + 1)) = 1 ∧
                            L * Matrix.conjTranspose L + Matrix.conjTranspose L * L = (2 : ℂ) • 1 ∧
                              Norm.norm (self :=
                                    NormedRing.toNorm (self := Matrix.instL2OpNormedRing)) L ≤
                                  √2 ∧
                                M * Matrix.conjTranspose L = L * M ∧
                                  Matrix.IsHermitian B ∧
                                    B * M + M * B =
                                        (Complex.I / 2) •
                                          (C113.jumpIntensity jumps * M -
                                            M * C113.jumpIntensity jumps) ∧
                                      (∀
                                          (X :
                                            Matrix (C113.SpinConfig (n + 1))
                                              (C113.SpinConfig (n + 1)) ℂ),
                                          C113.generator B jumps (C113.gamma M X) =
                                            C113.gamma M (C113.generatorAdjoint B jumps X)) ∧
                                        C113.generator B jumps (M * M) = 0 ∧
                                          ∀ (Y : C113.JW.SpinMatrix (n + 1)),
                                            Matrix.trace Y = 1 →
                                              Filter.Tendsto
                                                (fun (t : ℝ) ↦
                                                  (NormedSpace.exp
                                                        ((↑t : ℂ) •
                                                          C113.stateGeneratorVecCoordinate B
                                                            jumps)).mulVec
                                                    (Matrix.vec Y))
                                                Filter.atTop
                                                (nhds ((M * M).trace⁻¹ • (M * M)).vec) :=
  _root_.C113.JW.exists_physical_ising_primitive_right_boundary

public theorem problem_physical_restriction_bound.{u_1} :
    ∀ {N : ℕ} {L : Fin N → Type u_1} [(i : Fin N) → Fintype (L i)]
      [(i : Fin N) → DecidableEq (L i)] [∀ (i : Fin N), Nonempty.{u_1 + 1} (L i)]
      (D : C113AppendixF.Chain (L := L))
      {Q : Matrix (C113AppendixF.Config L) (C113AppendixF.Config L) ℂ} {l u R : ℕ},
      l < u →
        u ≤ N →
          C113AppendixF.Supports L (C113AppendixF.interval l u) Q →
            ∀ {β J : ℝ},
              0 < β →
                0 < J →
                  (∀ (i : ℕ),
                      Norm.norm (self := NormedRing.toNorm (self := Matrix.instL2OpNormedRing))
                          (D.bondAt (L := L) i) ≤
                        J) →
                    1 ≤ R →
                      Norm.norm (self := NormedRing.toNorm (self := Matrix.instL2OpNormedRing))
                          (C113AppendixF.thermalCompletion
                              (C113AppendixF.Chain.restrictedH_hermitian (L := L) D 0 N) β Q -
                            C113AppendixF.thermalCompletion (H :=
                              D.restrictedH (L := L) (l - (R - 1)) (u + (R - 1)))
                              (C113AppendixF.Chain.restrictedH_hermitian (L := L) D (l - (R - 1))
                                (u + (R - 1)))
                              β Q) ≤
                        Norm.norm (self := NormedRing.toNorm (self := Matrix.instL2OpNormedRing))
                            Q *
                          C113AppendixF.thermalTail R (β * J) :=
  _root_.C113AppendixF.physical_restriction_bound

public theorem problem_single_jump_common_time_lower_bound.{u_1} :
    ∀ {N : ℕ} {L : Fin N → Type u_1} [(i : Fin N) → Fintype (L i)]
      [(i : Fin N) → DecidableEq (L i)] [∀ (i : Fin N), Nonempty.{u_1 + 1} (L i)]
      (D : C113AppendixF.Chain (L := L))
      {B j : Matrix (C113AppendixF.Config L) (C113AppendixF.Config L) ℂ},
      B.IsHermitian →
        j.trace = 0 →
          ∀ {β J α : ℝ},
            0 < β →
              0 < J →
                0 < α ∧ α < 1 →
                  (∀ (i : ℕ),
                      Norm.norm (self := NormedRing.toNorm (self := Matrix.instL2OpNormedRing))
                          (D.bondAt (L := L) i) ≤
                        J) →
                    C113AppendixF.singleStrictKMS
                        (NormedSpace.exp ((-(↑β : ℂ) / 2) • D.restrictedH (L := L) 0 N)) B j →
                      ∀ {k : ℕ},
                        1 ≤ k →
                          k < N →
                            C113AppendixF.Supports L (C113AppendixF.interval 0 k) j →
                              ∀ (x : Fin N),
                                (↑x : ℕ) + 1 = N →
                                  ∀ [Nontrivial.{u_1} (L x)],
                                    have d :=
                                      2 *
                                          Norm.norm (self :=
                                              NormedRing.toNorm (self :=
                                                Matrix.instL2OpNormedRing))
                                              j ^
                                            2 *
                                        C113AppendixF.thermalTail (N - k) (β * J);
                                    (if d = 0 then ⊤ else (↑((1 - α) / d) : EReal)) ≤
                                      C113AppendixF.ordinaryCommonTime B j α :=
  _root_.C113AppendixF.single_jump_common_time_lower_bound

public theorem problem_exists_base_bridge_scalar_kernel_and_gap_of_sector_i16.{u_1} :
    ∀ {b : Type u_1} [Fintype b] [DecidableEq b] [Nonempty b]
      {A B lPlus lMinus : Matrix b b ℂ},
      @Matrix.PosDef _ _ _ Complex.partialOrder _ A →
        @Matrix.PosDef _ _ _ Complex.partialOrder _ B →
          A * lPlus.conjTranspose = lPlus * A →
            B * lMinus.conjTranspose = lMinus * B →
              C113Pilot.SectorI16Package A lPlus →
                C113Pilot.SectorI16Package B lMinus →
                  ∀ {r : ℝ},
                    r ≠ 0 →
                      lPlus * lPlus.conjTranspose + lPlus.conjTranspose * lPlus = (2 : ℂ) • 1 →
                        ∃ (BPlus : Matrix b b ℂ) (BMinus : Matrix b b ℂ),
                          BPlus.IsHermitian ∧
                            BMinus.IsHermitian ∧
                              ∃ (C : Matrix (b ⊕ b) (b ⊕ b) ℂ),
                                C.IsHermitian ∧
                                  C * C113Pilot.sectorDiagonal A B +
                                        C113Pilot.sectorDiagonal A B * C =
                                      (Complex.I / 2) •
                                        ((C113Pilot.jumpIntensity fun (_x : Unit) ↦
                                              C113Pilot.bridge A B r) *
                                            C113Pilot.sectorDiagonal A B -
                                          C113Pilot.sectorDiagonal A B *
                                            C113Pilot.jumpIntensity fun (_x : Unit) ↦
                                              C113Pilot.bridge A B r) ∧
                                    (∀ (X : Matrix (b ⊕ b) (b ⊕ b) ℂ),
                                        (C113Pilot.kmsDirichletCoordinate
                                                    (C113Pilot.sectorDiagonal A B)
                                                    (C113Pilot.sectorDiagonal BPlus BMinus)
                                                    (C113Pilot.conditionalJumps lPlus lMinus) +
                                                  C113Pilot.kmsDirichletCoordinate
                                                    (C113Pilot.sectorDiagonal A B) C
                                                    fun (_x : Unit) ↦
                                                    C113Pilot.bridge A B r).mulVec
                                              ((@CFC.sqrt _ Matrix.instPartialOrder _ _ _ _ _ _
                                                    Matrix.instStarOrderedRing _
                                                    Matrix.instNonnegSpectrumClass
                                                    (C113Pilot.kmsCoordinateMetric
                                                      (C113Pilot.sectorDiagonal A B))).mulVec
                                                X.vec) =
                                            0 →
                                          ∃ (z : ℂ), X = z • 1) ∧
                                      ∃ (g : ℝ),
                                        0 < g ∧
                                          ∀ (v : EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b))),
                                            ‖v‖ = 1 →
                                              Star.star
                                                      ((@CFC.sqrt _ Matrix.instPartialOrder _ _ _
                                                            _ _ _ Matrix.instStarOrderedRing _
                                                            Matrix.instNonnegSpectrumClass
                                                            (C113Pilot.kmsCoordinateMetric
                                                              (C113Pilot.sectorDiagonal A
                                                                B))).mulVec
                                                        (Matrix.vec 1)) ⬝ᵥ
                                                    (EuclideanSpace.equiv ((b ⊕ b) × (b ⊕ b)) ℂ :
                                                        EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)) →
                                                          (b ⊕ b) × (b ⊕ b) → ℂ)
                                                      v =
                                                  0 →
                                                g ≤
                                                  (Star.star
                                                        ((EuclideanSpace.equiv ((b ⊕ b) × (b ⊕ b))
                                                              ℂ :
                                                            EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)) →
                                                              (b ⊕ b) × (b ⊕ b) → ℂ)
                                                          v) ⬝ᵥ
                                                      (C113Pilot.kmsDirichletCoordinate
                                                              (C113Pilot.sectorDiagonal A B)
                                                              (C113Pilot.sectorDiagonal BPlus
                                                                BMinus)
                                                              (C113Pilot.conditionalJumps lPlus
                                                                lMinus) +
                                                            C113Pilot.kmsDirichletCoordinate
                                                              (C113Pilot.sectorDiagonal A B) C
                                                              fun (_x : Unit) ↦
                                                              C113Pilot.bridge A B r).mulVec
                                                        ((EuclideanSpace.equiv ((b ⊕ b) × (b ⊕ b))
                                                              ℂ :
                                                            EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)) →
                                                              (b ⊕ b) × (b ⊕ b) → ℂ)
                                                          v)).re :=
  _root_.C113Pilot.exists_base_bridge_scalar_kernel_and_gap_of_sector_i16
