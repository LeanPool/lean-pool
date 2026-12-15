/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DFT.Lattice.Generic.DensityDim.Fermions
public import LeanPool.DFT.Lattice.GenericHK
public import LeanPool.DFT.Lattice.KohnSham.Hypersimplex
public import LeanPool.DFT.Lattice.KohnSham.RegularizedKS
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_generic_hk_lattice_fermions_w :
    ∀ {M N : ℕ} {G : SimpleGraph (Fin M)} [DecidableRel G.Adj],
      G.Connected →
        ∀ {t : Fin M → Fin M → ℝ},
          (∀ (a b : Fin M), G.Adj a b → t a b = t b a) →
            ∀ {s : ℝ},
              (∀ (a b : Fin M), G.Adj a b → 0 < s * t a b) →
                0 < N →
                  N < M →
                    ∀ (Vint : DFT.Conf M N → ℝ),
                      ∃ (Z : Set (Fin M → ℝ)),
                        IsClosed Z ∧
                          interior Z = ∅ ∧
                            (MeasureTheory.MeasureSpace.volume : Set (Fin M → ℝ) → ENNReal)
                                  Z =
                                0 ∧
                              {v : Fin M → ℝ | DFT.NonUV (DFT.H0Fw G t Vint) DFT.occF v} ⊆ Z :=
  _root_.DFT.generic_hk_lattice_fermions_w

public theorem problem_dimH_nonUVDens_lattice_fermions_w :
    ∀ {M N : ℕ} {G : SimpleGraph (Fin M)} [DecidableRel G.Adj],
      G.Connected →
        ∀ {t : Fin M → Fin M → ℝ},
          (∀ (a b : Fin M), G.Adj a b → t a b = t b a) →
            ∀ {s : ℝ},
              (∀ (a b : Fin M), G.Adj a b → 0 < s * t a b) →
                0 < N →
                  N < M →
                    ∀ (Vint : DFT.Conf M N → ℝ),
                      dimH (DFT.NonUVDens (DFT.H0Fw G t Vint) DFT.occF) ≤ (↑M : ENNReal) - 3 :=
  _root_.DFT.dimH_nonUVDens_lattice_fermions_w

public theorem problem_ks_potential_exists_interior :
    ∀ {M N : ℕ} (G : SimpleGraph (Fin M)) [DecidableRel G.Adj] (t : ℝ),
      0 < N →
        ∀ (hNM : N < M) {ρ : Fin M → ℝ},
          (∀ (i : Fin M), 0 < ρ i ∧ ρ i < 1) →
            Eq (α := ℝ) (∑ i : Fin M, ρ i) (↑N : ℝ) →
              let _ : Nonempty (DFT.Conf M N) := DFT.conf_nonempty hNM.le
              ∃ (vs : Fin M → ℝ),
                ∃ Γ ∈ DFT.Ens (DFT.H0F G t (0 : DFT.Conf M N → ℝ)) DFT.occF vs, DFT.ensDens
                  DFT.occF Γ = ρ :=
  _root_.DFT.ks_potential_exists_interior

public theorem problem_lattice_myksoda.{u_1, u_2} :
    ∀ {C : Type u_1} {V : Type u_2} [Fintype C] [DecidableEq C]
      [Fintype V] [Nonempty C] {ε : ℝ} {H0 H0' : Matrix C C ℝ}
      {n : V → C → ℝ},
      0 < ε →
        H0.IsSymm →
          H0'.IsSymm →
            ∀ (v : EuclideanSpace ℝ V) {x x' : ℕ → EuclideanSpace ℝ V},
              (∀ (i : ℕ),
                  DFT.gFreg H0' n ε (x' i) =
                    -(v + DFT.gFreg H0 n ε (x i) - DFT.gFreg H0' n ε (x i))) →
                (∀ (i : ℕ),
                    x (i + 1) =
                      x i +
                        DFT.ksStep ε (DFT.gFreg H0 n ε (x i) + v) (x' i - x i) •
                          (x' i - x i)) →
                  (Antitone (β := ℝ) fun (i : ℕ) ↦
                      DFT.Freg H0 n ε (x i) + Inner.inner ℝ v (x i)) ∧
                    (∃ (z : EuclideanSpace ℝ V) (φ : ℕ → ℕ),
                        StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) ∧
                      ∀ (z : EuclideanSpace ℝ V) (φ : ℕ → ℕ),
                        StrictMono φ →
                          Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z) →
                            (∀ (y : EuclideanSpace ℝ V),
                                DFT.Freg H0 n ε z + Inner.inner ℝ v z ≤
                                  DFT.Freg H0 n ε y + Inner.inner ℝ v y) ∧
                              Filter.Tendsto
                                  (fun (i : ℕ) ↦
                                    DFT.Freg H0 n ε (x i) + Inner.inner ℝ v (x i))
                                  Filter.atTop
                                  (nhds (DFT.Freg H0 n ε z + Inner.inner ℝ v z)) ∧
                                ((z + ε • v).ofLp ∈ DFT.DensDomain n ∧
                                    DFT.lieb H0 n (z + ε • v).ofLp +
                                        v.ofLp ⬝ᵥ (z + ε • v).ofLp =
                                      DFT.Egs H0 n v.ofLp) ∧
                                  ∃ (vKS : EuclideanSpace ℝ V),
                                    Filter.Tendsto
                                        (fun (i : ℕ) ↦
                                          v + DFT.gFreg H0 n ε (x (φ i)) -
                                            DFT.gFreg H0' n ε (x (φ i)))
                                        Filter.atTop (nhds vKS) ∧
                                      (z + ε • vKS).ofLp ∈ DFT.DensDomain n ∧
                                        DFT.lieb H0' n (z + ε • vKS).ofLp +
                                            vKS.ofLp ⬝ᵥ (z + ε • vKS).ofLp =
                                          DFT.Egs H0' n vKS.ofLp :=
  _root_.DFT.lattice_myksoda
