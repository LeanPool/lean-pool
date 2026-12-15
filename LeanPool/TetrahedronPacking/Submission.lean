/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TetrahedronPacking
public import LeanPool.TetrahedronPacking.ClearanceCertificate
public import LeanPool.TetrahedronPacking.PeriodicDensity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Filter MeasureTheory Set PackingCertificate TetrahedronPacking
open scoped ENNReal Pointwise Topology

public theorem problem_packing_density :
    (∀ i a b : Fin 4, a ≠ b →
      ∑ r : Fin 3, ((motifVertex i a r : ℝ) - (motifVertex i b r : ℝ)) ^ 2 = 460800) ∧
    (Pairwise fun p q => Disjoint (interior (piece p)) (interior (piece q))) ∧
    Tendsto (fun R : ℝ =>
      volume.real ((⋃ p, piece p) ∩ Metric.closedBall 0 R) /
        volume.real (Metric.closedBall (0 : Fin 3 → ℝ) R))
      atTop (𝓝 (4000 / 4671 : ℝ)) :=
  _root_.PackingCertificate.packing_density

public theorem problem_periodic_convex_density :
    ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ι → Set (κ → ℝ)) (d : ℝ)
    (_hc : ∀ i, Convex ℝ (s i)) (_hb : ∀ i x, x ∈ s i → ‖x‖ ≤ d)
    (_hd : Pairwise fun p q : ι × L =>
      Disjoint (interior ((p.2 : κ → ℝ) +ᵥ s p.1))
        (interior ((q.2 : κ → ℝ) +ᵥ s q.1))),
    Tendsto (fun R : ℝ =>
      volume.real ((⋃ p : ι × L, (p.2 : κ → ℝ) +ᵥ s p.1) ∩ Metric.closedBall 0 R) /
        volume.real (Metric.closedBall (0 : κ → ℝ) R))
      atTop (𝓝 ((∑ i, volume.real (s i)) / ZLattice.covolume L)) :=
  _root_.TetrahedronPacking.periodic_convex_density

public theorem problem_disjoint_interiors_of_checkClearancePair :
    ∀ {m : ℕ} (C : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (v : Fin m → Fin 4 → Fin 3 → ℤ)
      (u : Fin m → Fin 4 → Fin 3 → ℝ) (i j : Fin m) {d ε : ℤ},
      0 < d →
        0 ≤ ε →
          (∀ (i : Fin m) (a : Fin 4) (r : Fin 3),
              |u i a r - HDiv.hDiv (α := ℝ) (↑(v i a r) : ℝ) (↑d : ℝ)| ≤
                HDiv.hDiv (α := ℝ) (↑ε : ℝ) (↑d : ℝ)) →
            ∀ (axes : List ((Fin 3 → ℤ) × (Fin 3 → ℤ))),
              TetrahedronPacking.checkClearancePair (v i) (v j) d (ε + ε)
                    (Decidable.decide (i = j)) axes =
                  Bool.true →
                ∀ (k : Fin 3 → ℤ),
                  i ≠ j ∨ k ≠ 0 →
                    Disjoint (α := Set (Fin 3 → ℝ))
                      (interior
                        ((convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ))
                          (Set.range fun (a : Fin 4) ↦
                            (C.symm : (Fin 3 → ℝ) → Fin 3 → ℝ) (u i a))))
                      (interior
                        ((convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ))
                          (Set.range fun (a : Fin 4) ↦
                            HAdd.hAdd (α := Fin 3 → ℝ) (β := Fin 3 → ℝ)
                              ((C.symm : (Fin 3 → ℝ) → Fin 3 → ℝ) (u j a) : Fin 3 → ℝ)
                              ((C.symm : (Fin 3 → ℝ) → Fin 3 → ℝ) fun (r : Fin 3) ↦
                                  (↑(k r) : ℝ) :
                                Fin 3 → ℝ)))) :=
  _root_.TetrahedronPacking.disjoint_interiors_of_checkClearancePair
