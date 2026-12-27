/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot

/-! # MLC from accepted results and two size estimates

`mlc_of_accepted` : accepted literature (`Accepted`) + the new size estimates (`SizeClaims`) ⟹ `M`
is
locally connected. This is CONDITIONAL. `SizeClaims` is the mathematics of the 2026 preprints and is
not proved here. See `ACCEPTED.md`. -/

@[expose] public section

open Set Filter Topology

namespace MLC

/--
`f_c` is simply renormalizable with period `p` (Douady-Hubbard renormalization): `f_c^p` restricts
to
a quadratic-like map `U → V` with connected filled Julia set `K`, whose images `K, …,
f_c^{p-1}(K)` are
disjoint or touch at the images of its fixed point `β` that does not separate `K`. -/
def Renorm (c : ℂ) (p : ℕ) : Prop :=
  1 < p ∧
    ∃ U V : Set ℂ,
      ∃ β : ℂ,
        IsOpen U ∧
          IsOpen V ∧
            IsSimplyConnected U ∧
              IsSimplyConnected V ∧
                IsCompact (closure U) ∧
                  closure U ⊆ V ∧
                    MapsTo (f c)^[p] U V ∧
                      (∀ A ⊆ V, IsCompact A → IsCompact (U ∩ (f c)^[p] ⁻¹' A)) ∧
                        (0 : ℂ) ∈ U ∧
                          (∀ z ∈ U, deriv ((f c)^[p]) z = 0 → z = 0) ∧
                            (∀ v ∈ V, (U ∩ (f c)^[p] ⁻¹' { v }).encard ≤ 2) ∧
                              (let K := {z | ∀ n : ℕ, ((f c)^[p])^[n] z ∈ U}
                              IsConnected K ∧
                                β ∈ K ∧
                                  (f c)^[p] β = β ∧
                                    IsConnected (K \ { β }) ∧
                                      ∀ i k,
                                        i < k →
                                          k < p →
                                            ∀ z ∈ (f c)^[i] '' K ∩ (f c)^[k] '' K,
                                              z = (f c)^[i] β ∧ z = (f c)^[k] β)

/-- The periods of all renormalizations of `f_c`. -/
def renPeriods (c : ℂ) : Set ℕ := {p | Renorm c p}

end MLC
