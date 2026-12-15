/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube

/-!
# The FKN quartic

Definitions for the sum-of-squares proof of the FKN theorem with constant `4`
(`SoS.Derives.fkn`). The Fourier coefficients of a function on the hypercube `ι → Bool` are
arbitrary polynomials `z S`, `S ⊆ ι`; write `aᵢ = z {i}` for the level-one coefficients and `b_T`
for the others, with `b_{{i}} = 0`, so that `f = ℓ + g` with `ℓ = ∑ᵢ aᵢ χᵢ` and
`g = ∑_T b_T χ_T`. With `s = ∑ᵢ aᵢ²`, `h = ∑_T b_T²`, `K = ∑_{i<j} aᵢ² aⱼ²`, and
`X_{S,i} = aᵢ b_{S ∆ {i}}` (so that `E[(ℓ g)²] = ∑_S (∑ᵢ X_{S,i})²` and
`E[ℓ³ g] = 6 ∑_{i<j<k} aᵢ aⱼ a_k b_{ijk}`), the quartic is
`Q = 2K + s h + E[ℓ² g²] + 2 E[ℓ³ g] + 3 h²` (`SoS.Cube.FKN.Q`).

`Q` is a sum of squares for arbitrary `z`: `Q - R` is one (blocks indexed by `S`, completed
squares), and so is `R` (Cauchy–Schwarz with counting), for the residual quartic
`R = 3h² - (1/8) ∑_{|S|=2} H_S² - (7/4) ∑_{|S|=4, i∉S} J_{S,i}² - (5/34) ∑_{|S|=4, i∈S} L_{S,i}²
- (105/184) ∑_{|S|=6} N_S²` (`SoS.Cube.FKN.R`).
-/

@[expose] public section

namespace SoS

namespace Cube

namespace FKN

open MvPolynomial Finset

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- The level-one coefficient `aᵢ = z {i}`. -/
noncomputable def a (z : Finset ι → MvPolynomial σ ℝ) (i : ι) : MvPolynomial σ ℝ := z {i}

/-- The coefficient `b_T = z T` off level one, and `0` at the singletons. -/
noncomputable def b (z : Finset ι → MvPolynomial σ ℝ) (T : Finset ι) : MvPolynomial σ ℝ :=
  if T.card = 1 then 0 else z T

/-- `X_{S,i} = aᵢ b_{S ∆ {i}}`. -/
noncomputable def xm (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) (i : ι) :
    MvPolynomial σ ℝ :=
  a z i * b z (symmDiff S {i})

/-- `U_S = ∑_{i ∈ S} X_{S,i}`. -/
noncomputable def U (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) : MvPolynomial σ ℝ :=
  ∑ i ∈ S, xm z S i

/-- `V_S = ∑_{i ∉ S} X_{S,i}`. -/
noncomputable def V (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) : MvPolynomial σ ℝ :=
  ∑ i ∈ Sᶜ, xm z S i

/-- `p_S = ∏_{i ∈ S} aᵢ` (used for pairs `S = {i, j}`: `p_S = aᵢ aⱼ`). -/
noncomputable def p (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) : MvPolynomial σ ℝ :=
  ∏ i ∈ S, a z i

/-- `s = ∑ᵢ aᵢ²`. -/
noncomputable def s (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := ∑ i, a z i ^ 2

/-- `h = ∑_T b_T²`. -/
noncomputable def h (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := ∑ T, b z T ^ 2

/-- `K = ∑_{i<j} aᵢ² aⱼ²`. -/
noncomputable def K (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ S with S.card = 2, p z S ^ 2

/-- `∑_{i<j<k} aᵢ aⱼ a_k b_{ijk}`, so that `E[ℓ³ g]` is `6` times it. -/
noncomputable def E3 (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ T with T.card = 3, p z T * b z T

/-- The FKN quartic `Q = 2K + s h + ∑_S (∑ᵢ X_{S,i})² + 12 ∑_{i<j<k} aᵢ aⱼ a_k b_{ijk} + 3 h²`,
that is, `2K + s h + E[ℓ² g²] + 2 E[ℓ³ g] + 3 h²`. -/
noncomputable def Q (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  2 * K z + s z * h z + ∑ S, (∑ i, xm z S i) ^ 2 + 12 * E3 z + 3 * h z ^ 2

/-- `H_S = ∑_{|T|=3, T ∩ S = ∅} b_T b_{T ∪ S}`, for pairs `S`. -/
noncomputable def H (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) : MvPolynomial σ ℝ :=
  ∑ T with T.card = 3 ∧ Disjoint T S, b z T * b z (T ∪ S)

/-- `J_{S,i} = ∑ b_{A ∪ {i}} b_{B ∪ {i}}` over the unordered splittings `S = A ⊔ B` into pairs,
for `|S| = 4` and `i ∉ S` (half the sum over ordered splittings). -/
noncomputable def J (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) (i : ι) :
    MvPolynomial σ ℝ :=
  C (1 / 2) * ∑ A with A ⊆ S ∧ A.card = 2, b z (insert i A) * b z (insert i (S \ A))

/-- `L_{S,i} = ∑_{|T|=2, T ∩ S = ∅} b_{T ∪ {i}} b_{T ∪ (S \ {i})}`, for `|S| = 4` and `i ∈ S`. -/
noncomputable def L (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) (i : ι) :
    MvPolynomial σ ℝ :=
  ∑ T with T.card = 2 ∧ Disjoint T S, b z (insert i T) * b z (T ∪ S.erase i)

/-- `N_S = ∑ b_A b_B` over the unordered splittings `S = A ⊔ B` into triples, for `|S| = 6`
(half the sum over ordered splittings). -/
noncomputable def N (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) : MvPolynomial σ ℝ :=
  C (1 / 2) * ∑ A with A ⊆ S ∧ A.card = 3, b z A * b z (S \ A)

/-- The residual quartic `R = 3h² - (1/8) ∑_{|S|=2} H_S² - (7/4) ∑_{|S|=4, i∉S} J_{S,i}²
- (5/34) ∑_{|S|=4, i∈S} L_{S,i}² - (105/184) ∑_{|S|=6} N_S²`. -/
noncomputable def R (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  3 * h z ^ 2 - C (1 / 8) * ∑ S with S.card = 2, H z S ^ 2 -
    C (7 / 4) * ∑ S with S.card = 4, ∑ i ∈ Sᶜ, J z S i ^ 2 -
    C (5 / 34) * ∑ S with S.card = 4, ∑ i ∈ S, L z S i ^ 2 -
    C (105 / 184) * ∑ S with S.card = 6, N z S ^ 2

end FKN

end Cube

end SoS
