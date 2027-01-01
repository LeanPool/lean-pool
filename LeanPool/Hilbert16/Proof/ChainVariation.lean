/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# First variation of the interleaved compiler family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330 and
355–368; DAG node `C08_ChainVariation`.

The maps `F i` are the registered states `C (j i)`, including `F 0 = id` and
`F P = C Q`. Unregistered states do not occur in this calculus identity. A sequence on
`ℕ` is used for recursion; only indices at most `P` occur in the hypotheses or result.
Each map is a Mathlib open partial homeomorphism, with C² regularity of the map and
its inverse supplied explicitly. No orientation assumption is needed for the identity.
The source's positive-prefactor conclusion is included with its orientation hypothesis.

All expressions are total real functions. `LegalPrefix` records the actual open domains
and positive radicands, and the theorem provides one parameter neighborhood for a whole
compact set. No word representation, length budget or approximation is assumed here.
-/

@[expose] public section

namespace Hilbert16.ChainVariation

open scoped BigOperators

/-- Radicand of the exact power flow, from source §3.3, line 330.
The natural power equals the source's real power on the positive domain. -/
noncomputable def radicand (h : ℕ) (γ u y : ℝ) : ℝ :=
  y ^ (h + 1) + ((h : ℝ) + 1) * γ * u

/-- The source's exact power flow `Ψ^(h)_{u,γ}`, used as `Θ_{i,u}` in lines 357–360.
Only its restriction to positive inputs and positive radicands is a legal flow. -/
noncomputable def powerFlow (h : ℕ) (γ u y : ℝ) : ℝ :=
  Real.rpow (radicand h γ u y) (((h : ℝ) + 1)⁻¹)

/-- The prefix `Z_i` of the interleaved family in source §3.3, lines 357–360.
`interleavedPrefix ... P` is `H_u`; each transition is `F (i+1) ∘ (F i)⁻¹`, in that order. -/
noncomputable def interleavedPrefix (h : ℕ) (γ : ℕ → ℝ) (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (u z : ℝ) : ℕ → ℝ
  | 0 => powerFlow h (γ 0) u z
  | i + 1 => powerFlow h (γ (i + 1)) u
      (F (i + 1) ((F i).symm (interleavedPrefix h γ F u z i)))

/-- All inverse/forward domains and positive radicands up to the indicated insertion.
Source: the positive-domain convention at line 330 and the interleaving at lines 357–360.
Requiring each output to remain in its state's target also makes the next inverse legal. -/
def LegalPrefix (h : ℕ) (γ : ℕ → ℝ) (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (u z : ℝ) : ℕ → Prop
  | 0 => z ∈ (F 0).source ∧ 0 < z ∧ 0 < radicand h (γ 0) u z ∧
      interleavedPrefix h γ F u z 0 ∈ (F 0).target
  | i + 1 =>
      let x := interleavedPrefix h γ F u z i
      let y := F (i + 1) ((F i).symm x)
      LegalPrefix h γ F u z i ∧ x ∈ (F i).target ∧
        (F i).symm x ∈ (F (i + 1)).source ∧ 0 < y ∧
        0 < radicand h (γ (i + 1)) u y ∧
        interleavedPrefix h γ F u z (i + 1) ∈ (F (i + 1)).target

/-- The source's `Q_h`, line 355, summing over all registered states, including both ends.
Negative and zero coefficients are allowed. Denominator nonvanishing is a theorem consequence
of positive coordinates and C² inverses, rather than an assumption built into this formula. -/
noncomputable def weightSum (h P : ℕ) (γ : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (P + 1),
    γ i * Real.rpow (F i z) (-(h : ℝ)) /
      (Real.rpow z (-(h : ℝ)) * deriv (fun x ↦ F i x) z)

private theorem zeros_of_nonvanishing_factor {U : Set ℝ} (hUopen : IsOpen U)
    {V A Q : ℝ → ℝ} (hfactor : Set.EqOn V (fun z ↦ A z * Q z) U)
    (hAne : ∀ z ∈ U, A z ≠ 0) (hAc : ContDiffOn ℝ 1 A U) (hQc : ContDiffOn ℝ 1 Q U) :
    ∀ z ∈ U, (V z = 0 ↔ Q z = 0) ∧
      (Q z = 0 → deriv V z = A z * deriv Q z) ∧
      ((V z = 0 ∧ deriv V z ≠ 0) ↔ (Q z = 0 ∧ deriv Q z ≠ 0)) := by
  intro z hz
  have hv : V z = 0 ↔ Q z = 0 := by rw [hfactor hz, mul_eq_zero]; simp [hAne z hz]
  have hd : Q z = 0 → deriv V z = A z * deriv Q z := by
    intro hq
    have hAd := (hAc.contDiffAt (hUopen.mem_nhds hz)).differentiableAt (by norm_num)
    have hQd := (hQc.contDiffAt (hUopen.mem_nhds hz)).differentiableAt (by norm_num)
    have heq : V =ᶠ[nhds z] (fun z ↦ A z * Q z) := by
      filter_upwards [hUopen.mem_nhds hz] with x hx
      exact hfactor hx
    rw [heq.deriv_eq]
    exact (hAd.hasDerivAt.mul hQd.hasDerivAt).deriv.trans (by simp [hq])
  refine ⟨hv, hd, ?_⟩
  constructor
  · rintro ⟨hvz, hdv⟩
    have hq := hv.mp hvz
    refine ⟨hq, ?_⟩
    rwa [hd hq, mul_ne_zero_iff, and_iff_right (hAne z hz)] at hdv
  · rintro ⟨hq, hdq⟩
    exact ⟨hv.mpr hq, by rw [hd hq]; exact mul_ne_zero (hAne z hz) hdq⟩

private theorem powerFlow_hasDerivAt_zero (h : ℕ) (c : ℝ) (y : ℝ → ℝ) (b : ℝ)
    (hy : 0 < y 0) (hd : HasDerivAt y b 0) :
    HasDerivAt (fun u ↦ powerFlow h c u (y u))
      (b + c * Real.rpow (y 0) (-(h : ℝ))) 0 := by
  have hp : (h : ℝ) + 1 ≠ 0 := by positivity
  have ha : y 0 ≠ 0 := hy.ne'
  have hr := ((hd.pow (h + 1)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (((h : ℝ) + 1) * c))).rpow_const
    (p := ((h : ℝ) + 1)⁻¹) (Or.inl (by simpa using pow_ne_zero (h + 1) ha))
  have hexp : ((h + 1 : ℕ) : ℝ) * (((h : ℝ) + 1)⁻¹ - 1) = -(h : ℝ) := by
    push_cast
    field_simp
    ring
  have hpow : Real.rpow ((y 0) ^ (h + 1)) (((h : ℝ) + 1)⁻¹ - 1) =
      Real.rpow (y 0) (-(h : ℝ)) := by
    rw [Real.rpow_eq_pow, ← Real.rpow_natCast_mul hy.le, hexp]
    rfl
  convert hr using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.add_apply, id_eq, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, mul_zero, add_zero, mul_one]
    change b + c * Real.rpow (y 0) (-(h : ℝ)) =
      (((h : ℝ) + 1) * y 0 ^ h * b + ((h : ℝ) + 1) * c) *
        ((h : ℝ) + 1)⁻¹ * Real.rpow (y 0 ^ (h + 1)) (((h : ℝ) + 1)⁻¹ - 1)
    rw [hpow]
    rw [Real.rpow_eq_pow, Real.rpow_neg hy.le, Real.rpow_natCast]
    field_simp

private theorem legalPrefix_near_compact (h P : ℕ) (γ : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) {U : Set ℝ} (hU : U ⊆ Set.Ioi 0)
    (hsource : ∀ i ≤ P, (F i).source = U) (htarget : ∀ i ≤ P, (F i).target ⊆ Set.Ioi 0)
    (hbase : ∀ i ≤ P, ∀ z ∈ U, interleavedPrefix h γ F 0 z i = F i z) :
    ∀ J : Set ℝ, IsCompact J → J ⊆ U →
      ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ J ⊆ W ∧ W ⊆ U ∧
        ∀ u : ℝ, |u| < ε → ∀ z ∈ W, LegalPrefix h γ F u z P :=
  open Filter in
  by
    classical
    have hUopen : IsOpen U := hsource 0 (Nat.zero_le P) ▸ (F 0).open_source
    have hmem (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : z ∈ (F i).source := by
      rwa [hsource i hi]
    have himage (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : F i z ∈ (F i).target :=
      (F i).map_source (hmem i hi hz)
    have hpos (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : 0 < F i z :=
      htarget i hi (himage i hi hz)
    -- Joint continuity gives local legality; compactness provides one common parameter radius.
    have hfc (c : ℝ) : Continuous (fun q : ℝ × ℝ ↦ powerFlow h c q.1 q.2) := by
      unfold powerFlow radicand
      exact ((continuous_snd.pow (h + 1)).add
        (continuous_const.mul continuous_fst)).rpow_const (fun _ ↦ Or.inr (by positivity))
    have hlocal : ∀ i ≤ P, ∀ z ∈ U,
        ContinuousAt (fun q : ℝ × ℝ ↦ interleavedPrefix h γ F q.1 q.2 i) (0, z) ∧
        ∀ᶠ q : ℝ × ℝ in nhds (0, z), LegalPrefix h γ F q.1 q.2 i := by
      intro i hi z hz
      have hzu : ∀ᶠ q : ℝ × ℝ in nhds (0, z), q.2 ∈ U :=
        continuousAt_snd (hUopen.mem_nhds hz)
      induction i with
      | zero =>
        have hc : ContinuousAt
            (fun q : ℝ × ℝ ↦ interleavedPrefix h γ F q.1 q.2 0) (0, z) :=
          (hfc (γ 0)).continuousAt
        refine ⟨hc, ?_⟩
        have htar : ∀ᶠ q : ℝ × ℝ in nhds (0, z),
            interleavedPrefix h γ F q.1 q.2 0 ∈ (F 0).target :=
          hc (by change (F 0).target ∈ nhds (interleavedPrefix h γ F 0 z 0)
                 rw [hbase 0 (Nat.zero_le P) z hz];
                 exact (F 0).open_target.mem_nhds (himage 0 (Nat.zero_le P) hz))
        have hrc : Continuous (fun q : ℝ × ℝ ↦ radicand h (γ 0) q.1 q.2) :=
          (continuous_snd.pow _).add (continuous_const.mul continuous_fst)
        have hr : ∀ᶠ q : ℝ × ℝ in nhds (0, z), 0 < radicand h (γ 0) q.1 q.2 :=
          hrc.continuousAt (isOpen_Ioi.mem_nhds (by
            simpa [radicand] using pow_pos (hU hz) (h + 1)))
        filter_upwards [hzu, htar, hr] with q hq ht hrq
        exact ⟨hmem 0 (Nat.zero_le P) hq, hU hq, hrq, ht⟩
      | succ i ih =>
        have hi' : i ≤ P := by omega
        obtain ⟨hc, hl⟩ := ih hi'
        let x := fun q : ℝ × ℝ ↦ interleavedPrefix h γ F q.1 q.2 i
        let y := fun q : ℝ × ℝ ↦ F (i + 1) ((F i).symm (x q))
        have hx : x (0, z) = F i z := hbase i hi' z hz
        have hix : (F i).symm (x (0, z)) = z := by
          rw [hx, (F i).left_inv (hmem i hi' hz)]
        have hy : y (0, z) = F (i + 1) z := by dsimp [y]; rw [hix]
        have hci : ContinuousAt (fun q : ℝ × ℝ ↦ (F i).symm (x q)) (0, z) :=
          (show ContinuousAt (fun x ↦ (F i).symm x) (x (0, z)) by
            rw [hx]
            exact (F i).continuousOn_symm.continuousAt
              ((F i).open_target.mem_nhds (himage i hi' hz))).comp hc
        have hcy : ContinuousAt y (0, z) := by
          have hout : ContinuousAt (fun t ↦ F (i + 1) t)
              ((fun q : ℝ × ℝ ↦ (F i).symm (x q)) (0, z)) := by
            change ContinuousAt (fun t ↦ F (i + 1) t) ((F i).symm (x (0, z)))
            rw [hix]
            exact (F (i + 1)).continuousOn.continuousAt
              ((F (i + 1)).open_source.mem_nhds (hmem (i + 1) hi hz))
          exact ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ (F i).symm (x q)) hout hci
        have hcn : ContinuousAt
            (fun q : ℝ × ℝ ↦ interleavedPrefix h γ F q.1 q.2 (i + 1)) (0, z) :=
          (hfc (γ (i + 1))).continuousAt.comp (continuousAt_fst.prodMk hcy)
        refine ⟨hcn, ?_⟩
        have hxt : ∀ᶠ q : ℝ × ℝ in nhds (0, z), x q ∈ (F i).target :=
          hc (by change (F i).target ∈ nhds (x (0, z))
                 rw [hx]; exact (F i).open_target.mem_nhds (himage i hi' hz))
        have hsrc : ∀ᶠ q : ℝ × ℝ in nhds (0, z), (F i).symm (x q) ∈ (F (i + 1)).source :=
          hci (by change (F (i + 1)).source ∈ nhds ((F i).symm (x (0, z)))
                  rw [hix]; exact (F (i + 1)).open_source.mem_nhds (hmem (i + 1) hi hz))
        have hyp : ∀ᶠ q : ℝ × ℝ in nhds (0, z), 0 < y q :=
          hcy (isOpen_Ioi.mem_nhds (by rw [hy]; exact hpos (i + 1) hi hz))
        have hrc : ContinuousAt
            (fun q : ℝ × ℝ ↦ radicand h (γ (i + 1)) q.1 (y q)) (0, z) :=
          (hcy.pow _).add (continuousAt_const.mul continuousAt_fst)
        have hr : ∀ᶠ q : ℝ × ℝ in nhds (0, z), 0 < radicand h (γ (i + 1)) q.1 (y q) :=
          hrc (isOpen_Ioi.mem_nhds (by
            simpa [radicand, hy] using pow_pos (hpos (i + 1) hi hz) (h + 1)))
        have htar : ∀ᶠ q : ℝ × ℝ in nhds (0, z),
            interleavedPrefix h γ F q.1 q.2 (i + 1) ∈ (F (i + 1)).target :=
          hcn (by change (F (i + 1)).target ∈ nhds (interleavedPrefix h γ F 0 z (i + 1))
                  rw [hbase (i + 1) hi z hz];
                  exact (F (i + 1)).open_target.mem_nhds (himage (i + 1) hi hz))
        filter_upwards [hl, hxt, hsrc, hyp, hr, htar] with q hlq hxtq hsrcq hypq hrq htarq
        exact ⟨hlq, hxtq, hsrcq, hypq, hrq, htarq⟩
    intro J hJ hJU
    have hall : {q : ℝ × ℝ | LegalPrefix h γ F q.1 q.2 P} ∈ (nhds (0 : ℝ)) ×ˢ nhdsSet J :=
      hJ.mem_prod_nhdsSet_of_forall (fun z hz ↦ by
        rw [← nhds_prod_eq]; exact (hlocal P le_rfl z (hJU hz)).2)
    obtain ⟨D, hD, E, hE, hDE⟩ := Filter.mem_prod_iff.mp hall
    obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.mp hD
    obtain ⟨W, hWo, hJW, hWE⟩ := mem_nhdsSet_iff_exists.mp hE
    refine ⟨ε, hε, W ∩ U, hWo.inter hUopen,
      (fun z hz ↦ ⟨hJW hz, hJU hz⟩), Set.inter_subset_right, ?_⟩
    intro u hu z hz
    apply hDE (a := (u, z))
    exact ⟨hεD (by simpa [Real.dist_eq] using hu), hWE hz.1⟩

/-- Exact first variation, local legality, and preservation of simple zeros.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 357–368;
the outer power flow is defined at line 330. This is DAG node `C08_ChainVariation`.

To instantiate the source, take `F i = C (j i)` for `i ≤ P`, with `j 0 = 0` and
`j P = Q`. Thus `K = F P` is the actual terminal state, not necessarily the identity.
The theorem works on any positive open set `U`; the source uses an open interval.
An arbitrary compact `J ⊆ U` includes the source's compact subintervals. Openness
of `U` follows from `hsource` and `(F 0).open_source`. Regularity and the inverse
identities hold on open sets, so `deriv` is the ordinary derivative, even at the
endpoints of a chosen compact subinterval. All data are fixed while differentiating in `u`.

Proof:

1. Put `p = h + 1 > 0`. For `a > 0`, the radicand at parameter zero is `a^p > 0`,
   and positive-base power identities give `powerFlow h γ 0 a = a`. Since `F 0 = id`
   on `U`, induction using the inverse identities gives `interleavedPrefix ... 0 z i = F i z`
   for `i ≤ P` and `z ∈ U`. All these values belong to the open positive targets.
   The source of `F 0` is `U`; its target is also `U` because its restriction is the
   identity and it is onto its target. This handles the initial insertion's target.
   At each `(0,z)`, continuity, target openness, and strict radicand positivity give
   an open rectangle on which all legality conditions hold, by finite induction.
   For compact `J`, choose finitely many such rectangles covering `{0} × J`.
   The minimum of their positive parameter radii and the union of their spatial
   neighborhoods, intersected with `U`, give `ε` and `W`. For empty `J` use `W = ∅`.

2. Suppose `y(0) = a > 0` and `y'(0) = b`. For
   `R(u) = y(u)^p + p*γ*u`, the scalar chain, sum and product rules give
   `R'(0) = p*a^(p-1)*b + p*γ`. Its positive radicand near zero permits another
   real-power differentiation. The derivative of `R(u)^(1/p)` at zero is
   `(1/p)*(a^p)^(1/p-1)*(p*a^(p-1)*b + p*γ) = b + γ*a^(-h)`.
   This proves differentiability with a moving input, without inferring joint
   differentiability merely from separate partial derivatives.

3. Differentiating `(F i).symm ∘ F i = id` on `U` gives
   `((F i).symm)'(F i z) * (F i)'(z) = 1`. Thus all state derivatives are nonzero.
   For `A_i = F (i+1) ∘ (F i).symm`, differentiate `A_i ∘ F i = F (i+1)` to get
   `A_i'(F i z) = (F (i+1))'(z) / (F i)'(z)`.

4. Write `v_i(z) = ∂u interleavedPrefix h γ F u z i |_(u=0)`. Step 2 gives
   `v_0 = γ_0*z^(-h)`. Since `(F 0)' = 1` locally on `U`, this is the required
   one-term sum. Steps 2 and 3 give the induction recurrence
   `v_(i+1) = γ_(i+1)*(F (i+1) z)^(-h) + ((F (i+1))'/(F i)')*v_i`.
   Substitute the induction hypothesis and cancel the nonzero `(F i)'` to get
   `v_i = (F i)' * ∑_(k=0)^i γ_k*(F k)^(-h)/(F k)'`.
   Taking `i = P` gives the displayed `HasDerivAt`; its uniqueness identifies `V`.
   Factor the nonzero `z^(-h)` out of the sum to obtain `V = A * Qh`.

5. Since each state is C² with nonvanishing derivative, its derivative is C¹ on
   the open set `U`, and so is its reciprocal. Real powers of the positive state
   values and of `z` are C¹. The finite sum defining `Qh` is therefore C¹, as is
   `A = K' * z^(-h)`. The identity of step 4 makes `V` C¹ as well. Both factors
   in `A` are nonzero, so `V(z) = 0` iff `Qh(z) = 0`. At such a point the product
   rule gives `V'(z) = A'(z)*0 + A(z)*Qh'(z) = A(z)*Qh'(z)`. Nonvanishing of `A`
   proves the equivalence of simple zeros. If `K'(z) > 0`, positivity of `z^(-h)`
   makes `A(z) > 0`, exactly the source's prefactor argument.

Edge cases: `P = 0` leaves the single initial insertion and `K = id` on `U`.
The last summand contributes `γ P * (K z)^(-h)` and requires no terminal return.
All coefficients may vanish or have either sign; only the parameter neighborhood
shrinks. Orientation-reversing intermediate states are permitted because only
nonzero derivatives are used; the positive-prefactor clause states its extra condition.
-/
theorem chain_variation (h P : ℕ) (hh : 1 ≤ h) (γ : ℕ → ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) (U : Set ℝ)
    (hU : U ⊆ Set.Ioi 0)
    (hsource : ∀ i ≤ P, (F i).source = U)
    (htarget : ∀ i ≤ P, (F i).target ⊆ Set.Ioi 0)
    (hforward : ∀ i ≤ P, ContDiffOn ℝ 2 (fun z ↦ F i z) U)
    (hinverse : ∀ i ≤ P, ContDiffOn ℝ 2 (fun y ↦ (F i).symm y) (F i).target)
    (hzero : Set.EqOn (fun z ↦ F 0 z) id U) :
    let H := fun u z ↦ interleavedPrefix h γ F u z P
    let K := fun z ↦ F P z
    let V := fun z ↦ deriv (fun u ↦ H u z) 0
    let Qh := weightSum h P γ F
    let A := fun z ↦ deriv K z * Real.rpow z (-(h : ℝ))
    (∀ J : Set ℝ, IsCompact J → J ⊆ U →
      ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ J ⊆ W ∧ W ⊆ U ∧
        ∀ u : ℝ, |u| < ε → ∀ z ∈ W, LegalPrefix h γ F u z P) ∧
    Set.EqOn (H 0) K U ∧
    (∀ z ∈ U, HasDerivAt (fun u ↦ H u z)
      (deriv K z * ∑ i ∈ Finset.range (P + 1),
        γ i * Real.rpow (F i z) (-(h : ℝ)) / deriv (fun x ↦ F i x) z) 0) ∧
    Set.EqOn V (fun z ↦ A z * Qh z) U ∧
    ContDiffOn ℝ 1 V U ∧ ContDiffOn ℝ 1 Qh U ∧
    (∀ z ∈ U, (V z = 0 ↔ Qh z = 0) ∧
      (Qh z = 0 → deriv V z = A z * deriv Qh z) ∧
      ((V z = 0 ∧ deriv V z ≠ 0) ↔ (Qh z = 0 ∧ deriv Qh z ≠ 0))) ∧
    (∀ z ∈ U, deriv K z ≠ 0 ∧ A z ≠ 0) ∧
    (∀ z ∈ U, 0 < deriv K z → 0 < A z) :=
  open Filter in
  by
    classical
    dsimp only
    -- Work on the actual open chart domains and differentiate the inverse identities.
    have hUopen : IsOpen U := hsource 0 (Nat.zero_le P) ▸ (F 0).open_source
    have hmem (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : z ∈ (F i).source := by
      rwa [hsource i hi]
    have himage (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : F i z ∈ (F i).target :=
      (F i).map_source (hmem i hi hz)
    have hpos (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) : 0 < F i z :=
      htarget i hi (himage i hi hz)
    have hfd (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) :
        HasDerivAt (fun x ↦ F i x) (deriv (fun x ↦ F i x) z) z :=
      ((hforward i hi).contDiffAt (hUopen.mem_nhds hz)).differentiableAt (by norm_num)
        |>.hasDerivAt
    have hid (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) :
        HasDerivAt (fun x ↦ (F i).symm x)
          (deriv (fun x ↦ (F i).symm x) (F i z)) (F i z) :=
      ((hinverse i hi).contDiffAt ((F i).open_target.mem_nhds (himage i hi hz))).differentiableAt
        (by norm_num) |>.hasDerivAt
    have hinv (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) :
        deriv (fun x ↦ (F i).symm x) (F i z) * deriv (fun x ↦ F i x) z = 1 := by
      have heq : (fun x ↦ (F i).symm (F i x)) =ᶠ[nhds z] id := by
        filter_upwards [hUopen.mem_nhds hz] with x hx
        exact (F i).left_inv (hmem i hi hx)
      exact ((hid i hi hz).comp z (hfd i hi hz)).deriv.symm.trans
        (heq.deriv_eq.trans (deriv_id z))
    have hne (i : ℕ) (hi : i ≤ P) {z : ℝ} (hz : z ∈ U) :
        deriv (fun x ↦ F i x) z ≠ 0 := by
      intro he
      simpa [he] using hinv i hi hz
    have hd0 {z : ℝ} (hz : z ∈ U) : deriv (fun x ↦ F 0 x) z = 1 := by
      have heq : (fun x ↦ F 0 x) =ᶠ[nhds z] id := by
        filter_upwards [hUopen.mem_nhds hz] with x hx
        exact hzero hx
      exact heq.deriv_eq.trans (deriv_id z)
    -- The explicit power formula suffices; no word-realization theorem is needed.
    have hfzero (c y : ℝ) (hy : 0 < y) : powerFlow h c 0 y = y := by
      have hp : 0 < h + 1 := (lt_of_lt_of_le Nat.zero_lt_one hh).trans (Nat.lt_succ_self h)
      simpa [powerFlow, radicand] using Real.pow_rpow_inv_natCast hy.le hp.ne'
    have hfderiv := powerFlow_hasDerivAt_zero h
    have hbase : ∀ i ≤ P, ∀ z ∈ U, interleavedPrefix h γ F 0 z i = F i z := by
      intro i hi z hz
      induction i with
      | zero => exact (hfzero _ _ (hU hz)).trans (hzero hz).symm
      | succ i ih =>
        rw [interleavedPrefix, ih (by omega), (F i).left_inv (hmem i (by omega) hz)]
        exact hfzero _ _ (hpos (i + 1) hi hz)
    -- Each insertion contributes once; the inverse derivative cancels the prefix derivative.
    have hvariation : ∀ i ≤ P, ∀ z ∈ U,
        HasDerivAt (fun u ↦ interleavedPrefix h γ F u z i)
          (deriv (fun x ↦ F i x) z * ∑ k ∈ Finset.range (i + 1),
            γ k * Real.rpow (F k z) (-(h : ℝ)) / deriv (fun x ↦ F k x) z) 0 := by
      intro i hi z hz
      induction i with
      | zero =>
        simpa [interleavedPrefix, hd0 hz, hzero hz] using
          hfderiv (γ 0) (fun _ ↦ z) 0 (hU hz) (hasDerivAt_const 0 z)
      | succ i ih =>
        have hi' : i ≤ P := by omega
        have hleft := (F i).left_inv (hmem i hi' hz)
        have hval : F (i + 1) ((F i).symm (interleavedPrefix h γ F 0 z i)) =
            F (i + 1) z := by rw [hbase i hi' z hz, hleft]
        have hdi := (hid i hi' hz).comp_of_eq 0 (ih hi') (hbase i hi' z hz).symm
        have hd := (hfd (i + 1) hi hz).comp_of_eq 0 hdi
          (by simp only [Function.comp_apply, hbase i hi' z hz, hleft])
        have hd' := hfderiv (γ (i + 1))
          (fun u ↦ F (i + 1) ((F i).symm (interleavedPrefix h γ F u z i))) _
          (by rw [hval]; exact hpos (i + 1) hi hz) hd
        simp only [hval] at hd'
        convert hd' using 1
        · rfl
        · rw [Finset.sum_range_succ]
          have hn := hne (i + 1) hi hz
          have hin := hinv i hi' hz
          rw [← mul_assoc (deriv (fun x ↦ (F i).symm x) (F i z)), hin, one_mul,
            mul_add, mul_div_cancel₀ _ hn]
    -- Normalize the finite sum and transfer regularity and simple zeros.
    let V := fun z ↦ deriv (fun u ↦ interleavedPrefix h γ F u z P) 0
    let A := fun z ↦ deriv (fun x ↦ F P x) z * Real.rpow z (-(h : ℝ))
    let Q := weightSum h P γ F
    have hrpos {z : ℝ} (hz : z ∈ U) : 0 < Real.rpow z (-(h : ℝ)) :=
      Real.rpow_pos_of_pos (hU hz) _
    have hAne {z : ℝ} (hz : z ∈ U) : A z ≠ 0 :=
      mul_ne_zero (hne P le_rfl hz) (hrpos hz).ne'
    have hfactor : Set.EqOn V (fun z ↦ A z * Q z) U := by
      intro z hz
      dsimp [V, A, Q, weightSum]
      rw [(hvariation P le_rfl z hz).deriv]
      rw [mul_assoc]
      apply congrArg (fun t ↦ deriv (fun x ↦ F P x) z * t)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hn := (hrpos hz).ne'
      simp only [Real.rpow_eq_pow, Real.rpow_neg_natCast] at hn ⊢
      rw [← mul_div_assoc, mul_div_mul_left _ _ hn]
    have hrd : ContDiffOn ℝ 1 (fun z ↦ Real.rpow z (-(h : ℝ))) U :=
      contDiffOn_id.rpow_const_of_ne (fun z hz ↦ (hU hz).ne')
    have hdd (i : ℕ) (hi : i ≤ P) : ContDiffOn ℝ 1 (deriv (fun x ↦ F i x)) U :=
      (hforward i hi).deriv_of_isOpen hUopen (by norm_num)
    have hAc : ContDiffOn ℝ 1 A U := (hdd P le_rfl).mul hrd
    have hQc : ContDiffOn ℝ 1 Q U := by
      apply ContDiffOn.sum
      intro i hi
      have hip : i ≤ P := by simpa using Finset.mem_range.mp hi
      exact (contDiffOn_const.mul
        ((hforward i hip).of_le (by norm_num) |>.rpow_const_of_ne
          (fun z hz ↦ (hpos i hip hz).ne'))).div
        (hrd.mul (hdd i hip)) (fun z hz ↦ mul_ne_zero (hrpos hz).ne' (hne i hip hz))
    have hVc : ContDiffOn ℝ 1 V U := (hAc.mul hQc).congr hfactor
    have hzeros := zeros_of_nonvanishing_factor hUopen hfactor (fun _ hz ↦ hAne hz) hAc hQc
    have hlegal := legalPrefix_near_compact h P γ F hU hsource htarget hbase
    exact ⟨hlegal, hbase P le_rfl, hvariation P le_rfl, hfactor, hVc, hQc, hzeros,
      (fun z hz ↦ ⟨hne P le_rfl hz, hAne hz⟩), (fun z hz hk ↦ mul_pos hk (hrpos hz))⟩

end Hilbert16.ChainVariation
