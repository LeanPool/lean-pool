/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.MatrixApprox
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Reduction.MinkowskiSecond

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
(known result; see Lib.Adelic.Landherr.Landherr).

This file: Weak approximation for unitary groups over CM fields by a Cayley-type transform. -/

@[expose] public section

namespace GRH

namespace Space

open Matrix Topology Filter G Function Gf RingHom Algebra
variable {E n : Type*} [Field E] [CMType E] [Fintype n] {s} (V : Space E n s)

instance : Infinite (unitary E) := exists_isUnit_sub_star.elim fun z _ ↦ .of_injective ((fun y ↦ ⟨1
  - (y - star y) * y⁻¹, by simp [unitary]; grind [star_eq_zero]⟩) ∘ (Nat.cast · + z)) (by aesop_cat)

/-- A Cayley-type map: for c cBar = 1 and A over E, the image in G of the J-unitary matrix A +
(c⁻¹−A)(1−Q⁻¹N), where N = (c−Aᴴ)J, Q = N + (c/2)(AᴴJA−J), and Q⁻¹ = 0 for singular Q. -/
noncomputable def cayleyMap (c : unitary E) A := let N := (c.val • 1 - Aᴴ) * V.J
  let Q := N + (c.val / 2) • (Aᴴ * V.J * A - V.J)
  V.ratEmbed (U.of V.isUnit_J (A + (c.val⁻¹ • 1 - A) * (1 - Q⁻¹ * N)) (by
    have k : c.val • ((Q * Q⁻¹)ᴴ - 1) * Q⁻¹ = 0 := by cases Q.nonsing_inv_cancel_or_zero <;> aesop
    linear_combination (norm :=
      simp only [one_classical, conjTranspose_add, conjTranspose_mul, conjTranspose_sub,
        conjTranspose_one, conjTranspose_J, conjTranspose_smul, conjTranspose_conjTranspose,
        star_inv₀, conjTranspose_zero, add_zero, mul_zero, zero_mul, star_div₀, star_ofNat,
        Algebra.smul_mul_assoc, star_star, sub_eq_zero, Q, N]) congr(Nᴴ * ($k + $kᴴ) * N)
    noncomm_ring; match_scalars <;> clear * - <;> grind [c.property.1]))

lemma eventually_tendsto_cayleyMap g e {K} [NormedField K] (f : _ →+* K) (t : Continuous f) (h :
  f e = 0 ∧ f (star e) = 0) : ∀ᶠ c in cofinite, Tendsto (V.cayleyMap c ·.1 |>.mat.map f)
  (comap (fun p ↦ p.1.map toAdele + e • Prod.snd p) (𝓝 (V.toRatCoords g)))
  (𝓝 (g.mat.map f)) := let φ := f.comp toAdele; .mono (φ.injective.injOn.injective.tendsto_cofinite
    ((V.toRatCoords g).val.valᴴ.map f).finite_spectrum) fun c d ↦ by
    rcases (d.mul (V.isUnit_J.map φ.mapMatrix)).map detMonoidHom,
        congr(map $((V.toRatCoords g).property)
      f)
    convert (?_ :
      ContinuousAt (uncurry ?G ∘ fun x ↦ (map x f, xᴴ.map f)) _).tendsto.comp map_comap_le
    · simp only [cayleyMap, one_classical, @inv_def _ E, Ring.inverse_eq_inv',
        Algebra.smul_mul_assoc, mat_ratEmbed, coe_units_inv, U.val_of_coe, map_add, implies_true,
        Matrix.map_add, Matrix.map_mul, map_sub, Matrix.map_sub, map_mul, map_smul', map_zero,
        map_one, Matrix.map_one, Matrix.map_map, ← coe_comp, ← f.comp_apply, map_inv₀, map_det,
        mapMatrix_apply, map_div₀, ← φ.mapMatrix_apply (adjugate _), φ.map_adjugate,
        Function.comp_apply, zero_smul, add_zero, conjTranspose_add, conjTranspose_map_toAdele,
        conjTranspose_smul, uncurry_apply_pair, φ, h]
      generalize map _ φ = x, map _ φ = y; rfl
    all_goals
      simp_all only [coe_comp, Set.domRestrict_apply, Function.comp_apply, algebraMap_eq_smul_one,
        one_classical, mapMatrix_apply, coe_detMonoidHom, isUnit_iff_ne_zero, ne_eq, Matrix.map_mul,
        Matrix.map_map, uncurry_apply_pair, sub_self, smul_zero, add_zero, adjugate_mul,
        not_false_eq_true, inv_smul_smul₀, mul_zero, φ]
    · simp [mul_assoc, ← Matrix.map_mul, toRatCoords, mat]
    · fun_prop (disch := aesop)

/-- Weak approximation for U(J): for a finite set S of finite places, a neighbourhood O of 1 in
G and g in G, some rational γ has γg = hu with u in O and h in G_f trivial at S.

Known result: Landherr's Hasse principle for hermitian forms; weak approximation for unitary
groups. -/
lemma weak_approximation {S} (hS : S.Finite) : DenseRange fun p : V.Γ × trivialOn n S ↦ p.1.val *
    (1,
  p.2.val) := fun g ↦ ((eventually_all.2 fun w ↦ V.eventually_tendsto_cayleyMap g (idemAdele
  S.conjClosureᶜ) _ (continuous_apply w).fst' (by simp)).and (hS.cj.toFinset.eventually_all.2 fun w
  _ ↦ V.eventually_tendsto_cayleyMap g (idemAdele S.conjClosureᶜ) ((evalAt w).comp (snd ..))
  (continuous_evalAt w).snd' (by aesop))).exists.elim fun c h ↦ let π := Prod.map id (componentOn n
    S); mul_inv_cancel_left (π g) g ▸ mem_closure_of_frequently_of_tendsto (@.of_forall _ _
    (comap_neBot fun _ ↦ by
      have nonempty : S.conjClosureᶜ.Nonempty := hS.cj.exists_notMem
      simpa using! (denseRange_rat_matrix_add nonempty 1).mem_nhds)
    _ (let x := V.cayleyMap c ·.1; ⟨(⟨x, _, rfl⟩, ⟨(x⁻¹ * π (x * g⁻¹) * g).2, by aesop⟩), by
      aesop⟩)) (.mul_const _ (isClosedEmbedding_mat.tendsto_nhds_iff (g := π ∘ V.cayleyMap c ∘ _).2
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ .prodMk_nhds (tendsto_pi_nhds.2
    (h.1 · |>.apply_nhds i |>.apply_nhds j)) (.add_const _ (by convert tendsto_finsetSum _ (.comp
    (continuous_singleAdele _).continuousAt <| h.2 · · |>.apply_nhds i
    |>.apply_nhds j) <;> ext <;> erw [map_sum (evalAt _), Finset.sum_pi_single] <;> aesop)))))

end Space

end GRH
