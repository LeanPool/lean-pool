/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Specialize

/-!
# Grouping local degrees under deformation
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division

/-- Group the real characters by their old zeros, without choosing signs. -/
theorem regroup {P I : Type} [Fintype P] [DecidableEq P] [Fintype I]
    (w : P → ℝ) (d : P → ℤ) (π : I → P) (J v : I → ℝ) (hj : ∀ i, J i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (hs : ∀ i, sgn (v i) = sgn (w (π i)))
    (hd : ∀ p, d p = ∑ i ∈ univ.filter (fun i => π i = p), sgn (J i)) :
    ∑ i, sgn (v i / J i) = ∑ p, sgn (w p) * d p := by
  conv_rhs =>
    arg 2
    ext p
    rw [hd p, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite, sgn_div (hv i) (hj i), hs]

/-- Every positive space on the simple fibre is bounded by the sign count. -/
theorem bound_simple {A : Type} [AddCommGroup A] [Module ℝ A]
    {r c k : ℕ} (e : A ≃ₗ[ℝ] Factors (Fin r) (Fin c))
    (u : Fin r → (Fin k → ℝ) →ₗ[ℝ] ℝ) (v : Fin c → (Fin k → ℝ) →ₗ[ℝ] ℂ)
    (L : Dual ℝ A) (B : Fin r → A) (J : Fin r → ℝ)
    (hB : ∀ i, e (B i) = (Pi.single i (J i), 0)) (hj : ∀ i, J i ≠ 0)
    (hb : ∀ i, L (B i) ≠ 0)
    (hp : ∀ x, x ≠ 0 → 0 < L (e.symm (fun i => (u i x) ^ 2, fun j => (v j x) ^ 2))) :
    2 * (k : ℤ) - finrank ℝ A ≤ ∑ i, sgn (L (B i) / J i) := by
  let D := L.comp e.symm.toLinearMap
  have hc (i : Fin r) : D (Pi.single i (J i), 0) = L (B i) := by
    rw [← hB]; simp [D]
  have hr : finrank ℝ (Fin k → ℝ) ≤
      Fintype.card {i : Fin r // 0 < L (B i) / J i} + Fintype.card (Fin c) := by
    refine rank_bound u v (fun i => L (B i) / J i) (atComplex D) ?_
    intro x hx
    have hh : 0 < D (fun i => (u i x) ^ 2, fun j => (v j x) ^ 2) := hp x hx
    rw [expand D J hj] at hh
    simpa only [hc] using hh
  have hd := factor_count e
  rw [signature_card _ (fun i => div_ne_zero (hb i) (hj i))]
  rw [finrank_pi, Fintype.card_fin] at hr
  omega
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

variable {F G : Form} {P : Type} [Fintype P] (D : Chart P n f g)

/-- The degree `2(n - 1)` of a product of two test forms. -/
abbrev top (n : ℕ) := n - 1 + (n - 1)
/-- The value of `L` on the reduced row determinant at the chart center indexed by `i`. -/
def weights (B : Lift n (top n) f g) (L : Dual ℝ (SpaceA n)) (i : P) :=
  L (B.red (D.rows i).det)

/-- The sum of the local degrees `d i`, each multiplied by the sign of its weight `w i`. -/
def degreeSum (w : P → ℝ) (d : P → ℤ) := ∑ i, sgn (w i) * d i

omit [Fintype P] in
theorem weights_nonzero (w : ℝ) (h : w ≠ 0) : sgn w ≠ 0 := by
  rcases h.lt_or_gt with h|h <;> simp [sgn, h, h.not_gt]

theorem bound_central [DecidableEq P]
    (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red = R.reduce 0)
    (K : ProductData B h F G) (L : Dual ℝ (SpaceA n))
    (hL : ∀ i, weights D B L i ≠ 0) (hp : Positive (form K L) k) :
    2 * (k : ℤ) - finrank ℝ (SpaceA n) ≤ degreeSum (weights D B L) D.degree := by
  let M := R.interpolation hn hf hg hF hG D
  have hw (i : P) : L (M.B 0 (D.center i)) = weights D B L i := by
    rw [M.agrees, weights, hR];rfl
  obtain ⟨E, hE⟩ := hp
  obtain ⟨δ, hδ, hs⟩ := stable_signs D.center M.B L M.continuous_B
    (fun i => by rw [hw];exact hL i)
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < K.scale t :=
    K.cont.continuousAt.eventually (lt_mem_nhds (by rw [K.atZero];norm_num))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp
    ((persist K R hR L E hE).and (hc.and R.kernel))
  obtain ⟨t, ht, S, π, hπ, hd⟩ := near (min δ η) (lt_min hδ hη)
  obtain ⟨hu, ht'⟩ := lt_min_iff.mp ht
  obtain ⟨hp', hc', hk⟩ := hη' (y := t) (by rwa [Real.dist_eq, sub_zero])
  obtain ⟨e, he⟩ := S.equivalence (deformation_degree hf hF t)
    (deformation_degree hg hG t) (R.reduce t) hk
  obtain ⟨u, v, hsq⟩ := eval_square K R hc' rfl S e he
  let C' (i : Fin S.nr) := M.B (t, 0) (S.real i)
  let J (i : Fin S.nr) := jacobian (deformation f F t) (deformation g G t) (S.real i)
  have hj (i) : J i ≠ 0 := (S.at_real i).2.2
  have ha (i) : e (C' i) = (Pi.single i (J i), 0) := by
    let A := ((row hf).line (row hF) t).matrix ((row hg).line (row hG) t)
      (S.at_real i).1 (S.at_real i).2.1
    change e (R.reduce t A.det) = _
    rw [he _ A.homogeneous];exact S.values_det i A
  have hd' : dist (t, (0 : ℝ)) 0 < δ := by
    rwa [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _)]
  have heq (i) : sgn (L (C' i)) = sgn (weights D B L (π i)) :=
    (hs _ _ _ hd' (lt_min_iff.mp (hπ i)).1).trans (congrArg sgn (hw (π i)))
  have hb (i) : L (C' i) ≠ 0 := by
    intro hy
    apply weights_nonzero _ (hL (π i))
    rw [← heq, hy];simp [sgn]
  unfold degreeSum
  rw [← regroup _ _ π J (fun i => L (C' i)) hj hb heq hd]
  refine bound_simple e (fun i => (u i).comp E) (fun j => (v j).comp E) L C' J ha hj hb ?_
  intro x hx
  have hv := hp' x hx
  have eq := congrArg e.symm (hsq (E x))
  rw [e.symm_apply_apply, map_smul] at eq
  rw [eq, map_smul, smul_eq_mul] at hv
  exact pos_of_mul_pos_right hv hc'.le

end ForgetDB.Harmonics.Signed.Gichev.ELK
