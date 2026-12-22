/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import LeanPool.LiYau.Interval.Cosine

/-! # Completeness of the Neumann cosine system -/

@[expose] public section

open MeasureTheory Set Real

namespace LiYau.Interval
noncomputable section

/-- The n-th Neumann cosine mode as a continuous function. -/
def cosMap (n : ℕ) : C(X,ℝ) := ⟨fun x => cosine n x,by unfold cosine; fun_prop⟩
/-- The real linear span of the interval cosine modes. -/
def polynomials := Submodule.span ℝ (range cosMap)

lemma cos_mem (n : ℕ) : cosMap n ∈ polynomials := Submodule.subset_span (mem_range_self n)

lemma product_mem (m n : ℕ) : cosMap m * cosMap n ∈ polynomials := by
  wlog h : n ≤ m generalizing m n
  · rw [mul_comm]
    exact this n m (by omega)
  have e : cosMap m * cosMap n = (1/2:ℝ) • (cosMap (m+n) + cosMap (m-n)) := by
    ext x
    change cosine m x * cosine n x = 1/2 * (cosine (m+n) x + cosine (m-n) x)
    unfold cosine freq
    rw [Nat.cast_add,Nat.cast_sub h,cos_add_cos]
    ring_nf
  rw [e]
  exact polynomials.smul_mem _ (polynomials.add_mem (cos_mem _) (cos_mem _))

lemma poly_mul {f g : C(X, ℝ)} (hf : f ∈ polynomials) (hg : g ∈ polynomials) :
    f * g ∈ polynomials := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy => obtain ⟨n,rfl⟩ := hy; exact product_mem m n
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact polynomials.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact polynomials.smul_mem a hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact polynomials.add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact polynomials.smul_mem a hx

/-- The subalgebra spanned by the cosine modes on the unit interval. -/
def cosAlgebra : Subalgebra ℝ C(X,ℝ) where
  carrier := polynomials
  mul_mem' := poly_mul
  add_mem' := polynomials.add_mem
  zero_mem' := polynomials.zero_mem
  algebraMap_mem' := by
    intro r
    have e : algebraMap ℝ C(X,ℝ) r = r • cosMap 0 := by
      ext x
      change r = r * cosine 0 x
      simp [cosine,freq]
    rw [e]
    exact polynomials.smul_mem _ (cos_mem _)

theorem cos_dense : polynomials.topologicalClosure = ⊤ := by
  have hs : cosAlgebra.SeparatesPoints := by
    intro x y hne
    refine ⟨cosMap 1,⟨cosMap 1,cos_mem 1,rfl⟩,?_⟩
    have h (z : X) : freq 1 * z ∈ Icc 0 π := by
      simp only [freq,Nat.cast_one,one_mul]
      exact ⟨mul_nonneg pi_pos.le z.property.1,mul_le_of_le_one_right pi_pos.le z.property.2⟩
    intro he
    have eq := strictAntiOn_cos.injOn (h x) (h y) he
    simp only [freq,Nat.cast_one,one_mul] at eq
    exact hne (Subtype.ext (mul_left_cancel₀ pi_pos.ne' eq))
  have hh := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints cosAlgebra hs
  exact congrArg Subalgebra.toSubmodule hh

theorem mode_complete :
    (Submodule.span ℝ (range (fun n => form.j (mode n)))).topologicalClosure = ⊤ := by
  have he : DenseRange embed := ContinuousMap.toLp_denseRange ℝ volume ℝ (by norm_num)
  have h := DenseRange.topologicalClosure_map_submodule (f := embed) he cos_dense
  rw [polynomials,Submodule.map_span,← range_comp] at h
  exact h

end
end LiYau.Interval
