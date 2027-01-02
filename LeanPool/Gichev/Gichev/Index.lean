/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Factor

/-!
# Local indices and the signed count on a disk
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real

variable {ι : Type} (s : Finset ι) (L : ι → Point → ℂ) (H : Point → ℂ)

/-- Quotient by the local factors, with a vanishing factor canceled against the numerator at its
zero. -/
def residual (q : Point) :=
  if ∏ i ∈ s, L i q = 0 then (∏ i ∈ s, if L i q = 0 then 1 else L i q)⁻¹
  else H q / ∏ i ∈ s, L i q

theorem residual_cont (x : ι → Point) (hx : Function.Injective x) (hH : Continuous H)
    (hc : ∀ i, Continuous (L i)) (hz : ∀ i q, L i q = 0 ↔ q = x i)
    (he : ∀ i, ContinuousAt (fun q => if q = x i then (1 : ℂ) else H q / L i q) (x i)) :
    Continuous (residual s L H) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : ∏ i ∈ s, L i p = 0
  · obtain ⟨i, hi, hi'⟩ := Finset.prod_eq_zero_iff.mp hp
    rw [(hz i p).mp hi']
    let B (q : Point) := ∏ j ∈ s.erase i, L j q
    have cb : Continuous B := continuous_finsetProd _ fun j _ => hc j
    have hb : B (x i) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro j hj
      exact fun heq => (mem_erase.mp hj).1 (hx ((hz _ _).mp heq).symm)
    apply ((he i).div cb.continuousAt hb).congr
    filter_upwards [cb.continuousAt.eventually_ne hb] with q hq
    simp only [Pi.div_apply, residual, ← s.mul_prod_erase _ hi]
    have heq : (∏ j ∈ s.erase i, if L j q = 0 then 1 else L j q) = B q := by
      apply prod_congr rfl
      intro j hj
      exact ite_eq_right (prod_ne_zero_iff.mp hq j hj)
    rw [heq]
    simp only [show (∏ j ∈ s.erase i, L j q) = B q from rfl, mul_eq_zero,
      or_iff_left hq, hz, div_mul_eq_div_div]
    split <;> simp
  · have c := continuous_finsetProd s (fun j _ => hc j)
    apply (hH.continuousAt.div c.continuousAt hp).congr
    filter_upwards [c.continuousAt.eventually_ne hp] with q hq
    exact (ite_eq_right hq).symm

theorem disk_winds {c : Point} {r : ℝ} (hc : Continuous H)
    (h : ∀ q, distanceSq c q ≤ r ^ 2 → H q ≠ 0) : Winds (fun t => H (around c r t)) 0 := by
  let F (s t : I) := H (around c (s * r) t)
  have he : F 1 = fun t => H (around c r t) := by simp [F]
  rw [← he, ← winds_homotopy F]
  · simpa [F, around] using Winds.const (h c (by simpa [distanceSq] using sq_nonneg r))
  · unfold Function.uncurry F around; fun_prop
  · intro s; unfold F; rw [around_closed]
  · intro s t; apply h
    rw [on_circle, mul_pow]
    simpa using mul_le_mul_of_nonneg_right (unit_sq s) (sq_nonneg r)

theorem index_sum (x : ι → Point) (hx : Function.Injective x) (hH : Continuous H)
    (hc : ∀ i, Continuous (L i)) (hz : ∀ i q, L i q = 0 ↔ q = x i)
    (he : ∀ i, ContinuousAt (fun q => if q = x i then (1 : ℂ) else H q / L i q) (x i))
    {c : Point} {r : ℝ} (hi : ∀ i ∈ s, distanceSq c (x i) < r ^ 2)
    (hr : ∀ q, distanceSq c q ≤ r ^ 2 → H q = 0 → ∃ i ∈ s, x i = q)
    (w : ι → ℤ) (hw : ∀ i ∈ s, Winds (fun t => L i (around c r t)) (w i)) :
    Winds (fun t => H (around c r t)) (∑ i ∈ s, w i) := by
  classical
  have hc' := residual_cont s L H x hx hH hc hz he
  have h (q : Point) (hq : distanceSq c q ≤ r ^ 2) : residual s L H q ≠ 0 := by
    unfold residual
    split
    · apply inv_ne_zero
      apply prod_ne_zero_iff.mpr
      intro i _
      split
      · exact one_ne_zero
      · assumption
    next hm =>
      apply div_ne_zero _ hm
      intro heq
      obtain ⟨i, hi, hx⟩ := hr q hq heq
      exact hm (prod_eq_zero hi ((hz i q).mpr hx.symm))
  have wh := (disk_winds _ hc' h).mul
    (Winds.prod s (fun i t => L i (around c r t)) w hw)
  have eq (t : I) : residual s L H (around c r t) * (∏ i ∈ s, L i (around c r t)) =
      H (around c r t) := by
    have hn : ∏ i ∈ s, L i (around c r t) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i his hj
      have hh := hi i his
      rw [← (hz _ _).mp hj, on_circle] at hh
      exact (lt_irrefl _ hh)
    rw [residual, ite_eq_right hn, div_mul_cancel₀ _ hn]
  simpa only [zero_add, eq] using wh

variable {f g : Form} {n : ℕ}

/-- Winding on a real disk with only simple zeros equals the signed count inside. -/
theorem signed_disk (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (S : Simple n f g) (u : Finset (Fin S.nr)) {c : Point} {r : ℝ} (hr : 0 < r)
    (hi : ∀ i ∈ u, distanceSq c (S.real i) < r ^ 2)
    (hz : ∀ q, distanceSq c q ≤ r ^ 2 → onChart f q = 0 → onChart g q = 0 →
      ∃ i ∈ u, S.real i = q) :
    Winds (fun t => pairAt f g (around c r t)) (∑ i ∈ u, sgn (jacobian f g (S.real i))) := by
  let A (i : Fin S.nr) := (row hf).matrix (row hg) (S.at_real i).1 (S.at_real i).2.1
  apply index_sum u (fun i => tangentMap (A i)) _ S.real S.real_injective (pair_cont f g)
    (fun i => tangentMap_cont _) _ (fun i => divide_tangentMap _ (S.at_real i).2.2) hi
  · intro q hq h
    exact hz _ hq ((pair_zero _ _ _).mp h).1 ((pair_zero _ _ _).mp h).2
  · intro i his
    rw [← cross_jac (A i)]
    exact lin_winds (by rw [cross_jac]; exact (S.at_real i).2.2) hr (hi i his)
  · intro i q
    exact ⟨fun h => Classical.byContradiction fun hn => tangentMap_ne (A i) (S.at_real i).2.2 hn h,
      fun h => by rw [h, at_tangentMap]⟩

end ForgetDB.Harmonics.Signed.Gichev
