/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgA

/-! # Nested satellite levels: petals in different sectors

`Lv.petal_strip`: a point of the petal `f^i(K)`, not the cusp, is joined to rays of the gap `i` by
a connected set off the rays at the cusp. `Lv.sect`: **two petals at one cusp are in different
sectors of any set of rays at the cusp that contains the
two rays of one gap.** The petal `i` is in the strip `i`, but for the cusp and the other end point
`f^i(y')`; there one takes a ray at the end point. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (An InA SepA)

variable {c y y' z w : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ}

namespace Lv

theorem petal_strip (L : Lv c n t t' y y' K) {i : ℕ} (hi : i < n)
    (hz : z ∈ (f c)^[i] '' K) (hne : z ≠ (f c)^[i] y) :
    ∃ S,
      IsPreconnected S ∧
        z ∈ S ∧
          (∀ j θ,
              Ld (Rb c) θ ((f c)^[j] y) →
                (f c)^[j] y = (f c)^[i] y →
                  Disjoint S (ry (Rb c) ((f c)^[i] y) θ)) ∧
            ∃ θ ∈ Ioo (2 ^ i * t) (2 ^ i * t + gp t t' i), Rb c θ 1 ∈ S :=
  by
  have X := L.dyn
  have hd := L.δ_pos i
  have h2 := L.two_le_gp hi
  obtain ⟨u, hu, rfl⟩ := hz
  have h0 := hu
  rw [L.kf] at h0
  obtain ⟨α, Q⟩ := L.Q
  rcases X.closure_K L.A.C Q h0.1 (h0.2 0) with h | h | h
  · exact
      ⟨Sp c n t t' y y' i, strip_conn i, mem_image_of_mem _ h, fun j θ hθ e =>
        by rw [e] at hθ; exact L.star_strip hi.le hθ, _,
        ⟨by linarith, by linarith⟩,
        L.near (x := 2 ^ i * ((t' - t) / 2 ^ n) / 2) (by linarith) (by linarith)
          one_pos⟩
  · exact absurd (congrArg _ h) hne
  · have hl : Ld (Rb c) (2 ^ i * (t + (t' - t) / 2 ^ n)) ((f c)^[i] u) := by
      rw [h]; exact X.ld_iter Q.land i
    refine
      ⟨_, X.ry_conn hl, Or.inl rfl, fun j θ hθ e => ?_, _, ⟨?_, ?_⟩,
        Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩⟩
    · rw [e] at hθ
      exact X.ry_disj (X.mem_iter h0.1 i) (X.mem_iter L.A.C.mem i) hl hθ hne
    · rw [mul_add]; linarith
    · rw [mul_add]; linarith

/-- the gap `j` is outside of the gap `i` -/
lemma gap_out (L : Lv c n t t' y y' K) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (e : (f c)^[i] y = (f c)^[j] y) {θ : ℝ}
    (h : θ ∈ Ioo (2 ^ j * t) (2 ^ j * t + gp t t' j)) :
    ∃ k : ℤ, θ + k ∈ Ioo (2 ^ i * t + gp t t' i) (2 ^ i * t + 1) :=
  by
  have hd := L.δ_pos j
  have h2 := L.two_le_gp hj
  obtain ⟨k, k1, k2⟩ :=
    L.ang_out hi hj hij e one_pos
      (L.near (i := j) (x := 2 ^ j * ((t' - t) / 2 ^ n) / 2) (by linarith)
        (by linarith) one_pos)
  have a1 : Ld (Rb c) (2 ^ i * t + gp t t' i + ((-k : ℤ) : ℝ)) ((f c)^[j] y) := by
    rw [← e]; exact L.dyn.ld_add _ (L.ld_v i)
  have a2 : Ld (Rb c) (2 ^ i * t + ((1 - k : ℤ) : ℝ)) ((f c)^[j] y) := by
    rw [← e]
    exact L.dyn.ld_add _ (L.ld_u i)
  have b1 := L.gap hj.le a1
  have b2 := L.gap hj.le a2
  push_cast at b1 b2
  refine ⟨k, ?_, ?_⟩
  · by_contra! h3
    exact b1 ⟨by linarith [h.1], by linarith⟩
  · by_contra! h3
    exact b2 ⟨by linarith, by linarith [h.2]⟩

/-- **two petals at one cusp are in different sectors** -/
theorem sect (L : Lv c n t t' y y' K) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (e : (f c)^[i] y = (f c)^[j] y) (hz : z ∈ (f c)^[i] '' K) (hz' : z ≠ (f c)^[i] y)
    (hw : w ∈ (f c)^[j] '' K) (hw' : w ≠ (f c)^[i] y) {C : Set ℂ} (hC : IsPreconnected C)
    (h1 : z ∈ C) (h2 : w ∈ C)
    (dis : ∀ θ, Ld (Rb c) θ ((f c)^[i] y) → Disjoint C (ry (Rb c) ((f c)^[i] y) θ)) :
    False := by
  obtain ⟨S, s1, s2, s3, θ, s4, s5⟩ := L.petal_strip hi hz hz'
  obtain ⟨S', t1, t2, t3, θ', t4, t5⟩ := L.petal_strip hj hw (e ▸ hw')
  have hT : IsPreconnected (S ∪ C ∪ S') := (s1.union z s2 h1 hC).union w (Or.inr h2) t2 t1
  have dT :
    ∀ θ, Ld (Rb c) θ ((f c)^[i] y) → Disjoint (S ∪ C ∪ S') (ry (Rb c) ((f c)^[i] y) θ) :=
    fun θ hθ =>
    ((s3 i θ hθ rfl).union_left (dis θ hθ)).union_left
      (by have := t3 i θ hθ e; rwa [← e] at this)
  have hw := L.gp_pos hi.le
  obtain ⟨k, hk⟩ :=
    arc_of L.dyn.toEx L.A.hJ (L.dyn.mem_iter L.A.C.mem i) (L.ld_u i) (L.ld_v i)
      (by linarith) (by linarith [gp_lt (t := t) (t' := t') i]) hT (dT _ (L.ld_u i))
      (dT _ (L.ld_v i)) one_pos one_pos s4 (Or.inl (Or.inl s5)) (Or.inr t5)
  obtain ⟨k', hk'⟩ := L.gap_out hi hj hij e t4
  exact
    Nc.InA.not (A := { θ' }) (singleton_nonempty _)
      (fun x hx => ⟨k, by rw [mem_singleton_iff.1 hx]; exact hk⟩)
      (fun x hx => ⟨k', by rw [mem_singleton_iff.1 hx]; exact hk'⟩)

end Lv
end MLC.Rg
