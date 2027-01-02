/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Latitude

/-!
# Finiteness on meridians and latitudes
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

/-- The polar expression consists of a single sine mode of frequency `k` in degree `n`. -/
def Single (n k : ℕ) (f : Form) :=
  ∀ s t, eval (polarPoint s t) f = rad n k s * sn k t

lemma one_form (n k : ℕ) (hk : k > 0) (kn : k ≤ n) :
    ∃ f : Form, Harmonic n f ∧ onChart f 0 = 0 ∧ Single n k f := by
  let M : Data := fun j x => if j = k then sn k x else 0
  have b : Band n M := by
    refine ⟨?_, by simp [M, hk.ne], fun j hj => by simp [M, show j ≠ k by omega]⟩
    intro j
    by_cases h : j = k
    · subst j; simpa [M] using scaled k 1
    rw [show M j = fun _ => 0 by funext t; simp [M, h]]
    exact zero_wave j
  obtain ⟨f, hf, hz, he⟩ := exists_form b
  refine ⟨_, hf, hz, fun s t => ?_⟩
  let i : Fin n := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := Nat.sub_add_cancel hk
  rw [he, series, sum_eq_single i]
  · simp [M, hi]
  · intro j _ h; simp [M, show j.val + 1 ≠ k by omega]
  simp

/-- Meridians are controlled by isolation at the pole. On a latitude
    the top mode prevents identical vanishing. Poles count as points. -/
theorem finite_global {f g : Form} (hn : 0 < n) (hk : 0 < k)
    (u : Single n k f) (v : Models n g M) (h : Band n M)
    (high : ∃ t, M n t ≠ 0) (idx : Index k (series n M) D) :
    (Conic.zeroSet f g).Finite := by
  have mer (t : ℝ) (ht : sn k t = 0) : ∃ s, series n M s t ≠ 0 := by
    obtain ⟨s, hs⟩ := idx.exists
    exact ⟨s, trace_nonzero hk (regular h s).2 hs t ht⟩
  let S := Set.Icc (0 : ℝ) π
  let T := Set.Icc (0 : ℝ) (2 * π)
  let A := {s | s ∈ S ∧ rad n k s = 0}
  let J := {t | t ∈ T ∧ sn k t = 0}
  let V (t : ℝ) := {s | s ∈ S ∧ series n M s t = 0}
  let U (s : ℝ) := {t | t ∈ T ∧ series n M s t = 0}
  have jfin : J.Finite := finite_on (by unfold sn; fun_prop)
    ⟨π / 2 / k, by simp [sn, mul_div_cancel₀ _ (show (k : ℝ) ≠ 0 by positivity)]⟩ 0 (2 * π)
  have afin : A.Finite := finite_on (rad_analytic n k)
    ((rad_positive n k).mono (fun _ hu => hu.ne')).exists 0 π
  have vfin : (⋃ t ∈ J, (fun s => polarPoint s t) '' V t).Finite := by
    apply jfin.biUnion
    exact fun t ht => (finite_on (meridian n M t) (mer t ht.2) 0 π).image _
  have ufin : (⋃ s ∈ A, polarPoint s '' U s).Finite := by
    apply afin.biUnion
    intro s hs
    by_cases h0 : sin s = 0
    · refine (Set.finite_singleton (polarPoint s 0)).subset ?_
      rintro _ ⟨t, _, rfl⟩
      simp [polarPoint, h0]
    exact (finite_on (latitude h s) (top_keeps hn h high h0) 0 (2 * π)).image _
  refine (vfin.union ufin).subset ?_
  rintro z ⟨hz, hf, hg⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := on_globe hz
  rw [u, mul_eq_zero] at hf
  rw [v] at hg
  rcases hf with h0|h0
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, ⟨hs, h0⟩, t, ⟨ht, hg⟩, rfl⟩)
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, ⟨ht, h0⟩, s, ⟨hs, hg⟩, rfl⟩)

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
