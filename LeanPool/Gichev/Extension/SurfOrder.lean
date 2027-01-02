/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfElliptic

/-!
# Taylor jets and vanishing orders for smooth germs
-/

@[expose] public section

/-!
Ordinary finite order, expressed using all Fréchet differentials, agrees
with the ray limits used in the reduction. We do not assume nonvanishing
of a diagonal contraction of the first nonzero differential.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology
open scoped ContDiff

/-- The first nonzero iterated real derivative at the origin has order `k`. -/
def JetOrder (u : Plane) (k : ℕ) : Prop :=
  (∀ i < k, iteratedFDeriv ℝ i u 0 = 0) ∧ iteratedFDeriv ℝ k u 0 ≠ 0

/-- Homogeneous Taylor polynomial of order `k` obtained by diagonal evaluation. -/
def taylorTerm (u : Plane) (k : ℕ) (z : ℂ) : ℝ :=
  iteratedFDeriv ℝ k u 0 (fun _ => z) / (k.factorial : ℝ)

variable {u v p : Plane} {k i : ℕ} {F : Profile}

lemma JetOrder.congr (h : JetOrder u k) (e : u =ᶠ[𝓝 0] v) : JetOrder v k := by
  constructor
  · intro j hj
    rw [← (e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact h.1 j hj
  rw [← (e.iteratedFDeriv ℝ k).eq_of_nhds]
  exact h.2

lemma Division.jet_cont (h : Division u k F) (i : ℕ) (m : Fin i → ℂ) :
    Continuous (fun r => iteratedFDeriv ℝ i (F r) 0 m) := by
  let L : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
  let U := Function.uncurry F
  have E (r : ℝ) : iteratedFDeriv ℝ i (F r) 0 m =
      iteratedFDeriv ℝ i U (r, 0) (fun j => L (m j)) := by
    have H : ContDiff ℝ ∞ (fun w : ℝ × ℂ => U ((r, 0) + w)) :=
      h.smooth.comp (contDiff_const.add contDiff_id)
    have e : F r = (fun w : ℝ × ℂ => U ((r, 0) + w)) ∘ L := by
      funext z
      simp [U, L]
    rw [e, L.iteratedFDeriv_comp_right H 0 (by simp), iteratedFDeriv_comp_add_left]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp_rw [E]
  have C : Continuous (fun r : ℝ => iteratedFDeriv ℝ i U (r, 0)) :=
    (h.smooth.continuous_iteratedFDeriv (m := i) (by simp)).comp
      (show Continuous (fun r : ℝ => (r, (0 : ℂ))) by fun_prop)
  exact C.eval continuous_const

lemma Division.zero_below (h : Division u k F) (s : ContDiff ℝ ∞ u) (hi : i < k) :
    iteratedFDeriv ℝ i u 0 = 0 := by
  ext m
  have t : Tendsto (fun r : ℝ => r ^ (k - i) * iteratedFDeriv ℝ i (F r) 0 m)
      (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => r ^ (k - i) * iteratedFDeriv ℝ i (F r) 0 m) :=
      (continuous_id'.pow (k - i)).mul (h.jet_cont i m)
    simpa [zero_pow (Nat.sub_pos_of_lt hi).ne'] using
      (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) tendsto_const_nhds ?_
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  have e : (fun z : ℂ => u (r • z)) = r ^ k • F r := funext (h.eqn r)
  have a := congrArg (fun w : Plane => iteratedFDeriv ℝ i w 0 m) e
  rw [iteratedFDeriv_comp_const_smul r (s.of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((h.slice r).contDiffAt.of_le (by simp))] at a
  simp only [smul_zero, smul_apply, smul_eq_mul] at a
  apply mul_left_cancel₀ (pow_ne_zero i rp.ne')
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le]
  exact a.symm

lemma Division.diagonal (h : Division u k F) (s : ContDiff ℝ ∞ u) (z : ℂ) :
    iteratedFDeriv ℝ k u 0 (fun _ => z) = (k.factorial : ℝ) * F 0 z := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have t : iteratedDeriv k (u ∘ L) 0 = iteratedFDeriv ℝ k u 0 (fun _ => z) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right s 0 (by simp)]
    simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let g (r : ℝ) := F r z
  have sg : ContDiff ℝ ∞ g :=
    h.smooth.comp (show ContDiff ℝ ∞ (fun r : ℝ => (r, z)) by fun_prop)
  have e : u ∘ L = (fun r : ℝ => r ^ k) * g := funext fun r => h.eqn r z
  rw [← t, e, iteratedDeriv_mul (by fun_prop) (sg.contDiffAt.of_le (by simp)),
    Finset.sum_eq_single k]
  · simp [iteratedDeriv_pow, g, Nat.descFactorial_self]
  · intro j hj ne
    have lt : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ne
    simp [iteratedDeriv_pow, zero_pow (Nat.sub_pos_of_lt lt).ne']
  simp

lemma Division.top (h : Division u k F) (s : ContDiff ℝ ∞ u) :
    taylorTerm u k = F 0 := by
  funext z
  rw [taylorTerm, h.diagonal s, mul_div_cancel_left₀ _ (by positivity)]

lemma division_of_jets (s : ContDiff ℝ ∞ u) (h : ∀ i < k, iteratedFDeriv ℝ i u 0 = 0) :
    ∃ F, Division u k F := by
  induction k with
  | zero =>
    refine ⟨fun r z => u (r • z), ?_, by simp⟩
    exact s.comp (show ContDiff ℝ ∞ (fun w : ℝ × ℂ => w.1 • w.2) by fun_prop)
  | succ k ih =>
    obtain ⟨F, H⟩ := ih (fun i hi => h i (by omega))
    apply H.next
    rw [← H.top s]
    ext z
    simp [taylorTerm, h k (by omega)]

lemma JetOrder.limits (h : JetOrder u k) (s : Smooth u) :
    RayLimits u k (taylorTerm u k) ∧ taylorTerm u k ≠ 0 := by
  obtain ⟨v, t, e⟩ := s.extend
  have a := h.congr e
  obtain ⟨F, H⟩ := division_of_jets t a.1
  have m : taylorTerm u k = taylorTerm v k := by
    unfold taylorTerm
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [m, H.top t]
  refine ⟨H.limit.congr e.symm, ?_⟩
  intro f
  obtain ⟨G, g⟩ := H.next f
  exact a.2 (g.zero_below t k.lt_succ_self)

theorem order_iff (s : Smooth u) : JetOrder u k ↔ HasOrder u k := by
  constructor
  · intro h
    exact ⟨_, h.limits s⟩
  rintro ⟨p, hp, np⟩
  obtain ⟨v, F, e, t, H, rfl⟩ := germ_division s hp
  apply JetOrder.congr _ e.symm
  refine ⟨fun i hi => H.zero_below t hi, ?_⟩
  intro z
  apply np
  rw [← H.top t]
  ext w
  simp [taylorTerm, z]

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
