/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AreaStability

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site Block : Type} [Fintype Site]

/-- Exported C19Core declaration: vectorResidualBound. -/
def vectorResidualBound (ε h M Mx Mt : ℝ) : ℝ :=
  Mt*h^2 + (1+2*M/19^2)*24*Mx*ε^4

/-- Exported C19Core declaration: full_consistency. -/
theorem full_consistency (g : C19Lattice Site) (ε h M Mx Mt : ℝ)
    (old now next : VectorLayer Site) (H : Site → ChannelHessian)
    (hM : 0 ≤ M) (hMx : 0 ≤ Mx) (hq : ‖now‖ ≤ M)
    (hx : ChannelTaylor g ε Mx (channels ∘ now) H)
    (ht :
      ‖centeredDefect (fun _ => effectiveVectorForce ε now H) h old now next‖ ≤ Mt * h ^ 2) :
    ‖centeredDefect (vectorForce g) h old now next‖ ≤ vectorResidualBound ε h M Mx Mt := by
  have hz := full_spatial_consistency g ε Mx M now H hM hMx hq hx
  have he : centeredDefect (vectorForce g) h old now next =
      centeredDefect (fun _ => effectiveVectorForce ε now H) h old now next -
        (vectorForce g now - effectiveVectorForce ε now H) := by
    simp only [centeredDefect]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add ht hz)

/-- The finite-lattice comparison starts with the native complex action update.
The only reference assumptions are bounded amplitude and independent spatial and time remainders. -/
theorem full_vector_convergence (M : ℝ) (hM : 1 ≤ M) :
    ∃ L ≥ 0, ∀ (g : C19Lattice Site) (ε h Mx Mt : ℝ) (N : ℕ)
      (native : ℕ → State Site) (ref : ℕ → VectorLayer Site) (H : ℕ → Site → ChannelHessian),
      0 < h → h ≤ 1 → 0 ≤ Mx → 0 ≤ Mt →
      (∀ n < N, native (n+2) = LeanGauge.advance h (c19Bond g) (native n) (native (n+1))) →
      vectorLayer (native 0) = ref 0 → vectorLayer (native 1) = ref 1 →
      (∀ n ≤ N, ‖ref (n+1)‖ ≤ M-1) →
      (∀ n < N, ChannelTaylor g ε Mx (channels ∘ ref (n+1)) (H n)) →
      (∀ n < N,
        ‖centeredDefect (fun _ => effectiveVectorForce ε (ref (n+1)) (H n))
          h (ref n) (ref (n+1)) (ref (n+2))‖ ≤ Mt*h^2) →
      centeredError h L 0 (vectorResidualBound ε h M Mx Mt) N ≤ 1 →
      ∀ n ≤ N,
        ‖centeredPhase h (vectorLayer (native n)) (vectorLayer (native (n+1))) -
          centeredPhase h (ref n) (ref (n+1))‖ ≤
          centeredError h L 0 (vectorResidualBound ε h M Mx Mt) n := by
  obtain ⟨L, hL, hLip⟩ := vectorForce_lipschitz M
  refine ⟨L, hL, ?_⟩
  intro g ε h Mx Mt N native ref H hh hh₁ hx0 ht0 hn hi₀ hi₁ href hx ht hslack
  let F := vectorForce g
  let q := fun n => centeredPhase h (vectorLayer (native n)) (vectorLayer (native (n+1)))
  let r := fun n => centeredPhase h (ref n) (ref (n+1))
  let source := fun n => centeredDefect F h (ref n) (ref (n+1)) (ref (n+2))
  have hR : 0 ≤ vectorResidualBound ε h M Mx Mt := by unfold vectorResidualBound; positivity
  refine normed_centered_stability F h M L 0 _ N hh.le hh₁ hL (by norm_num) hR
    (hLip g) q r source ?_ ?_ ?_ href ?_ hslack
  · intro n hN
    have hstep := native_vector_step g h (native n) (native (n+1))
    rw [← hn n hN] at hstep
    simpa only [q, Nat.add_assoc, forcedKick_native F h hh.ne', verlet, F] using
      congrArg (centeredPhase h (vectorLayer (native (n+1)))) hstep
  · intro n _
    simpa only [r, source, Nat.add_assoc] using
      (forcedKick_centered F h hh.ne' (ref n) (ref (n+1)) (ref (n+2))).symm
  · simp [q, r, hi₀, hi₁]
  · intro n hnN
    exact full_consistency g ε h M Mx Mt (ref n) (ref (n+1)) (ref (n+2)) (H n)
      (by linarith) hx0 ((href n hnN.le).trans (by linarith)) (hx n hnN) (ht n hnN)

/-- Exported C19Core declaration: full_vector_rate. -/
theorem full_vector_rate (h ε T M L Mx Mt : ℝ) (n : ℕ)
    (hh : 0 ≤ h) (hhε : h ≤ ε ^ 2) (hT : (n : ℝ) * h ≤ T)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hx : 0 ≤ Mx) (ht : 0 ≤ Mt) :
    centeredError h L 0 (vectorResidualBound ε h M Mx Mt) n ≤
      Real.exp ((1+2*L)*T) * (2*T*(Mt+(1+2*M/19^2)*24*Mx)) * ε^4 := by
  let K := (1+2*M/19^2)*24*Mx
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htime : 0 ≤ (n:ℝ)*h := by positivity
  have hT0 := htime.trans hT
  have hR : 0 ≤ vectorResidualBound ε h M Mx Mt := by unfold vectorResidualBound; positivity
  have hp : h^2 ≤ ε^4 := (pow_le_pow_left₀ hh hhε 2).trans_eq (by ring)
  have hr : vectorResidualBound ε h M Mx Mt ≤ (Mt+K)*ε^4 := by
    change Mt*h^2+K*ε^4 ≤ _
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp ht) le_rfl
  unfold centeredError
  rw [zero_add]
  change _ ≤ Real.exp ((1+2*L)*T) * (2*T*(Mt+K)) * ε^4
  rw [show Real.exp ((1+2*L)*T) * (2*T*(Mt+K)) * ε^4 =
    Real.exp ((1+2*L)*T) * (2*T*((Mt+K)*ε^4)) by ring]
  gcongr

/-- Exported C19Core declaration: vectorBlockMean. -/
def vectorBlockMean (blocks : Partition Site Block) (q : VectorLayer Site) (b : Block) :
    SiteVector := (blocks.volume b : ℝ)⁻¹ • ∑ i ∈ blocks.sites b, q i

/-- Exported C19Core declaration: vector_block_error. -/
theorem vector_block_error (blocks : Partition Site Block) (q r : VectorLayer Site) (b : Block) :
    ‖vectorBlockMean blocks q b - vectorBlockMean blocks r b‖ ≤ ‖q-r‖ := by
  have hV : 0 < (blocks.volume b : ℝ) := by exact_mod_cast blocks.volume_pos b
  rw [vectorBlockMean, vectorBlockMean, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hV)]
  calc
    _ ≤ (blocks.volume b : ℝ)⁻¹ * (∑ i ∈ blocks.sites b, ‖q i-r i‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hV.le)
    _ ≤ (blocks.volume b : ℝ)⁻¹ * (∑ _i ∈ blocks.sites b, ‖q-r‖) := by
      gcongr with i
      exact norm_le_pi_norm (q-r) i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (blocks.volume b : ℝ)⁻¹ * ((blocks.volume b : ℝ) * ‖q-r‖) = _
      rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]

end
end C19Core.CoarseGraining
