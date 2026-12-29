/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Closure
public import LeanPool.C19Wigner.TickStreaming

/-! # Exact phase-space overlap and reversal on the native free branch -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate
open scoped RCLike

namespace C19Wigner

noncomputable section

variable (L : ℕ) [NeZero L]

/-- The normalized inner product in phase space. The factor is the spatial
volume only, in the same convention as the Wigner momentum marginal. -/
def phaseSpaceInner (A B : Site L → Site L → ℂ) : ℂ :=
  (∑ k, ∑ x, conj (A x k) * B x k) / Fintype.card (Site L)

/-- The coefficient-space overlap of two packets in one transverse component. -/
def modalInner (a b : PacketMode L → ℂ) (j : Fin 2) : ℂ :=
  ∑ k, conj (a (k,j)) * b (k,j)

private theorem synthBeat_inner_at (A : Site L → Site L → ℂ) (W : Site L → Site L → ℂ)
    (k : Site L) :
    (∑ x, conj (synthBeat L A x k) * W x k) / Fintype.card (Site L) =
      ∑ q, conj (A k q) * recoverBeat L W k q := by
  unfold synthBeat recoverBeat
  simp_rw [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  simp_rw [show ∀ x : Site L,
      (conj (torusChar L (q+q) x) * conj (A k q)) * W x k =
        conj (A k q) * (conj (torusChar L (q+q) x) * W x k) by intro; ring,
    ← Finset.mul_sum, mul_div_assoc]

theorem phaseSpaceInner_synthBeat (ho : Odd L) (A B : Site L → Site L → ℂ) :
    phaseSpaceInner L (synthBeat L A) (synthBeat L B) =
      ∑ k, ∑ q, conj (A k q) * B k q := by
  unfold phaseSpaceInner
  rw [Finset.sum_div]
  simp_rw [synthBeat_inner_at, recoverBeat_synthBeat L ho]

/-- Finite Wigner overlap equals the squared modal overlap, including
cross interference. The two states may be different. -/
theorem phaseSpaceInner_wigner (ho : Odd L) (a b : PacketMode L → ℂ) (j : Fin 2) :
    phaseSpaceInner L (wigner L a j) (wigner L b j) = normSq (modalInner L a b j) := by
  change phaseSpaceInner L (synthBeat L (coherence L a j)) (synthBeat L (coherence L b j)) = _
  rw [phaseSpaceInner_synthBeat L ho]
  let f (p : Site L × Site L) := conj (a (p.1,j)) * b (p.1,j) *
    conj (conj (a (p.2,j)) * b (p.2,j))
  let g (p : Site L × Site L) := conj (coherence L a j p.1 p.2) * coherence L b j p.1 p.2
  change (∑ k, ∑ q, g (k,q)) = _
  rw [← Fintype.sum_prod_type g]
  have hh : (∑ p, g p) = ∑ p, f p := by
    refine Fintype.sum_equiv (endpoints L ho) _ _ (fun p => ?_)
    change g p = f (p.1+p.2,p.1-p.2)
    simp only [g, f, coherence, map_mul, Complex.conj_conj]
    ring
  rw [hh, Fintype.sum_prod_type, ← Complex.mul_conj]
  unfold f modalInner
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

/-- Parseval identifies the modal overlap with the literal site overlap
of the same two matter-wave components. -/
theorem phaseSpaceInner_wigner_spatial (ho : Odd L) (a b : PacketMode L → ℂ) (j : Fin 2) :
    phaseSpaceInner L (wigner L a j) (wigner L b j) =
      normSq ⟪synthesis L a j, synthesis L b j⟫ₙ_[ℂ] := by
  rw [phaseSpaceInner_wigner L ho, synthesis_parseval L]
  rfl

/-- Advancement at any fixed multiplier, acting on the site readout alone. -/
def phaseSpaceStep (weight : Site L → Site L → ℂ) (W : Site L → Site L → ℂ) :
    Site L → Site L → ℂ :=
  synthBeat L (fun k q => weight k q * recoverBeat L W k q)

theorem phaseSpaceStep_synth (ho : Odd L) (m B : Site L → Site L → ℂ) :
    phaseSpaceStep L m (synthBeat L B) = synthBeat L (fun k q => m k q * B k q) := by
  unfold phaseSpaceStep
  simp_rw [recoverBeat_synthBeat L ho]

omit [NeZero L] in
theorem beat_mul_conj {h : ℝ} (hs : StableBand h) (k q : Site L) :
    beat L h k q * conj (beat L h k q) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, beat_norm_one L hs]
  norm_num

/-- True inverse on every synthesized Wigner array, including mixed
coherence arrays. It needs only the current readout. -/
theorem phaseSpace_reversal (ho : Odd L) {h : ℝ} (hs : StableBand h)
    (B : Site L → Site L → ℂ) :
    phaseSpaceStep L (fun k q => conj (beat L h k q))
        (phaseSpaceStep L (beat L h) (synthBeat L B)) = synthBeat L B ∧
      phaseSpaceStep L (beat L h)
        (phaseSpaceStep L (fun k q => conj (beat L h k q)) (synthBeat L B)) = synthBeat L B := by
  constructor <;> rw [phaseSpaceStep_synth L ho, phaseSpaceStep_synth L ho] <;>
    congr 1 <;> funext k q
  · rw [← mul_assoc, mul_comm (conj (beat L h k q)), beat_mul_conj L hs, one_mul]
  · rw [← mul_assoc, beat_mul_conj L hs, one_mul]

theorem phaseSpace_native_step (ho : Odd L) (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ)
    (j : Fin 2) :
    phaseSpaceStep L (beat L h) (wigner L (modeAt h (packetRates L) a n) j) =
      wigner L (modeAt h (packetRates L) a (n+1)) j := by
  funext x k
  exact (wigner_closed_native_tick L ho h a n j x k).symm

/-- Applying the native phase step to both Wigner arrays preserves their
normalized phase-space inner product. -/
theorem phaseSpace_step_isometry (ho : Odd L) {h : ℝ} (hs : StableBand h)
    (A B : Site L → Site L → ℂ) :
    phaseSpaceInner L (phaseSpaceStep L (beat L h) (synthBeat L A))
        (phaseSpaceStep L (beat L h) (synthBeat L B)) =
      phaseSpaceInner L (synthBeat L A) (synthBeat L B) := by
  rw [phaseSpaceStep_synth L ho, phaseSpaceStep_synth L ho,
    phaseSpaceInner_synthBeat L ho, phaseSpaceInner_synthBeat L ho]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul, show ∀ z a b : ℂ, (conj z * conj a) * (z * b) =
      (z * conj z) * (conj a * b) by intro z a b; ring, beat_mul_conj L hs, one_mul]

theorem native_wigner_overlap_conserved (ho : Odd L) {h : ℝ} (hs : StableBand h)
    (a b : PacketMode L → ℂ) (n : ℕ) (j : Fin 2) :
    phaseSpaceInner L (wigner L (modeAt h (packetRates L) a n) j)
        (wigner L (modeAt h (packetRates L) b n) j) =
      normSq (modalInner L a b j) := by
  induction n with
  | zero =>
    have hz (c : PacketMode L → ℂ) : modeAt h (packetRates L) c 0 = c := by
      funext m
      simp [modeAt]
    rw [hz, hz]
    exact phaseSpaceInner_wigner L ho a b j
  | succ n ih =>
    rw [← phaseSpace_native_step L ho h a n j, ← phaseSpace_native_step L ho h b n j]
    exact (phaseSpace_step_isometry L ho hs
      (coherence L (modeAt h (packetRates L) a n) j)
      (coherence L (modeAt h (packetRates L) b n) j)).trans ih

end
end C19Wigner
