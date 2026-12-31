/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Confinement
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Cost
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Probability
import LeanPool.FPPFluctuations.Curvature.Found.Predicates.Probability
import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx

/-! Connections to the layer faces with overwhelming probability (pl:3740–3744). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private def ends_line (t : ℝ) (v : Vertex 1) : ℝ := (v.2 0 : ℝ) - t * v.1

private noncomputable def ends_face (L : ℕ) (j : ℤ) (t : ℝ) (v : Vertex 1) : Vertex 1 :=
  cutSite L j (round ((v.2 0 : ℝ) - t * ((v.1 : ℝ) - (j : ℝ) * L)))

private theorem ends_face_col (L : ℕ) (j : ℤ) (t : ℝ) (v : Vertex 1) :
    (ends_face L j t v).1 = j * (L : ℤ) := rfl

private theorem ends_face_eq (L : ℕ) (j : ℤ) (t : ℝ) (v : Vertex 1)
    (hj : v.1 = j * (L : ℤ)) : ends_face L j t v = v := by
  have hj' : (v.1 : ℝ) = (j : ℝ) * L := by exact_mod_cast hj
  unfold ends_face cutSite
  rw [hj', sub_self, mul_zero, sub_zero, round_intCast, ← hj]
  refine Prod.ext (by rfl) ?_
  funext k
  rw [Subsingleton.elim k (0 : Fin 1)]
  rfl

private theorem ends_face_offset (L : ℕ) (j : ℤ) (t : ℝ) (v : Vertex 1) :
    |lineOffset t (ends_line t v) (ends_face L j t v)| ≤ 1 / 2 := by
  let w := (v.2 0 : ℝ) - t * ((v.1 : ℝ) - (j : ℝ) * L)
  have he : lineOffset t (ends_line t v) (ends_face L j t v) = (round w : ℝ) - w := by
    change (↑(round w) : ℝ) - ((v.2 0 : ℝ) - t * v.1) - t * (↑(j * (L : ℤ)) : ℝ) = _
    push_cast
    dsimp [w]
    ring
  rw [he, abs_sub_comm]
  exact abs_sub_round _

private theorem ends_vertex_offset (t : ℝ) (v : Vertex 1) :
    |lineOffset t (ends_line t v) v| ≤ 1 / 2 := by
  have he : lineOffset t (ends_line t v) v = 0 := by unfold lineOffset ends_line; ring
  rw [he, abs_zero]
  norm_num

private theorem ends_bound_budgets {c C J M : ℝ} (hc : 0 < c) (hC : 0 < C) (hJ : 1 ≤ J)
    (hM : 0 < M) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ z : ℝ, 1 ≤ z →
      M * z ≤ A * z ^ B ∧
      1 + (J + (M * z) / c + (2 * C / c) * (z + 2 * Real.log (3 + J) + 2 * C) ^ C) ^ 2
        ≤ A * z ^ B := by
  let p := max 1 C
  have hp : 1 ≤ p := le_max_left _ _
  let X := 2 * Real.log (3 + J) + 2 * C
  have hlog : 0 ≤ Real.log (3 + J) := Real.log_nonneg (by linarith)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let K := J + M / c + (2 * C / c) * (1 + X) ^ C
  have hK : 0 < K := by
    have : 0 < J := by linarith
    dsimp [K]
    positivity
  refine ⟨2 * p, M + 1 + K ^ 2, by linarith, by positivity, fun z hz => ?_⟩
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hzP : z ≤ z ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz hp
  have hzPP : z ≤ z ^ (2 * p) := hzP.trans
    (Real.rpow_le_rpow_of_exponent_le hz (by linarith))
  refine ⟨mul_le_mul (by nlinarith only [sq_nonneg K]) hzPP (by positivity) (by positivity), ?_⟩
  have hZ : (z + X) ^ C ≤ (1 + X) ^ C * z ^ p := by
    calc
      _ ≤ ((1 + X) * z) ^ C :=
        Real.rpow_le_rpow (by positivity) (by nlinarith only [mul_nonneg hX (sub_nonneg.mpr hz)])
          hC.le
      _ = (1 + X) ^ C * z ^ C := Real.mul_rpow (by positivity) hz₀
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz (le_max_right _ _))
        (by positivity)
  have hcoef : 0 ≤ 2 * C / c := by positivity
  have hsum : J + M * z / c + (2 * C / c) * (z + X) ^ C ≤ K * z ^ p := by
    have hh := mul_le_mul_of_nonneg_left hZ hcoef
    dsimp [K]
    rw [mul_div_right_comm]
    nlinarith only [hh, mul_le_mul_of_nonneg_left hzP (show 0 ≤ M / c by positivity),
      mul_nonneg (show 0 ≤ J by linarith) (sub_nonneg.mpr (hz.trans hzP))]
  have hsq := pow_le_pow_left₀ (show 0 ≤ J + M * z / c + (2 * C / c) * (z + X) ^ C by
    have : 0 ≤ J := by linarith
    positivity) hsum 2
  rw [mul_pow, ← Real.rpow_natCast (z ^ p) 2, ← Real.rpow_mul hz₀, mul_comm p] at hsq
  push_cast at hsq
  rw [show z + 2 * Real.log (3 + J) + 2 * C = z + X by dsimp [X]; ring]
  change 1 + (J + M * z / c + (2 * C / c) * (z + X) ^ C) ^ 2 ≤ (M + 1 + K ^ 2) * z ^ (2 * p)
  nlinarith only [hsq, hz.trans hzPP, mul_nonneg hM.le (Real.rpow_nonneg hz₀ (2 * p))]

/-- The statement assumed as `h_profile_compact_of_useful` in `layerEnds_holdsWOP_of_inputs`. -/
private abbrev ProfileCompactOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
        ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
        P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
              v * scaleR μ s t <
                  |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y -
                    x)| +
                  |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_intervalZ_tail` in `layerEnds_holdsWOP_of_inputs`. -/
private abbrev IntervalZTailInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
        ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
              ℝ)) → ∀ h : ℝ,
              Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
              (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
                    ω e = ω' e) →
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                    intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
              ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
                Cε ω} ≤
                  ENNReal.ofReal (C * Real.exp (-c * s ^ κ))

/-- The proof of `layerEnds_holdsWOP_of_inputs`, stated with names for its long hypotheses. -/
private theorem layerEnds_holdsWOP_of_inputs_core
    (h_profile_compact_of_useful : ProfileCompactOfUsefulInput)
    (h_intervalZ_tail : IntervalZTailInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
          (∃ π : (latticeGraph 1).Walk
              (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i *
                  (q.val.1 ^ 19))))) v,
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
          (∃ π : (latticeGraph 1).Walk v
              (cutSite ((q.val.1 ^ 19)) (i + 1)
                (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)} := by
  classical
  obtain ⟨r, hr, hR⟩ := ends_exists_scaleR_lower μ
  obtain ⟨c, C, θ, hc, hC, hθ, hcompact⟩ :=
    h_profile_compact_of_useful F hU P hP μ hμ (r⁻¹ ^ 2)
  obtain ⟨M, D, d, hM, hD, hd, hcost⟩ :=
    ends_measure_no_connection_le F hU P hP μ hr hR hcompact
  obtain ⟨c₁, u, hc₁, _hu, _hu', htail⟩ := h_intervalZ_tail F hU P hP μ hμ
  obtain ⟨T, hT, htail⟩ := htail (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cz, cz, κ, hCz, hcz, hκ, k₀, hzTail⟩ := htail T le_rfl
  let b := max 2 (max (2 / θ) (2 / κ))
  have hb : 1 < b := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hbθ : 1 < b * θ := (by norm_num : (1 : ℝ) < 2).trans_le
    ((div_le_iff₀ hθ).mp ((le_max_left (2 / θ) (2 / κ)).trans (le_max_right _ _)))
  have hbκ : 1 < b * κ := (by norm_num : (1 : ℝ) < 2).trans_le
    ((div_le_iff₀ hκ).mp ((le_max_right (2 / θ) (2 / κ)).trans (le_max_right _ _)))
  let J := 1 + r⁻¹ ^ 2
  have hJ : 1 ≤ J := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨B, A, hB, hA, hbudget⟩ := ends_bound_budgets hc₁ hT hJ hM
  refine ⟨A, b * B, hA, mul_pos (by linarith) hB, ?_⟩
  let Q := {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4}
  let Site := Q × (ℤ × Vertex 1)
  let len (q : Q) := q.val.1 ^ 20
  let k (s : Site) := s.1.val.1
  let L (s : Site) := k s ^ 19
  let t (s : Site) := s.1.val.2
  let i (s : Site) := s.2.1
  let v (s : Site) := s.2.2
  let h (s : Site) := ends_line (t s) (v s)
  let x (s : Site) := ends_face (L s) (i s) (t s) (v s)
  let y (s : Site) := ends_face (L s) (i s + 1) (t s) (v s)
  let z (s : Site) := Real.log ((k s : ℝ) ^ 20) ^ b
  let Inside (s : Site) : Prop :=
    i s * (L s : ℤ) ≤ (v s).1 ∧ (v s).1 ≤ (i s + 1) * (L s : ℤ)
  let ZE (s : Site) : Set (Config 1) :=
    {ω | intervalZ μ (t s) (h s) (L s) (i s) (i s + 1) c₁ u (1 / 2) T ω ≤ ENNReal.ofReal (z s)}
  let CE (s : Site) (a e : Vertex 1) : Set (Config 1) :=
    {ω | ∃ π : (latticeGraph 1).Walk a e, IsLayeredWalk (L s) (i s) (i s + 1) π ∧
      reducedCost μ (t s) (deriv (slopeCost μ) (t s)) ω π ≤ M * z s * scaleR μ (L s) (t s)}
  let Front (s : Site) : Set (Config 1) := {ω | Inside s → ω ∈ CE s (x s) (v s)}
  let Back (s : Site) : Set (Config 1) := {ω | Inside s → ω ∈ CE s (v s) (y s)}
  have hk (s : Site) : 2 ≤ k s := s.1.property.1
  have hlen (q : Q) : 1 ≤ len q := one_le_pow₀ (by have := q.property.1; omega)
  have hL (s : Site) : 2 ≤ L s := by
    have hh := Nat.pow_le_pow_left (hk s) 19
    exact (by decide : 2 ≤ 2 ^ 19).trans hh
  have hz (s : Site) : 1 ≤ z s := Real.one_le_rpow (ends_one_le_log (hk s)) (by linarith)
  have hZR (s : Site) : z s ^ κ = Real.log ((k s : ℝ) ^ 20) ^ (b * κ) :=
    (Real.rpow_mul (by linarith only [ends_one_le_log (hk s)]) b κ).symm
  have hZE : HoldsWOP P (fun s => k s ^ 20) ZE := by
    refine ends_log_tail_holdsWOP hk k₀ hCz hcz hbκ fun s hs => ?_
    have hK : (1 : ℝ) ≤ k s := by exact_mod_cast (show 1 ≤ k s by have := hk s; omega)
    have hpow : ((k s : ℝ) ^ 19) ≤ ((k s : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
      calc
        _ ≤ (k s : ℝ) ^ 20 := pow_le_pow_right₀ hK (by decide)
        _ ≤ _ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hK)
            (by norm_num : (1 : ℝ) ≤ 101 / 100)
    have hlen' : (((i s + 1 : ℤ) : ℝ) - i s) * (k s : ℝ) ^ 19 ≤
        2 * (4 * ((k s : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
      push_cast
      rw [add_sub_cancel_left, one_mul]
      nlinarith only [hpow, Real.rpow_nonneg (pow_nonneg (zero_le_one.trans hK) 20) (101 / 100 : ℝ)]
    have hh := (hzTail (k s) hs (t s) s.1.property.2 (i s) (i s + 1) (by omega) hlen' (h s)).2.2
      (z s) (zero_le_one.trans (hz s))
    simpa only [ZE, L, compl_ofPred, not_le, ← hZR] using hh
  have hθR (s : Site) : z s ^ θ = Real.log ((k s : ℝ) ^ 20) ^ (b * θ) :=
    (Real.rpow_mul (by linarith only [ends_one_le_log (hk s)]) b θ).symm
  let ρ := min (b * θ) b
  let e := min c d
  have hρ : 1 < ρ := lt_min hbθ hb
  have he : 0 < e := lt_min hc hd
  have hcostWOP (a f : Site → Vertex 1)
      (hgeom : ∀ s, Inside s →
        i s * (L s : ℤ) ≤ (a s).1 ∧ (a s).1 ≤ (f s).1 ∧ (f s).1 ≤ (i s + 1) * (L s : ℤ) ∧
        ((a s).1 = (f s).1 → a s = f s) ∧
        |lineOffset (t s) (h s) (a s)| ≤ 1 / 2 ∧ |lineOffset (t s) (h s) (f s)| ≤ 1 / 2) :
      HoldsWOP P (fun s => k s ^ 20) (fun s => {ω | Inside s → ω ∈ CE s (a s) (f s)}) := by
    refine ends_log_tail_holdsWOP hk 0 (add_pos hC hD) he hρ fun s _ => ?_
    by_cases hI : Inside s
    · obtain ⟨ha, haf, hf, heq, ho, ho'⟩ := hgeom s hI
      have hh := hcost (L s) (hL s) (i s) (t s) (h s) s.1.property.2 (a s)
          (f s) ha haf hf heq ho ho' (z
        s) (hz s)
      simp only [hI, true_implies]
      refine hh.trans ?_
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      have hl := ends_one_le_log (hk s)
      have h₁ := Real.rpow_le_rpow_of_exponent_le hl (min_le_left (b * θ) b)
      have h₂ := Real.rpow_le_rpow_of_exponent_le hl (min_le_right (b * θ) b)
      rw [hθR s]
      apply add_le_add <;> apply ENNReal.ofReal_le_ofReal <;>
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      · rw [neg_mul]
        exact neg_le_neg (mul_le_mul (min_le_left c d) h₁ (by positivity) hc.le)
      · rw [neg_mul]
        exact neg_le_neg (mul_le_mul (min_le_right c d) h₂ (by positivity) hd.le)
    · simp [hI]
  have hFront : HoldsWOP P (fun s => k s ^ 20) Front := by
    refine hcostWOP x v fun s hs => ?_
    have hcol := ends_face_col (L s) (i s) (t s) (v s)
    exact ⟨hcol.ge, hs.1.trans_eq' hcol, hs.2,
      fun heq => ends_face_eq (L s) (i s) (t s) (v s) (heq.symm.trans hcol),
      ends_face_offset .., ends_vertex_offset ..⟩
  have hBack : HoldsWOP P (fun s => k s ^ 20) Back := by
    refine hcostWOP v y fun s hs => ?_
    have hcol := ends_face_col (L s) (i s + 1) (t s) (v s)
    exact ⟨hs.1, hs.2.trans_eq hcol.symm, hcol.le,
      fun heq => (ends_face_eq (L s) (i s + 1) (t s) (v s) (heq.trans hcol)).symm,
      ends_vertex_offset .., ends_face_offset ..⟩
  refine (ends_holdsWOP_window hlen (hZE.inter (hFront.inter hBack))).mono ?_
  intro q ω hω i' v' h₁ h₂ h₃ h₄
  let s : Site := (q, i', v')
  have hsI : Inside s := ⟨h₃, h₄⟩
  have hmem : (i', v') ∈ endsWindow (len q) := ends_mem_window (hlen q)
    (le_trans (by decide : 1 ≤ 2) (hL s)) (by exact_mod_cast h₁) (by exact_mod_cast h₂) h₃ h₄
  have hω' : ω ∈ ZE s ∩ (Front s ∩ Back s) := by
    simpa only [Set.mem_iInter, Set.mem_inter_iff] using
      ((Set.mem_iInter.mp hω (i', v')) |> fun h => Set.mem_iInter.mp h hmem)
  have htest := intervalTests_of_intervalZ_le μ (t s) (h s) (L s)
    (le_trans (by decide : 1 ≤ 2) (hL s)) (i s) (i s + 1) (by omega)
    c₁ u (1 / 2) T hT.le ω (z s) hω'.1
  obtain ⟨π, hπ, hπc⟩ := hω'.2.1 hsI
  obtain ⟨τ, hτ, hτc⟩ := hω'.2.2 hsI
  have hLpos : (0 : ℝ) < L s := by exact_mod_cast (show 0 < L s by have := hL s; omega)
  have hW : 1 ≤ J * scaleW μ (L s) (t s) := by
    have hrR := hR _ (t s) hLpos
    have hh : 1 ≤ r⁻¹ * scaleR μ (L s) (t s) := by
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hr, one_mul]
      exact hrR
    have hsq := pow_le_pow_left₀ zero_le_one hh 2
    rw [one_pow, mul_pow] at hsq
    change _ ≤ (1 + r⁻¹ ^ 2) * scaleR μ (L s) (t s) ^ 2
    nlinarith only [hsq, sq_nonneg (scaleR μ (L s) (t s))]
  obtain ⟨hcostBudget, hwidthBudget⟩ := hbudget (z s) (hz s)
  have hpow : z s ^ B = Real.log ((k s : ℝ) ^ 20) ^ (b * B) :=
    (Real.rpow_mul (by linarith only [ends_one_le_log (hk s)]) b B).symm
  rw [hpow] at hcostBudget hwidthBudget
  have hwidth (a f : Vertex 1) (p : (latticeGraph 1).Walk a f)
      (hp : IsLayeredWalk (L s) (i s) (i s + 1) p)
      (hc' : reducedCost μ (t s) (deriv (slopeCost μ) (t s)) ω p ≤ M * z s * scaleR μ (L s) (t s))
      (ha : |lineOffset (t s) (h s) a| ≤ 1 / 2) (hf : |lineOffset (t s) (h s) f| ≤ 1 / 2) :
      ∀ w ∈ p.support, |lineOffset (t s) (h s) w| ≤
        A * Real.log ((k s : ℝ) ^ 20) ^ (b * B) * scaleW μ (L s) (t s) := by
    intro w hw
    refine (ends_offset_le_of_intervalTests μ (t s) (h s) (by have := hL s; omega) (i s)
      hc₁ hT hJ (by linarith only [hz s]) (by have := hz s; positivity) ω htest p hp
      (ha.trans (by linarith only [hW])) (hf.trans (by linarith only [hW])) hc' w hw).trans ?_
    exact mul_le_mul_of_nonneg_right hwidthBudget (by unfold scaleW; positivity)
  have hπc' := hπc.trans (mul_le_mul_of_nonneg_right hcostBudget
    (hr.le.trans (hR _ (t s) hLpos)))
  have hτc' := hτc.trans (mul_le_mul_of_nonneg_right hcostBudget
    (hr.le.trans (hR _ (t s) hLpos)))
  have hxw := hwidth _ _ π hπ hπc (ends_face_offset ..) (ends_vertex_offset ..)
  have hyw := hwidth _ _ τ hτ hτc (ends_vertex_offset ..) (ends_face_offset ..)
  have hxeq : x s = cutSite (q.val.1 ^ 19) i'
      (round ((v'.2 0 : ℝ) - q.val.2 * (v'.1 - i' * (q.val.1 ^ 19)))) := by
    dsimp [x, ends_face, L, k, i, t, v, s]
    push_cast
    rfl
  have hyeq : y s = cutSite (q.val.1 ^ 19) (i' + 1)
      (round ((v'.2 0 : ℝ) + q.val.2 * ((i' + 1) * (q.val.1 ^ 19) - v'.1))) := by
    dsimp [y, ends_face, L, k, i, t, v, s]
    congr 2
    push_cast
    ring
  rw [← hxeq, ← hyeq]
  refine ⟨⟨π, hπ, ?_, ?_⟩, ⟨τ, hτ, ?_, ?_⟩⟩
  · simpa only [s, t, k, L, Nat.cast_pow] using hπc'
  · simpa only [s, t, h, v, k, L, ends_line, Nat.cast_pow] using hxw
  · simpa only [s, t, k, L, Nat.cast_pow] using hτc'
  · simpa only [s, t, h, v, k, L, ends_line, Nat.cast_pow] using hyw

/-- **l:ends** (pl:3740–3744), conditional on g:compact and l:one. -/
theorem layerEnds_holdsWOP_of_inputs
    (h_profile_compact_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
        ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
        P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
              v * scaleR μ s t <
                  |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y -
                    x)| +
                  |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_intervalZ_tail : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
        ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
              ℝ)) → ∀ h : ℝ,
              Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
              (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
                    ω e = ω' e) →
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                    intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
              ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
                Cε ω} ≤
                  ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
          (∃ π : (latticeGraph 1).Walk
              (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i *
                  (q.val.1 ^ 19))))) v,
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
          (∃ π : (latticeGraph 1).Walk v
              (cutSite ((q.val.1 ^ 19)) (i + 1)
                (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)} :=
  layerEnds_holdsWOP_of_inputs_core h_profile_compact_of_useful h_intervalZ_tail F hU P hP μ hμ

end FPPCurvature
