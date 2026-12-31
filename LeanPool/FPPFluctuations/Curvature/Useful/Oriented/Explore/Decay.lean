/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Explore.Phi
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Arms

/-!
# Exponential decay of oriented arms

Exploration gives contraction every `1 + sup_{z ∈ S} (level z).toNat` levels.
Translation invariance supplies the same comparison probability at each exit
vertex. The strict one-step bound handles the short initial segment.

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Decay.lean
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- The level immediately above the maximum nonnegative level in `S`. -/
@[expose] def orientedExploreLength (S : Finset (Vertex 1)) : ℕ :=
  1 + S.sup (fun z => (level z).toNat)

private theorem level_lt_orientedExploreLength {S : Finset (Vertex 1)} {z : Vertex 1}
    (hz : z ∈ S) : level z < (orientedExploreLength S : ℤ) := by
  have hsup : (level z).toNat ≤ S.sup (fun x => (level x).toNat) :=
    Finset.le_sup (f := fun x => (level x).toNat) hz
  change level z < ((1 + S.sup (fun x => (level x).toNat) : ℕ) : ℤ)
  omega

/-- One step of the exploration contracts the origin arm probability by `φₚ(S)`. -/
theorem percolation_orientedArm_add_le {p : unitInterval} {S : Finset (Vertex 1)}
    (h0 : (0 : Vertex 1) ∈ S) (n : ℕ) :
    percolation (latticeGraph 1) p (orientedArm 0 (n + orientedExploreLength S)) ≤
      ENNReal.ofReal (orientedPhi p 0 S) * percolation (latticeGraph 1) p (orientedArm 0 n) := by
  set L := orientedExploreLength S
  let W : Set (Vertex 1) := {w | level w = (n + L : ℕ)}
  have hW : ∀ w ∈ W, w ∉ S := by
    intro w hw hwS
    have hlt := level_lt_orientedExploreLength hwS
    change level w = ((n + L : ℕ) : ℤ) at hw
    omega
  have ha : ∀ x ∈ S, ∀ y ∈ orientedSucc x, y ∉ S →
      percolation (latticeGraph 1) p {ω | ∃ w ∈ W, OrientedConnected ω Set.univ y w} ≤
        percolation (latticeGraph 1) p (orientedArm 0 n) := by
    intro x hx y hy _
    have hlt := level_lt_orientedExploreLength hx
    have hs := level_of_isOrientedStep (mem_orientedSucc.1 hy)
    rw [← percolation_orientedArm_eq p y n]
    apply measure_mono
    rintro ω ⟨w, hw, q, hq, ho⟩
    change level w = ((n + L : ℕ) : ℤ) at hw
    have hlen := hq.level_eq
    obtain ⟨z, r, hr, hro, hrl⟩ := oriented_prefix hq ho (n := n) (by omega)
    exact ⟨z, hr.level_eq.trans (congrArg (fun m : ℕ => level y + (m : ℤ)) hrl), r, hr, hro⟩
  have h := measure_exists_orientedConnected_le_orientedPhi h0 hW p ha
  have hzero : level (0 : Vertex 1) = 0 := rfl
  simpa only [W, orientedArm, hzero, zero_add, Set.mem_ofPred_eq] using h

theorem percolation_orientedArm_mul_add_le {p : unitInterval} {S : Finset (Vertex 1)}
    (h0 : (0 : Vertex 1) ∈ S) (j m : ℕ) :
    percolation (latticeGraph 1) p (orientedArm 0 (j * orientedExploreLength S + m)) ≤
      ENNReal.ofReal (orientedPhi p 0 S) ^ j * percolation (latticeGraph 1) p (orientedArm 0 m) :=
        by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (j + 1) * orientedExploreLength S + m =
        (j * orientedExploreLength S + m) + orientedExploreLength S := by ring
    rw [h]
    calc
      _ ≤ ENNReal.ofReal (orientedPhi p 0 S) *
          percolation (latticeGraph 1) p (orientedArm 0 (j * orientedExploreLength S + m)) :=
        percolation_orientedArm_add_le h0 _
      _ ≤ ENNReal.ofReal (orientedPhi p 0 S) *
          (ENNReal.ofReal (orientedPhi p 0 S) ^ j *
            percolation (latticeGraph 1) p (orientedArm 0 m)) :=
        mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ', mul_assoc]

/-- The one-step arm is the complement of the event that both forward edges are closed. -/
theorem percolation_orientedArm_one_eq (p : unitInterval) (v : Vertex 1) :
    percolation (latticeGraph 1) p (orientedArm v 1) = 1 - ENNReal.ofReal ((1 - p) ^ 2) := by
  let x : Vertex 1 := (v.1 + 1, v.2)
  let y : Vertex 1 := (v.1, v.2 + 1)
  have hx : IsOrientedStep v x := Or.inl rfl
  have hy : IsOrientedStep v y := Or.inr rfl
  let e : Edge 1 := ⟨s(v, x), isOrientedStep_adj hx⟩
  let f : Edge 1 := ⟨s(v, y), isOrientedStep_adj hy⟩
  have hef : e ≠ f := by
    intro h
    have hxy : x = y := Sym2.congr_right.1 (congrArg Subtype.val h)
    have hcoord : v.1 + 1 = v.1 := congrArg Prod.fst hxy
    omega
  let B : Set (Edge 1 → Bool) := Set.pi (↑({e, f} : Finset (Edge 1))) fun _ => {false}
  have hBm : MeasurableSet B :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton false
  have hB : percolation (latticeGraph 1) p B = ENNReal.ofReal ((1 - p) ^ 2) := by
    rw [percolation, bernoulliProduct, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    simp only [bernoulliMeasure_false, Finset.prod_const, Finset.card_insert_of_notMem
      (show e ∉ ({f} : Finset (Edge 1)) by simpa only [Finset.mem_singleton] using hef),
      Finset.card_singleton]
    rw [ENNReal.ofReal_pow (sub_nonneg.2 p.property.2)]
  have heq : orientedArm v 1 = Bᶜ := by
    ext ω
    constructor
    · rintro ⟨w, hw, q, hq, ho⟩ hclosed
      cases q with
      | nil => omega
      | cons h r =>
        have hs := (oriented_walk_cons_iff.1 hq).1
        have hopen := (isOpenIn_cons.1 ho).1.2
        obtain hstep | hstep := hs
        · subst hstep
          have hc : ω e = false := hclosed e (by simp)
          exact Bool.false_ne_true (hc.symm.trans hopen)
        · subst hstep
          have hc : ω f = false := hclosed f (by simp)
          exact Bool.false_ne_true (hc.symm.trans hopen)
    · intro h
      by_cases he : ω e = true
      · exact ⟨x, level_of_isOrientedStep hx, OrientedConnected.of_step hx (Set.mem_univ _) he⟩
      · have hf : ω f = true := by
          by_contra hf
          apply h
          intro g hg
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · cases hω : ω e <;> simp_all
          · cases hω : ω f <;> simp_all
        exact ⟨y, level_of_isOrientedStep hy, OrientedConnected.of_step hy (Set.mem_univ _) hf⟩
  rw [heq, prob_compl_eq_one_sub hBm, hB]

private theorem percolation_orientedArm_one_lt_one {p : unitInterval} (hp1 : (p : ℝ) < 1) :
    percolation (latticeGraph 1) p (orientedArm 0 1) < 1 := by
  rw [percolation_orientedArm_one_eq]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.ofReal_pos.2 (pow_pos (sub_pos.2 hp1) _)).ne'

private theorem exists_percolation_orientedArm_pos_le_exp {p : unitInterval}
    (hp1 : (p : ℝ) < 1) {S : Finset (Vertex 1)} (h0 : (0 : Vertex 1) ∈ S)
    (hS : orientedPhi p 0 S < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 1 ≤ n →
      percolation (latticeGraph 1) p (orientedArm 0 n) ≤ ENNReal.ofReal (Real.exp (-(κ * n))) := by
  set L := orientedExploreLength S
  set c := orientedPhi p 0 S
  have hc : c < 1 := hS
  have hL : 1 ≤ L := by simp [L, orientedExploreLength]
  have h1 := percolation_orientedArm_one_lt_one hp1
  set a₁ := percolation (latticeGraph 1) p (orientedArm 0 1)
  set q : ℝ := max a₁.toReal (max c 0)
  have hq0 : 0 ≤ q := (le_max_right _ _).trans' (le_max_right _ _)
  have hq1 : q < 1 := by
    refine max_lt ?_ (max_lt hc one_pos)
    have := (ENNReal.toReal_lt_toReal (ne_top_of_lt h1) ENNReal.one_ne_top).2 h1
    simpa using this
  have hcq : ENNReal.ofReal c ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_le_ofReal ((le_max_left c 0).trans (le_max_right _ _))
  have haq : a₁ ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt h1)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  -- Each block of length `L` contributes a contraction, with a final one-step arm.
  have key : ∀ j, percolation (latticeGraph 1) p (orientedArm 0 (j * L + 1)) ≤
      ENNReal.ofReal (q ^ (j + 1)) := by
    intro j
    calc _ ≤ ENNReal.ofReal c ^ j * a₁ :=
          percolation_orientedArm_mul_add_le h0 j 1
      _ ≤ ENNReal.ofReal q ^ j * ENNReal.ofReal q := by gcongr
      _ = ENNReal.ofReal (q ^ (j + 1)) := by rw [← pow_succ, ENNReal.ofReal_pow hq0]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have bound : ∀ n : ℕ, 1 ≤ n → percolation (latticeGraph 1) p (orientedArm 0 n) ≤
      ENNReal.ofReal (q ^ ((n - 1) / L + 1)) := by
    intro n hn
    refine (measure_mono (antitone_orientedArm 0 ?_)).trans (key _)
    have := Nat.div_mul_le_self (n - 1) L
    omega
  have hnle : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (((n - 1) / L + 1 : ℕ) : ℝ) * L := by
    intro n hn
    have h1 := Nat.div_add_mod (n - 1) L
    have h2 := Nat.mod_lt (n - 1) (show 0 < L by omega)
    have e : ((n - 1) / L + 1) * L = L * ((n - 1) / L) + L := by ring
    have : n ≤ ((n - 1) / L + 1) * L := by omega
    exact_mod_cast this
  rcases hq0.eq_or_lt with hqzero | hpos
  · refine ⟨1, one_pos, fun n hn => (bound n hn).trans ?_⟩
    rw [← hqzero, zero_pow (Nat.succ_ne_zero _)]
    simp
  · refine ⟨-Real.log q / L, div_pos (neg_pos.2 (Real.log_neg hpos hq1)) hLpos, fun n hn => ?_⟩
    refine (bound n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    set j := (n - 1) / L
    have hlog : Real.log q < 0 := Real.log_neg hpos hq1
    have e1 : q ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log q) := by
      rw [Real.exp_natCast_mul, Real.exp_log hpos]
    rw [e1]
    refine Real.exp_le_exp.2 ?_
    have := hnle n hn
    have h3 : Real.log q * (((j + 1 : ℕ) : ℝ) * L) ≤ Real.log q * n :=
      mul_le_mul_of_nonpos_left this hlog.le
    have h4 : -(-Real.log q / L * n) = Real.log q * n / L := by field_simp
    rw [h4, le_div_iff₀ hLpos]
    linarith

/-- A strictly subcritical oriented boundary sum implies exponential decay at every length. -/
theorem exists_percolation_orientedArm_le_exp_of_orientedPhi_lt_one {p : unitInterval}
    (hp1 : (p : ℝ) < 1) {S : Finset (Vertex 1)} (h0 : (0 : Vertex 1) ∈ S)
    (hS : orientedPhi p 0 S < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ,
      percolation (latticeGraph 1) p (orientedArm 0 n) ≤ ENNReal.ofReal (Real.exp (-(κ * n))) := by
  obtain ⟨κ, hκ, h⟩ := exists_percolation_orientedArm_pos_le_exp hp1 h0 hS
  refine ⟨κ, hκ, fun n => ?_⟩
  cases n with
  | zero => simpa using (prob_le_one (μ := percolation (latticeGraph 1) p) (s := orientedArm 0 0))
  | succ n => exact h (n + 1) (Nat.succ_pos n)

end FPPCurvature.Oriented

end
