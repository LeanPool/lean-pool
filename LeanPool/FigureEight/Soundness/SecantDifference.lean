/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Acceleration
public import LeanPool.FigureEight.Soundness.SecantBlock

/-!
# SecantDifference

(section `SecS2` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8

namespace Fig8C

section
variable {w : Fin 4 → ℝ}

/-- The three positions lie in the position boxes of the state box. -/
def Qmem (q : Fin 3 → ℂ) (B : St) : Prop :=
  P2.mem (q 0) B.q0 ∧ P2.mem (q 1) B.q1 ∧ P2.mem (q 2) B.q2

lemma Qmem_of {x : PS} {B : St} (h : St.mem x B) : Qmem x.1 B := ⟨h.1, h.2.1, h.2.2.1⟩

lemma okSt_pairs {B : St} (h : okSt B = true) :
    pairOK (B.q1.sub B.q0) = true ∧ pairOK (B.q2.sub B.q0) = true ∧ pairOK (B.q2.sub B.q1) = true :=
        by
  unfold okSt at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem AT_mem {q q' : Fin 3 → ℂ} {B : St} {T : SM} (hq : Qmem q B) (hq' : Qmem q' B)
    (hok : okSt B = true) (h0 : PR.mem (q 0 - q' 0) T.q0 w) (h1 : PR.mem (q 1 - q' 1) T.q1 w)
    (h2 : PR.mem (q 2 - q' 2) T.q2 w) :
    PR.mem (accel q 0 - accel q' 0) (AT0 B T) w ∧ PR.mem (accel q 1 - accel q' 1) (AT1 B T) w ∧
      PR.mem (accel q 2 - accel q' 2) (AT2 B T) w := by
  obtain ⟨k1, k2, k3⟩ := okSt_pairs hok
  obtain ⟨m0, m1, m2⟩ := hq
  obtain ⟨n0, n1, n2⟩ := hq'
  have e10 : (q 1 - q 0) - (q' 1 - q' 0) = (q 1 - q' 1) - (q 0 - q' 0) := by ring
  have e20 : (q 2 - q 0) - (q' 2 - q' 0) = (q 2 - q' 2) - (q 0 - q' 0) := by ring
  have e21 : (q 2 - q 1) - (q' 2 - q' 1) = (q 2 - q' 2) - (q 1 - q' 1) := by ring
  have P01 := pair_sec (P2.sub_mem m1 m0) (P2.sub_mem n1 n0) k1
    (by rw [e10]; exact PR.sub_mem h1 h0)
  have P02 := pair_sec (P2.sub_mem m2 m0) (P2.sub_mem n2 n0) k2
    (by rw [e20]; exact PR.sub_mem h2 h0)
  have P12 := pair_sec (P2.sub_mem m2 m1) (P2.sub_mem n2 n1) k3
    (by rw [e21]; exact PR.sub_mem h2 h1)
  refine ⟨?_, ?_, ?_⟩
  · rw [accel_0, accel_0]
    have := PR.add_mem P01 P02
    convert this using 1
    · ring
    · rfl
  · rw [accel_1, accel_1]
    have := PR.sub_mem P12 P01
    convert this using 1
    · ring
    · rfl
  · rw [accel_2, accel_2]
    have := PR.neg_mem (PR.add_mem P02 P12)
    convert this using 1
    · ring
    · rfl

/-- the difference of two states lies in the secant matrix applied to `w` -/
def SMm (x y : PS) (N : SM) (w : Fin 4 → ℝ) : Prop :=
  PR.mem (x.1 0 - y.1 0) N.q0 w ∧ PR.mem (x.1 1 - y.1 1) N.q1 w ∧ PR.mem (x.1 2 - y.1 2) N.q2 w ∧
  PR.mem (x.2 0 - y.2 0) N.v0 w ∧ PR.mem (x.2 1 - y.2 1) N.v1 w ∧ PR.mem (x.2 2 - y.2 2) N.v2 w

/-- Strict version of `PR.mem`. -/
def PR.smem (z : ℂ) (P : PR) (w : Fin 4 → ℝ) : Prop := Row.smem z.re P.x w ∧ Row.smem z.im P.y w

/-- The difference of two states lies in the image of `w` under the secant matrix. -/
def SMs (x y : PS) (N : SM) (w : Fin 4 → ℝ) : Prop :=
  PR.smem (x.1 0 - y.1 0) N.q0 w ∧ PR.smem (x.1 1 - y.1 1) N.q1 w ∧ PR.smem (x.1 2 - y.1 2) N.q2 w ∧
  PR.smem (x.2 0 - y.2 0) N.v0 w ∧ PR.smem (x.2 1 - y.2 1) N.v1 w ∧ PR.smem (x.2 2 - y.2 2) N.v2 w

lemma PR.smem_of_inside {z : ℂ} {a b : PR} (h : a.inside b = true) (hz : PR.mem z a w) (hw : w ≠ 0)
    :
    PR.smem z b w := by
  unfold PR.inside at h; simp only [Bool.and_eq_true] at h
  exact ⟨Row.smem_of_inside h.1 hz.1 hw, Row.smem_of_inside h.2 hz.2 hw⟩

lemma PR.mem_of_smem {z : ℂ} {a : PR} (h : PR.smem z a w) (hne : a.ne = true) : PR.mem z a w := by
  unfold PR.ne at hne; simp only [Bool.and_eq_true] at hne
  exact ⟨Row.mem_of_smem h.1 hne.1, Row.mem_of_smem h.2 hne.2⟩

lemma SMs_of_inside {x y : PS} {a b : SM} (h : a.inside b = true) (hx : SMm x y a w) (hw : w ≠ 0) :
    SMs x y b w := by
  unfold SM.inside at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hx
  exact ⟨PR.smem_of_inside h0 m0 hw, PR.smem_of_inside h1 m1 hw, PR.smem_of_inside h2 m2 hw,
    PR.smem_of_inside h3 m3 hw, PR.smem_of_inside h4 m4 hw, PR.smem_of_inside h5 m5 hw⟩

lemma SMm_of_SMs {x y : PS} {a : SM} (h : SMs x y a w) (hne : a.ne = true) : SMm x y a w := by
  unfold SM.ne at hne; simp only [Bool.and_eq_true] at hne
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hne
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := h
  exact ⟨PR.mem_of_smem m0 h0, PR.mem_of_smem m1 h1, PR.mem_of_smem m2 h2,
    PR.mem_of_smem m3 h3, PR.mem_of_smem m4 h4, PR.mem_of_smem m5 h5⟩

lemma isOpen_Rsmem (f : PS → ℝ) (hf : Continuous f) (R : Row) :
    IsOpen {x : PS | Row.smem (f x) R w} :=
  (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)

lemma isOpen_PRsmem (g : PS → ℂ) (hg : Continuous g) (p : PR) :
    IsOpen {x : PS | PR.smem (g x) p w} :=
  (isOpen_Rsmem _ (Complex.continuous_re.comp hg) p.x).inter
    (isOpen_Rsmem _ (Complex.continuous_im.comp hg) p.y)

lemma isOpen_SMs (y : PS) (N : SM) : IsOpen {x : PS | SMs x y N w} := by
  have c1 : ∀ i : Fin 3, Continuous fun x : PS => x.1 i - y.1 i := fun i =>
    ((continuous_apply i).comp continuous_fst).sub continuous_const
  have c2 : ∀ i : Fin 3, Continuous fun x : PS => x.2 i - y.2 i := fun i =>
    ((continuous_apply i).comp continuous_snd).sub continuous_const
  exact (isOpen_PRsmem _ (c1 0) _).inter ((isOpen_PRsmem _ (c1 1) _).inter
    ((isOpen_PRsmem _ (c1 2) _).inter ((isOpen_PRsmem _ (c2 0) _).inter
    ((isOpen_PRsmem _ (c2 1) _).inter (isOpen_PRsmem _ (c2 2) _)))))

lemma findT_spec {n : Nat} {h0 : IV} {B : St} {N T0 T : SM} (h : findT n h0 B N T0 = some T) :
    T.ne = true ∧ N.inside T = true ∧ (secPic h0 B N T).inside T = true := by
  induction n generalizing T0 with
  | zero => simp [findT] at h
  | succ k ih =>
    unfold findT at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · exact ih h

end

end Fig8C
