/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZFPrefixStarts

/-! Build CP5's primitive geometric/work inputs for the very same branch
family used by the movie. The register must have the prescribed mark law;
no bound on reach, genuine traffic or conditional emissions is supplied. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open A62U12.Mark A62U12.Work A62U12.Palm A62U12.Physical A62U12.Accuracy
variable {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
/-- Stationary finite register kernel whose mark projection has the prescribed marginal. -/
structure Register (W M : Type*) [Fintype W] [DecidableEq M] (p : M → ℝ) where
  /-- Mark emitted by each register state. -/
  m : W→M
  /-- Stationary probability weights of the register states. -/
  ν : W→ℝ
  /-- One-step transition kernel of the register. -/
  R : W→W→ℝ
  ν0 : ∀ x,0≤ν x
  ν1 : ∑ x,ν x=1
  r0 : ∀ x y,0≤R x y
  r1 : ∀ x,∑ y,R x y=1
  inv : ∀ y,∑ x,ν x*R x y=ν y
  fiber : ∀ j,(∑ x,if m x=j then ν x else 0)=p j
variable (B J : ℕ) {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (low : ∀ m, a ≤ target g m) (R : Register W M (target g))
/-- Combine the finite branch clocks with the stationary register to form the physical machine. -/
def machine : Machine W M (Fin (J+1)) (Nets (widthN B) M J) where
  D := physicalBranch B J D g ha G
  mark := R.m
  p := target g
  ppos m := ha.trans_le (low m)
  weights := mark_weights B J D g ha G
  reg := R.R
  reg0 := R.r0
  row1 := R.r1
  ν := R.ν
  nu0 := R.ν0
  nu1 := R.ν1
  inv := R.inv
  markLaw := R.fiber
/-- Read the gate’s continuation probability from the corresponding coordinate, or zero past the
valid levels. -/
def cont (x : states B J) (i : ℕ) := if e : i<J+1 then pass B J D i false (x ⟨i,e⟩) else 0
/-- Embed a ring site as its centered signed integer coordinate. -/
def signAt (i : ℕ) : Cycle B i ↪ ℤ where
  toFun x := (x.val:ℤ)-(B*4^i:ℕ)
  inj' := by intro x y e;apply Fin.ext;change x.val=y.val;change (x.val:ℤ)-_=(y.val:ℤ)-_ at e;omega
/-- Ring sites whose scaled readings are within tolerance of the selected ordered threshold. -/
def region (i : ℕ) (z : Fin D.card) : Finset (Cycle B i) :=
  Finset.univ.filter fun x => |value B i x-(D.orderEmbOfFin rfl z)|≤width J i
theorem region_gate (i : ℕ) (x : Cycle B i) :
    x∈Finset.univ.biUnion (region B J D i) ↔ gate D (width J i) (value B i x) := by
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,region,Finset.mem_filter,gate]
  constructor
  · rintro ⟨z,h⟩;exact ⟨_,D.orderEmbOfFin_mem rfl z,h⟩
  · rintro ⟨z,hz,h⟩;obtain ⟨j,ej⟩ := (show z∈Set.range (D.orderEmbOfFin rfl) from
      D.range_orderEmbOfFin rfl ▸ hz)
    exact ⟨j,ej ▸ h⟩
theorem region_band (i : ℕ) (z : Fin D.card) (x : Cycle B i) (hx : x ∈ region B J D i z) :
    scale i*(D.orderEmbOfFin rfl z)-scale i*width J i≤(signAt B i x:ℝ) ∧
    (signAt B i x:ℝ)≤scale i*(D.orderEmbOfFin rfl z)+scale i*width J i := by
  have e := abs_le.mp (Finset.mem_filter.mp hx).2
  have v : value B i x*scale i=(signAt B i x:ℝ) := by
    simp [value,signAt,scale,ZMod.val]
  rw [←v]
  constructor <;> nlinarith only [
    mul_le_mul_of_nonneg_right e.1 (by simp [scale] : 0 ≤ scale i),
    mul_le_mul_of_nonneg_right e.2 (by simp [scale] : 0 ≤ scale i)]
theorem factored_score (x : states B J) (l : Fin (J + 1)) (m : M) :
    let z := value B l (x l)
    let localRow := recolor (fun j => mix (d (4*J)) (g z j) (target g j)) (fixed B J D g)
    correctedScore B J D g m l (restrictV (widthN B)
      (Nat.le_of_lt_succ l.isLt) x)=stop J (cont B J D x) l*localRow m := by
  dsimp only
  have eq j : score B J D l (decide (l.val=J)) (target g j) (fun r => g r j)
      (restrictV (widthN B) (Nat.le_of_lt_succ l.isLt) x) =
      stop J (cont B J D x) l*mix (d (4*J)) (g (value B l (x l)) j) (target g j) := by
    unfold score;rw [Fin.prod_univ_castSucc];unfold stop survival
    rw [←Fin.prod_univ_eq_prod_range _ l.val]
    have fac : (∏ i : Fin l.val,rawFactor B J D l (decide
      (l.val=J)) (target g j) (fun r => g r j) i.castSucc
      (restrictV (widthN B) (Nat.le_of_lt_succ l.isLt) x i.castSucc)) =
      ∏ i : Fin l.val,cont B J D x i := Finset.prod_congr rfl fun i _ => by
        simp [rawFactor,i.isLt.ne,cont,show (i:ℕ)<J+1 by omega,restrictV,pick]
    have hstop : cont B J D x l.val = pass B J D l.val false (x l) := dite_eq_left l.isLt
    have hlast : restrictV (widthN B) (Nat.le_of_lt_succ l.isLt) x (Fin.last l.val) = x l := rfl
    rw [fac, rawFactor, ite_eq_left (Fin.val_last l.val), reward, hlast]
    by_cases e : l.val = J
    · simp [e, pass, passProb]
    · rw [ite_eq_right e, hstop]
      simp only [e, decide_false, Fin.val_last, mul_assoc]
  simp only [correctedScore,recolor,mean,eq,mul_assoc,Finset.mul_sum]
/-- Construct the projected clock data needed for the machine’s adaptive-work estimate. -/
def workInputs (hB : 0 < B) (hg : ∀ t, Prob (g t)) (mg : ∀ m, Measurable (fun t => g t m)) :
    Inputs (widthN B) (machine B J D g ha G low R) D.card where
  a := alpha B J J
  mass := (alpha_law B J J).2
  nonneg := (alpha_law B J J).1
  starts m l v := prefix_start B J (Nat.le_of_lt_succ l.isLt) v
  clocks _ _ := rfl
  room i _ := by dsimp [widthN];positivity
  large i _ := by
    have e0 : 4^i≤B*4^i := by simpa using Nat.mul_le_mul_right (4^i) (show 1≤B by omega)
    have e : 4^i≤2*(B*4^i)+1 := by omega
    simpa [widthN,scale] using (show ((4^i:ℕ):ℝ)≤((2*(B*4^i)+1:ℕ):ℝ) by exact_mod_cast e)
  signed := signAt B
  center i z := scale i*(D.orderEmbOfFin rfl z)
  cells := region B J D
  width := width J
  width0 i _ := mul_nonneg (d_pos _).le (Real.sqrt_nonneg _)
  widthMax i _ := by simp [width, d]
  band i _ := region_band B J D i
  c := cont B J D
  valid x i := by
    unfold cont
    split <;> first | exact ⟨(pass_strict ..).1.le,(pass_strict ..).2.le⟩ | norm_num
  rule i hi x := by
    simp [cont,show i<J+1 by omega,pass,passProb,mix,bit,(region_gate B J D i _).symm];ring
  markFactor x l := by
    let z := value B l (x l)
    let row := fun j => mix (d (4*J)) (g z j) (target g j)
    have prob : Prob row := by
      constructor
      · intro j;apply (mix_unit ⟨(d_pos _).le,
          d_one _⟩ (prob_unit (hg _) _) (prob_unit (marginal_prob hg mg) _)).1
      · have hp : (∑ j,target g j)=1 := (marginal_prob hg mg).2
        simp [row,mix,Finset.sum_add_distrib,←Finset.mul_sum,(hg _).2,hp]
    exact ⟨recolor row (fixed B J D g),(recolor_prob prob G.stochastic).2,factored_score B J D g x
      l⟩
theorem joint_payment (hB : 0 < B) (hg : ∀ t, Prob (g t)) (mg : ∀ m, Measurable (fun t => g t m)) :
    let A := machine B J D g ha G low R
    traffic A≤(3+36*(6*(D.card:ℝ)+1))*(2:ℝ)^J ∧
    ∀ k C,CounterInputs A J k C →
      entropy A≤(Real.log 2*(3+36*(6*(D.card:ℝ)+1))+3*((25+3*(k:ℝ))*Real.log 2))*(2:ℝ)^J := by
  let I := workInputs B J D g ha G low R hB hg mg
  exact ⟨actual_traffic (assemble I),fun _ _ S => (concrete_payment I S).2⟩
end A62U12.Flow
