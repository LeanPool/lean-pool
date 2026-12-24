/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZBStoppedScores
public import LeanPool.BinaryMovieApproximation.A62U12.ZZWCP7MovieTolerance

/-! Construct the positive harmonic potentials, product entrances and
physical CP7 branches from the original threshold design. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open NormedSpace Matrix A62U12.Palm A62U12.Mark A62U12.Physical A62U12.Accuracy A62U12.Work
open scoped NNReal Matrix.Norms.Operator
variable {X : Type*} [Fintype X] [DecidableEq X]
omit [DecidableEq X] in
theorem harmonic_pos (C : Clock X) (b h : X → ℝ) (hb : ∀ x,
    0 < b x) (eq : C.res h = b) (x : X) : 0<h x := by
  classical
  let P : Clock X := {C with a := fun j => if j=x then 1 else 0,unitStart:=by simp,
                              startNonneg:=by intro j;split <;> norm_num}
  have eg : P.res h=b := eq
  have pair := P.green_pair h
  rw [eg] at pair
  have hx : h x=∑ j,P.g j*b j := by simpa [P,ite_mul] using pair.symm
  rw [hx];have g := green_law P.K P.a P.stochastic P.nonneg P.unitStart P.startNonneg P.rateNonneg
  have ex : ∃ j,0<P.g j := by
    by_contra! no;have zero j : P.g j=0 := le_antisymm (no j) (g.2 j)
    have one : (∑ j,P.g j)=1 := g.1;simp [zero] at one
  obtain ⟨j,hj⟩ := ex;exact Finset.sum_pos' (fun k _ => mul_nonneg (g.2 k) (hb k).le) ⟨j,
      Finset.mem_univ _,mul_pos hj (hb j)⟩
/-- Construct a conditioned clock branch by solving its killed harmonic equation for a positive
exit source. -/
def makeBranch (C : Clock X) (b : X → ℝ) (hb : ∀ x, 0 < b x) : Branch X :=
  let h := (C.surjective_res b).choose
  let e := (C.surjective_res b).choose_spec
  {toClock:=C,h:=h,b:=b,pos:=harmonic_pos C b h hb e,exitNonneg:=fun x => (hb x).le,
    harmonic:=congrFun e}
variable (B J : ℕ)
theorem alpha_law (l : ℕ) : Prob (alpha B l J) := by
  have law0 (i : ℕ) (x : Cycle B i) : initial B J i x=law B J i 0 x := by
    simpa [Matrix.one_apply,mul_ite] using cp7_coordinate B J i 0 x
  constructor
  · intro x;apply Finset.prod_nonneg;intro i _;rw [law0];exact (mixed_law ..).1 _
  · unfold alpha;rw [←Fintype.prod_sum (fun (i : Fin (l+1)) (x : Cycle B i) => initial B J i x)]
    apply Finset.prod_eq_one;intro i _;simp only [law0];exact (mixed_law B J i 0).2
/-- Underlying product clock on levels through `l`, started from their joint entrance law. -/
def baseClock (l : ℕ) := concrete (widthN B) (alpha B l J) (alpha_law B J l).2 (alpha_law B J l).1
theorem pass_strict (D : Finset ℝ) (i : ℕ) (z : Cycle B i) :
    0<pass B J D i false z ∧ pass B J D i false z<1 := by
  have h := d_pos (4*J);have u := d_one (4*J)
  simp only [pass,passProb,mix,bit,Bool.false_eq_true,ite_false];split <;> constructor <;> linarith
variable {M : Type*} [Fintype M] [DecidableEq M]
theorem score_positive (D : Finset ℝ) (g : ℝ → M → ℝ) {a : ℝ} (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) (l : Fin (J + 1)) (x : states B l) :
    0<correctedScore B J D g m l x := by
  let v := value B l (x (Fin.last l.val))
  let earlier := ∏ j : Fin l.val,pass B J D j false (x j.castSucc)
  let stop := 1-pass B J D l (decide (l.val=J)) (x (Fin.last l.val))
  have eq j : score B J D l (decide (l.val=J)) (target g j) (fun r => g r j) x =
    (earlier*stop)*mix (d (4*J)) (g v j) (target g j) := by
    unfold score;
    rw [Fin.prod_univ_castSucc];
    have hprod :
        (∏ i : Fin l.val,
          if i.val = l.val then
            (1 - pass B J D i.val (decide (l.val = J)) (x i.castSucc)) *
              mix (d (4 * J)) (g (value B i.val (x i.castSucc)) j) (target g j)
          else pass B J D i.val false (x i.castSucc)) = earlier := by
      apply Finset.prod_congr rfl
      intro q _
      simp [q.isLt.ne]
    simpa [rawFactor, earlier, stop, v, reward, mul_assoc] using
      (Or.inl hprod : _ ∨ stop = 0 ∨ mix (d (4 * J)) (g v j) (target g j) = 0)
  have hE : 0<earlier := Finset.prod_pos fun j _ => (pass_strict B J D _ _).1
  have hS : 0<stop := by
    by_cases e : l.val=J
    · simp [stop,e,pass,passProb]
    · simpa only [stop,decide_eq_false e,sub_pos] using (pass_strict B J D _ _).2
  have L := (show 0<d (4*J)*a/2 from div_pos (mul_pos (d_pos _) ha)
    (by norm_num)).trans_le (G.localFloor v m)
  exact (show correctedScore B J D g m l x=earlier*stop*recolor (fun j => mix (d (4*J)) (g v j)
    (target g j)) (fixed B J D g) m by
    simp only [correctedScore,recolor,mean,eq,Finset.mul_sum,mul_assoc]).symm ▸ mul_pos (mul_pos hE
      hS) L
/-- Condition the base clock using the corrected emission score as its positive exit source. -/
def physicalBranch {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) (l : Fin (J + 1)) :=
  makeBranch (baseClock B J l) (correctedScore B J D g m l) (score_positive B J D g ha G m l)
/-- Exit-time density obtained by propagating entrance mass and then applying exit rates. -/
def exitDensity {X : Type*} [Fintype X] [DecidableEq X] (D : Branch X) (t : ℝ) :=
  ∑ x,∑ y,D.start x * exp (t • doobQ D) x y * D.exit y
theorem physical_readout {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) (t : ℝ≥0) :
    (∑ l, exitDensity (physicalBranch B J D g ha G m l) t) = age t * finalRow B J D g t m := by
  simp only [exitDensity, branch_wait, ← Finset.mul_sum]; congr 1
  rw [← endpoint_readout B J D t g m]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_comm]; simp only [← Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y _
  congr 1
  exact actual_endpoint B l J _ _ _ t y
end A62U12.Flow
