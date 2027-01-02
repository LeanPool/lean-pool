/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.SoftHard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.TensorTask
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.SHUpper
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Meets.Tensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.TenSheet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.TensorTask.Consequences

/-!
# Soft-hard pressure: iteration and service

Tensoring up and imposing the gadgets on a growing set of slots.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
open OAI.NumberTheory.HeckeWeil.AR Sheet Finset
universe u

namespace Setup
variable {W : Coh} [W.Core]
variable {ι : Type u} [Fintype ι] {B : W.C.Ob} {p : Pens ι W.G.Cut}
  {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ}
  {Y X : W.G.Cut} {i : ι} {f : Finset ι}

open scoped Classical in
/-- Interim stage's ambient object. -/
def room (_s : Setup B p T J q h R K) (f) := B * Finset.ten f T

open scoped Classical in
/-- Interim targets. -/
def target (_s : Setup B p T J q h R K) (f) (i) := p.tgt i * topCut (Finset.ten f T)

open scoped Classical in
/-- Interim cylinder. -/
def wall (_s : Setup B p T J q h R K) (f : Finset ι) (i) :=
  W.cyl B (f.ten T) (p.tgt i) (J i * topCut ((f.erase i).ten T))

variable (s : Setup B p T J q h R K)

open scoped Classical in
/-- Interim hard domain. -/
def stage (f : Finset ι) (Y) :=
  meets (Y * topCut (f.ten T)) fun i : f => s.wall f i

open scoped Classical in
/-- Interim penalties; hard slots `f`, soft slots off `g`. -/
def pens (f g : Finset ι) : Pens ι W.G.Cut :=
  ⟨fun i => if i ∈ g then 0 else q * p.w i, s.target f⟩

include s
-- Internal lemmas: keep uniform category/finite hypotheses

omit [Fintype ι] [W.Core] in
open scoped Classical in
lemma frame : Frame q R K B := by
  exact ⟨s.q_pos, s.bundle, s.rank, s.cap⟩

omit [Fintype ι] [W.Core] in
open scoped Classical in
lemma sep (hi : i ∉ f) : (T i).Apart (f.ten T) := by
  exact Ob.apart_ten fun _ hj => s.apart (ne_of_mem_of_not_mem hj hi).symm

omit [Fintype ι] in
open scoped Classical in
lemma insert_eq (hi : i ∉ f) : (insert i f).ten T = T i * f.ten T := by
  exact ten_insert hi fun _ _ _ _ hij => (s.apart hij).commute

omit [Fintype ι] in
open scoped Classical in
lemma join_eq [Finite ι] (hi : i ∉ f) : (insert i f).ten T = f.ten T * T i := by
  cases nonempty_fintype ι
  exact (s.insert_eq hi).trans (s.sep hi).commute.eq

omit [Fintype ι] in
open scoped Classical in
lemma room_empty : s.room ∅ = B := by
  simp [room]

omit [Fintype ι] in
open scoped Classical in
lemma room_insert [Finite ι] (hi : i ∉ f) : s.room (insert i f) = s.room f * T i := by
  cases nonempty_fintype ι
  rw [room, s.join_eq hi, ← mul_assoc]; rfl

omit [Fintype ι] in
open scoped Classical in
lemma bead [Finite ι] (f) : Bead (Finset.ten f T) := by
  cases nonempty_fintype ι
  induction f using Finset.induction_on with
  | empty => rw [ten_empty]; exact Bead.one
  | @insert i f hi ih => rw [s.join_eq hi]; exact ih.mul (s.cell i).bead

omit [Fintype ι] [W.Core] in
open scoped Classical in
lemma wall_eq (f i) : s.wall f i =
    p.tgt i * topCut (f.ten T) ⊔ topCut B * (J i * topCut ((f.erase i).ten T)) := by
  exact rfl

omit [Fintype ι] in
open scoped Classical in
lemma wall_le [Finite ι] (hi : i ∈ f) : s.wall f i ≤ topCut (B * f.ten T) := by
  cases nonempty_fintype ι
  rw [s.wall_eq]
  refine sup_le (mul_topCut (s.reg i).le le_rfl) (mul_topCut le_rfl ?_)
  have e := s.insert_eq (notMem_erase i f)
  rw [insert_erase hi] at e
  rw [e]
  exact mul_topCut (s.cell i).reg.le le_rfl

omit [Fintype ι] in
open scoped Classical in
lemma wall_old [Finite ι] (hi : i ∉ f) {j} (hj : j ∈ f) :
    s.wall (insert i f) j = s.wall f j * topCut (T i) := by
  cases nonempty_fintype ι
  rw [s.wall_eq, s.wall_eq, erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
    s.join_eq hi, s.join_eq (mt mem_of_mem_erase hi), Cut.sup_mul_cut]
  simp only [topCut_mul, mul_assoc]

omit [Fintype ι] in
open scoped Classical in
lemma wall_new [Finite ι] (hi : i ∉ f) :
    s.wall (insert i f) i = W.cyl (s.room f) (T i) (s.target f i) (J i) := by
  cases nonempty_fintype ι
  have e := (W.η.apart_obT (s.sep hi)).commute_cut (s.cell i).reg.le le_rfl
  rw [s.wall_eq, erase_insert hi, s.join_eq hi, topCut_mul, e.eq]
  change _ = (p.tgt i * topCut (f.ten T)) * topCut (T i) ⊔ topCut (B * f.ten T) * J i
  rw [topCut_mul, mul_assoc, mul_assoc]

omit [Fintype ι] in
open scoped Classical in
lemma stage_le (hy : Y ≤ topCut B) (f) : s.stage f Y ≤ topCut (s.room f) := by
  exact (meets_le_self ..).trans (mul_topCut hy le_rfl)

omit [Fintype ι] in
open scoped Classical in
lemma stage_mono (hle : X ≤ Y) (f) : s.stage f X ≤ s.stage f Y := by
  exact meets_mono (mul_le_mul' hle le_rfl) (fun _ => le_rfl)

omit [Fintype ι] in
open scoped Classical in
lemma stage_empty (Y) : s.stage ∅ Y = Y := by
  simp [stage, topCut_one]

open scoped Classical in
lemma stage_univ (Y) : s.stage univ Y = hard B p.tgt T J Y := by
  rw [stage, meets_comp_surjective _ (s.wall _) (p := Subtype.val)
    (fun i => ⟨⟨i, mem_univ i⟩, rfl⟩), hard]
  refine congrArg (meets _) (funext fun i => ?_)
  have e : univ.erase i = univ.filter (· ≠ i) := by ext; simp
  rw [wall, e]
  rfl

omit [Fintype ι] in
open scoped Classical in
lemma stage_insert [Finite ι] (hi : i ∉ f) (hy : Y ≤ topCut B) :
    s.stage (insert i f) Y = gate (s.room f) (s.target f i) (T i) (J i) (s.stage f Y) := by
  cases nonempty_fintype ι
  rw [stage, gate, stage, ← s.wall_new hi,
    Cut.meets_mul_cut (mul_topCut hy le_rfl) (fun j => s.wall_le j.property) le_rfl,
    s.join_eq hi, topCut_mul, ← mul_assoc]
  refine eq_of_forall_le_iff fun _ => ?_
  rw [le_meets_iff, le_inf_iff, le_meets_iff]
  simp only [Subtype.forall, mem_insert, or_imp, forall_and, forall_eq]
  simp +contextual only [s.wall_old hi]
  tauto

omit [Fintype ι] in
open scoped Classical in
lemma pens_empty : s.pens ∅ ∅ = p.scale q := by
  exact Pens.ext (by funext; simp [pens]) (by funext; simp [pens, target, topCut_one])

omit [Fintype ι] in
open scoped Classical in
lemma pens_insert [Finite ι] (hi : i ∉ f) (g) :
    s.pens (insert i f) g = fees (T i) (s.pens f g) := by
  cases nonempty_fintype ι
  refine Pens.ext rfl (funext fun j => ?_)
  change p.tgt j * topCut _ = (p.tgt j * topCut _) * _
  rw [s.join_eq hi, topCut_mul, mul_assoc]

omit [W.Core] in
open scoped Classical in
lemma loss_zero (f X) : (s.pens f univ).loss X = 0 := by simp [Pens.loss_eq, pens]

omit [W.Core] in
open scoped Classical in
lemma loss_push (hi : i ∉ f) (X) :
    ((s.pens f (insert i f)).push (q*p.w i) (s.target f i)).loss X =
      (s.pens f f).loss X := by
  rw [Pens.loss_push, Pens.loss_eq, Pens.loss_eq, ← sum_erase_add _ _ (mem_univ i)]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [pens, mem_insert_self, ite_true, zero_mul, add_zero, hi, ite_false]
  congr 1
  exact sum_congr rfl (fun j hj => by simp [(mem_erase.mp hj).1])

omit [Fintype ι] in
open scoped Classical in
lemma step [Finite ι] (f g i) :
    Step q R K h (s.room f) (s.pens f g) (p.w i) (s.target f i) (T i) (J i) where
  toFrame := by
    cases nonempty_fintype ι
    exact s.frame.mul (s.bead f)
  nonneg j := by
    simp only [pens]
    exact ite_nonneg le_rfl (mul_nonneg s.q_pos.le (s.nonneg j))
  targets j := mul_topCut (s.reg j).le le_rfl
  reg := (s.reg i).mul (s.bead f).reg
  deg := by
    rw [room, target, (s.bead f).cap s.bundle, (s.bead f).deg_mul (s.reg i)]
    exact s.deg i
  weight := s.nonneg i
  mesh := s.mesh i
  cell := s.cell i

open scoped Classical in
/-- Interim objective. -/
def obj (f : Finset ι) (t : ℝ) (X) :=
  (W.D (s.room f)).pObj (s.pens f f) (q*t) (s.stage f X)

open scoped Classical in
/-- Interim pressure. -/
def press (f : Finset ι) (Y) (t : ℝ) :=
  pp (s.room f) (s.stage f Y) (s.pens f f) (q*t)

open scoped Classical in
lemma obj_empty (t X) : s.obj ∅ t X = (W.D B).pObj (p.scale q) (q*t) X := by
  rw [obj, s.room_empty, s.stage_empty, s.pens_empty]

open scoped Classical in
lemma obj_univ (t X) : s.obj univ t X =
    W.deg (s.room univ) (s.stage univ X) + q*t * len (s.stage univ X) := by
  rw [obj, Deg.pObj, s.loss_zero, sub_zero]; rfl

open scoped Classical in
lemma press_empty (Y t) : s.press ∅ Y t = pp B Y (p.scale q) (q*t) := by
  rw [press, s.room_empty, s.stage_empty, s.pens_empty]

open scoped Classical in
lemma press_univ (Y t) :
    s.press univ Y t = W.cap (s.room univ) (s.stage univ Y) (q*t) := by
  rw [press, Coh.cap, Deg.cap_eq_P]
  exact Deg.P_loss_congr _ (fun _ _ => by rw [s.loss_zero, Pens.loss_empty])

open scoped Classical in
lemma shadow_stage (hx : W.Reg B X) (t : ℝ) (f : Finset ι) :
    W.Reg (s.room f) (s.stage f X) ∧
    len X - len (s.stage f X) ≤ R*h * f.sum p.w ∧
    s.obj ∅ t X ≤ s.obj f t X + q * (rate R K t * h * f.sum p.w) := by
  induction f using Finset.induction_on with
  | empty => simpa [s.stage_empty, s.room_empty]
  | @insert i f hi ih =>
      have step := s.step f (insert i f) i
      rw [s.stage_insert hi hx.le, s.room_insert hi, sum_insert hi]
      refine ⟨step.regular ih.1, ?_, ?_⟩
      · linarith only [step.loss ih.1, ih.2.1]
      · have hstep :
            s.obj f t X ≤ s.obj (insert i f) t X + q * (rate R K t * h * p.w i) := by
          rw [obj, obj, s.stage_insert hi hx.le, s.room_insert hi, s.pens_insert hi]
          refine le_trans ?_ (step.objective ih.1 t)
          rw [Deg.pObj, Deg.pObj, s.loss_push hi]
        linarith only [hstep, ih.2.2]

open scoped Classical in
lemma lower (Y) (t : ℝ) :
    s.press ∅ Y t - s.press univ Y t ≤ q * (rate R K t * h * p.mass) := by
  rw [s.press_empty, sub_le_iff_le_add']
  refine (goodBook s.bundle Y).P_le_iff.mpr ?_
  rintro X ⟨hx, le⟩
  obtain ⟨reg, -, e⟩ := s.shadow_stage hx t univ
  rw [s.obj_empty] at e
  exact e.trans (add_le_add (le_pp reg (s.stage_mono le _) ..) le_rfl)

open scoped Classical in
lemma summed (hy : Y ≤ topCut B) (t : ℝ) (m : ℕ) (f : Finset ι) :
    ∑ j ∈ range m, (s.press f Y (t-j*h) - s.press ∅ Y (t-j*h)) ≤
      q * ((m * rate R K t * h + R) * f.sum p.w) := by
  induction f using Finset.induction_on with
  | empty => simp
  | @insert i f hi ih =>
      have hstep : ∑ j ∈ range m,
          (s.press (insert i f) Y (t-j*h) - s.press f Y (t-j*h)) ≤
          q * ((m * rate R K t * h + R) * p.w i) := by
        refine le_trans ?_ ((s.step f (insert i f) i).summed (s.stage_le hy f) m t)
        refine le_of_eq (sum_congr rfl fun j _ => ?_)
        rw [press, press, s.stage_insert hi hy, s.room_insert hi, s.pens_insert hi]
        exact congrArg (_ - ·) (Deg.P_loss_congr _ (fun _ _ => (s.loss_push hi _).symm))
      rw [sum_insert hi]
      rw [sum_sub_distrib] at ih hstep ⊢
      linarith only [ih, hstep]

open scoped Classical in
lemma press_mono (f) (Y) : Monotone (s.press f Y) :=
  fun _ _ h => (goodBook (s.frame.mul (s.bead f)).bundle _).monotone_P _
    (mul_le_mul_of_nonneg_left h s.q_pos.le)

open scoped Classical in
lemma press_width (hy : Y ≤ topCut B) (f) (t : ℝ) {j m : ℕ} (hj : j ≤ m) :
    s.press f Y t ≤ s.press f Y (t-j*h) + q*(R * m * h) := by
  have frame : Frame q R K (s.room f) := s.frame.mul (s.bead f)
  refine (pp_le frame.bundle _ _ (q*(t-j*h))).trans (add_le_add le_rfl ?_)
  rw [show q*t - q*(t-j*h) = q*j*h by ring, show q * (R*m*h) = q*m*h*R by ring]
  have nn := mul_nonneg (mul_nonneg s.q_pos.le (Nat.cast_nonneg m)) s.h_nonneg
  refine mul_le_mul (max_le ?_ nn) (frame.len_le (s.stage_le hy f)) (Cut.len_nonneg _) nn
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) s.q_pos.le) s.h_nonneg

open scoped Classical in
lemma approx (hy : Y ≤ topCut B) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    |s.press univ Y t - s.press ∅ Y t| ≤ q * error m t h R K p.mass := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_sub_le_iff]
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ ≤ ∑ j ∈ range m,
          ((s.press univ Y (t-j*h) - s.press ∅ Y (t-j*h)) + q*(R*m*h)) := by
        rw [← card_range m, ← nsmul_eq_mul, ← sum_const, card_range]
        refine sum_le_sum fun j hj => ?_
        have up := s.press_width hy univ t (mem_range.mp hj).le
        have dn := s.press_mono ∅ Y (sub_le_self t (mul_nonneg (Nat.cast_nonneg j) s.h_nonneg))
        linarith only [up, dn]
      _ ≤ q * ((m * rate R K t * h + R) * p.mass) + m * (q*(R*m*h)) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        exact add_le_add (s.summed hy t m univ) le_rfl
      _ = _ := by
        unfold error rate
        field_simp
  · refine (s.lower Y t).trans (mul_le_mul_of_nonneg_left ?_ s.q_pos.le)
    have nn := s.frame.R_nonneg
    exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg nn s.nonneg.mass_nonneg) hp.le)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg nn hp.le) s.h_nonneg))

open scoped Classical in
theorem boundsCore : Bounds B p T J q h R K where
  approx hy t _ hm := by
    have e := s.approx hy t hm
    rwa [s.press_empty, s.press_univ, s.stage_univ] at e
  shadow hx t := by
    have e := s.shadow_stage hx t univ
    rwa [s.obj_empty, s.obj_univ, s.stage_univ] at e

end Setup

open scoped Classical in
public instance service : Service.{u} where
  bounds s := s.boundsCore

end OAI.NumberTheory.BSD.RADCOM.C09.SoftHard
