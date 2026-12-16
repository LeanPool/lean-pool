/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchDevelop
public import LeanPool.EffectiveBGT.Radii

/-! From the constant-power project, Flag.lean. -/

@[expose] public noncomputable section
namespace BGT.Local.Chart.Tower
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ} {δ : ℝ}
  {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem inv_gen (T : Tower δ C g m S) (i : Fin r) : S i (L.inv (g i)) := by
  induction T with
  | stop => exact Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    induction i using Fin.lastCases with
    | last =>
      have e : U.pi (L.inv U.u) = U.quotient.e := by
        simpa [readLetter] using U.pi_read_last g false
      simp [Direction.pull, e, prev.unit]
    | cast i =>
      have e : U.pi (L.inv (U.rep (g i))) = U.quotient.inv (g i) := by
        simpa [readLetter] using U.pi_read_cast g i false
      simpa [Direction.pull, e, i.isLt.le] using ih i

end BGT.Local.Chart.Tower

namespace BGT.Local.Paths.Regular
open Chart
variable {G : Type} {L : Local G} {A : Finset G} {K : Local.Budget} {R : Regular L A K}
  {a b c t δ B : ℝ} {x y : G} {P T : Set G} {D n r : ℕ}

open Classical in
theorem base_model (h : L.Covered K A) (ha : 0 ≤ a) (pd : 0 < δ)
    (eq : ∀ x ∈ R.inner a, x ∈ P ↔ x ∈ R.inner 0) : R.ModelAt P δ a 1 := by
  let H := ↥(R.inner 0)
  have he := R.unit h (a := 0) le_rfl
  have closed {x y} (hx : x ∈ R.inner 0) (hy : y ∈ R.inner 0) :
      L.total x y ∈ R.inner 0 := twice h hx hy (by norm_num) (by norm_num)
  let : Group H :=
    { one := ⟨_, he⟩
      mul := fun x y => ⟨_, closed x.property y.property⟩
      inv := fun x => ⟨_, R.inverse h x.property⟩
      mul_assoc := fun x y z => Subtype.ext (near_assoc h x.property.1.1
        y.property.1.1 z.property.1.1)
      one_mul := fun x => Subtype.ext (L.total_eq (L.left x.val))
      mul_one := fun x => Subtype.ext (L.total_eq (L.right x.val))
      inv_mul_cancel := fun x => Subtype.ext (L.total_eq (L.leftInv x.val)) }
  let f : G → H := fun x => if m : x ∈ R.inner 0 then ⟨x, m⟩ else 1
  have lift {x} (hx : x ∈ R.inner 0) : f x = ⟨x, hx⟩ := by simp [f, hx]
  have sub {x} (hx : x ∈ R.part P a) := (eq _ hx.1).mp hx.2
  have mem {x u} (hu : 0 ≤ u) (hx : x ∈ R.inner 0) : x ∈ R.part P u :=
    ⟨R.mono hu hx, (eq _ (R.mono ha hx)).mpr hx⟩
  refine ⟨H, inferInstance, f,?_, ⟨lift he,?_⟩,?_,?_,?_⟩
  · intro x hx y hy e
    rw [lift (sub hx), lift (sub hy)] at e
    exact congrArg Subtype.val e
  · intro x y hx hy hz
    rw [lift (sub hx), lift (sub hy), lift (sub hz)]
    rfl
  · intro z _
    exact ⟨z.val, z.property, (mem ha z.property).2, lift z.property⟩
  · intro J gj v w e
    ext x
    have m := e x.val (mem pd.le x.property)
    rw [lift x.property] at m
    exact m
  intro J gj t lo hi v hv
  have tp : 0 ≤ t := by linarith
  let w : H →* J :=
    { toFun := fun x => v x.val
      map_one' := hv.1
      map_mul' := fun x y => hv.2 (mem tp x.property) (mem tp y.property)
        (mem tp (closed x.property y.property)) }
  refine ⟨w,?_⟩
  intro x hx
  rw [div_one] at hx
  rw [lift (sub (widen hi hx))]
  rfl

open Classical in
/-- The reduction factor for one step in the patch flag. -/
def factorAt (D : ℕ) := (2 : ℝ) ^ (128 * (D + 1))
open Classical in
/-- The combined separation factor for all levels of the flag. -/
def buffer (D : ℕ) := factorAt D ^ (D + 1)
open Classical in
/-- The radius at level `n` after applying the buffer factor repeatedly. -/
def spanAt (D n : ℕ) := linearRadius D / buffer D ^ n
open Classical in
/-- The final radius after passing through the full flag. -/
def cutAt (D : ℕ) := spanAt D (D + 1)

open Classical in
theorem ample (D : ℕ) : 100000000 * Chart.growth D ≤ factorAt D := by
  apply (mul_le_mul (by norm_num : (100000000 : ℝ) ≤ 2 ^ 27) (growth_le_pow D)
    (growth_pos _).le (by norm_num)).trans
  rw [← pow_add]
  exact two_pow_mono (by omega)

open Classical in
theorem large_factor (D : ℕ) : 100 ≤ factorAt D := by
  linarith [ample D, growth_one D]

open Classical in
theorem large_buffer (D : ℕ) : 100 ≤ buffer D := (large_factor D).trans
  (le_self_pow₀ (by linarith [large_factor D]) (Nat.succ_ne_zero D))

open Classical in
theorem span_pos (D n : ℕ) : 0 < spanAt D n :=
  div_pos (linearRadius_pos _) (pow_pos (by linarith [large_buffer D]) _)

open Classical in
theorem span_small (D n : ℕ) : spanAt D n ≤ linearRadius D :=
  div_le_self (linearRadius_pos _).le (one_le_pow₀ (by linarith [large_buffer D]))

open Classical in
theorem step_room (le : n ≤ D + 1) (j : ℕ) :
    factorAt D ^ n * spanAt D (j + 1) ≤ spanAt D j := by
  have z : 1 ≤ factorAt D := by linarith [large_factor D]
  have p : 0 < buffer D := by linarith [large_buffer D]
  rw [spanAt, spanAt, pow_succ, ← div_div]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z le)
    (by have := linearRadius_pos D; positivity)).trans_eq (mul_div_cancel₀ _ p.ne')

open Classical in
theorem cut_room (D : ℕ) : 100 * cutAt D ≤ linearRadius D := by
  have h := step_room (D := D) (n := 1) (by omega) D
  rw [pow_one] at h
  exact (mul_le_mul_of_nonneg_right (large_factor D) (span_pos _ _).le).trans (h.trans (span_small
      ..))

open Classical in
theorem cut_pos (D : ℕ) : 0 < cutAt D := span_pos ..
open Classical in
theorem cut_small (D : ℕ) : cutAt D ≤ linearRadius D := span_small ..

open Classical in
theorem threshold (le : n ≤ D) : factorAt D ^ n * cutAt D ≤ spanAt D n := by
  apply (step_room (le.trans (Nat.le_succ D)) D).trans
  exact div_le_div_of_nonneg_left (linearRadius_pos _).le
    (by have : 0 < buffer D := by linarith [large_buffer D]
        positivity)
    (pow_le_pow_right₀ (by linarith [large_buffer D]) le)

open Classical in
theorem tiny_chart (le : r ≤ D) (hx : x ∈ R.inner (linearRadius D))
    (h : L.Covered K A) : Chart.growth r * (R.chart h).d (R.pi h x) ≤ 1 / 1000000 := by
  have p := linearRadius_pos D
  have z : linearRadius D * factorAt D = 1 :=
    one_div_mul_cancel (by positivity)
  have v := mul_le_mul_of_nonneg_left (ample D) p.le
  change Chart.growth r * R.size _ ≤ _
  rw [R.size_pi h (R.mono ((linearRadius_small _).trans (by norm_num)) hx)]
  have w := mul_le_mul (growth_mono le) hx.2 (R.nn (R.near h hx)) (growth_pos D).le
  linarith only [v, w, z]

variable (h : L.Covered K A) (R : Regular L A K)
  {g : Fin r → R.Class} {m : Fin r → ℝ} {S : ℕ → R.Class → Prop}

open Classical in
/-- The preimage of a stage predicate under the regular quotient map. -/
def stage (S : ℕ → R.Class → Prop) (i : ℕ) : Set G := {x | S i (R.pi h x)}

open Classical in
theorem layer_exists (tower : Tower (cutAt D) (R.chart h) g m S) (le : r ≤ D) (i : Fin r) :
    Nonempty (R.Layer (R.stage h S i) (R.stage h S (i.val + 1))
      (cutAt D) (linearRadius D) (30 * Chart.growth D)) := by
  obtain ⟨χ, v, p, data, add⟩ := tower.coordinate i
  have e : R.pi h (R.rep (g i)) = g i := R.pi_rep h _
  have near {x} (hx : x ∈ R.inner (linearRadius D)) :=
    R.mono ((linearRadius_small D).trans (by norm_num : (1 : ℝ) / 10000 ≤ 1)) hx
  refine ⟨⟨h, fun x => χ (R.pi h x), R.rep (g i), m i, tower.pos i, tower.le i, cut_room _,
    (linearRadius_small _).trans (by norm_num), by linarith [growth_one D],?_,?_,?_,
    tower.unit _,?_,?_,?_⟩⟩
  · have u : 10 * R.t (R.rep (g i)) ≤ m i := tower.gen i
    exact ⟨⟨(R.rep_mem _).1, by linarith [tower.pos i]⟩, by simp [stage, e, v]⟩
  · exact (congrArg χ e).trans p
  · exact tower.inv_gen i
  · intro x hx
    exact (data _ (tiny_chart le hx h)).1
  · intro a x ha hx
    have z := (data _ (tiny_chart le (R.mono ha hx.1) h)).2 hx.2
    change _ ≤ 3 * (Chart.growth r * R.size _) at z
    rw [R.size_pi h (near (R.mono ha hx.1))] at z
    have w := mul_le_mul (growth_mono le) hx.1.2 (R.nn (R.near h hx.1)) (growth_pos D).le
    linarith only [z, w]
  intro x y hx hy hz
  exact add _ _ _ hx.2 hy.2 (tiny_chart le hx.1 h) (tiny_chart le hy.1 h) (tiny_chart le hz h)
    ((R.quotient h).total_eq (R.descend h (near hx.1) (near hy.1) (near hz)
      (total_mul h hx.1.1.1 hy.1.1.1 (by decide))))

open Classical in
/-- Pull the tower back through the finite kernel. Build the target group
starting at the kernel and adjoining generators in reverse order. -/
theorem stage_model (tower : Tower (cutAt D) (R.chart h) g m S) (le : r ≤ D)
    (n j : ℕ) (eq : j + n = r) :
    R.ModelAt (R.stage h S j) (cutAt D) (spanAt D n) (factorAt D ^ n) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j
    rw [pow_zero]
    apply base_model h (span_pos ..).le (cut_pos D)
    intro x hx
    have a : x ∈ R.inner 1 :=
      R.mono ((span_small D 0).trans ((linearRadius_small _).trans (by norm_num))) hx
    change S r _ ↔ _
    rw [tower.bottom, ← R.size_zero h, R.size_pi h a, R.zero_iff h hx]
    simp
  | succ n ih =>
    let i : Fin r := ⟨j, by omega⟩
    obtain ⟨F⟩ := R.layer_exists h tower le i
    have large : 1 ≤ factorAt D := by linarith [large_factor D]
    apply F.develop (ih (j + 1) (by omega)) (one_le_pow₀ large)
      (span_small ..) (threshold (by omega)) (step_room (by omega) _)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith [ample D, growth_pos D]) (by positivity)

end BGT.Local.Paths.Regular
