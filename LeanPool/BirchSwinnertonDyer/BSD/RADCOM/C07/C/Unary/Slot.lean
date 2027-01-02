/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Rotate.Geo
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Link.Rank
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Dyadic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Multi
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Steps

/-!
# Comparison slots

For a given width d with x coefficient c, we have three points
`hi` (the shifted point), `lo` (on same ray), `sep` (separated).
And two families of sections `rho` from lo to hi and `tau` from lo
to sep. These families depend only on c and the approximation level n.
This is important for carrying comparison through tensoring with
a passive factor.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter LinkRay

/-- A comparison slot: width geometry, a rational coefficient `c` and an approximation level `n`. -/
structure Slot where
  /-- The width geometry of the comparison slot. -/
  g : Geo
  /-- The rational coefficient of `x` for the slot. -/
  c : ℚ
  /-- The approximation level of the slot. -/
  n : ℕ

namespace Slot
open Geo

variable (s : Slot)

/-- The chosen comparison plan for the slot's `c` and `n`. -/
def plan := s.g.plan s.c s.n
/-- The link ray of the slot. -/
def L := s.g.ray s.c s.n
/-- The initial ray parameter of the slot's plan. -/
def start := s.plan.start s.c s.n
/-- The number of steps of the slot's plan. -/
def count := s.plan.count

/-- The debited width obtained from `d`. -/
def old (d) := s.g.old d s.c s.n
/-- The shifted point obtained by moving `d` with the slot's `c` and `n`. -/
def hi (d) := s.g.move d s.c s.n
/-- The low point on the ray over the debited width, at the plan's start parameter. -/
def lo (d) := s.L.point (s.old d) s.start
/-- The test shift of the ray at the plan's price. -/
def part := s.L.test s.plan.price
/-- The width `d` plus the test shift `part`. -/
def sep (d) := d + s.part
/-- The ray direction scaled by the start parameter. -/
def dir := s.start • s.L.dir

theorem hi_add (u d) : s.hi (u + d) = u + s.hi d := by
  simp only [hi, move, add_sub_assoc, add_assoc]

theorem lo_add (u d) : s.lo (u + d) = u + s.lo d := by
  simp only [lo, point, base, old, Geo.old, add_assoc]

theorem sep_add (u d) : s.sep (u + d) = u + s.sep d :=
  add_assoc ..

/-- A chosen dyadic family of algebra elements for the direction `dir` at the plan depth. -/
def rho (T : Tower) : Fin s.count → T.A :=
  Classical.epsilon (Dyadic T s.dir s.plan.depth)

/-- A chosen family in `T.H` of the plan shift whose distinct members are pairwise in the `Pencil`
relation. -/
def tau (T : Tower) : Fin s.count → T.A :=
  Classical.epsilon fun f => (∀ i, f i ∈ T.H s.plan.delta) ∧
    Pairwise (fun i j => T.Pencil s.plan.delta (f i) (f j))

/-- A slot whose plan satisfies `Plans` and whose coefficient is positive. -/
structure Good : Prop extends s.g.Plans s.c s.n s.plan where
  pos : 0 < s.c

theorem good (g : Geo) {c} (hc : 0 < c) : ∀ᶠ n in atTop, Good ⟨g,c,n⟩ :=
  (g.plans hc).mono fun _ hp => ⟨hp, hc⟩

theorem count_tendsto (g : Geo) {c} (hc : 0 < c) :
    Tendsto (fun n => count ⟨g,c,n⟩) atTop atTop :=
  tendsto_atTop_mono' _ ((good g hc).mono fun _ h => h.large) tendsto_id

namespace Good
variable {s} (hs : s.Good)
include hs

theorem start_pos : 0 < s.start := s.plan.start_pos hs.pos _

theorem hi_ray (d) : s.hi d = s.L.point (s.old d) (fee s.c s.n) :=
  (s.g.atRay_fee hs.pos d _).symm

theorem hi_eq (d) : s.hi d = s.L.base (s.old d) + (2^s.plan.depth:ℚ) • s.dir := by
  rw [hs.hi_ray, point, Slot.dir, smul_smul, Slot.start, Plan.start,
    mul_div_cancel₀ _ (by positivity)]

theorem sep_sub_lo (d) : s.sep d - s.lo d = s.plan.delta :=
  sub_eq_of_eq_add' (hs.compare d).symm

theorem sep_step (d) : (s.sep d - s.lo d).Step := by
  rw [hs.sep_sub_lo]
  exact hs.step

variable (T : Tower) [T.Laws]

private theorem tau_spec :
    (∀ i, s.tau T i ∈ T.H s.plan.delta) ∧
    Pairwise (fun i j => T.Pencil s.plan.delta (s.tau T i) (s.tau T j)) := by
  refine Classical.epsilon_spec (p := fun f : Fin s.count → T.A =>
    (∀ i, f i ∈ T.H s.plan.delta) ∧ Pairwise (fun i j => T.Pencil s.plan.delta (f i) (f j))) ?_
  obtain ⟨f,hf,hp⟩ := T.exists_pencil_seq hs.step
  exact ⟨fun i => f i, fun i => hf i, fun _ _ ne => hp (Fin.val_injective.ne ne)⟩

theorem tau_mem (d i) : s.tau T i ∈ T.H (s.sep d - s.lo d) := by
  rw [hs.sep_sub_lo]
  exact (hs.tau_spec T).1 i

theorem tau_pairwise (d) : Pairwise
    (fun i j => T.Pencil (s.sep d - s.lo d) (s.tau T i) (s.tau T j)) := by
  rw [hs.sep_sub_lo]
  exact (hs.tau_spec T).2

private theorem rho_spec : Dyadic T s.dir s.plan.depth (s.rho T) :=
  Classical.epsilon_spec (exists_dyadic ((s.L.dir_step s.g.color).rat_smul hs.start_pos.le) _)

theorem rho_mem (d i) : s.rho T i ∈ T.H (s.hi d - s.lo d) := by
  rw [hs.hi_eq, lo, point, add_sub_add_left_eq_sub]
  exact (hs.rho_spec T).mem i

variable {T} {C : Sheet} {ℓ : C.LocLen} {F H : Pen T C} {d : HMat ℕ}
  (hp : s.L.Pair F H ℓ) (hd : s.old d ∈ F.dom)
include hp hd

omit [T.Laws] in
theorem hi_mem : s.hi d ∈ H.dom := by
  rw [hs.hi_ray]
  exact hp.mem hd (fee_pos hs.pos _)

omit [T.Laws] in
theorem lo_mem : s.lo d ∈ H.dom := hp.mem hd hs.start_pos

theorem rho_row [ℓ.Strict] : StackRow (H.obj (s.lo d)) (H.obj (s.hi d))
    (fun i => H.map (s.lo d) (s.hi d) (s.rho T i)) := by
  rw [hs.hi_eq]
  exact (hs.rho_spec T).row ((hp.zeroRay hd).rescale hs.start_pos) hp.ex'.toLex hp.loc'

end Good
end Slot
end OAI.NumberTheory.BSD.RADCOM.Rot
