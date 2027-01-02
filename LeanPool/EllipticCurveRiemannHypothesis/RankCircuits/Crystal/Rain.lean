/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.EC.Good
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Coin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Sampling
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Zeta
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Effect

/-! # Rain data attached to a job -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

/-- A rain for the job `J`: a prime `q` passing the test of `J` together with a finite embedding of
`J.K` at `q`. -/
structure Rain {E : Env} (J : Job E) where
  /-- The prime `q` of the rain, which passes the test of `J`. -/
  q : Nat.Primes
  test : J.Test q
  /-- The finite embedding of `J.K` at the prime `q`. -/
  emb : FinEmb J.K q

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)

/-- The world given by the finite embedding of `r`. -/
abbrev w : World := .fin (J.fin r.emb)

lemma clean : r.q ∉ E.bad := r.test.1
lemma good : E.Good r.q := E.clean_good r.q r.clean
lemma eleven : 11 ≤ r.q.val := E.clean_large r.q r.clean

lemma vq : r.w.v r.q.val = (r.q.val:ℝ)⁻¹ := World.v_p _

/-- A chosen sixteenth root in `ℂ` of the prime `r.q`. -/
def s : ℂ := (IsAlgClosed.exists_pow_nat_eq (r.q.val:ℂ) (show 0 < 16 by decide)).choose
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

lemma sq_val : r.s ^ 16 = r.q.val :=
  (IsAlgClosed.exists_pow_nat_eq (r.q.val:ℂ) (show 0 < 16 by decide)).choose_spec

lemma size : ε ^ 16 = (r.q.val:ℝ)⁻¹ := by rw [←map_pow,sq_val,vq]
lemma small : 0 < ε ∧ ε < 1 := by mist only [r.size,r.eleven]

/-- The fog with the absolute value of `r`, the nonarchimedean property and the element `r.s`. -/
abbrev p : Fog where
  «v» := v
  nonarch := Mist.Ultra.na
  s := r.s
  pos := r.small.1
  lt := r.small.2

/-- The sheet with modulus `J.d`, theory `E.T`, fog `r.p` and lattice `grid J.fullN`. -/
abbrev page : Sheet where
  M := J.d
  T := E.T
  p := r.p
  L := grid J.fullN
  inc := grid_mono (J.d_dvd.trans J.main_dvd)

lemma unitM : v J.d = 1 := (World.v_nat_unit ..).mpr (fun h => by
  apply r.q.prop.coprime_iff_not_dvd.mp (J.full_coprime r.clean)
  exact h.trans (J.d_dvd.trans J.main_dvd))

lemma slack : E.slack r.w = 1 := E.slack_good _ r.good
lemma coin : J.coin r.w = 1 := by simp [Job.coin, Base.allow, w, E.relief_fin, r.clean]

lemma unit_disc : v (discriminant E.a E.b) = 1 := r.good.unit _
lemma unit_two : v 2 = 1 := by
  exact (World.v_nat_unit _ 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
    (lt_of_lt_of_le (by decide) r.eleven))

lemma dry {P} (hp : P ∈ grid J.fullN) (hne : P ≠ 0) : ρ P = 1 :=
  E.rho_grid_unit _ (J.clean_unit _ r.clean) hp hne

lemma psi {x z : Z} (hp : pr x + pr z ∈ grid J.fullN) (hne : pr x + pr z ≠ 0) :
    r.p.Tight 0 (E.T.psi z x) := by
  rw [Fog.teq]
  change v _ = 1
  rw [E.v_psi,E.delta_good _ r.good,r.dry hp hne,E.logN_tors _ (torsion_of_grid hp)]
  simp

lemma zeta {P} (hp : P ∈ grid J.fullN) : v (E.T.zeta P) ≤ 1 := by
  simpa [r.coin] using J.zeta_grid r.w hp

lemma gridL (t : Grid J.d) : t.val ∈ grid J.fullN :=
  grid_mono (J.d_dvd.trans J.main_dvd) t.property

lemma full_add (a : r.page.Pole) (t : r.page.G) : t.val + a.val ∈ grid J.fullN :=
  (grid _).add_mem (gridL t) a.mem

lemma dry_add (a : r.page.Pole) (t : r.page.G) : ρ (t.val + a.val) = 1 :=
  r.dry (r.full_add a t) (a.avoids t)

lemma eta (a : r.page.Pole) (t : r.page.G) : r.p.B 0 (r.page.η a t) :=
  r.p.ble.mpr (r.zeta (r.full_add a t))

open Sheet Multiset

lemma peak₂ (a b : r.page.Pole) (hab : a ≠ b) :
    Peak {a,b} a (r.page.η a - r.page.η b) := by
  have h : a.val ≠ b.val := mt Pole.ext hab
  obtain ⟨f,hf,fa,e⟩ := E.T.sec_zeta_pair (a:=a.u) (b:=b.u) (by simpa)
  refine ⟨⟨f,⟨by simpa using hf, fun t => ?_⟩, ?_⟩, fun t => (r.eta a t).sub (r.eta b t)⟩
  · rw [e _ (by simpa using a.avoids t) (by simpa using b.avoids t),mul_comm]
    simp [Sheet.η]
  · rw [fa]
    apply r.psi
    · simp only [map_neg, Pole.pr_u]; exact (grid _).add_mem ((grid _).neg_mem a.mem) b.mem
    · simp [neg_add_eq_zero,h]

lemma peak_X (a : r.page.Pole) : Peak (replicate 2 a) a (r.page.X a) := by
  refine ⟨⟨_, ⟨(E.T.sec_X.translate a.u).adjust (by simp) (by rw [label_repl, zero_add]; rfl),
      fun t => ?_⟩, ?_⟩,
    fun t => r.p.ble.mpr (E.xy_int _ (r.dry_add a t)).1⟩
  · rw [E.T.X_of_ne (by simpa using a.avoids t), phase.zsmul_left]
    simp [Sheet.X,Theta.psi]
    ring_nf
  · rw [Fog.teq]
    change v _ = 1
    simp

lemma peak_Y (a : r.page.Pole) : Peak (replicate 3 a) a (r.page.Y a) := by
  refine ⟨⟨_, ⟨(E.T.sec_Y.translate a.u).adjust (by simp) (by rw [label_repl, zero_add]; rfl),
      fun t => ?_⟩, ?_⟩,
    fun t => r.p.ble.mpr (E.xy_int _ (r.dry_add a t)).2⟩
  · rw [E.T.Y_of_ne (by simpa using a.avoids t), phase.zsmul_left]
    simp [Sheet.Y,Theta.psi]
    ring_nf
  · rw [Fog.teq]
    change v _ = 1
    simp

instance : Clean r.page where
  psi _ _ hx hz := r.psi ((grid _).add_mem hx hz)
  max hf hd _ h x hx := by
    have hx' : pr x ∈ grid J.fullN := hx
    have k := E.grid_max _ r.slack r.unitM hf hd h x
    rw [E.weight_tors _ _ _ (torsion_of_grid hx'), div_one] at k
    exact k
  eta := r.eta
  zeta := r.peak₂
  x := r.peak_X
  y := r.peak_Y

instance : Full r.page where
  fill := by
    intro d hd z
    obtain ⟨f,hf,u⟩ := E.fills _ r.slack (fun t : Grid J.d => t.val.up) (z:=z) hd
    have un (t : Grid J.d) : r.p.Tight 0 (f t.val.up) := by
      have h := u t
      rw [E.weight_tors,div_one] at h
      · exact r.p.teq.mpr h
      · rw [pr_up]; exact torsion_of_grid t.property
    exact ⟨_, ⟨fun t => (un t).down, f,hf.sec,fun _ => rfl⟩,un⟩

lemma grid_main : grid J.d ≤ J.main :=
  (grid_mono J.d_dvd).trans (E.grid_level _)

/-- The pole of `r.page` with value `J.b`. -/
def pin : r.page.Pole where
  val := J.b
  mem := J.b_full_grid
  outer h := J.b_not_main (grid_main h)

/-- The series on `Grid J.d` given by the soft series of `crystal r.pin` at level `n`. -/
abbrev soft (n : ℕ) : Series r.p (Grid J.d) ℕ := (crystal r.pin).soft n

/-- The series on `Grid J.d × Grid J.d` given by the soft series of `stone r.pin r.pin` at level
`n`. -/
abbrev quad (n : ℕ) : Series r.p (Grid J.d × Grid J.d) (ℕ × ℕ) :=
  (stone r.pin r.pin).soft n

/-- `misty [xs]` calls `mist only` with the facts `xs`, unfolding `Fog.B`, `Fog.Tight`, `Fog.Same`
and `Fog.r`. -/
scoped macro &"misty" cfg:Lean.Parser.Tactic.optConfig
    "[" xs:term,* "]" : tactic =>
  `(tactic| mist $cfg only [$xs,*] unfold [Fog.B,Fog.Tight,Fog.Same,Fog.r])

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
