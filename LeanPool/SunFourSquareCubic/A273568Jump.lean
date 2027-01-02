/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Lines
public import LeanPool.SunFourSquareCubic.A273568Enumerate

/-! # Jump -/

@[expose] public section

namespace Sun273568.Lines
open Geo Mark OddGrid Sun273568.Field


/-- The perp condition used in the jump argument. -/
def Perp (L : Bundle) (z : Vec) : Prop := ∀ a ∈ L, a.1 ∣ dot a.2 z

/-- Uniform rejection over the residues that have the specified lines.
    L is allowed to be a partial list, in any order. -/
def Banned (F : Family) (x : Vec) (L : Bundle) : Prop :=
  ∀ z, Admitted F (modulus F) z → Perp L z → Rejected F (modulus F) x z

lemma extend {F : Family} {x : Vec} {L K : Bundle}
    (h : Banned F x L) (hk : L ⊆ K) : Banned F x K :=
  fun z hz hp => h z hz (fun a ha => hp a (hk ha))

/-- The bundle data for the jump construction. -/
def bundle (F : Family) (a : Label) : Bundle :=
  (F.b.p, a.back) :: (F.b.p, a.go) :: a.lines

theorem bans {F : Family} {a : Label} : Banned F a.x (bundle F a) ↔ AllReject F a := by
  have eq (z : Vec) : Perp (bundle F a) z ↔ Incident F z a := by
    simp only [Perp, bundle, List.forall_mem_cons, Incident]
    tauto
  exact ⟨fun h z hz hi => h z hz ((eq z).mpr hi), fun h z hz hp => h z hz ((eq z).mp hp)⟩

/-- The chosen column combination c witnesses the direction b on the reverse
    edge. At the other primes the forward congruence suffices. -/
def jump (H q : ℤ) (x y : Vec) (L K : Bundle) (d b c : Vec) (M : Mat) : Bool :=
  decide (0 < q) && decide (q ∣ H) && orth M q &&
  L.contains (q, d) && aligned q M.1 d && aligned q M.2.1 d && aligned q M.2.2 d &&
  (cut 11 (act M x) == cut 11 (scale q y)) &&
  (cut 2 (act M (0, 1, 1)) == cut 2 (scale q (0, 1, 1))) &&
  (cut q b == cut q (act M c)) &&
  K.all (fun a => decide (a.1 ∣ H) && pushed q M L a)

lemma push_line {H q : ℤ} {M : Mat} {L : Bundle} {a : ℤ × Vec} {z w : Vec}
    (hd : a.1 ∣ H) (hp : pushed q M L a = true) (h : Perp L z)
    (hw : cut H (scale q w) = cut H (act M z)) : a.1 ∣ dot a.2 w := by
  simp only [pushed, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hp
  obtain ⟨hc, b, hb, eq, ha⟩ := hp
  have e := row ha (v:=z) (by rw [eq]; exact h b hb)
  rw [right_dot] at e
  have he := (dot_congr a.2 hw).of_dvd hd
  rw [RotationStep.dot_comm _ a.2, RotationStep.dot_comm (act M z) a.2, scale_dot] at he
  exact (cop hc).dvd_of_dvd_mul_left (he.dvd_iff.mpr e)

lemma reverse_hit {H q : ℤ} {M : Mat} {b c z w : Vec} (hd : q ∣ H)
    (hc : cut q b = cut q (act M c))
    (hr : cut H (right w M) = cut H (scale q z)) : q ∣ dot b w := by
  have ht := (dot_congr c hr).of_dvd hd
  rw [right_dot, dot_scale] at ht
  apply (dot_congr w hc).dvd_iff.mpr
  rw [RotationStep.dot_comm]
  exact ht.dvd_iff.mpr (dvd_mul_right _ _)

theorem propagate {F : Family} {q : ℤ} {x y d b c : Vec} {M : Mat} {L K : Bundle}
    (h : jump (modulus F) q x y L K d b c M = true)
    (next : Banned F y ((q, b)::K)) : Banned F x L := by
  simp only [jump, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hd⟩, ho⟩, hl⟩, h₁⟩, h₂⟩, h₃⟩, hx⟩, hp⟩, hc⟩, hk⟩ := h
  intro z _ hz
  have hg : q ∣ dot d z := hz (q, d) hl
  refine .move hq hd ho ⟨row h₁ hg, row h₂ hg, row h₃ hg⟩ hx hp ?_
  intro w hw e₁ e₂
  apply next w hw
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact reverse_hit hd hc e₂
  · exact push_line (hk a ha).1 (hk a ha).2 hz e₁

lemma available {p : ℕ} {F : Family} {z : Vec} (hz : Admitted F (modulus F) z)
    (h : (p, true) ∈ Projective.spec F) : Grid.Square z p true := by
  rcases List.mem_cons.mp h with he|he
  · rw [Prod.mk.injEq] at he
    rw [he.1]; exact hz.2.1
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp he
  rw [Prod.mk.injEq] at ea
  rw [← ea.1, ← ea.2]
  exact hz.2.2 a ha

lemma alternative {p : ℕ} {D : List Vec} {z : Vec} (b : Vec) (hp : p.Prime)
    (ht : table p D = true) (h : Grid.Square z p true) :
    ∃ d ∈ D, d ≠ b ∧ (p : ℤ) ∣ dot d z := by
  let N := (dot z z).toNat
  have hv : dot z z = (N : ℤ) := by
    have hn : 0 ≤ dot z z := by simp only [dot, ← sq]; positivity
    exact (Int.toNat_of_nonneg hn).symm
  obtain ⟨j, hj, hne, he⟩ := h
  rw [hv] at he
  have hr : Available p N true :=
    ⟨j, Int.modEq_zero_iff_dvd.mp he, fun hs hd =>
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (hne hs)) hj (Int.natCast_dvd_natCast.mp hd)⟩
  obtain ⟨u, v, hu, hv', hne', h₁, h₂⟩ := Field.pair (D:=D) (p:=p) ⟨hp, ht, .inr rfl, hr⟩ z hv
  by_cases eq : u = b
  · exact ⟨v, hv', by rw [← eq];exact Ne.symm hne', h₂⟩
  · exact ⟨u, hu, eq, h₁⟩

/-- When the moving prime requires two directions, all completions must
    be rejected. No uniqueness assumption is needed in this rule. -/
theorem complete {F : Family} {p : ℕ} {D : List Vec} {K : Bundle} {y b : Vec}
    (hs : (p, true) ∈ Projective.spec F) (hp : p.Prime) (ht : table p D = true)
    (all : ∀ d ∈ D, d ≠ b → Banned F y ((p, d)::(p, b)::K)) :
    Banned F y ((p, b)::K) := by
  intro z hz h
  obtain ⟨d, hd, hne, he⟩ := alternative b hp ht (available hz hs)
  apply all d hd hne z hz
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact he
  · exact h a ha

end Sun273568.Lines
