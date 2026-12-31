/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoLowerDef

/-!
# Cancellation between balanced groups of copies

Removing a red and a blue copy of the same edge may join two groups.
After the join at least one red copy remains, so each cancellation costs
at most one group. The proof keeps the original endpoint lists throughout.
-/

@[expose] public section
namespace DegreeBox.Lower

variable {n : Nat}

-- As in BoxExtract, move one occurrence to the front without testing equality
-- of groups. Apply the same permutation to both colours.
private theorem expose {α : Type} (f : α → Graph n) {D : List α} {e : Edge n}
    (h : e ∈ D.flatMap f) :
    ∃ (d : α) (T : List α), D.Perm (d :: T) ∧ e ∈ f d := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
  obtain ⟨L, R, hD⟩ := List.mem_iff_append.mp hd
  exact ⟨d, L ++ R, by rw [hD]; exact List.perm_middle, he⟩

private theorem gather {D : List (Part n)} {e : Edge n}
    (hr : e ∈ rs D) (hb : e ∈ bs D) :
    ∃ (d : Part n) (T : List (Part n)),
      (rs D).Perm (d.red ++ rs T) ∧ (bs D).Perm (d.blue ++ bs T) ∧
      e ∈ d.red ∧ e ∈ d.blue ∧
      (D.length = T.length + 1 ∨
        (D.length = T.length + 2 ∧ 2 ≤ d.red.length)) := by
  obtain ⟨c, S, h, rc⟩ := expose Part.red hr
  have pr : (rs D).Perm (c.red ++ rs S) := List.Perm.flatMap_right Part.red h
  have pb : (bs D).Perm (c.blue ++ bs S) := List.Perm.flatMap_right Part.blue h
  by_cases bc : e ∈ c.blue
  · exact ⟨c, S, pr, pb, rc, bc, .inl h.length_eq⟩
  have hs : e ∈ bs S := (List.mem_append.mp (pb.mem_iff.mp hb)).resolve_left bc
  obtain ⟨b, T, g, bb⟩ := expose Part.blue hs
  have qr : (rs S).Perm (b.red ++ rs T) := List.Perm.flatMap_right Part.red g
  have qb : (bs S).Perm (b.blue ++ bs T) := List.Perm.flatMap_right Part.blue g
  have h2 : 2 ≤ (c.red ++ b.red).length := by
    rw [List.length_append]
    have := c.pos
    have := b.pos
    omega
  have bal : Same (c.red ++ b.red) (c.blue ++ b.blue) := by
    intro v
    rw [deg_append, deg_append, c.same v, b.same v]
  have eq : (c.red ++ b.red).length = (c.blue ++ b.blue).length := by
    rw [List.length_append, List.length_append, c.eq, b.eq]
  let d : Part n :=
    ⟨_, _, clean_append.mpr ⟨c.rc, b.rc⟩, clean_append.mpr ⟨c.bc, b.bc⟩,
      bal, eq, by omega⟩
  refine ⟨d, T, ?_, ?_, List.mem_append_left _ rc, List.mem_append_right _ bb,
    .inr ⟨?_, h2⟩⟩
  · change (rs D).Perm ((c.red ++ b.red) ++ rs T)
    rw [List.append_assoc]
    exact pr.trans (qr.append_left _)
  · change (bs D).Perm ((c.blue ++ b.blue) ++ bs T)
    rw [List.append_assoc]
    exact pb.trans (qb.append_left _)
  · rw [h.length_eq, List.length_cons, g.length_eq, List.length_cons]

private theorem trim (d : Part n) {e : Edge n} (hr : e ∈ d.red) (hb : e ∈ d.blue) :
    ∃ F : List (Part n), d.red.Perm (e :: rs F) ∧ d.blue.Perm (e :: bs F) ∧
      (2 ≤ d.red.length → F.length = 1) := by
  obtain ⟨R, pr⟩ : ∃ R : Graph n, d.red.Perm ([e] ++ R) :=
    ⟨d.red.erase e, List.perm_cons_erase hr⟩
  obtain ⟨B, pb⟩ : ∃ B : Graph n, d.blue.Perm ([e] ++ B) :=
    ⟨d.blue.erase e, List.perm_cons_erase hb⟩
  have rc := (clean_append.mp ((clean_perm pr).mp d.rc)).2
  have bc := (clean_append.mp ((clean_perm pb).mp d.bc)).2
  have bal : Same R B := by
    intro v
    have eq := d.same v
    rw [deg_perm pr, deg_perm pb, deg_append, deg_append] at eq
    exact Nat.add_left_cancel eq
  have len : d.red.length = 1 + R.length := by rw [pr.length_eq, List.length_append]; rfl
  have eq : R.length = B.length := by
    have h := d.eq
    rw [pr.length_eq, pb.length_eq, List.length_append, List.length_append] at h
    exact Nat.add_left_cancel h
  cases R with
  | nil =>
    cases B with
    | nil =>
      refine ⟨[], pr, pb, ?_⟩
      simp only [List.length_nil] at len
      omega
    | cons b B => simp at eq
  | cons a R =>
    let c : Part n := ⟨_, _, rc, bc, bal, eq, by simp⟩
    refine ⟨[c], ?_, ?_, fun _ => rfl⟩
    · change d.red.Perm (e :: ((a :: R) ++ []))
      rw [List.append_nil]
      exact pr
    · change d.blue.Perm (e :: (B ++ []))
      rw [List.append_nil]
      exact pb

private theorem cancel_one {D : List (Part n)} {e : Edge n}
    (hr : e ∈ rs D) (hb : e ∈ bs D) :
    ∃ Q : List (Part n), (rs D).Perm (e :: rs Q) ∧ (bs D).Perm (e :: bs Q) ∧
      D.length ≤ Q.length + 1 := by
  obtain ⟨d, T, pr, pb, r, b, sz⟩ := gather hr hb
  obtain ⟨F, qr, qb, keep⟩ := trim d r b
  refine ⟨F ++ T, ?_, ?_, ?_⟩
  · unfold rs
    rw [List.flatMap_append]
    exact pr.trans (qr.append_right _)
  · unfold bs
    rw [List.flatMap_append]
    exact pb.trans (qb.append_right _)
  · rw [List.length_append]
    rcases sz with one | ⟨two, big⟩
    · omega
    · rw [keep big]
      omega

/-- Cancel all opposite copies, retaining the net change and the group budget. -/
theorem normalize {X Y : Graph n} {m : Nat} (D : List (Part n))
    (net : Net X Y (rs D) (bs D)) (budget : (rs D).length ≤ m + D.length) :
    ∃ Q : List (Part n), Net X Y (rs Q) (bs Q) ∧ Apart (rs Q) (bs Q) ∧
      (rs Q).length ≤ m + Q.length := by
  generalize fuel : (rs D).length = k
  induction k generalizing D with
  | zero =>
    refine ⟨D, net, ?_, budget⟩
    intro e he
    have := List.length_pos_of_mem he
    omega
  | succ k ih =>
    by_cases h : ∃ e, e ∈ rs D ∧ e ∈ bs D
    · obtain ⟨e, hr, hb⟩ := h
      obtain ⟨Q, pr, pb, keep⟩ := cancel_one hr hb
      have len := pr.length_eq
      rw [List.length_cons] at len
      have newNet : Net X Y (rs Q) (bs Q) := by
        have p := (pb.append_right X).symm.trans (net.trans (pr.append_right Y))
        rw [List.cons_append, List.cons_append] at p
        exact p.cons_inv
      exact ih Q newNet (by omega) (by omega)
    · exact ⟨D, net, fun e hr hb => h ⟨e, hr, hb⟩, budget⟩

end DegreeBox.Lower
