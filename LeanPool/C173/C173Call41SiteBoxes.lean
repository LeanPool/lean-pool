/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call35StaticClassification

/-! The exact finite enumeration of independent site assignments and
a counting theorem for independent finite boxes. -/

@[expose] public section
namespace C173.Call41

/-- Add one first coordinate to a finite assignment. -/
def consSite {n : Nat} (x : Nat) (f : Fin n → Nat) : Fin (n+1) → Nat := Fin.cases x f

/-- Enumerate all finite assignments from independent coordinate menus. -/
def boxes : (n : Nat) → (Fin n → List Nat) → List (Fin n → Nat)
  | 0, _ => [Fin.elim0]
  | n+1, menus => (menus 0).flatMap fun x ↦
      (boxes n (fun i ↦ menus i.succ)).map (consSite x)

/-- Membership is exactly coordinatewise membership in these menus. -/
theorem mem_boxes {n : Nat} (menus : Fin n → List Nat) (f : Fin n → Nat) :
    f ∈ boxes n menus ↔ ∀ i, f i ∈ menus i := by
  induction n with
  | zero =>
    have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [boxes, hf]
  | succ n ih =>
    simp only [boxes, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x,hx,g,hg,rfl⟩
      rw [Fin.forall_fin_succ]
      exact ⟨hx, (ih _ _).1 hg⟩
    · intro h
      rw [Fin.forall_fin_succ] at h
      refine ⟨f 0,h.1,fun i ↦ f i.succ,(ih _ _).2 h.2,?_⟩
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i

/-- The box enumeration has no duplicates if its coordinate menus do not. -/
theorem boxes_nodup {n : Nat} (menus : Fin n → List Nat)
    (hm : ∀ i, (menus i).Nodup) : (boxes n menus).Nodup := by
  induction n with
  | zero => simp [boxes]
  | succ n ih =>
    rw [boxes, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun x _ ↦ ?_, (List.nodup_iff_pairwise_ne.1 (hm 0)).imp ?_⟩
    · rw [List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.1 (ih _ fun i ↦ hm i.succ)).imp
      intro f g h he
      have ht : f = g := funext fun i ↦ congrFun he i.succ
      exact h ht
    · intro x y h f hf g hg he
      obtain ⟨_,_,rfl⟩ := List.mem_map.1 hf
      obtain ⟨_,_,rfl⟩ := List.mem_map.1 hg
      exact h (congrFun he 0)

private theorem const_sum (xs : List α) (k : Nat) :
    (xs.map fun _ ↦ k).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Product rule for the box count, including empty and singleton menus. -/
theorem boxes_length {n : Nat} (menus : Fin n → List Nat) :
    (boxes n menus).length = (List.ofFn fun i ↦ (menus i).length).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boxes, List.length_flatMap, List.length_map, const_sum, List.ofFn_succ,
      List.prod_cons, ih]

private theorem decode_cons (x : Nat) (xs : List Nat) (n : Nat) :
    (fun i : Fin (n+1) ↦ (x :: xs)[i.val]!) =
      consSite x (fun i : Fin n ↦ xs[i.val]!) := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- The Call 35 native sites are precisely the all-16 site box. This is an
equality of literal lists, not merely of sets or their cardinalities. -/
theorem nativeSites_eq_boxes (n : Nat) :
    Call35.nativeSites n = boxes n (fun _ ↦ Call05.verts) := by
  induction n with
  | zero =>
    apply congrArg (fun f : Fin 0 → Nat ↦ [f])
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [Call35.nativeSites, Call32.siteAssignments, List.map_flatMap,
      List.map_map, Function.comp_def] at ih ⊢
    rw [boxes]
    apply congrArg (fun F : Nat → List (Fin (n+1) → Nat) ↦ Call05.verts.flatMap F)
    funext x
    rw [← ih, List.map_map]
    exact List.map_congr_left (fun xs _ ↦ decode_cons x xs n)

/-- Length comparison for two duplicate-free enumerations under a
bijection specified on their members. The map need not be injective
outside the first enumeration. -/
theorem length_of_enumeration_bijection {α β : Type}
    (as : List α) (bs : List β) (f : α → β)
    (ha : as.Nodup) (hb : bs.Nodup)
    (hin : ∀ a ∈ as, f a ∈ bs)
    (hsurj : ∀ b ∈ bs, ∃ a ∈ as, f a = b)
    (hinj : ∀ a ∈ as, ∀ a' ∈ as, f a = f a' → a = a') :
    as.length = bs.length := by
  have hm : (as.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have hp := List.nodup_iff_pairwise_ne.1 ha
    exact (List.pairwise_iff_getElem.2 fun i j hi hj hij ↦ by
      intro he
      exact (List.pairwise_iff_getElem.1 hp i j hi hj hij)
        (hinj _ (List.getElem_mem hi) _ (List.getElem_mem hj) he))
  have hperm : (as.map f).Perm bs := (List.perm_ext_iff_of_nodup hm hb).2 (fun b ↦ by
    rw [List.mem_map]
    exact ⟨fun ⟨a,h,e⟩ ↦ e ▸ hin a h, hsurj b⟩)
  simpa only [List.length_map] using hperm.length_eq

end C173.Call41
