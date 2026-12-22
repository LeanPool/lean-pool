/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.CanonicalCache
public import LeanPool.ErdosNesetril.Certificate.DegreeRecipes

/-! Efficient computation of the verified degree recipe keys. -/

@[expose] public section

namespace EN.Certificate

/-- Use the stored cache when its active size agrees with the requested size. -/
def cacheAt (entry : Sigma MaskCache) (n : Fin 6) : MaskCache n :=
  if h : entry.1 = n then h ▸ entry.2 else maskCache n

/-- Build all six finite mask caches once, then retrieve them by their size. -/
def allMaskCaches : ∀ n : Fin 6, MaskCache n :=
  let entries := Array.ofFn (fun n => (⟨n, maskCache n⟩ : Sigma MaskCache))
  fun n => cacheAt (entries[n.val]'(by simp [entries])) n

theorem allMaskCaches_eq (n : Fin 6) : allMaskCaches n = maskCache n := by
  unfold allMaskCaches
  rw [Array.getElem_ofFn]
  simp [cacheAt]

/-- Build the active extension from its neighbour signature, using cached mask data. -/
def activeExtensionDataFast (K : Pattern) (h : size K ≤ 6) (sig : K.Active → Bool) :
    LabelledPattern ((extendedActiveSize K h).val + 2) :=
  ⟨encodeMaskFast (extendedActiveSize K h) (extendAdj K.data.adjacent sig),
    extendMark K.data.firstMark, extendMark K.data.secondMark, Fin.snoc K.data.leaves 0⟩

theorem activeExtensionDataFast_eq (K : Pattern) (h : size K ≤ 6) (sig : K.Active → Bool) :
    activeExtensionDataFast K h sig = activeExtensionData K h sig := by
  unfold activeExtensionDataFast
  rw [encodeMaskFast_eq]

/-- One canonical key per extension, with the coefficient of the original
pattern equal to one and each extension contributing minus one. -/
def cachedDegreeRecipe (caches : ∀ n : Fin 6, MaskCache n)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active) : Option (List (PatternKey × ℚ)) := do
  let leaf ← cachedSerialize (caches K.val.1) (leafExtensionData K h i)
  let extensions ← (extensionSignatures K i).mapM fun sig =>
    cachedSerialize (caches (extendedActiveSize K h)) (activeExtensionDataFast K h sig.val)
  return (serialize K, 1) :: (leaf, -1) :: extensions.map fun key => (key, -1)

theorem mapM_some_eq {A B : Type*} (xs : List A) (f : A → Option B) (g : A → B)
    (h : ∀ a ∈ xs, f a = some (g a)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [hx, ht]

/-- The cached computation yields the terms of the degree identity
proved in Lean, with an identical multiplicity for each canonical key. -/
theorem cachedDegreeRecipe_eq (K : Pattern) (h : size K ≤ 6) (i : K.Active) :
    cachedDegreeRecipe allMaskCaches K h i =
      some ((degreeRecipe K h i).map fun (K, c) => (serialize K, c)) := by
  unfold cachedDegreeRecipe
  simp only [allMaskCaches_eq]
  have hl : cachedSerialize (maskCache K.val.1) (leafExtensionData K h i) =
      some (serialize (leafExtension K h i)) := by
    unfold leafExtension
    exact cachedSerialize_eq _ _ _ _ _
  have hr (sig : Signatures K i) :
      cachedSerialize (maskCache (extendedActiveSize K h)) (activeExtensionDataFast K h sig.val) =
        some (serialize (activeExtension K h i sig)) := by
    rw [activeExtensionDataFast_eq]
    unfold activeExtension
    exact cachedSerialize_eq _ _ _ _ _
  rw [hl, mapM_some_eq _ _ (fun sig => serialize (activeExtension K h i sig)) (fun s _ => hr s)]
  simp [degreeRecipe, List.map_map, Function.comp_def]

end EN.Certificate
