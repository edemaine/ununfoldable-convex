module

public import Durer.AsymptoticCapBridge
public import Durer.AsymptoticCapBridge.LocalConcavity
public import Durer.AsymptoticCapBridge.LargeTetBridge

import Mathlib.Tactic.Linarith

public section

/-!
# Fast `O(F log F)` Large-Cap Constructors & Propositional Transfer (`Durer.AsymptoticCapBridge.FastCap`)

Replaces all `O(E^2)`, `O(E·F)`, and `O(F^2·E)` brute-force `CapComplex` / `AsymptoticCap` checks
with `O(E + F)` / `O(F log F)` checkers + propositional transfer lemmas proving the EXACT same
`CapComplex` and `= true` hypotheses (`checkNbrs`, `checkPRDistinct`, `checkCapFacesDistinct`,
`checkCapSharedEdgesInt`, `checkEdgeOppOrient`) with ZERO edits to existing cached modules!
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 0: `O(N log N)` Index-Tree Matching & Range-Sharded `Fin` Checks -/

@[expose] def checkIdxTreeMatchGo {α : Type*} [BEq α] (n : ℕ) (f : Fin n → α) : ℕ → List α → Bool
  | _, [] => true
  | k, x :: rest =>
    if h : k < n then (f ⟨k, h⟩ == x) && checkIdxTreeMatchGo n f (k + 1) rest
    else false

@[expose] def checkIdxTreeMatch {α : Type*} [BEq α] (l : List α) (f : Fin l.length → α) : Bool :=
  checkIdxTreeMatchGo l.length f 0 l

private lemma checkIdxTreeMatchGo_sound {α : Type*} [BEq α] [LawfulBEq α]
    (n : ℕ) (f : Fin n → α) :
    ∀ (k : ℕ) (rest : List α),
      checkIdxTreeMatchGo n f k rest = true →
      ∀ (j : ℕ) (hj : j < rest.length) (hkj : k + j < n),
        f ⟨k + j, hkj⟩ = rest[j]'hj
  | _, [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k, x :: rest, h, j, hj, hkj => by
    unfold checkIdxTreeMatchGo at h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j' =>
        have ih := checkIdxTreeMatchGo_sound n f (k + 1) rest h.2 j'
          (Nat.lt_of_succ_lt_succ hj) (by omega)
        have hfin : (⟨k + (j' + 1), hkj⟩ : Fin n) = ⟨k + 1 + j', by omega⟩ := by
          ext; dsimp; omega
        rw [hfin, ih]; rfl
    · exact absurd h Bool.false_ne_true

lemma idxTreeMatch_eq {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (f : Fin l.length → α)
    (h : checkIdxTreeMatch l f = true) (i : Fin l.length) : f i = l[i] := by
  have h1 := checkIdxTreeMatchGo_sound l.length f 0 l h i.val i.isLt (by simp)
  simpa using h1

@[expose] def finRangeSliceGo (n : ℕ) (p : Fin n → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, fuel + 1 =>
    if h : k < n then p ⟨k, h⟩ && finRangeSliceGo n p (k + 1) fuel
    else true

@[expose] def finRangeSlice (n lo hi : ℕ) (p : Fin n → Bool) : Bool :=
  finRangeSliceGo n p lo (hi - lo)

private lemma finRangeSliceGo_sound (n : ℕ) (p : Fin n → Bool) :
    ∀ (fuel k : ℕ), finRangeSliceGo n p k fuel = true →
      ∀ (i : Fin n), k ≤ i.val → i.val < k + fuel → p i = true
  | 0, _, _, _, h1, h2 => by omega
  | fuel + 1, k, h, i, h1, h2 => by
    unfold finRangeSliceGo at h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true] at h
      by_cases hik : i.val = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext hik
        rw [hfin]; exact h.1
      · exact finRangeSliceGo_sound n p fuel (k + 1) h.2 i (by omega) (by omega)
    · rename_i hnk; exfalso; have := i.isLt; omega

lemma finRangeSlice_sound {n lo hi : ℕ} {p : Fin n → Bool}
    (h : finRangeSlice n lo hi p = true) (i : Fin n) (hlo : lo ≤ i.val) (hhi : i.val < hi) :
    p i = true :=
  finRangeSliceGo_sound n p (hi - lo) lo h i hlo (by omega)

lemma finRangeAll_of_slices {n : ℕ} {p : Fin n → Bool}
    (h : ∀ i : Fin n, p i = true) :
    (List.finRange n).all p = true :=
  List.all_eq_true.mpr (fun i _ => h i)

/-! ## Section 0b: True `O(N log N)` Linear-Use `fastSort` & Propositional `msort = fastSort` -/

/-- Linear-use merge helper: avoids calling `.length` on recursive thunks (which causes
`2^d` call-by-name blowup in Lean 4's kernel reducer on `msort`). -/
@[expose] def fastMergeAux {α : Type} (le : α → α → Bool) (x : α) (xs : List α)
    (rec_xs : List α → List α) : List α → List α
  | [] => x :: xs
  | y :: ys => if le x y then x :: rec_xs (y :: ys) else y :: fastMergeAux le x xs rec_xs ys

@[expose] def fastMerge {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => fastMergeAux le x xs (fastMerge le xs) ys

@[expose] def fastMergePairs {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => fastMerge le xs ys :: fastMergePairs le rest

@[expose] def fastMergeAllFuel {α : Type} (le : α → α → Bool) : ℕ → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, runs => runs.flatten
  | fuel + 1, runs => fastMergeAllFuel le fuel (fastMergePairs le runs)

@[expose] def fastSort {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  fastMergeAllFuel le (Nat.log2 l.length + 1) (l.map fun x => [x])

private lemma fastMergeAux_perm {α : Type} (le : α → α → Bool) (x : α) (xs : List α)
    (rec_xs : List α → List α) (hrec : ∀ ys, (rec_xs ys).Perm (xs ++ ys)) :
    ∀ ys : List α, (fastMergeAux le x xs rec_xs ys).Perm (x :: xs ++ ys)
  | [] => by simp [fastMergeAux]
  | y :: ys => by
    unfold fastMergeAux
    split_ifs
    · exact (hrec (y :: ys)).cons x
    · have ih := fastMergeAux_perm le x xs rec_xs hrec ys
      have hmid : (y :: (x :: xs ++ ys)).Perm (x :: xs ++ (y :: ys)) := by
        simpa [List.cons_append] using (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm
      exact (ih.cons y).trans hmid

lemma fastMerge_perm {α : Type} (le : α → α → Bool) :
    ∀ (xs ys : List α), (fastMerge le xs ys).Perm (xs ++ ys)
  | [], ys => by simp [fastMerge]
  | x :: xs, ys => fastMergeAux_perm le x xs (fastMerge le xs) (fastMerge_perm le xs) ys

private lemma fastMergePairs_perm {α : Type} (le : α → α → Bool) :
    ∀ runs : List (List α), (fastMergePairs le runs).flatten.Perm runs.flatten
  | [] => by simp [fastMergePairs]
  | [xs] => by simp [fastMergePairs]
  | xs :: ys :: rest => by
    simp only [fastMergePairs, List.flatten_cons, ← List.append_assoc]
    exact (fastMerge_perm le xs ys).append (fastMergePairs_perm le rest)

private lemma fastMergeAllFuel_perm {α : Type} (le : α → α → Bool) :
    ∀ (fuel : ℕ) (runs : List (List α)), (fastMergeAllFuel le fuel runs).Perm runs.flatten
  | 0, [] => by simp [fastMergeAllFuel]
  | 0, [xs] => by simp [fastMergeAllFuel]
  | 0, _ :: _ :: _ => List.Perm.refl _
  | fuel + 1, [] => by simp [fastMergeAllFuel]
  | fuel + 1, [xs] => by simp [fastMergeAllFuel]
  | fuel + 1, xs :: ys :: rest => by
    simp only [fastMergeAllFuel]
    exact (fastMergeAllFuel_perm le fuel (fastMergePairs le (xs :: ys :: rest))).trans
      (fastMergePairs_perm le (xs :: ys :: rest))

theorem fastSort_perm {α : Type} (le : α → α → Bool) (l : List α) : (fastSort le l).Perm l := by
  have hflat : (l.map fun x => [x]).flatten = l := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  simpa [fastSort, hflat] using fastMergeAllFuel_perm le (Nat.log2 l.length + 1) (l.map fun x => [x])

private lemma fastMergeAux_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (x : α) (xs : List α) (hx : ∀ z ∈ xs, le x z = true)
    (rec_xs : List α → List α)
    (hrec_p : ∀ ys, (rec_xs ys).Perm (xs ++ ys))
    (hrec_s : ∀ ys, ys.Pairwise (fun a b => le a b = true) → (rec_xs ys).Pairwise (fun a b => le a b = true))
    (hxs : xs.Pairwise (fun a b => le a b = true)) :
    ∀ ys : List α, ys.Pairwise (fun a b => le a b = true) →
      (fastMergeAux le x xs rec_xs ys).Pairwise (fun a b => le a b = true)
  | [], _ => by simpa [fastMergeAux] using List.pairwise_cons.mpr ⟨hx, hxs⟩
  | y :: ys, hys => by
    rw [List.pairwise_cons] at hys
    unfold fastMergeAux
    by_cases hxy : le x y = true
    · simp only [hxy, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hrec_s (y :: ys) (List.pairwise_cons.mpr hys)⟩
      have hmem := (hrec_p (y :: ys)).mem_iff.mp hz
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hx z h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hxy
        · exact htrans x y z hxy (hys.1 z h2')
    · have hxy_f : le x y = false := Bool.eq_false_iff.mpr hxy
      have hyx : le y x = true := (htotal x y).resolve_left hxy
      simp only [hxy_f, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, fastMergeAux_pairwise le htotal htrans x xs hx rec_xs hrec_p hrec_s hxs ys hys.2⟩
      have hmem := (fastMergeAux_perm le x xs rec_xs hrec_p ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | h1
      · exact hyx
      · rcases List.mem_append.mp h1 with h2 | h3
        · exact htrans y x z hyx (hx z h2)
        · exact hys.1 z h3

private lemma fastMerge_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (xs ys : List α), xs.Pairwise (fun a b => le a b = true) → ys.Pairwise (fun a b => le a b = true) →
      (fastMerge le xs ys).Pairwise (fun a b => le a b = true)
  | [], ys, _, hys => hys
  | x :: xs, ys, hxs, hys => by
    rw [List.pairwise_cons] at hxs
    exact fastMergeAux_pairwise le htotal htrans x xs hxs.1 (fastMerge le xs)
      (fastMerge_perm le xs) (fun zs hzs => fastMerge_pairwise le htotal htrans xs zs hxs.2 hzs)
      hxs.2 ys hys

private lemma fastMergePairs_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ runs : List (List α), (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      ∀ r ∈ fastMergePairs le runs, r.Pairwise (fun a b => le a b = true)
  | [], _, _, hr => nomatch hr
  | [xs], h, r, hr => by simp [fastMergePairs] at hr; subst hr; exact h _ (by simp)
  | xs :: ys :: rest, h, r, hr => by
    simp only [fastMergePairs, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact fastMerge_pairwise le htotal htrans xs ys (h xs (by simp)) (h ys (by simp))
    · exact fastMergePairs_pairwise le htotal htrans rest (fun s hs => h s (by simp [hs])) r hr'

private lemma fastMergePairs_length {α : Type} (le : α → α → Bool) :
    ∀ runs : List (List α), (fastMergePairs le runs).length = (runs.length + 1) / 2
  | [] => by simp [fastMergePairs]
  | [_] => by simp [fastMergePairs]
  | _ :: _ :: rest => by
    simp only [fastMergePairs, List.length_cons]
    have ih := fastMergePairs_length le rest
    omega

private lemma fastMergeAllFuel_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (runs : List (List α)),
      runs.length ≤ 2 ^ fuel →
      (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      (fastMergeAllFuel le fuel runs).Pairwise (fun a b => le a b = true)
  | 0, [], _, _ => List.Pairwise.nil
  | 0, [xs], _, h => h xs (by simp)
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, [], _, _ => List.Pairwise.nil
  | fuel + 1, [xs], _, h => h xs (by simp)
  | fuel + 1, xs :: ys :: rest, hlen, h => by
    simp only [fastMergeAllFuel]
    apply fastMergeAllFuel_pairwise le htotal htrans fuel (fastMergePairs le (xs :: ys :: rest))
    · rw [fastMergePairs_length]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    · exact fastMergePairs_pairwise le htotal htrans _ h

theorem fastSort_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (l : List α) : (fastSort le l).Pairwise (fun a b => le a b = true) := by
  apply fastMergeAllFuel_pairwise le htotal htrans (Nat.log2 l.length + 1) (l.map fun x => [x])
  · rw [List.length_map, Nat.log2_eq_log_two]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) l.length)
  · intro r hr; rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact List.pairwise_singleton _ _

private lemma mmergeFuel_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (xs ys : List α), xs.length + ys.length ≤ fuel →
      xs.Pairwise (fun a b => le a b = true) → ys.Pairwise (fun a b => le a b = true) →
      (mmergeFuel le fuel xs ys).Pairwise (fun a b => le a b = true)
  | 0, [], [], _, _, _ => List.Pairwise.nil
  | 0, _ :: _, _, hlen, _, _ => by simp at hlen
  | 0, [], _ :: _, hlen, _, _ => by simp at hlen
  | _ + 1, [], ys, _, _, hys => hys
  | _ + 1, x :: xs, [], _, hxs, _ => hxs
  | fuel + 1, x :: xs, y :: ys, hlen, hxs, hys => by
    rw [List.pairwise_cons] at hxs hys
    unfold mmergeFuel
    by_cases hxy : le x y = true
    · simp only [hxy, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, mmergeFuel_pairwise le htotal htrans fuel xs (y :: ys)
        (by simp only [List.length_cons] at hlen ⊢; omega) hxs.2 (List.pairwise_cons.mpr hys)⟩
      have hmem := (mmergeFuel_perm le fuel xs (y :: ys)).mem_iff.mp hz
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hxs.1 z h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hxy
        · exact htrans x y z hxy (hys.1 z h2')
    · have hxy_f : le x y = false := Bool.eq_false_iff.mpr hxy
      have hyx : le y x = true := (htotal x y).resolve_left hxy
      simp only [hxy_f, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, mmergeFuel_pairwise le htotal htrans fuel (x :: xs) ys
        (by simp only [List.length_cons] at hlen ⊢; omega) (List.pairwise_cons.mpr hxs) hys.2⟩
      have hmem := (mmergeFuel_perm le fuel (x :: xs) ys).mem_iff.mp hz
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact hyx
        · exact htrans y x z hyx (hxs.1 z h1')
      · exact hys.1 z h2

private lemma mergePairs_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ runs : List (List α), (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      ∀ r ∈ mergePairs le runs, r.Pairwise (fun a b => le a b = true)
  | [], _, _, hr => nomatch hr
  | [xs], h, r, hr => by simp [mergePairs] at hr; subst hr; exact h _ (by simp)
  | xs :: ys :: rest, h, r, hr => by
    simp only [mergePairs, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact mmergeFuel_pairwise le htotal htrans _ xs ys (Nat.le_refl _) (h xs (by simp)) (h ys (by simp))
    · exact mergePairs_pairwise le htotal htrans rest (fun s hs => h s (by simp [hs])) r hr'

private lemma mergePairs_length {α : Type} (le : α → α → Bool) :
    ∀ runs : List (List α), (mergePairs le runs).length = (runs.length + 1) / 2
  | [] => by simp [mergePairs]
  | [_] => by simp [mergePairs]
  | _ :: _ :: rest => by
    simp only [mergePairs, List.length_cons]
    have ih := mergePairs_length le rest
    omega

private lemma mergeAllFuel_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (runs : List (List α)),
      runs.length ≤ fuel + 1 →
      (∀ r ∈ runs, r.Pairwise (fun a b => le a b = true)) →
      (mergeAllFuel le fuel runs).Pairwise (fun a b => le a b = true)
  | 0, [], _, _ => List.Pairwise.nil
  | 0, [xs], _, h => h xs (by simp)
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, [], _, _ => List.Pairwise.nil
  | fuel + 1, [xs], _, h => h xs (by simp)
  | fuel + 1, xs :: ys :: rest, hlen, h => by
    simp only [mergeAllFuel]
    apply mergeAllFuel_pairwise le htotal htrans fuel (mergePairs le (xs :: ys :: rest))
    · rw [mergePairs_length]; simp only [List.length_cons] at hlen ⊢; omega
    · exact mergePairs_pairwise le htotal htrans _ h

theorem msort_pairwise {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (l : List α) : (msort le l).Pairwise (fun a b => le a b = true) := by
  apply mergeAllFuel_pairwise le htotal htrans l.length (l.map fun x => [x])
  · rw [List.length_map]; omega
  · intro r hr; rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact List.pairwise_singleton _ _

private lemma eq_of_pairwise_perm {α : Type} (R : α → α → Prop)
    (hantisymm : ∀ a b, R a b → R b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => absurd hp.length_eq (by simp)
  | _ :: _, [], _, _, hp => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, h1, h2, hp => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha_in : a ∈ b :: t₂ := hp.mem_iff.mp (by simp)
      have hb_in : b ∈ a :: t₁ := hp.mem_iff.mpr (by simp)
      rcases List.mem_cons.mp ha_in with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb_in with hba | hb'
        · exact hba.symm
        · exact hantisymm a b (h1.1 b hb') (h2.1 a ha')
    subst hab
    exact congrArg (a :: ·) (eq_of_pairwise_perm R hantisymm h1.2 h2.2 (hp.cons_inv))

/-- **Propositional `msort = fastSort`!** Replaces exponential-thunk `Durer.msort` with
linear-use `fastSort` for any total, transitive, antisymmetric Boolean order `le`. -/
theorem msort_eq_fastSort {α : Type} (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (hantisymm : ∀ a b, le a b = true → le b a = true → a = b)
    (l : List α) : msort le l = fastSort le l :=
  eq_of_pairwise_perm (fun a b => le a b = true) hantisymm
    (msort_pairwise le htotal htrans l)
    (fastSort_pairwise le htotal htrans l)
    ((msort_perm le l).trans (fastSort_perm le l).symm)

lemma msort_leNat_eq_fastSort (l : List ℕ) :
    msort (fun a b => decide (a ≤ b)) l = fastSort (fun a b => decide (a ≤ b)) l :=
  msort_eq_fastSort (fun a b => decide (a ≤ b))
    (fun a b => by simp only [decide_eq_true_eq]; omega)
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b h1 h2 => by simp only [decide_eq_true_eq] at h1 h2; omega) l

lemma msort_lePairNat_eq_fastSort (l : List (ℕ × ℕ)) :
    msort lePairNat l = fastSort lePairNat l :=
  msort_eq_fastSort lePairNat
    (fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
      unfold lePairNat ltPairNat
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega)
    (fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ h1 h2 => by
      unfold lePairNat ltPairNat at h1 h2 ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2 ⊢; omega)
    (fun ⟨a1, a2⟩ ⟨b1, b2⟩ h1 h2 => by
      unfold lePairNat ltPairNat at h1 h2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2
      ext <;> dsimp only <;> omega) l

lemma msort_leTriNat_eq_fastSort (l : List (ℕ × ℕ × ℕ)) :
    msort leTriNat l = fastSort leTriNat l :=
  msort_eq_fastSort leTriNat
    (fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
      unfold leTriNat ltTriNat
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega)
    (fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ h1 h2 => by
      unfold leTriNat ltTriNat at h1 h2 ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2 ⊢; omega)
    (fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h1 h2 => by
      unfold leTriNat ltTriNat at h1 h2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2
      simp only [Prod.mk.injEq]; omega) l

/-! ## Section 1: `O(F log F)` Fast `CapComplex` Constructor -/

/-- Fast `O(F log F)` checker for constructing a `CapComplex` using `BitTree`-backed
`faceGet` / `edgeGet` plus witnessed `leftF`, `edgeIdx`, and BFS spanning-tree edge indices. -/
@[expose] def checkFastCapComplex (n nRim : ℕ)
    (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n))
    (faceGet : Fin faces.length → Fin n × Fin n × Fin n)
    (edgeGet : Fin intEdges.length → Fin n × Fin n)
    (leftF : Fin n → Fin n → Fin faces.length)
    (edgeIdx : Fin n → Fin n → Fin intEdges.length)
    (parRim : Fin n → Fin n) (depRim : Fin n → ℕ) (parEdgeIdx : Fin n → Fin intEdges.length)
    (dualPar : Fin faces.length → Fin faces.length) (dualDep : Fin faces.length → ℕ)
    (dualEdgeIdx : Fin faces.length → Fin intEdges.length) : Bool :=
  decide (3 ≤ nRim ∧ nRim ≤ n ∧ 0 < faces.length ∧ intEdges.length = (n - nRim) + faces.length - 1) &&
  checkIdxTreeMatch faces faceGet &&
  checkIdxTreeMatch intEdges edgeGet &&
  intEdges.all (fun e => decide (e.1.val < e.2.val)) &&
  isStrictlySorted ltPairNat (intEdges.map fun e => (e.1.val, e.2.val)) &&
  (List.finRange faces.length).all (fun fi =>
    let f := faceGet fi
    leftF f.1 f.2.1 == fi && leftF f.2.1 f.2.2 == fi && leftF f.2.2 f.1 == fi) &&
  faces.all (fun f => f.1 != f.2.1 && f.2.1 != f.2.2 && f.2.2 != f.1) &&
  intEdges.all (fun e =>
    let f1 := leftF e.1 e.2
    let f2 := leftF e.2 e.1
    (f1 != f2) && hasDirEdgeB (faceGet f1) e.1 e.2 && hasDirEdgeB (faceGet f2) e.2 e.1) &&
  (List.finRange faces.length).all (fun fi =>
    let f := faceGet fi
    let chkV (v w1 w2 : Fin n) : Bool :=
      if v.val < nRim then true
      else
        let i1 := edgeIdx v w1
        let i2 := edgeIdx v w2
        let e1 := edgeGet i1
        let e2 := edgeGet i2
        (i1 != i2) &&
        ((e1.1 == v && e1.2 == w1) || (e1.1 == w1 && e1.2 == v)) &&
        ((e2.1 == v && e2.2 == w2) || (e2.1 == w2 && e2.2 == v))
    chkV f.1 f.2.1 f.2.2 && chkV f.2.1 f.2.2 f.1 && chkV f.2.2 f.1 f.2.1) &&
  (List.finRange n).all (fun u =>
    decide (depRim u ≤ n) &&
    if u.val < nRim then true
    else
      let p := parRim u
      let e := edgeGet (parEdgeIdx u)
      ((e.1 == u && e.2 == p) || (e.1 == p && e.2 == u)) && decide (depRim p < depRim u)) &&
  (List.finRange faces.length).all (fun fi =>
    decide (dualDep fi ≤ faces.length) &&
    if fi.val == 0 then true
    else
      let g := dualPar fi
      let e := edgeGet (dualEdgeIdx fi)
      let f1 := faceGet fi; let f2 := faceGet g
      (fi != g) &&
      ((e.1 == f1.1 || e.1 == f1.2.1 || e.1 == f1.2.2) && (e.2 == f1.1 || e.2 == f1.2.1 || e.2 == f1.2.2)) &&
      ((e.1 == f2.1 || e.1 == f2.2.1 || e.1 == f2.2.2) && (e.2 == f2.1 || e.2 == f2.2.1 || e.2 == f2.2.2)) &&
      decide (dualDep g < dualDep fi))

lemma dirEdge_unique_of_nodup {n : ℕ} :
    ∀ (l : List (Fin n × Fin n × Fin n)),
      (l.flatMap fun (a, b, c) => [(a.val, b.val), (b.val, c.val), (c.val, a.val)]).Nodup →
      ∀ (i j : Fin l.length) (u v : Fin n),
        Durer.Asymptotic.hasDirEdge l[i] u v → Durer.Asymptotic.hasDirEdge l[j] u v → i = j
  | [], _, i, _, _, _, _, _ => Fin.elim0 i
  | f :: tl, hnd, i, j, u, v, hi, hj => by
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    have hmem_f : ∀ {g : Fin n × Fin n × Fin n}, Durer.Asymptotic.hasDirEdge g u v →
        (u.val, v.val) ∈ [(g.1.val, g.2.1.val), (g.2.1.val, g.2.2.val), (g.2.2.val, g.1.val)] := by
      intro g hg; rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        exact hnd.2.2 (u.val, v.val) (hmem_f hi) (u.val, v.val)
          (List.mem_flatMap.mpr ⟨tl[j'], List.getElem_mem j'.isLt, hmem_f hj⟩) rfl
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        exact hnd.2.2 (u.val, v.val) (hmem_f hj) (u.val, v.val)
          (List.mem_flatMap.mpr ⟨tl[i'], List.getElem_mem i'.isLt, hmem_f hi⟩) rfl
      | succ j' =>
        exact congrArg Fin.succ (dirEdge_unique_of_nodup tl hnd.2.1 i' j' u v hi hj)

set_option maxHeartbeats 600000 in
/-- Construct a `CapComplex` in `O(F log F)` from `checkFastCapComplex = true`. -/
@[expose] def mkFastCapComplex (n nRim : ℕ)
    (faces : List (Fin n × Fin n × Fin n))
    (intEdges : List (Fin n × Fin n))
    (faceGet : Fin faces.length → Fin n × Fin n × Fin n)
    (edgeGet : Fin intEdges.length → Fin n × Fin n)
    (leftF : Fin n → Fin n → Fin faces.length)
    (edgeIdx : Fin n → Fin n → Fin intEdges.length)
    (parRim : Fin n → Fin n) (depRim : Fin n → ℕ) (parEdgeIdx : Fin n → Fin intEdges.length)
    (dualPar : Fin faces.length → Fin faces.length) (dualDep : Fin faces.length → ℕ)
    (dualEdgeIdx : Fin faces.length → Fin intEdges.length)
    (hchk : checkFastCapComplex n nRim faces intEdges faceGet edgeGet leftF edgeIdx parRim depRim parEdgeIdx
      dualPar dualDep dualEdgeIdx = true) : CapComplex := by
  classical
  unfold checkFastCapComplex at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbasic, hfg_chk⟩, heg_chk⟩, hlt⟩, hss⟩, hlf_inv⟩, hfdist_v⟩, h2f⟩, hv2e⟩, hrim⟩, hdual⟩ := hchk
  have hfg : ∀ i : Fin faces.length, faceGet i = faces[i] := idxTreeMatch_eq faces faceGet hfg_chk
  have heg : ∀ i : Fin intEdges.length, edgeGet i = intEdges[i] := idxTreeMatch_eq intEdges edgeGet heg_chk
  simp only [hfg, heg] at hlf_inv h2f hv2e hrim hdual
  simp only [decide_eq_true_eq] at hbasic
  obtain ⟨hnRim_ge, hnRim_le, hf_pos, heuler⟩ := hbasic
  have hint_lt : ∀ e ∈ intEdges, e.1 < e.2 := fun e he => of_decide_eq_true (List.all_eq_true.mp hlt e he)
  have hint_nd : intEdges.Nodup :=
    (nodup_of_isStrictlySorted ltPairNat ltPairNat_irrefl ltPairNat_trans _ hss).of_map _
  have hdir_uniq : ∀ (i j : Fin faces.length) (u v : Fin n),
      Durer.Asymptotic.hasDirEdge faces[i] u v → Durer.Asymptotic.hasDirEdge faces[j] u v → i = j := by
    have hlf : ∀ (i : Fin faces.length) (u v : Fin n),
        Durer.Asymptotic.hasDirEdge faces[i] u v → leftF u v = i := by
      intro i u v hd
      have hi := List.all_eq_true.mp hlf_inv i (List.mem_finRange i)
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hi.1.1
      · exact hi.1.2
      · exact hi.2
    intro i j u v hi hj
    exact (hlf i u v hi).symm.trans (hlf j u v hj)
  have hmem_of_dir : ∀ {f : Fin n × Fin n × Fin n} {u v : Fin n},
      hasDirEdgeB f u v = true → edgeInFace (u, v) f := by
    intro f u v hd
    rw [hasDirEdgeB_iff] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
  have hrim_step : ∀ u : Fin n, nRim ≤ u.val →
      primalAdj intEdges u (parRim u) ∧ depRim (parRim u) < depRim u := by
    intro u hu
    have h := List.all_eq_true.mp hrim u (List.mem_finRange u)
    simp only [Bool.and_eq_true, Nat.not_lt.mpr hu, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    refine ⟨?_, h.2.2⟩
    have hmem : intEdges[parEdgeIdx u] ∈ intEdges := List.getElem_mem (parEdgeIdx u).isLt
    rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : intEdges[parEdgeIdx u] = (u, parRim u) := Prod.ext h1 h2
      exact Or.inl (heq ▸ hmem)
    · have heq : intEdges[parEdgeIdx u] = (parRim u, u) := Prod.ext h1 h2
      exact Or.inr (heq ▸ hmem)
  have hrim_conn : ∀ k (u : Fin n), depRim u ≤ k →
      ∃ r : Fin n, r.val < nRim ∧ Relation.ReflTransGen (primalAdj intEdges) u r := by
    intro k; induction k with
    | zero =>
      intro u hu; by_cases hr : u.val < nRim
      · exact ⟨u, hr, Relation.ReflTransGen.refl⟩
      · exfalso; have ⟨_, hlt'⟩ := hrim_step u (Nat.le_of_not_lt hr); omega
    | succ k ih =>
      intro u hu; by_cases hr : u.val < nRim
      · exact ⟨u, hr, Relation.ReflTransGen.refl⟩
      · have ⟨hadj, hlt'⟩ := hrim_step u (Nat.le_of_not_lt hr)
        obtain ⟨r, hr_lt, hpath⟩ := ih (parRim u) (by omega)
        exact ⟨r, hr_lt, Relation.ReflTransGen.head hadj hpath⟩
  have hdual_step : ∀ fi : Fin faces.length, fi.val ≠ 0 →
      dualAdj faces intEdges fi (dualPar fi) ∧ dualDep (dualPar fi) < dualDep fi := by
    intro fi hfi
    have h := List.all_eq_true.mp hdual fi (List.mem_finRange fi)
    have h0 : (fi.val == 0) = false := beq_false_of_ne hfi
    simp only [Bool.and_eq_true, h0, Bool.false_eq_true, ↓reduceIte, bne_iff_ne,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hmf : ∀ {v : Fin n} {f : Fin n × Fin n × Fin n},
        ((v = f.1 ∨ v = f.2.1) ∨ v = f.2.2) → memFace v f := by
      intro v f hm; rcases hm with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    refine ⟨⟨h.2.1.1.1, intEdges[dualEdgeIdx fi], List.getElem_mem _,
      ⟨hmf h.2.1.1.2.1, hmf h.2.1.1.2.2⟩, ⟨hmf h.2.1.2.1, hmf h.2.1.2.2⟩⟩, h.2.2⟩
  have hdual_to0 : ∀ k (fi : Fin faces.length), dualDep fi ≤ k →
      Relation.ReflTransGen (dualAdj faces intEdges) fi ⟨0, hf_pos⟩ := by
    intro k; induction k with
    | zero =>
      intro fi hfi; by_cases h0 : fi.val = 0
      · have hfi0 : fi = ⟨0, hf_pos⟩ := Fin.ext h0
        rw [hfi0]
      · exfalso; have ⟨_, hlt'⟩ := hdual_step fi h0; omega
    | succ k ih =>
      intro fi hfi; by_cases h0 : fi.val = 0
      · have hfi0 : fi = ⟨0, hf_pos⟩ := Fin.ext h0
        rw [hfi0]
      · have ⟨hadj, hlt'⟩ := hdual_step fi h0
        exact Relation.ReflTransGen.head hadj (ih (dualPar fi) (by omega))
  have hdual_symm : ∀ {a b : Fin faces.length},
      Relation.ReflTransGen (dualAdj faces intEdges) a b →
      Relation.ReflTransGen (dualAdj faces intEdges) b a := by
    intro a b h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ c _ hbc ih =>
      rcases hbc with ⟨hne, e, he, h1, h2⟩
      exact Relation.ReflTransGen.head ⟨hne.symm, e, he, h2, h1⟩ ih
  refine
    { n := n
      nRim := nRim
      faces := faces
      intEdges := intEdges
      nRim_ge := hnRim_ge
      nRim_le := hnRim_le
      faces_nonempty := hf_pos
      euler := heuler
      intEdges_lt := hint_lt
      intEdges_nodup := hint_nd
      edge_two_faces := fun k => by
        let e := intEdges[k]
        have he : e ∈ intEdges := List.getElem_mem k.isLt
        have hne_e : e.1 ≠ e.2 := ne_of_lt (hint_lt e he)
        have hc := List.all_eq_true.mp h2f e he
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        let i1 := leftF e.1 e.2
        let i2 := leftF e.2 e.1
        have hd1 : Durer.Asymptotic.hasDirEdge faces[i1] e.1 e.2 := (hasDirEdgeB_iff _ _ _).mp hc.1.2
        have hd2 : Durer.Asymptotic.hasDirEdge faces[i2] e.2 e.1 := (hasDirEdgeB_iff _ _ _).mp hc.2
        have hset : (Finset.univ.filter fun i : Fin faces.length => edgeInFace e faces[i]) = {i1, i2} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hmem
            rcases hmem.1 with h1 | h1 | h1 <;> rcases hmem.2 with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) hne_e
            · exact Or.inl (hdir_uniq i i1 e.1 e.2 (Or.inl ⟨h1.symm, h2.symm⟩) hd1)
            · exact Or.inr (hdir_uniq i i2 e.2 e.1 (Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)) hd2)
            · exact Or.inr (hdir_uniq i i2 e.2 e.1 (Or.inl ⟨h2.symm, h1.symm⟩) hd2)
            · exact absurd (h1.trans h2.symm) hne_e
            · exact Or.inl (hdir_uniq i i1 e.1 e.2 (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)) hd1)
            · exact Or.inl (hdir_uniq i i1 e.1 e.2 (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)) hd1)
            · exact Or.inr (hdir_uniq i i2 e.2 e.1 (Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)) hd2)
            · exact absurd (h1.trans h2.symm) hne_e
          · rintro (rfl | rfl)
            · exact hmem_of_dir hc.1.2
            · have h := hmem_of_dir hc.2; exact ⟨h.2, h.1⟩
        rw [hset, Finset.card_pair hc.1.1]
      intVert_two_edges_in_face := fun fi v hv_int hv_mem => by
        have h := List.all_eq_true.mp hv2e fi (List.mem_finRange fi)
        simp only [Bool.and_eq_true] at h
        have hfv := List.all_eq_true.mp hfdist_v faces[fi] (List.getElem_mem fi.isLt)
        simp only [Bool.and_eq_true, bne_iff_ne] at hfv
        have hedge_eq_of_unordered : ∀ (k1 k2 : Fin intEdges.length) (a b : Fin n),
            ((intEdges[k1].1 = a ∧ intEdges[k1].2 = b) ∨ (intEdges[k1].1 = b ∧ intEdges[k1].2 = a)) →
            ((intEdges[k2].1 = a ∧ intEdges[k2].2 = b) ∨ (intEdges[k2].1 = b ∧ intEdges[k2].2 = a)) →
            k1 = k2 := by
          intro k1 k2 a b h1 h2
          have hlt1 := hint_lt intEdges[k1] (List.getElem_mem k1.isLt)
          have hlt2 := hint_lt intEdges[k2] (List.getElem_mem k2.isLt)
          have heq_e : intEdges[k1] = intEdges[k2] := by
            rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases h2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
            · exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
            · rw [h11, h12] at hlt1; rw [h21, h22] at hlt2; exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
            · rw [h11, h12] at hlt1; rw [h21, h22] at hlt2; exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
            · exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
          exact (List.nodup_iff_injective_getElem.mp hint_nd) (by simpa using heq_e)
        have hstep : ∀ {u w1 w2 : Fin n},
            (∀ x, memFace x faces[fi] ↔ x = u ∨ x = w1 ∨ x = w2) →
            nRim ≤ u.val →
            (if u.val < nRim then true else
              let i1 := edgeIdx u w1; let i2 := edgeIdx u w2
              let e1 := intEdges[i1]; let e2 := intEdges[i2]
              (i1 != i2) && ((e1.1 == u && e1.2 == w1) || (e1.1 == w1 && e1.2 == u)) &&
              ((e2.1 == u && e2.2 == w2) || (e2.1 == w2 && e2.2 == u))) = true →
            (Finset.univ.filter fun k : Fin intEdges.length =>
              memEdge u intEdges[k] ∧ edgeInFace intEdges[k] faces[fi]).card = 2 := by
          intro u w1 w2 hiff hu_int hc
          simp only [Nat.not_lt.mpr hu_int, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
            Bool.or_eq_true, beq_iff_eq] at hc
          let i1 := edgeIdx u w1
          let i2 := edgeIdx u w2
          have hset : (Finset.univ.filter fun k : Fin intEdges.length =>
              memEdge u intEdges[k] ∧ edgeInFace intEdges[k] faces[fi]) = {i1, i2} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hm_u, hm_f1, hm_f2⟩
              have hne_k : intEdges[k].1 ≠ intEdges[k].2 := ne_of_lt (hint_lt intEdges[k] (List.getElem_mem k.isLt))
              rcases hm_u with h1 | h2
              · have h2f := (hiff intEdges[k].2).mp hm_f2
                rcases h2f with heq | heq | heq
                · exact absurd (h1.symm.trans heq.symm) hne_k
                · exact Or.inl (hedge_eq_of_unordered k i1 u w1 (Or.inl ⟨h1.symm, heq⟩) hc.1.2)
                · exact Or.inr (hedge_eq_of_unordered k i2 u w2 (Or.inl ⟨h1.symm, heq⟩) hc.2)
              · have h1f := (hiff intEdges[k].1).mp hm_f1
                rcases h1f with heq | heq | heq
                · exact absurd (heq.trans h2) hne_k
                · exact Or.inl (hedge_eq_of_unordered k i1 u w1 (Or.inr ⟨heq, h2.symm⟩) hc.1.2)
                · exact Or.inr (hedge_eq_of_unordered k i2 u w2 (Or.inr ⟨heq, h2.symm⟩) hc.2)
            · rintro (rfl | rfl)
              · rcases hc.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨Or.inl h1.symm, (hiff _).mpr (Or.inl h1), (hiff _).mpr (Or.inr (Or.inl h2))⟩
                · exact ⟨Or.inr h2.symm, (hiff _).mpr (Or.inr (Or.inl h1)), (hiff _).mpr (Or.inl h2)⟩
              · rcases hc.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨Or.inl h1.symm, (hiff _).mpr (Or.inl h1), (hiff _).mpr (Or.inr (Or.inr h2))⟩
                · exact ⟨Or.inr h2.symm, (hiff _).mpr (Or.inr (Or.inr h1)), (hiff _).mpr (Or.inl h2)⟩
          rw [hset, Finset.card_pair hc.1.1]
        rcases hv_mem with rfl | rfl | rfl
        · exact hstep (fun x => by simp [memFace]) hv_int h.1.1
        · exact hstep (fun x => by simp [memFace]; tauto) hv_int h.1.2
        · exact hstep (fun x => by simp [memFace]; tauto) hv_int h.2
      int_connected_to_rim := fun v => by
        have hv := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hrim v (List.mem_finRange v))
        exact hrim_conn n v (of_decide_eq_true hv.1)
      dual_connected := fun i j => by
        have hi := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdual i (List.mem_finRange i))
        have hj := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdual j (List.mem_finRange j))
        exact (hdual_to0 faces.length i (of_decide_eq_true hi.1)).trans
          (hdual_symm (hdual_to0 faces.length j (of_decide_eq_true hj.1))) }

/-! ## Section 2: `O(E log E)` `checkNbrsFast` → `checkNbrs = true` -/

private lemma listNodup_of_nodup {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.Nodup → listNodup l = true
  | [], _ => rfl
  | a :: tl, h => by
    rw [List.nodup_cons] at h
    unfold listNodup
    rw [Bool.and_eq_true]
    exact ⟨by rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hc; exact h.1 (List.contains_iff_mem.mp hc),
           listNodup_of_nodup tl h.2⟩

/-- Zero-sorting `O(E log E)` neighbor-table verifier using `edgeGet` + `edgeIdx`. -/
@[expose] def checkNbrsFast (C : CapComplex)
    (edgeGet : Fin C.intEdges.length → Fin C.n × Fin C.n)
    (edgeIdx : Fin C.n → Fin C.n → Fin C.intEdges.length)
    (nbrs : Fin C.n → List (Fin C.n)) : Bool :=
  (List.finRange C.n).all (fun u => isStrictlySorted (fun a b => decide (a < b)) ((nbrs u).map Fin.val)) &&
  (List.finRange C.n).all (fun u => (nbrs u).all fun v =>
    let e := edgeGet (edgeIdx u v)
    (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) &&
  C.intEdges.all (fun e => (nbrs e.1).contains e.2 && (nbrs e.2).contains e.1)

/-- Propositional transfer from zero-sorting `checkNbrsFast` to `checkNbrs C nbrs = true`! -/
theorem checkNbrs_of_fast (C : CapComplex)
    (edgeGet : Fin C.intEdges.length → Fin C.n × Fin C.n)
    (edgeIdx : Fin C.n → Fin C.n → Fin C.intEdges.length)
    (nbrs : Fin C.n → List (Fin C.n))
    (heg : checkIdxTreeMatch C.intEdges edgeGet = true)
    (hf : checkNbrsFast C edgeGet edgeIdx nbrs = true) : checkNbrs C nbrs = true := by
  have heq : ∀ i, edgeGet i = C.intEdges[i] := idxTreeMatch_eq C.intEdges edgeGet heg
  unfold checkNbrsFast at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨hsort, hsub⟩, hsup⟩ := hf
  unfold checkNbrs
  rw [List.all_eq_true]
  intro z _
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem]
  refine ⟨⟨?_, fun w hw => ?_⟩, fun e he => ?_⟩
  · have hs := List.all_eq_true.mp hsort z (List.mem_finRange z)
    have hnd_val : ((nbrs z).map Fin.val).Nodup :=
      nodup_of_isStrictlySorted (fun a b : ℕ => decide (a < b))
        (fun a => decide_eq_false (Nat.lt_irrefl a))
        (fun _ _ _ h1 h2 => decide_eq_true (Nat.lt_trans (of_decide_eq_true h1) (of_decide_eq_true h2))) _ hs
    exact listNodup_of_nodup (nbrs z) (hnd_val.of_map Fin.val)
  · have hzw := List.all_eq_true.mp (List.all_eq_true.mp hsub z (List.mem_finRange z)) w hw
    rw [heq] at hzw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hzw
    exact ⟨C.intEdges[edgeIdx z w], List.getElem_mem (edgeIdx z w).isLt, hzw⟩
  · have he_ok := List.all_eq_true.mp hsup e he
    simp only [Bool.and_eq_true, List.contains_iff_mem] at he_ok
    constructor
    · by_cases h1 : e.1 = z
      · right; subst h1; exact he_ok.1
      · left; exact beq_false_of_ne h1
    · by_cases h2 : e.2 = z
      · right; subst h2; exact he_ok.2
      · left; exact beq_false_of_ne h2

/-! ## Section 3: Zero-Sorting `O(n)` `checkPRDistinctFast` → `checkPRDistinct = true` -/

/-- Exact lexicographic strict comparison on `RawRat × RawRat` (zero-GCD!). -/
@[expose] def ltPRRaw (p q : RawRat × RawRat) : Bool :=
  RawRat.ltB p.1 q.1 || (RawRat.eqB p.1 q.1 && RawRat.ltB p.2 q.2)

/-- Zero-sorting `O(n)` distinctness check for `PR` using a pre-sorted vertex permutation `order`. -/
@[expose] def checkPRDistinctFast {n : ℕ} (PR : Fin n → RawRat × RawRat) (order : List (Fin n)) : Bool :=
  (List.finRange n).all (fun v => decide (0 < (PR v).1.2 ∧ 0 < (PR v).2.2)) &&
  (order.length == n) &&
  isStrictlySorted (fun u v => ltPRRaw (PR u) (PR v)) order

/-- Propositional transfer from zero-sorting `checkPRDistinctFast` to `checkPRDistinct PR = true`! -/
theorem checkPRDistinct_of_fast {n : ℕ} (PR : Fin n → RawRat × RawRat) (order : List (Fin n))
    (hf : checkPRDistinctFast PR order = true) : checkPRDistinct PR = true := by
  unfold checkPRDistinctFast at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨hden, hlen⟩, hss⟩ := hf
  have hlt_R : ∀ u v : Fin n, ltPRRaw (PR u) (PR v) = true →
      (PR u).1.toR < (PR v).1.toR ∨ ((PR u).1.toR = (PR v).1.toR ∧ (PR u).2.toR < (PR v).2.toR) := by
    intro u v h
    unfold ltPRRaw at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl (RawRat.ltB_sound h1)
    · exact Or.inr ⟨RawRat.eqB_sound h1, RawRat.ltB_sound h2⟩
  have hord_ne : ∀ l : List (Fin n), isStrictlySorted (fun u v => ltPRRaw (PR u) (PR v)) l = true →
      ∀ (i j : Fin l.length), i.val < j.val →
        (PR l[i]).1.toR < (PR l[j]).1.toR ∨ ((PR l[i]).1.toR = (PR l[j]).1.toR ∧ (PR l[i]).2.toR < (PR l[j]).2.toR) := by
    intro l; induction l with
    | nil => intro _ i; exact Fin.elim0 i
    | cons a tl ih =>
      intro hs i j hij
      cases tl with
      | nil => have := i.isLt; have := j.isLt; simp at *
      | cons b rest =>
        simp only [isStrictlySorted, Bool.and_eq_true] at hs
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' =>
            cases j' using Fin.cases with
            | zero => exact hlt_R a b hs.1
            | succ j'' =>
              have h1 := hlt_R a b hs.1
              have h2 := ih hs.2 ⟨0, by simp⟩ ⟨j''.val + 1, by simp⟩ (by simp)
              rcases h1 with h1a | ⟨h1a, h1b⟩ <;> rcases h2 with h2a | ⟨h2a, h2b⟩
              · exact Or.inl (lt_trans h1a h2a)
              · exact Or.inl (h2a ▸ h1a)
              · exact Or.inl (h1a.symm ▸ h2a)
              · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' => exact ih hs.2 i' j' (by simpa using hij)
  have hord_nd : order.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · have h := hord_ne order hss i j hlt
      simp only [Fin.getElem_fin, hij] at h
      rcases h with h1 | ⟨_, h2⟩ <;> linarith
    · have h := hord_ne order hss j i hlt
      simp only [Fin.getElem_fin, hij] at h
      rcases h with h1 | ⟨_, h2⟩ <;> linarith
  have hall_mem : ∀ v : Fin n, v ∈ order := by
    have hcard : order.toFinset.card = Fintype.card (Fin n) := by
      rw [List.toFinset_card_of_nodup hord_nd, hlen, Fintype.card_fin]
    have heq_univ : order.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro v
    exact List.mem_toFinset.mp (heq_univ ▸ Finset.mem_univ v)
  unfold checkPRDistinct
  rw [List.all_eq_true]; intro u _; rw [List.all_eq_true]; intro v _
  by_cases huv : u.val < v.val
  · simp only [huv, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff]
    by_contra hboth
    push Not at hboth
    have heq1 : RawRat.eqB (PR u).1 (PR v).1 = true := Bool.eq_true_of_not_eq_false hboth.1
    have heq2 : RawRat.eqB (PR u).2 (PR v).2 = true := Bool.eq_true_of_not_eq_false hboth.2
    have hR1 := RawRat.eqB_sound heq1
    have hR2 := RawRat.eqB_sound heq2
    obtain ⟨iu, hiu, hgu⟩ := List.mem_iff_getElem.mp (hall_mem u)
    obtain ⟨iv, hiv, hgv⟩ := List.mem_iff_getElem.mp (hall_mem v)
    have hne_i : iu ≠ iv := by
      intro heq; subst heq; rw [hgu] at hgv
      exact (Nat.ne_of_lt huv) (congrArg Fin.val hgv)
    rcases lt_or_gt_of_ne hne_i with hlt | hlt
    · have h := hord_ne order hss ⟨iu, hiu⟩ ⟨iv, hiv⟩ hlt
      simp only [Fin.getElem_fin, hgu, hgv] at h
      rcases h with h1 | ⟨_, h2⟩ <;> linarith
    · have h := hord_ne order hss ⟨iv, hiv⟩ ⟨iu, hiu⟩ hlt
      simp only [Fin.getElem_fin, hgu, hgv] at h
      rcases h with h1 | ⟨_, h2⟩ <;> linarith
  · simp [huv]

/-! ## Section 4: Zero-Compute Propositional Proofs of `checkCapFacesDistinct`, `checkCapSharedEdgesInt`, `checkEdgeOppOrient` -/

private lemma dirEdge_unique_of_mesh {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (hmesh : checkCapTriangulationMesh C nbrs = true) :
    (∀ (i j : C.FaceIdx) (u v : Fin C.n),
      Durer.Asymptotic.hasDirEdge C.faces[i] u v → Durer.Asymptotic.hasDirEdge C.faces[j] u v → i = j) ∧
    (∀ (i : C.FaceIdx) (u v : Fin C.n),
      Durer.Asymptotic.hasDirEdge C.faces[i] u v →
      ¬ ((u.val = 1 ∧ v.val = 0) ∨ (u.val = 2 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2))) ∧
    (∀ (i : C.FaceIdx) (u v : Fin C.n),
      Durer.Asymptotic.hasDirEdge C.faces[i] u v →
      (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨ v ∈ nbrs u) := by
  unfold checkCapTriangulationMesh at hmesh
  simp only [Bool.and_eq_true, beq_iff_eq] at hmesh
  obtain ⟨⟨⟨⟨hnRim3, hss⟩, hms⟩, _⟩, hnbrCov⟩ := hmesh
  have hnd_all : (capFwdEdgesNat C ++ [(1, 0), (2, 1), (0, 2)]).Nodup := by
    have hnd_s : (msort lePairNat (capFwdEdgesNat C ++ [(1, 0), (2, 1), (0, 2)])).Nodup :=
      nodup_of_isStrictlySorted ltPairNat ltPairNat_irrefl ltPairNat_trans _ hss
    exact (msort_perm lePairNat (capFwdEdgesNat C ++ [(1, 0), (2, 1), (0, 2)])).nodup_iff.mp hnd_s
  have hnd_fwd : (capFwdEdgesNat C).Nodup := (List.nodup_append.mp hnd_all).1
  have hdisj_rim : ∀ x ∈ capFwdEdgesNat C, ∀ y ∈ ([(1, 0), (2, 1), (0, 2)] : List (ℕ × ℕ)), x ≠ y :=
    (List.nodup_append.mp hnd_all).2.2
  have hmem_fwd : ∀ (i : C.FaceIdx) (u v : Fin C.n),
      Durer.Asymptotic.hasDirEdge C.faces[i] u v → (u.val, v.val) ∈ capFwdEdgesNat C := by
    intro i u v hd
    unfold capFwdEdgesNat
    rw [List.mem_flatMap]
    refine ⟨C.faces[i], List.getElem_mem i.isLt, ?_⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine ⟨dirEdge_unique_of_nodup C.faces hnd_fwd, ?_, ?_⟩
  · intro i u v hd hrim
    have hm := hdisj_rim (u.val, v.val) (hmem_fwd i u v hd) (u.val, v.val)
    rcases hrim with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hm (by simp [h1, h2]) rfl
  · intro i u v hd
    have hc := List.all_eq_true.mp hnbrCov C.faces[i] (List.getElem_mem i.isLt)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hc.1.1 with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hc.1.2 with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hc.2 with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

private lemma face_verts_distinct_of_pos {C : CapComplex} {PR : Fin C.n → RawRat × RawRat}
    (hden : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2)
    (hpos : checkFacesPosRaw C PR = true) (i : C.FaceIdx) :
    C.faces[i].1 ≠ C.faces[i].2.1 ∧ C.faces[i].2.1 ≠ C.faces[i].2.2 ∧ C.faces[i].2.2 ≠ C.faces[i].1 := by
  have hp := RawRat.pos_sound (List.all_eq_true.mp hpos i (List.mem_finRange i))
  rw [det2Raw_toR (hden _).1 (hden _).2 (hden _).1 (hden _).2 (hden _).1 (hden _).2] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq] at hp; linarith
  · intro heq; rw [heq] at hp; linarith
  · intro heq; rw [heq] at hp; linarith

/-- Zero-compute propositional proof of `checkCapFacesDistinct C = true` from `hmesh` + `hpos`! -/
theorem checkCapFacesDistinct_of_pos_mesh {C : CapComplex} {PR : Fin C.n → RawRat × RawRat}
    {ZR : Fin C.n → RawRat} {nbrs : Fin C.n → List (Fin C.n)}
    (hden : checkRawDenPos PR ZR = true) (hpos : checkFacesPosRaw C PR = true)
    (hmesh : checkCapTriangulationMesh C nbrs = true) :
    checkCapFacesDistinct C = true := by
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 := fun v => by
    have h := of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
    exact ⟨h.1, h.2.1⟩
  have huniq := (dirEdge_unique_of_mesh hmesh).1
  unfold checkCapFacesDistinct
  rw [List.all_eq_true]; intro fi _; rw [List.all_eq_true]; intro fj _
  by_cases hij : fi.val < fj.val
  · simp only [hij, ↓reduceIte, Bool.not_eq_true']
    by_contra hne_f
    have hsame : _ = true := Bool.eq_true_of_not_eq_false hne_f
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsame
    have hdi := face_verts_distinct_of_pos hden' hpos fi
    have hpi := RawRat.pos_sound (List.all_eq_true.mp hpos fi (List.mem_finRange fi))
    have hpj := RawRat.pos_sound (List.all_eq_true.mp hpos fj (List.mem_finRange fj))
    rw [det2Raw_toR (hden' _).1 (hden' _).2 (hden' _).1 (hden' _).2 (hden' _).1 (hden' _).2] at hpi hpj
    have hne_ij : fi ≠ fj := fun e => Nat.ne_of_lt hij (congrArg Fin.val e)
    obtain ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, _⟩, _⟩, _⟩ := hsame
    rcases ha1 with (h1 | h1) | h1 <;> rcases ha2 with (h2 | h2) | h2 <;> rcases ha3 with (h3 | h3) | h3
    all_goals first
      | exact hdi.1 (h1.trans h2.symm)
      | exact hdi.2.1 (h2.trans h3.symm)
      | exact hdi.2.2 (h3.trans h1.symm)
      | exact hne_ij (huniq fi fj C.faces[fi].1 C.faces[fi].2.1 (Or.inl ⟨rfl, rfl⟩) (by rw [h1, h2]; exact Or.inl ⟨rfl, rfl⟩))
      | exact hne_ij (huniq fi fj C.faces[fi].1 C.faces[fi].2.1 (Or.inl ⟨rfl, rfl⟩) (by rw [h1, h2]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact hne_ij (huniq fi fj C.faces[fi].1 C.faces[fi].2.1 (Or.inl ⟨rfl, rfl⟩) (by rw [h1, h2]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)))
      | (rw [h1, h2, h3] at hpi; linarith)
  · simp [hij]

/-- Zero-compute propositional proof of `checkCapSharedEdgesInt C = true` from `hmesh` + `hnbrs` + `hpos`! -/
theorem checkCapSharedEdgesInt_of_mesh {C : CapComplex} {PR : Fin C.n → RawRat × RawRat}
    {ZR : Fin C.n → RawRat} {nbrs : Fin C.n → List (Fin C.n)}
    (hden : checkRawDenPos PR ZR = true) (hpos : checkFacesPosRaw C PR = true)
    (hmesh : checkCapTriangulationMesh C nbrs = true)
    (hnbrs : checkNbrs C nbrs = true) :
    checkCapSharedEdgesInt C = true := by
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 := fun v => by
    have h := of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
    exact ⟨h.1, h.2.1⟩
  obtain ⟨huniq, hno_rev, hnbr_cov⟩ := dirEdge_unique_of_mesh hmesh
  have hnbr_to_int : ∀ u v : Fin C.n, v ∈ nbrs u →
      (let lo := if u.val < v.val then u.val else v.val
       let hi := if u.val < v.val then v.val else u.val
       C.intEdges.any fun e => e.1.val == lo && e.2.val == hi) = true := by
    intro u v hv
    unfold checkNbrs at hnbrs
    have hu := List.all_eq_true.mp hnbrs u (List.mem_finRange u)
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
    obtain ⟨e, he, hcase⟩ := hu.1.2 v hv
    have hlt := C.intEdges_lt e he
    rw [List.any_eq_true]
    refine ⟨e, he, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h : e.1.val < e.2.val := hlt
      simp [h]
    · have h : ¬ (e.2.val < e.1.val) := Nat.not_lt.mpr (Nat.le_of_lt hlt)
      simp [h]
  have hshared_pair : ∀ (i j : C.FaceIdx), i ≠ j → ∀ (u v : Fin C.n),
      Durer.Asymptotic.hasDirEdge C.faces[i] u v → memFace u C.faces[j] → memFace v C.faces[j] →
      (let lo := if u.val < v.val then u.val else v.val
       let hi := if u.val < v.val then v.val else u.val
       C.intEdges.any fun e => e.1.val == lo && e.2.val == hi) = true := by
    intro i j hij u v hdi hu hv
    have huv_ne : u ≠ v := by
      have hd := face_verts_distinct_of_pos hden' hpos i
      rcases hdi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd.1
      · exact hd.2.1
      · exact hd.2.2
    have hdj : Durer.Asymptotic.hasDirEdge C.faces[j] u v ∨ Durer.Asymptotic.hasDirEdge C.faces[j] v u := by
      rcases hu with rfl | rfl | rfl <;> rcases hv with h | h | h
      · exact absurd h.symm huv_ne
      · exact Or.inl (Or.inl ⟨rfl, h.symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, rfl⟩))
      · exact Or.inr (Or.inl ⟨h.symm, rfl⟩)
      · exact absurd h.symm huv_ne
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, h.symm⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, h.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h.symm, rfl⟩))
      · exact absurd h.symm huv_ne
    have hvu : Durer.Asymptotic.hasDirEdge C.faces[j] v u :=
      hdj.resolve_left (fun h => hij (huniq i j u v hdi h))
    rcases hnbr_cov i u v hdi with h01 | h12 | h20 | hv_nbr
    · exfalso; exact hno_rev j v u hvu (Or.inl ⟨h01.2, h01.1⟩)
    · exfalso; exact hno_rev j v u hvu (Or.inr (Or.inl ⟨h12.2, h12.1⟩))
    · exfalso; exact hno_rev j v u hvu (Or.inr (Or.inr ⟨h20.2, h20.1⟩))
    · exact hnbr_to_int u v hv_nbr
  have hgo : ∀ (k : ℕ) (hk : k ≤ C.faces.length),
      checkFacePairsSharedEdges C.intEdges (C.faces.drop k) = true := by
    intro k
    induction hrem : C.faces.length - k generalizing k with
    | zero =>
      intro hk
      have hge : C.faces.length ≤ k := by omega
      rw [List.drop_eq_nil_of_le hge]; rfl
    | succ r ih =>
      intro hk
      have hk_lt : k < C.faces.length := by omega
      rw [List.drop_eq_getElem_cons hk_lt]
      unfold checkFacePairsSharedEdges
      rw [Bool.and_eq_true]
      refine ⟨?_, ih (k + 1) (by omega) (by omega)⟩
      rw [List.all_eq_true]
      intro fj hfj
      obtain ⟨off, hoff, rfl⟩ := List.mem_iff_getElem.mp hfj
      have hj_lt : k + 1 + off < C.faces.length := by
        simp only [List.length_drop] at hoff; omega
      have hfj_eq : (C.faces.drop (k + 1))[off]'hoff = C.faces[k + 1 + off]'hj_lt := by simp
      rw [hfj_eq]
      have hne_idx : (⟨k, hk_lt⟩ : C.FaceIdx) ≠ ⟨k + 1 + off, hj_lt⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hmem_of_b : ∀ (w : Fin C.n),
          (w.val == C.faces[k + 1 + off].1.val || w.val == C.faces[k + 1 + off].2.1.val ||
           w.val == C.faces[k + 1 + off].2.2.val) = true → memFace w C.faces[k + 1 + off] := by
        intro w hw; simp only [Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with (h | h) | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases h : ((C.faces[k].1.val == C.faces[k + 1 + off].1.val || C.faces[k].1.val == C.faces[k + 1 + off].2.1.val || C.faces[k].1.val == C.faces[k + 1 + off].2.2.val) &&
            (C.faces[k].2.1.val == C.faces[k + 1 + off].1.val || C.faces[k].2.1.val == C.faces[k + 1 + off].2.1.val || C.faces[k].2.1.val == C.faces[k + 1 + off].2.2.val)) = true
        · right; rw [Bool.and_eq_true] at h
          exact hshared_pair ⟨k, hk_lt⟩ ⟨k + 1 + off, hj_lt⟩ hne_idx _ _ (Or.inl ⟨rfl, rfl⟩) (hmem_of_b _ h.1) (hmem_of_b _ h.2)
        · left; exact Bool.eq_false_iff.mpr h
      · by_cases h : ((C.faces[k].2.1.val == C.faces[k + 1 + off].1.val || C.faces[k].2.1.val == C.faces[k + 1 + off].2.1.val || C.faces[k].2.1.val == C.faces[k + 1 + off].2.2.val) &&
            (C.faces[k].2.2.val == C.faces[k + 1 + off].1.val || C.faces[k].2.2.val == C.faces[k + 1 + off].2.1.val || C.faces[k].2.2.val == C.faces[k + 1 + off].2.2.val)) = true
        · right; rw [Bool.and_eq_true] at h
          exact hshared_pair ⟨k, hk_lt⟩ ⟨k + 1 + off, hj_lt⟩ hne_idx _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hmem_of_b _ h.1) (hmem_of_b _ h.2)
        · left; exact Bool.eq_false_iff.mpr h
      · by_cases h : ((C.faces[k].2.2.val == C.faces[k + 1 + off].1.val || C.faces[k].2.2.val == C.faces[k + 1 + off].2.1.val || C.faces[k].2.2.val == C.faces[k + 1 + off].2.2.val) &&
            (C.faces[k].1.val == C.faces[k + 1 + off].1.val || C.faces[k].1.val == C.faces[k + 1 + off].2.1.val || C.faces[k].1.val == C.faces[k + 1 + off].2.2.val)) = true
        · right; rw [Bool.and_eq_true] at h
          exact hshared_pair ⟨k, hk_lt⟩ ⟨k + 1 + off, hj_lt⟩ hne_idx _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) (hmem_of_b _ h.1) (hmem_of_b _ h.2)
        · left; exact Bool.eq_false_iff.mpr h
  simpa [checkCapSharedEdgesInt] using hgo 0 (Nat.zero_le _)

/-- Zero-compute propositional proof of `checkEdgeOppOrient C = true` from `hmesh` + `hnbrs` + `hleftF` + `hpos`! -/
theorem checkEdgeOppOrient_of_mesh {C : CapComplex} {PR : Fin C.n → RawRat × RawRat}
    {ZR : Fin C.n → RawRat} {nbrs : Fin C.n → List (Fin C.n)}
    {leftF : Fin C.n → Fin C.n → Fin C.faces.length}
    (hden : checkRawDenPos PR ZR = true) (hpos : checkFacesPosRaw C PR = true)
    (hmesh : checkCapTriangulationMesh C nbrs = true)
    (hnbrs : checkNbrs C nbrs = true)
    (hleftF : checkLeftF C nbrs leftF = true) :
    checkEdgeOppOrient C = true := by
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 := fun v => by
    have h := of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
    exact ⟨h.1, h.2.1⟩
  have huniq := (dirEdge_unique_of_mesh hmesh).1
  unfold checkEdgeOppOrient
  rw [List.all_eq_true]
  intro e he
  have hlt : e.1 < e.2 := C.intEdges_lt e he
  have hne : e.1 ≠ e.2 := ne_of_lt hlt
  have h12 : e.2 ∈ nbrs e.1 := by
    unfold checkNbrs at hnbrs
    have h := List.all_eq_true.mp hnbrs e.1 (List.mem_finRange e.1)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at h
    rcases (h.2 e he).1 with hne' | hm
    · simp at hne'
    · exact hm
  have h21 : e.1 ∈ nbrs e.2 := by
    unfold checkNbrs at hnbrs
    have h := List.all_eq_true.mp hnbrs e.2 (List.mem_finRange e.2)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at h
    rcases (h.2 e he).2 with hne' | hm
    · simp at hne'
    · exact hm
  let i1 : C.FaceIdx := leftF e.1 e.2
  let i2 : C.FaceIdx := leftF e.2 e.1
  have hd1B : hasDirEdgeB C.faces[i1] e.1 e.2 = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hleftF e.1 (List.mem_finRange e.1)) e.2 h12
  have hd2B : hasDirEdgeB C.faces[i2] e.2 e.1 = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hleftF e.2 (List.mem_finRange e.2)) e.1 h21
  have hd1 : Durer.Asymptotic.hasDirEdge C.faces[i1] e.1 e.2 := (hasDirEdgeB_iff _ _ _).mp hd1B
  have hd2 : Durer.Asymptotic.hasDirEdge C.faces[i2] e.2 e.1 := (hasDirEdgeB_iff _ _ _).mp hd2B
  have hi_ne : i1 ≠ i2 := by
    intro heq
    have hfeq : C.faces[i1] = C.faces[i2] := congrArg (fun k : C.FaceIdx => C.faces[k]) heq
    rw [← hfeq] at hd2
    have ⟨h12v, h23v, h31v⟩ := face_verts_distinct_of_pos hden' hpos i1
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hd2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp_all
  let p : Fin C.n × Fin C.n × Fin C.n → Bool := fun f =>
    (e.1.val == f.1.val || e.1.val == f.2.1.val || e.1.val == f.2.2.val) &&
    (e.2.val == f.1.val || e.2.val == f.2.1.val || e.2.val == f.2.2.val)
  have hp_iff : ∀ k : C.FaceIdx, p C.faces[k] = true ↔ k = i1 ∨ k = i2 := by
    intro k
    constructor
    · intro hp
      simp only [p, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      have hm1 : memFace e.1 C.faces[k] := by
        rcases hp.1 with (h | h) | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hm2 : memFace e.2 C.faces[k] := by
        rcases hp.2 with (h | h) | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl (huniq k i1 e.1 e.2 (Or.inl ⟨h1.symm, h2.symm⟩) hd1)
      · exact Or.inr (huniq k i2 e.2 e.1 (Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)) hd2)
      · exact Or.inr (huniq k i2 e.2 e.1 (Or.inl ⟨h2.symm, h1.symm⟩) hd2)
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl (huniq k i1 e.1 e.2 (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)) hd1)
      · exact Or.inl (huniq k i1 e.1 e.2 (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)) hd1)
      · exact Or.inr (huniq k i2 e.2 e.1 (Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)) hd2)
      · exact absurd (h1.trans h2.symm) hne
    · rintro (rfl | rfl)
      · dsimp only [p]; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl (Or.inl (congrArg Fin.val h1.symm)), Or.inl (Or.inr (congrArg Fin.val h2.symm))⟩
        · exact ⟨Or.inl (Or.inr (congrArg Fin.val h1.symm)), Or.inr (congrArg Fin.val h2.symm)⟩
        · exact ⟨Or.inr (congrArg Fin.val h1.symm), Or.inl (Or.inl (congrArg Fin.val h2.symm))⟩
      · dsimp only [p]; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        rcases hd2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl (Or.inr (congrArg Fin.val h2.symm)), Or.inl (Or.inl (congrArg Fin.val h1.symm))⟩
        · exact ⟨Or.inr (congrArg Fin.val h2.symm), Or.inl (Or.inr (congrArg Fin.val h1.symm))⟩
        · exact ⟨Or.inl (Or.inl (congrArg Fin.val h2.symm)), Or.inr (congrArg Fin.val h1.symm)⟩
  have hfilt_eq : C.faces.filter p = ((List.finRange C.faces.length).filter fun k => p C.faces[k]).map (fun k => C.faces[k]) := by
    have hmf : ∀ l : List C.FaceIdx,
        (l.filter fun k => p C.faces[k]).map (fun k => C.faces[k]) = (l.map fun k => C.faces[k]).filter p := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        by_cases hpa : p C.faces[a] = true
        · simp only [List.filter_cons, List.map_cons, hpa, ↓reduceIte, ih]
        · have hpf : p C.faces[a] = false := Bool.eq_false_iff.mpr hpa
          simp only [List.filter_cons, List.map_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]
    rw [hmf]; congr 1; apply List.ext_getElem <;> simp
  have hidx_filt : ((List.finRange C.faces.length).filter fun k => p C.faces[k]) = [i1, i2] ∨
      ((List.finRange C.faces.length).filter fun k => p C.faces[k]) = [i2, i1] := by
    set L := (List.finRange C.faces.length).filter fun k => p C.faces[k]
    have hnd : L.Nodup := (List.nodup_finRange _).filter _
    have hmemL : ∀ k, k ∈ L ↔ k = i1 ∨ k = i2 := fun k => by
      simp only [L, List.mem_filter, List.mem_finRange, true_and]; exact hp_iff k
    cases hL : L with
    | nil => exfalso; have := (hmemL i1).mpr (Or.inl rfl); rw [hL] at this; cases this
    | cons a rest =>
      cases rest with
      | nil =>
        exfalso
        have h1 : i1 = a := by have := (hmemL i1).mpr (Or.inl rfl); rw [hL] at this; simpa using this
        have h2 : i2 = a := by have := (hmemL i2).mpr (Or.inr rfl); rw [hL] at this; simpa using this
        exact hi_ne (h1.trans h2.symm)
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          rw [hL] at hnd
          have hab : a ≠ b := by simp at hnd; exact hnd
          have ha : a = i1 ∨ a = i2 := (hmemL a).mp (by rw [hL]; simp)
          have hb : b = i1 ∨ b = i2 := (hmemL b).mp (by rw [hL]; simp)
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hab
        | cons c rest3 =>
          exfalso
          rw [hL] at hnd
          have ha : a = i1 ∨ a = i2 := (hmemL a).mp (by rw [hL]; simp)
          have hb : b = i1 ∨ b = i2 := (hmemL b).mp (by rw [hL]; simp)
          have hc : c = i1 ∨ c = i2 := (hmemL c).mp (by rw [hL]; simp)
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto
  change (match C.faces.filter p with
    | [f1, f2] => (hasDirEdgeB f1 e.1 e.2 && hasDirEdgeB f2 e.2 e.1) || (hasDirEdgeB f1 e.2 e.1 && hasDirEdgeB f2 e.1 e.2)
    | _ => false) = true
  rw [hfilt_eq]
  rcases hidx_filt with h | h <;> rw [h]
  · simp only [List.map_cons, List.map_nil, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inl ⟨hd1B, hd2B⟩
  · simp only [List.map_cons, List.map_nil, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inr ⟨hd2B, hd1B⟩

/-! ## Section 5: `O(F log F)` Fast Checkers for `checkLeftF`, `checkFacesPosRaw`, `checkGradsRaw`, `checkBaryCap0LocalRaw`, `checkCapFlatMaxAngleAniso26` -/

@[expose] def checkLeftFFast (C : CapComplex)
    (faceGet : Fin C.faces.length → Fin C.n × Fin C.n × Fin C.n)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length) : Bool :=
  (List.finRange C.n).all fun u =>
    (nbrs u).all fun v => hasDirEdgeB (faceGet (leftF u v)) u v

theorem checkLeftF_of_fast (C : CapComplex)
    (faceGet : Fin C.faces.length → Fin C.n × Fin C.n × Fin C.n)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (hfg : checkIdxTreeMatch C.faces faceGet = true)
    (h : checkLeftFFast C faceGet nbrs leftF = true) :
    checkLeftF C nbrs leftF = true := by
  have heq : ∀ i, faceGet i = C.faces[i] := idxTreeMatch_eq C.faces faceGet hfg
  unfold checkLeftFFast at h
  unfold checkLeftF
  simpa only [heq] using h

theorem checkFacesPosRaw_of_list (C : CapComplex) (PR : Fin C.n → RawRat × RawRat)
    (h : C.faces.all (fun f => (det2Raw (PR f.1) (PR f.2.1) (PR f.2.2)).pos) = true) :
    checkFacesPosRaw C PR = true := by
  unfold checkFacesPosRaw
  rw [List.all_eq_true]
  intro i _
  exact List.all_eq_true.mp h C.faces[i] (List.getElem_mem i.isLt)

@[expose] def checkGradFaceFast (C : CapComplex)
    (faceGet : Fin C.faces.length → Fin C.n × Fin C.n × Fin C.n)
    (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    (gradR : Fin C.faces.length → RawRat × RawRat) (i : Fin C.faces.length) : Bool :=
  let f := faceGet i
  let g := gradR i
  let pa := PR f.1; let pb := PR f.2.1; let pc := PR f.2.2
  let za := ZR f.1; let zb := ZR f.2.1; let zc := ZR f.2.2
  decide (0 < g.1.2 ∧ 0 < g.2.2) &&
  RawRat.eqB (RawRat.add (RawRat.mul g.1 (RawRat.sub pb.1 pa.1))
                         (RawRat.mul g.2 (RawRat.sub pb.2 pa.2))) (RawRat.sub zb za) &&
  RawRat.eqB (RawRat.add (RawRat.mul g.1 (RawRat.sub pc.1 pa.1))
                         (RawRat.mul g.2 (RawRat.sub pc.2 pa.2))) (RawRat.sub zc za)

theorem checkGradsRaw_of_fast (C : CapComplex)
    (faceGet : Fin C.faces.length → Fin C.n × Fin C.n × Fin C.n)
    (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (hfg : checkIdxTreeMatch C.faces faceGet = true)
    (h : ∀ i : Fin C.faces.length, checkGradFaceFast C faceGet PR ZR gradR i = true) :
    checkGradsRaw C PR ZR gradR = true := by
  have heq : ∀ i, faceGet i = C.faces[i] := idxTreeMatch_eq C.faces faceGet hfg
  unfold checkGradsRaw
  rw [List.all_eq_true]
  intro i _
  have hi := h i
  unfold checkGradFaceFast at hi
  simpa only [heq] using hi

@[expose] def checkLocalConcaveVertFast (C0 : CapComplex)
    (faceGet : Fin C0.faces.length → Fin C0.n × Fin C0.n × Fin C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length) (u : Fin C0.n) : Bool :=
  (nbrs u).all fun v =>
    let f1 := faceGet (leftF u v)
    let f2 := faceGet (leftF v u)
    let d := succInFace f2 u
    (RawRat.neg (baryDet3Raw (baryR f1.1) (ZR f1.1) (baryR f1.2.1) (ZR f1.2.1)
      (baryR f1.2.2) (ZR f1.2.2) (baryR d) (ZR d))).pos

@[expose] def checkBaryCap0HeaderFast (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat) : Bool :=
  let denOk := (List.finRange C0.n).all fun v =>
    decide (0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2 ∧ 0 < (ZR v).2)
  let r0 := baryR ⟨0, by omega⟩; let r1 := baryR ⟨1, by omega⟩; let r2 := baryR ⟨2, by omega⟩
  let rimOk :=
    RawRat.eqB r0.1 (1, 1) && RawRat.eqB r0.2.1 (0, 1) && RawRat.eqB r0.2.2 (0, 1) &&
    RawRat.eqB r1.1 (0, 1) && RawRat.eqB r1.2.1 (1, 1) && RawRat.eqB r1.2.2 (0, 1) &&
    RawRat.eqB r2.1 (0, 1) && RawRat.eqB r2.2.1 (0, 1) && RawRat.eqB r2.2.2 (1, 1) &&
    RawRat.eqB (ZR ⟨0, by omega⟩) (0, 1) &&
    RawRat.eqB (ZR ⟨1, by omega⟩) (0, 1) &&
    RawRat.eqB (ZR ⟨2, by omega⟩) (0, 1)
  let sumOk := (List.finRange C0.n).all fun v =>
    RawRat.eqB (RawRat.add (RawRat.add (baryR v).1 (baryR v).2.1) (baryR v).2.2) (1, 1)
  let intOk := (List.finRange C0.n).all fun v =>
    if v.val < 3 then true
    else (baryR v).1.pos && (baryR v).2.1.pos && (baryR v).2.2.pos && (ZR v).pos
  let ccwOk := C0.faces.all fun f =>
    (baryDet2Raw (baryR f.1) (baryR f.2.1) (baryR f.2.2)).pos
  denOk && rimOk && sumOk && intOk && ccwOk

theorem checkBaryCap0LocalRaw_of_fast (C0 : CapComplex) (h3 : 3 < C0.n)
    (faceGet : Fin C0.faces.length → Fin C0.n × Fin C0.n × Fin C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length)
    (hfg : checkIdxTreeMatch C0.faces faceGet = true)
    (hhdr : checkBaryCap0HeaderFast C0 h3 baryR ZR = true)
    (hmesh : checkCapTriangulationMesh C0 nbrs = true)
    (hleftF : checkLeftF C0 nbrs leftF = true)
    (hloc : ∀ u : Fin C0.n, checkLocalConcaveVertFast C0 faceGet baryR ZR nbrs leftF u = true) :
    checkBaryCap0LocalRaw C0 h3 baryR ZR nbrs leftF = true := by
  have heq : ∀ i, faceGet i = C0.faces[i] := idxTreeMatch_eq C0.faces faceGet hfg
  unfold checkBaryCap0HeaderFast at hhdr
  simp only [Bool.and_eq_true] at hhdr
  obtain ⟨⟨⟨⟨hden, hrim⟩, hsum⟩, hint⟩, hccw⟩ := hhdr
  unfold checkBaryCap0LocalRaw
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hden, hrim⟩, hsum⟩, hint⟩, ?_⟩, hmesh⟩, hleftF⟩, ?_⟩
  · rw [List.all_eq_true]; intro i _
    exact List.all_eq_true.mp hccw C0.faces[i] (List.getElem_mem i.isLt)
  · unfold checkLocalConcaveRaw
    rw [List.all_eq_true]; intro u _
    have hu := hloc u
    unfold checkLocalConcaveVertFast at hu
    simpa only [heq] using hu

theorem checkCapFlatMaxAngleAniso26_of_list (C0 : CapComplex)
    (PR : Fin C0.n → RawRat × RawRat) (c_num : ℤ) (c_den : ℕ)
    (h : C0.faces.all (fun f =>
      let pa := PR f.1; let pb := PR f.2.1; let pc := PR f.2.2
      cosGtAniso26NegRaw (sub2Raw pb pa) (sub2Raw pc pa) c_num c_den &&
      cosGtAniso26NegRaw (sub2Raw pa pb) (sub2Raw pc pb) c_num c_den &&
      cosGtAniso26NegRaw (sub2Raw pa pc) (sub2Raw pb pc) c_num c_den) = true) :
    checkCapFlatMaxAngleAniso26 C0 PR c_num c_den = true := by
  unfold checkCapFlatMaxAngleAniso26
  rw [List.all_eq_true]
  intro i _
  exact List.all_eq_true.mp h C0.faces[i] (List.getElem_mem i.isLt)

/-! ## Section 6: Zero-Sorting Propositional `msort` / `checkMinDegree` / `checkCapTriangulationMesh` -/

lemma isStrictlySorted_of_pairwise_nodup {α : Type} [BEq α] [LawfulBEq α]
    (lt le : α → α → Bool)
    (hle_iff : ∀ a b, le a b = true → a ≠ b → lt a b = true) :
    ∀ l : List α, l.Pairwise (fun a b => le a b = true) → l.Nodup → isStrictlySorted lt l = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hpw, hnd => by
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons] at hnd
    unfold isStrictlySorted
    rw [Bool.and_eq_true]
    exact ⟨hle_iff a b (hpw.1 b (by simp)) (fun h => hnd.1 (by simp [h])),
           isStrictlySorted_of_pairwise_nodup lt le hle_iff (b :: rest) hpw.2 hnd.2⟩

theorem isStrictlySorted_msort_lePairNat_of_nodup (l : List (ℕ × ℕ)) (hnd : l.Nodup) :
    isStrictlySorted ltPairNat (msort lePairNat l) = true := by
  apply isStrictlySorted_of_pairwise_nodup ltPairNat lePairNat
  · intro a b hle hne
    unfold lePairNat at hle
    simp only [Bool.or_eq_true, beq_iff_eq] at hle
    exact hle.resolve_right hne
  · exact msort_pairwise lePairNat
      (fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by unfold lePairNat ltPairNat; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega)
      (fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ h1 h2 => by unfold lePairNat ltPairNat at h1 h2 ⊢; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2 ⊢; omega) l
  · exact (msort_perm lePairNat l).nodup_iff.mpr hnd

theorem msort_lePairNat_eq_of_perm {l₁ l₂ : List (ℕ × ℕ)} (hp : l₁.Perm l₂) :
    msort lePairNat l₁ = msort lePairNat l₂ := by
  have htot : ∀ a b : ℕ × ℕ, lePairNat a b = true ∨ lePairNat b a = true :=
    fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by unfold lePairNat ltPairNat; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega
  have htr : ∀ a b c : ℕ × ℕ, lePairNat a b = true → lePairNat b c = true → lePairNat a c = true :=
    fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ h1 h2 => by unfold lePairNat ltPairNat at h1 h2 ⊢; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2 ⊢; omega
  have hant : ∀ a b : ℕ × ℕ, lePairNat a b = true → lePairNat b a = true → a = b :=
    fun ⟨a1, a2⟩ ⟨b1, b2⟩ h1 h2 => by unfold lePairNat ltPairNat at h1 h2; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2; ext <;> dsimp only <;> omega
  exact eq_of_pairwise_perm (fun a b => lePairNat a b = true) hant
    (msort_pairwise lePairNat htot htr l₁) (msort_pairwise lePairNat htot htr l₂)
    ((msort_perm lePairNat l₁).trans (hp.trans (msort_perm lePairNat l₂).symm))

theorem isStrictlySorted_msort_leTriNat_of_nodup (l : List (ℕ × ℕ × ℕ)) (hnd : l.Nodup) :
    isStrictlySorted ltTriNat (msort leTriNat l) = true := by
  apply isStrictlySorted_of_pairwise_nodup ltTriNat leTriNat
  · intro a b hle hne
    unfold leTriNat at hle
    simp only [Bool.or_eq_true, beq_iff_eq] at hle
    exact hle.resolve_right hne
  · exact msort_pairwise leTriNat
      (fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by unfold leTriNat ltTriNat; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega)
      (fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ h1 h2 => by unfold leTriNat ltTriNat at h1 h2 ⊢; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at h1 h2 ⊢; omega) l
  · exact (msort_perm leTriNat l).nodup_iff.mpr hnd

private lemma takeWhile_beq_length_of_sorted (cur : ℕ) :
    ∀ l : List ℕ, l.Pairwise (fun a b => a ≤ b) → (∀ x ∈ l, cur ≤ x) →
      (l.takeWhile (fun x => x == cur)).length = l.count cur ∧
      (∀ x ∈ l.dropWhile (fun x => x == cur), cur + 1 ≤ x) ∧
      (l.dropWhile (fun x => x == cur)).Pairwise (fun a b => a ≤ b) ∧
      (∀ v, cur + 1 ≤ v → (l.dropWhile (fun x => x == cur)).count v = l.count v)
  | [], _, _ => by simp
  | a :: tl, hpw, hge => by
    rw [List.pairwise_cons] at hpw
    have ha_ge : cur ≤ a := hge a (by simp)
    by_cases hac : a = cur
    · subst hac
      have ih := takeWhile_beq_length_of_sorted a tl hpw.2 (fun x hx => hpw.1 x hx)
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.dropWhile_cons, List.count_cons_self]
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun v hv => ?_⟩
      rw [ih.2.2.2 v hv, List.count_cons_of_ne (by omega)]
    · have hlt : cur < a := by omega
      have hbeq : (a == cur) = false := beq_false_of_ne hac
      have hnot_in : cur ∉ tl := fun hm => by have := hpw.1 cur hm; omega
      have hcnt0 : (a :: tl).count cur = 0 := List.count_eq_zero.mpr (by simp [Ne.symm hac, hnot_in])
      simp only [List.takeWhile_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.dropWhile_cons]
      refine ⟨hcnt0.symm, fun x hx => ?_, List.pairwise_cons.mpr hpw, fun _ _ => trivial⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · omega
      · have := hpw.1 x hxt; omega

private lemma checkSortedRunsGE_of_sorted (d : ℕ) :
    ∀ (rem cur : ℕ) (l : List ℕ),
      l.Pairwise (fun a b => a ≤ b) →
      (∀ x ∈ l, cur ≤ x) →
      (∀ v, cur ≤ v → v < cur + rem → d ≤ l.count v) →
      checkSortedRunsGE d cur rem l = true
  | 0, _, _, _, _, _ => rfl
  | rem + 1, cur, l, hpw, hge, hcnt => by
    unfold checkSortedRunsGE
    have hdw_lt : l.dropWhile (fun x => decide (x < cur)) = l := by
      cases l with
      | nil => rfl
      | cons a tl =>
        have h1 : decide (a < cur) = false := decide_eq_false (by have := hge a (by simp); omega)
        simp [h1]
    rw [hdw_lt, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨htk, hge', hpw', hcnt'⟩ := takeWhile_beq_length_of_sorted cur l hpw hge
    refine ⟨htk ▸ hcnt cur (Nat.le_refl _) (by omega),
            checkSortedRunsGE_of_sorted d rem (cur + 1) _ hpw' hge' fun v hv1 hv2 => ?_⟩
    rw [hcnt' v hv1]
    exact hcnt v (by omega) (by omega)

/-- **Zero-sorting `checkMinDegree`!** Proves `checkMinDegree n tris d = true` purely from
incidence counts, with ZERO sorting in the kernel! -/
theorem checkMinDegree_of_count (n : ℕ) (tris : List (ℕ × ℕ × ℕ)) (d : ℕ)
    (hcnt : ∀ v, v < n → d ≤ (vertIncidences tris).count v) :
    checkMinDegree n tris d = true := by
  unfold checkMinDegree
  have hpwB : (msort (fun a b => decide (a ≤ b)) (vertIncidences tris)).Pairwise
      (fun a b => decide (a ≤ b) = true) :=
    msort_pairwise (fun a b => decide (a ≤ b))
      (fun a b => by simp only [decide_eq_true_eq]; omega)
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega) _
  have hpw : (msort (fun a b => decide (a ≤ b)) (vertIncidences tris)).Pairwise (fun a b => a ≤ b) :=
    hpwB.imp (fun h => of_decide_eq_true h)
  apply checkSortedRunsGE_of_sorted d n 0 _ hpw (fun _ _ => Nat.zero_le _)
  intro v _ hvn
  rw [(msort_perm (fun a b => decide (a ≤ b)) (vertIncidences tris)).count_eq]
  exact hcnt v (by omega)

/-- Zero-sorting `O(F log F)` triangulation mesh verifier using `faceGet`, `nbrs`, `leftF`. -/
@[expose] def checkCapTriangulationMeshFast (C0 : CapComplex)
    (faceGet : Fin C0.faces.length → Fin C0.n × Fin C0.n × Fin C0.n)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length) : Bool :=
  if h3 : 3 ≤ C0.n then
    let v0 : Fin C0.n := ⟨0, by omega⟩
    let v1 : Fin C0.n := ⟨1, by omega⟩
    let v2 : Fin C0.n := ⟨2, by omega⟩
    let isRim (u v : Fin C0.n) : Bool :=
      (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 0)
    let isRevRim (u v : Fin C0.n) : Bool :=
      (u.val == 1 && v.val == 0) || (u.val == 2 && v.val == 1) || (u.val == 0 && v.val == 2)
    let facesOk := (List.finRange C0.faces.length).all fun fi =>
      let f := faceGet fi
      let a := f.1; let b := f.2.1; let c := f.2.2
      let chkEdge (u v : Fin C0.n) : Bool :=
        (leftF u v == fi) && !(isRevRim u v) &&
        (isRim u v || ((nbrs u).contains v && hasDirEdgeB (faceGet (leftF v u)) v u))
      (a != b) && (b != c) && (c != a) && chkEdge a b && chkEdge b c && chkEdge c a
    let rimOk :=
      hasDirEdgeB (faceGet (leftF v0 v1)) v0 v1 &&
      hasDirEdgeB (faceGet (leftF v1 v2)) v1 v2 &&
      hasDirEdgeB (faceGet (leftF v2 v0)) v2 v0
    let vertOk := (List.finRange C0.n).all fun u =>
      match nbrs u with
      | [] => false
      | v :: _ => hasDirEdgeB (faceGet (leftF u v)) u v
    (C0.nRim == 3) && facesOk && rimOk && vertOk
  else false

/-- Propositional transfer from zero-sorting `checkCapTriangulationMeshFast` to
`checkCapTriangulationMesh C0 nbrs = true`! -/
theorem checkCapTriangulationMesh_of_fast (C0 : CapComplex)
    (faceGet : Fin C0.faces.length → Fin C0.n × Fin C0.n × Fin C0.n)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length)
    (hfg : checkIdxTreeMatch C0.faces faceGet = true)
    (h : checkCapTriangulationMeshFast C0 faceGet nbrs leftF = true) :
    checkCapTriangulationMesh C0 nbrs = true := by
  have heq : ∀ i, faceGet i = C0.faces[i] := idxTreeMatch_eq C0.faces faceGet hfg
  have h3 : 3 ≤ C0.n := le_trans C0.nRim_ge C0.nRim_le
  unfold checkCapTriangulationMeshFast at h
  simp only [h3, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hnRim3, hfacesOk⟩, hrimOk⟩, hvertOk⟩ := h
  have hface_info : ∀ fi : C0.FaceIdx,
      let f := C0.faces[fi]
      (f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) ∧
      ∀ u v : Fin C0.n, Durer.Asymptotic.hasDirEdge f u v →
        leftF u v = fi ∧
        ¬ ((u.val = 1 ∧ v.val = 0) ∨ (u.val = 2 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2)) ∧
        (((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) ∨
          (v ∈ nbrs u ∧ Durer.Asymptotic.hasDirEdge C0.faces[leftF v u] v u)) := by
    intro fi
    have hf := List.all_eq_true.mp hfacesOk fi (List.mem_finRange fi)
    rw [heq] at hf
    simp only [Bool.and_eq_true, bne_iff_ne] at hf
    obtain ⟨⟨⟨⟨⟨h12, h23⟩, h31⟩, hab⟩, hbc⟩, hca⟩ := hf
    have hparse : ∀ {x y : Fin C0.n},
        (((leftF x y == fi) = true ∧
          (!((x.val == 1 && y.val == 0) || (x.val == 2 && y.val == 1) || (x.val == 0 && y.val == 2))) = true) ∧
          (((x.val == 0 && y.val == 1) || (x.val == 1 && y.val == 2) || (x.val == 2 && y.val == 0)) ||
            ((nbrs x).contains y && hasDirEdgeB (faceGet (leftF y x)) y x)) = true) →
        leftF x y = fi ∧
        ¬ ((x.val = 1 ∧ y.val = 0) ∨ (x.val = 2 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 2)) ∧
        (((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)) ∨
          (y ∈ nbrs x ∧ Durer.Asymptotic.hasDirEdge C0.faces[leftF y x] y x)) := by
      rintro x y ⟨⟨hlf, hno⟩, hcov⟩
      refine ⟨beq_iff_eq.mp hlf, ?_, ?_⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2] at hno
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcov
        rcases hcov with ((h | h) | h) | ⟨hn, hd'⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · rw [heq, hasDirEdgeB_iff] at hd'; exact Or.inr ⟨hn, hd'⟩
    refine ⟨⟨h12, h23, h31⟩, fun u v hd => ?_⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hparse hab
    · exact hparse hbc
    · exact hparse hca
  -- 1. Prove `(capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Nodup`
  have hfwd_nd : (capFwdEdgesNat C0).Nodup := by
    have hmap : capFwdEdgesNat C0 =
        ((List.finRange C0.faces.length).flatMap fun fi =>
          let f := C0.faces[fi]; [(f.1.val, f.2.1.val), (f.2.1.val, f.2.2.val), (f.2.2.val, f.1.val)]) := by
      unfold capFwdEdgesNat
      have : C0.faces = (List.finRange C0.faces.length).map (fun fi => C0.faces[fi]) := by
        apply List.ext_getElem <;> simp
      conv_lhs => rw [this, List.flatMap_map]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun fi _ => ?_, ?_⟩
    · obtain ⟨⟨h12, h23, h31⟩, _⟩ := hface_info fi
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        Fin.val_inj, List.nodup_nil, and_true, not_or]
      exact ⟨⟨fun ⟨h, _⟩ => h12 h, fun ⟨h, _⟩ => h31 h.symm⟩, fun ⟨h, _⟩ => h23 h, not_false⟩
    · apply (List.nodup_finRange C0.faces.length).pairwise_of_forall_ne
      intro i _ j _ hij
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hpi hpj
      have hdir_of_mem : ∀ k : C0.FaceIdx,
          p ∈ [(C0.faces[k].1.val, C0.faces[k].2.1.val), (C0.faces[k].2.1.val, C0.faces[k].2.2.val),
               (C0.faces[k].2.2.val, C0.faces[k].1.val)] →
          ∃ u v : Fin C0.n, p = (u.val, v.val) ∧ Durer.Asymptotic.hasDirEdge C0.faces[k] u v := by
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact ⟨_, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, _, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨_, _, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      obtain ⟨u1, v1, hp1, hd1⟩ := hdir_of_mem i hpi
      obtain ⟨u2, v2, hp2, hd2⟩ := hdir_of_mem j hpj
      have hu : u1 = u2 := Fin.ext (Prod.mk.inj (hp1.symm.trans hp2)).1
      have hv : v1 = v2 := Fin.ext (Prod.mk.inj (hp1.symm.trans hp2)).2
      subst hu; subst hv
      exact hij (((hface_info i).2 u1 v1 hd1).1.symm.trans ((hface_info j).2 u1 v1 hd2).1)
  have hmem_fwd_iff : ∀ p : ℕ × ℕ, p ∈ capFwdEdgesNat C0 ↔
      ∃ (fi : C0.FaceIdx) (u v : Fin C0.n), p = (u.val, v.val) ∧ Durer.Asymptotic.hasDirEdge C0.faces[fi] u v := by
    intro p; unfold capFwdEdgesNat
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨f, hf, hpf⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      rcases hpf with rfl | rfl | rfl
      · exact ⟨⟨k, hk⟩, _, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, _, _, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨⟨k, hk⟩, _, _, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨fi, u, v, rfl, hd⟩
      refine ⟨C0.faces[fi], List.getElem_mem fi.isLt, ?_⟩
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hL1_nd : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hfwd_nd, by decide, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨fi, u, v, rfl, hd⟩ := (hmem_fwd_iff x).mp hx
    have hno := ((hface_info fi).2 u v hd).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hy
    exact hno hy
  -- 2. Prove `L1.Perm L2` where `L2 = L1.map Prod.swap`!
  have hrev_eq_swap : capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)] =
      (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).map Prod.swap := by
    rw [List.map_append]
    congr 1
    unfold capRevEdgesNat capFwdEdgesNat
    rw [List.map_flatMap]; rfl
  have hrim_in_fwd : ∀ p ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)), p ∈ capFwdEdgesNat C0 := by
    rw [heq, heq, heq, hasDirEdgeB_iff, hasDirEdgeB_iff, hasDirEdgeB_iff] at hrimOk
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hmem_fwd_iff _).mpr ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, rfl, hrimOk.1.1⟩
    · exact (hmem_fwd_iff _).mpr ⟨_, ⟨1, by omega⟩, ⟨2, by omega⟩, rfl, hrimOk.1.2⟩
    · exact (hmem_fwd_iff _).mpr ⟨_, ⟨2, by omega⟩, ⟨0, by omega⟩, rfl, hrimOk.2⟩
  have hswap_closed : ∀ p ∈ capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)],
      p.swap ∈ capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)] := by
    intro p hp
    rw [List.mem_append] at hp ⊢
    rcases hp with hf | hr
    · obtain ⟨fi, u, v, rfl, hd⟩ := (hmem_fwd_iff p).mp hf
      rcases ((hface_info fi).2 u v hd).2.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, hdrev⟩
      · right; simp [Prod.swap, h1, h2]
      · right; simp [Prod.swap, h1, h2]
      · right; simp [Prod.swap, h1, h2]
      · left; exact (hmem_fwd_iff _).mpr ⟨leftF v u, v, u, rfl, hdrev⟩
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hrim_in_fwd (0, 1) (by simp)
      · exact hrim_in_fwd (1, 2) (by simp)
      · exact hrim_in_fwd (2, 0) (by simp)
  have hL2_nd : (capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)]).Nodup := by
    rw [hrev_eq_swap]
    exact hL1_nd.map (fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by simp [Prod.swap] at h; exact Prod.ext h.2 h.1)
  have hperm : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Perm
      (capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)]) := by
    rw [List.perm_ext_iff_of_nodup hL1_nd hL2_nd]
    intro p
    rw [hrev_eq_swap, List.mem_map]
    constructor
    · intro hp; exact ⟨p.swap, hswap_closed p hp, by cases p; rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact hswap_closed q hq
  -- 3. Prove `vertCov` via `checkMinDegree_of_count`
  have hvertCov : checkMinDegree C0.n (C0.faces.map fun (a, b, c) => (a.val, b.val, c.val)) 1 = true := by
    apply checkMinDegree_of_count
    intro u hu
    have hvu := List.all_eq_true.mp hvertOk ⟨u, hu⟩ (List.mem_finRange _)
    cases hn : nbrs ⟨u, hu⟩ with
    | nil => rw [hn] at hvu; exact absurd hvu Bool.false_ne_true
    | cons v _ =>
      rw [hn] at hvu
      dsimp only at hvu
      rw [heq, hasDirEdgeB_iff] at hvu
      have hmem_f : (C0.faces[leftF ⟨u, hu⟩ v].1.val, C0.faces[leftF ⟨u, hu⟩ v].2.1.val,
          C0.faces[leftF ⟨u, hu⟩ v].2.2.val) ∈ C0.faces.map fun (a, b, c) => (a.val, b.val, c.val) :=
        List.mem_map.mpr ⟨C0.faces[leftF ⟨u, hu⟩ v], List.getElem_mem _, rfl⟩
      have hmem_inc : u ∈ vertIncidences (C0.faces.map fun (a, b, c) => (a.val, b.val, c.val)) := by
        unfold vertIncidences
        rw [List.mem_flatMap]
        refine ⟨_, hmem_f, ?_⟩
        rcases hvu with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact by have h1' := congrArg Fin.val h1; simp only [Fin.getElem_fin] at h1'; simp [h1']
      exact List.count_pos_iff.mpr hmem_inc
  -- 4. Assemble `checkCapTriangulationMesh`
  unfold checkCapTriangulationMesh
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨hnRim3, isStrictlySorted_msort_lePairNat_of_nodup _ hL1_nd⟩,
            msort_lePairNat_eq_of_perm hperm⟩, hvertCov⟩, ?_⟩
  rw [List.all_eq_true]
  intro f hf
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  have hstep : ∀ (u v : Fin C0.n), Durer.Asymptotic.hasDirEdge C0.faces[k] u v →
      ((u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 0) ||
       (nbrs u).contains v) = true := by
    intro u v hd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    rcases ((hface_info ⟨k, hk⟩).2 u v hd).2.2 with (h | h | h) | ⟨hn, _⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr hn
  simp only [Bool.and_eq_true]
  exact ⟨⟨hstep _ _ (Or.inl ⟨rfl, rfl⟩), hstep _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
         hstep _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

end Durer.AsymptoticCapBridge

end
