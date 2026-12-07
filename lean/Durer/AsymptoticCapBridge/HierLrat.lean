module

public import Durer.AsymptoticCapBridge

import Mathlib.Tactic.Linarith

public section

/-!
# Hierarchical Mode-A Pure-RUP LRAT DAG Engine (`Durer.AsymptoticCapBridge.HierLrat`)

Provides a clean, pure-kernel soundness engine for hierarchical Mode-A pure-RUP LRAT DAG proofs
(such as the `2,116v / 4,228f` `151.8474°` `SNSF-Q86` champion with 322 bottom-up DAG nodes):

- Unified subgraph lemma predicate `SubgraphDisj par edges` (`∃ e ∈ edges, par e.1 = e.2`)
  covering bays (`L1`), wing prefixes/suffixes/arches/hub-lattice/bridges (`L2`),
  and sector lemmas (`L3`).
- Core graph-separation theorems (`subtree_subset_of_no_entry`, `subtree_subset_of_closed_avoiding`,
  `isAncestor_2sep_bridge`) proving soundness of `struct_D_ext`, `struct_D_2sep_2`,
  `struct_D_2sep_3`, guarded `ovl_edge`, and projected child lemmas (`lemma_sub` / `lemma_sector`).
- Fast `O(|A|)` pure-kernel checker `checkSubOrigRange` + master theorems
  `subgraph_disj_of_chunked_lrat` and `asymptotic_cap_hasNoNet_of_hier_lrat`.
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Cert Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Variables, Valuations, and Subgraph Lemma Predicates -/

/-- Pure Mode-A SAT variable for a hierarchical subgraph proof on `C`. -/
inductive SubVar (C : CapComplex) where
  | varP (z w : Fin C.n)
  | varD (z x : Fin C.n)
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `SubVar C` under a parent forest `par : Fin C.n → Fin C.n`.
`varD z x` means `z` is a strict descendant of `x` (`x` is a strict ancestor of `z`). -/
noncomputable def evalSubVar (C : CapComplex) (par : Fin C.n → Fin C.n) : SubVar C → Bool :=
  letI := Classical.propDecidable
  fun v => match v with
  | .varP z w => decide (par z = w)
  | .varD z x => decide (FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x)

/-- Variable-ID valuation `ℕ → Bool` induced by `varOf` and `par`. -/
noncomputable def valOfSubForest (C : CapComplex) (varOf : ℕ → Option (SubVar C))
    (par : Fin C.n → Fin C.n) (v : ℕ) : Bool :=
  match varOf v with
  | some av => evalSubVar C par av
  | none => false

/-- Disjunction of directed parent edges `∃ (u, w) ∈ edges, par u = w`. -/
def SubgraphDisj {C : CapComplex} (par : Fin C.n → Fin C.n)
    (edges : List (Fin C.n × Fin C.n)) : Prop :=
  ∃ e ∈ edges, par e.1 = e.2

/-- Hypothesis that `par` neither uses a forbidden exit `e ∈ fb` nor enters `U` from any
interior neighbor `b ∉ U`. -/
def NoSubgraphExitOrEntry (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n))
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n)) (par : Fin C.n → Fin C.n) : Prop :=
  (∀ e ∈ fb, par e.1 ≠ e.2) ∧
  (∀ u ∈ U, ∀ b ∈ nbrs u, C.nRim ≤ b.val → b ∉ U → par b ≠ u)

/-- No Mode-A overlap witness exists on `ac` for `par`. -/
def NoModeA (ac : AsymptoticCap) (par : Fin ac.C.n → Fin ac.C.n) : Prop :=
  ¬ ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x

/-! ## Pure-Kernel Checkers -/

/-- Check that `edges` covers every forbidden exit in `fb` and every interior entry into `U`. -/
@[expose] def checkSubgraphCovers (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n))
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (edges : List (Fin C.n × Fin C.n)) : Bool :=
  fb.all (fun e => edges.contains e) &&
  U.all fun u => (nbrs u).all fun b =>
    decide (b.val < C.nRim) || U.contains b || edges.contains (b, u)

/-- Check that `U` is duplicate-free and contains only interior vertices (`C.nRim ≤ u.val`). -/
@[expose] def checkValidSubU (C : CapComplex) (U : List (Fin C.n)) : Bool :=
  listNodup U && U.all fun u => decide (C.nRim ≤ u.val)

/-- Check that `inA` is closed in the interior graph except at the 2-separator `{s1, s2}`. -/
@[expose] def checkSep2Closed (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n))
    (s1 s2 : Fin C.n) (inA : Fin C.n → Bool) : Bool :=
  (List.finRange C.n).all fun u =>
    !inA u || (nbrs u).all fun w =>
      decide (w.val < C.nRim) || inA w || w == s1 || w == s2

/-- Check that `A` is a duplicate-free subset of `U` (all interior) whose `U`-internal
boundary is contained in `gs`. -/
@[expose] def checkCompGuardClosed (C : CapComplex) (nbrs : Fin C.n → List (Fin C.n))
    (U : List (Fin C.n)) (gs A : List (Fin C.n)) : Bool :=
  listNodup A &&
  A.all fun v =>
    decide (C.nRim ≤ v.val) && U.contains v &&
    (nbrs v).all fun w =>
      decide (w.val < C.nRim) || !U.contains w || A.contains w || gs.contains w

/-- Exact certified integer lower bound on
`(kapScale * pScale^2) * kapR z * dot2AnisoRaw A B (P z - P x) (P y - P x)`
computed directly on the fly from integer floor tables `px, py, kap` (zero `edgeWLo` table storage!). -/
@[expose] def edgeWeightInt {n : ℕ} (A B : ℕ) (px py kap : Fin n → ℤ) (x y z : Fin n) : ℤ :=
  let dxy := px y - px x
  let ey := py y - py x
  let dzx := px z - px x
  let ez := py z - py x
  let dot0 := Int.ofNat A * (dzx * dxy) + Int.ofNat B * (ez * ey)
  let dotErr := Int.ofNat A * (Int.ofNat dzx.natAbs + Int.ofNat dxy.natAbs + 1) +
                Int.ofNat B * (Int.ofNat ez.natAbs + Int.ofNat ey.natAbs + 1)
  let kz := kap z
  kz * dot0 - (Int.ofNat kz.natAbs + 1) * dotErr - Int.ofNat dot0.natAbs

/-- Minimum possible integer Mode-A score over a subset of `A_set \ {x}` containing `ins`
and avoiding `outs`, computing `edgeWeightInt` on the fly in `O(|A_set|)`! -/
@[expose] def minSetScoreIntOn {n : ℕ} (A B : ℕ) (px py kap : Fin n → ℤ)
    (A_set : List (Fin n)) (x y : Fin n) (ins outs : List (Fin n)) : ℤ :=
  let dxy := px y - px x
  let ey := py y - py x
  let adxy := Int.ofNat dxy.natAbs
  let aey := Int.ofNat ey.natAbs
  (A_set.map fun z =>
    if z == x then 0
    else if ins.contains z then
      let dzx := px z - px x; let ez := py z - py x
      let dot0 := Int.ofNat A * (dzx * dxy) + Int.ofNat B * (ez * ey)
      let dotErr := Int.ofNat A * (Int.ofNat dzx.natAbs + adxy + 1) +
                    Int.ofNat B * (Int.ofNat ez.natAbs + aey + 1)
      let kz := kap z
      kz * dot0 - (Int.ofNat kz.natAbs + 1) * dotErr - Int.ofNat dot0.natAbs
    else if outs.contains z then 0
    else
      let dzx := px z - px x; let ez := py z - py x
      let dot0 := Int.ofNat A * (dzx * dxy) + Int.ofNat B * (ez * ey)
      let dotErr := Int.ofNat A * (Int.ofNat dzx.natAbs + adxy + 1) +
                    Int.ofNat B * (Int.ofNat ez.natAbs + aey + 1)
      let kz := kap z
      min 0 (kz * dot0 - (Int.ofNat kz.natAbs + 1) * dotErr - Int.ofNat dot0.natAbs)).sum

/-- Parse tail literals `[¬D(z, x), ..., +D(u, x), ..., +D(u, s1), ...]` into `(ins, outs, sepOuts)`.
Positive literals `+D(u, s1)` with `s1 ≠ x` are collected into `sepOuts` for 2-separator verification. -/
@[expose] def parseSubEdgeTail {C : CapComplex}
    (varOf : ℕ → Option (SubVar C)) (x : Fin C.n) :
    List ℕ → Option (List (Fin C.n) × List (Fin C.n) × List (Fin C.n × Fin C.n))
  | [] => some ([], [], [])
  | l :: rest =>
    match parseSubEdgeTail varOf x rest with
    | none => none
    | some (ins, outs, sepOuts) =>
      match varOf (l / 2) with
      | some (.varD z x') =>
        if x' == x then
          if Nat.beq (l % 2) 0 then some (ins, z :: outs, sepOuts)
          else some (z :: ins, outs, sepOuts)
        else if Nat.beq (l % 2) 0 then
          some (ins, outs, (z, x') :: sepOuts)
        else none
      | _ => none

/-- Check whether `lits` matches one of the 9 Mode-A structural rules (including `struct_D_ext`,
`struct_D_2sep_2`, and `struct_D_2sep_3`). -/
@[expose] def checkSubStructClause (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool)))
    (varOf : ℕ → Option (SubVar C))
    (lits : List ℕ) : Bool :=
  let dec (l : ℕ) : Bool × Option (SubVar C) := (Nat.beq (l % 2) 0, varOf (l / 2))
  match lits with
  | [] => false
  | l0 :: rest =>
    match dec l0 with
    | (true, some (.varP z _)) =>
      -- `struct_P_alo`: every non-forbidden neighbor `w ∈ nbrs z` appears positively.
      decide (C.nRim ≤ z.val) && U.contains z &&
      (nbrs z).all fun w =>
        fb.contains (z, w) ||
        lits.any fun l =>
          Nat.beq (l % 2) 0 &&
            match varOf (l / 2) with
            | some (.varP z' w') => z == z' && w == w'
            | _ => false
    | (false, some (.varD z x)) =>
      -- `struct_D_asym2`: `[¬D(z, x), ¬D(x, z)]`
      match rest.map dec with
      | [(false, some (.varD x' z'))] => z == z' && x == x' && z != x
      | _ => false
    | (false, some (.varP z w)) =>
      match rest.map dec with
      | [(false, some (.varP z' w'))] =>
        -- `struct_P_amo`
        z == z' && w != w'
      | [(true, some (.varD z' w'))] =>
        -- `struct_D_child`
        decide (C.nRim ≤ z.val) && z == z' && w == w' && z != w
      | [(false, some (.varD z' x))] =>
        -- `struct_D_rim`, `struct_D_ext`, or self-cycle `¬P(z, w) ∨ ¬D(w, z)`
        (z == z' && decide (w.val < C.nRim) && decide (C.nRim ≤ x.val)) ||
        (z == z' && U.contains z && U.contains x && !U.contains w) ||
        (decide (C.nRim ≤ z.val) && z' == w && x == z)
      | [(false, some (.varD a b)), (true, some (.varD c d))] =>
        -- `struct_D_dn`: `[¬P(z,w), ¬D(w,x), +D(z,x)]`
        -- `struct_D_up`: `[¬P(z,w), ¬D(z,x), +D(w,x)]`
        -- `struct_D_2sep_2`: `[¬P(s1,y), ¬D(s1,x), +D(s2,x)]`
        -- `struct_D_2sep_3`: `[¬P(s1,y), ¬D(s1,x), +D(y,s2)]`
        (decide (C.nRim ≤ z.val) && a == w && c == z && b == d && z != b) ||
        (decide (C.nRim ≤ z.val) && a == z && c == w && b == d && w != b) ||
        (a == z && decide (C.nRim ≤ b.val) &&
          sep2.any fun (s1, s2, inA) =>
            ((s1 == z && ((c == s2 && d == b && s2 != b) || (c == w && d == s2 && w != s2)) &&
              inA w && !inA b && b != s1 && b != s2) ||
             (s2 == z && ((c == s1 && d == b && s1 != b) || (c == w && d == s1 && w != s1)) &&
              inA w && !inA b && b != s1 && b != s2)))
      | [(true, some (.varD c d)), (false, some (.varD a b))] =>
        -- Swapped-order `struct_D_dn` / `struct_D_up`
        (decide (C.nRim ≤ z.val) && a == w && c == z && b == d && z != b) ||
        (decide (C.nRim ≤ z.val) && a == z && c == w && b == d && w != b)
      | _ => false
    | _ => false

/-- Check Mode-A `ovl_edge` clause on `U` (or on a tighter verified guarded component `A_set`),
supporting both direct `+D(u, x)` guards and 2-separator `+D(u, s1)` guards (`sepOuts`),
computing exact integer lower bounds directly from `(px, py, kap)` with zero weight tables! -/
@[expose] def checkSubOvlEdge (A B : ℕ) (C : CapComplex)
    (px py kap : Fin C.n → ℤ)
    (U : List (Fin C.n))
    (sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool)))
    (compGuards : List (List (Fin C.n) × List (Fin C.n)))
    (varOf : ℕ → Option (SubVar C))
    (lits : List ℕ) : Bool :=
  match lits with
  | [] => false
  | l0 :: rest =>
    if Nat.beq (l0 % 2) 0 then false
    else
      match varOf (l0 / 2) with
      | some (.varP x y) =>
        if decide (C.nRim ≤ x.val) && U.contains x then
          match parseSubEdgeTail varOf x rest with
          | some (ins, outs, sepOuts) =>
            let sepOk := sepOuts.all fun (u, s1) =>
              sep2.any fun (a, b, inA) =>
                ((a == s1 && outs.contains b) || (b == s1 && outs.contains a)) &&
                inA u && !inA x && x != a && x != b && u != s1
            if !sepOk then false
            else
              let outsAll := outs ++ sepOuts.map Prod.fst
              let disjoint := !(ins.any fun u => outsAll.contains u)
              if !disjoint then true
              else
                let A_set := match compGuards.find? fun (gs, A0) =>
                    A0.contains x && gs.all (fun g => outsAll.contains g) with
                  | some (_, A0) => A0
                  | none => U
                ins.all (fun z => A_set.contains z && z != x) &&
                decide (0 < minSetScoreIntOn A B px py kap A_set x y ins outsAll)
          | none => false
        else false
      | _ => false

/-- Check that a clause `lits` is implied by a proved child subgraph lemma `childEdges`
under the parent's `NoSubgraphExitOrEntry C nbrs U fb` assumption.
Unifies `lemma_sub`, `lemma_cluster`, `lemma_bridge`, and `lemma_sector`! -/
@[expose] def checkChildLemmaClause (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (varOf : ℕ → Option (SubVar C))
    (childEdges : List (Fin C.n × Fin C.n))
    (lits : List ℕ) : Bool :=
  childEdges.all fun (u, w) =>
    fb.contains (u, w) ||
    (decide (C.nRim ≤ u.val) && !U.contains u && U.contains w && (nbrs w).contains u) ||
    lits.any fun l =>
      match varOf (l / 2) with
      | some (.varP u' w') =>
        if Nat.beq (l % 2) 0 then u == u' && w == w'
        else u == u' && w != w'
      | _ => false

/-- Unified pure-kernel original clause checker for any DAG node. -/
@[expose] def checkSubOrigClause (A B : ℕ) (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (px py kap : Fin C.n → ℤ)
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool)))
    (compGuards : List (List (Fin C.n) × List (Fin C.n)))
    (childEdges : List (List (Fin C.n × Fin C.n)))
    (varOf : ℕ → Option (SubVar C))
    (lits : List ℕ) : Bool :=
  checkSubStructClause C nbrs U fb sep2 varOf lits ||
  checkSubOvlEdge A B C px py kap U sep2 compGuards varOf lits ||
  childEdges.any fun ce => checkChildLemmaClause C nbrs U fb varOf ce lits

/-- Check packed clauses `[start, start + count)` in `clauseDB`. -/
@[expose] noncomputable def checkSubOrigRange (A B : ℕ) (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (px py kap : Fin C.n → ℤ)
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool)))
    (compGuards : List (List (Fin C.n) × List (Fin C.n)))
    (childEdges : List (List (Fin C.n × Fin C.n)))
    (varOf : ℕ → Option (SubVar C))
    (clauseDB : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 =>
    checkSubOrigClause A B C nbrs px py kap U fb sep2 compGuards childEdges varOf (clauseOf clauseDB start) &&
      checkSubOrigRange A B C nbrs px py kap U fb sep2 compGuards childEdges varOf clauseDB (start + 1) count

/-! ## Core Forest & Graph-Separation Lemmas -/

private lemma isAncestor_not_rim' {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hx : C.nRim ≤ x.val) (hanc : FinGraph.IsAncestor C.rimVerts par x z) :
    C.nRim ≤ z.val := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hstep _ _ =>
    have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega

private lemma isAncestor_step_par' {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hz : C.nRim ≤ z.val) (hanc : FinGraph.IsAncestor C.rimVerts par x (par z)) :
    FinGraph.IsAncestor C.rimVerts par x z :=
  Relation.ReflTransGen.head ⟨by rw [C.mem_rimVerts]; omega, rfl⟩ hanc

private lemma isAncestor_of_ne_par' {C : CapComplex} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hanc : FinGraph.IsAncestor C.rimVerts par x z) (hne : z ≠ x) :
    FinGraph.IsAncestor C.rimVerts par x (par z) := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest _ => rwa [hstep.2] at hrest

private lemma isAncestor_asym' {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {z x : Fin C.n} (hne : z ≠ x)
    (h1 : FinGraph.IsAncestor C.rimVerts par x z)
    (h2 : FinGraph.IsAncestor C.rimVerts par z x) : False := by
  have hz_int : C.nRim ≤ z.val := by
    cases h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hne
    | head hstep _ _ => have := hstep.1; rw [C.mem_rimVerts] at this; omega
  have hpx := isAncestor_of_ne_par' h1 hne
  have hd1 := isAncestor_depth_le hrim hpx
  have hd2 := isAncestor_depth_le hrim h2
  have hdp := forestDepth_par hrim hz_int
  omega

private lemma isAncestor_not_cycle' {C : CapComplex} {par : Fin C.n → Fin C.n}
    (hrim : C.IsRimForest par) {z : Fin C.n} (hz : C.nRim ≤ z.val) :
    ¬ FinGraph.IsAncestor C.rimVerts par z (par z) := by
  intro hanc
  have h1 := isAncestor_depth_le hrim hanc
  have h2 := forestDepth_par hrim hz
  omega

/-- Helper: under `checkNbrs C nbrs = true` and `C.IsRimForest par`, every interior vertex `z`
has `par z ∈ nbrs z` and `z ∈ nbrs (par z)`. -/
private lemma par_mem_nbrs_symm {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : checkNbrs C nbrs = true) {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    {z : Fin C.n} (hz : C.nRim ≤ z.val) :
    par z ∈ nbrs z ∧ z ∈ nbrs (par z) := by
  have hadj : primalAdj C.intEdges z (par z) := hrim.2.1 z hz
  have hsymm : primalAdj C.intEdges (par z) z := by
    unfold primalAdj at hadj ⊢
    rcases hadj with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hchk : ∀ u v : Fin C.n, primalAdj C.intEdges u v → v ∈ nbrs u := by
    intro u v huv
    unfold checkNbrs at hnbrs
    have hu := List.all_eq_true.mp hnbrs u (List.mem_finRange u)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at hu
    rcases huv with h1 | h2
    · rcases (hu.2 (u, v) h1).1 with hne | hc
      · simp at hne
      · exact hc
    · rcases (hu.2 (v, u) h2).2 with hne | hc
      · simp at hne
      · exact hc
  exact ⟨hchk z (par z) hadj, hchk (par z) z hsymm⟩

/-- **Subtree containment under no external entry (`NoSubgraphExitOrEntry`):**
every descendant of `x ∈ U` stays inside `U`! -/
private lemma subtree_subset_of_no_entry {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : checkNbrs C nbrs = true)
    {U : List (Fin C.n)} {fb : List (Fin C.n × Fin C.n)}
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hno : NoSubgraphExitOrEntry C nbrs U fb par)
    {x z : Fin C.n} (hx : x ∈ U)
    (hanc : FinGraph.IsAncestor C.rimVerts par x z) : z ∈ U := by
  induction hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | @head a b hstep hrest ih =>
    have ha_int : C.nRim ≤ a.val := by
      have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega
    have hbU : par a ∈ U := hstep.2 ▸ ih
    have ha_nbr : a ∈ nbrs (par a) := (par_mem_nbrs_symm hnbrs hrim ha_int).2
    by_contra ha_not
    exact hno.2 (par a) hbU a ha_nbr ha_int ha_not rfl

/-- **Guarded component containment:** if `A ⊆ U` is closed in `U` avoiding `gs`, `x ∈ A`,
and no `g ∈ gs` is a strict descendant of `x`, then every descendant of `x` lies in `A`! -/
private lemma subtree_subset_of_closed_avoiding {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : checkNbrs C nbrs = true)
    {U gs A : List (Fin C.n)} {fb : List (Fin C.n × Fin C.n)}
    (hclosed : checkCompGuardClosed C nbrs U gs A = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hno : NoSubgraphExitOrEntry C nbrs U fb par)
    {x : Fin C.n} (hxA : x ∈ A)
    (hno_gs : ∀ g ∈ gs, ¬ (FinGraph.IsAncestor C.rimVerts par x g ∧ g ≠ x))
    {z : Fin C.n} (hanc : FinGraph.IsAncestor C.rimVerts par x z) : z ∈ A := by
  unfold checkCompGuardClosed at hclosed
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.contains_iff_mem] at hclosed
  have hxU : x ∈ U := (hclosed.2 x hxA).1.2
  induction hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hxA
  | @head a b hstep hrest ih =>
    have ha_int : C.nRim ≤ a.val := by
      have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega
    have hbA : par a ∈ A := hstep.2 ▸ ih
    have haU : a ∈ U :=
      subtree_subset_of_no_entry hnbrs hrim hno hxU (Relation.ReflTransGen.head hstep hrest)
    have ha_nbr : a ∈ nbrs (par a) := (par_mem_nbrs_symm hnbrs hrim ha_int).2
    have hstep_cl := (hclosed.2 (par a) hbA).2 a ha_nbr
    rcases hstep_cl with ((h_rim | h_notU) | h_inA) | h_inGs
    · omega
    · exfalso; exact (List.contains_iff_mem.mpr haU ▸ h_notU : true = false) |> Bool.noConfusion
    · exact h_inA
    · by_cases hax : a = x
      · exact hax ▸ hxA
      · exfalso
        exact hno_gs a h_inGs ⟨Relation.ReflTransGen.head hstep hrest, hax⟩

/-- **2-Separator Path Bridge (`struct_D_2sep_2` and `struct_D_2sep_3`):**
If `{s1, s2}` separates `inA` from its complement in the interior graph, `inA y = true`,
`inA x = false`, `x ∉ {s1, s2}`, `par s1 = y`, and `x` is an ancestor of `s1`, then the
parent path from `y` to `x` MUST pass through `s2`, giving BOTH:
`IsAncestor par s2 y` (`struct_D_2sep_3`) AND `IsAncestor par x s2` (`struct_D_2sep_2`)! -/
private lemma isAncestor_2sep_bridge {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : checkNbrs C nbrs = true)
    {s1 s2 : Fin C.n} {inA : Fin C.n → Bool}
    (hsep : checkSep2Closed C nbrs s1 s2 inA = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    {y x : Fin C.n} (hx_int : C.nRim ≤ x.val)
    (hyA : inA y = true) (hxA : inA x = false)
    (hxs1 : x ≠ s1) (hxs2 : x ≠ s2)
    (hps1 : par s1 = y)
    (hanc_s1 : FinGraph.IsAncestor C.rimVerts par x s1) :
    FinGraph.IsAncestor C.rimVerts par s2 y ∧ FinGraph.IsAncestor C.rimVerts par x s2 := by
  have hs1_int : C.nRim ≤ s1.val := isAncestor_not_rim' hx_int hanc_s1
  have hanc_y : FinGraph.IsAncestor C.rimVerts par x y := by
    have := isAncestor_of_ne_par' hanc_s1 hxs1.symm; rwa [hps1] at this
  have hdy_lt : forestDepth C par hrim y < forestDepth C par hrim s1 := by
    have := forestDepth_par hrim hs1_int; rw [hps1] at this; omega
  have hcl : ∀ u : Fin C.n, inA u = true → ∀ w ∈ nbrs u,
      w.val < C.nRim ∨ inA w = true ∨ w = s1 ∨ w = s2 := by
    intro u hu w hw
    unfold checkSep2Closed at hsep
    have h1 := List.all_eq_true.mp hsep u (List.mem_finRange u)
    simp only [hu, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 w hw
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    tauto
  have hmain : ∀ v : Fin C.n, FinGraph.IsAncestor C.rimVerts par x v →
      forestDepth C par hrim v < forestDepth C par hrim s1 →
      inA v = true →
      FinGraph.IsAncestor C.rimVerts par s2 v ∧ FinGraph.IsAncestor C.rimVerts par x s2 := by
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ hxT; rw [hxA] at hxT; cases hxT
    | @head a b hstep hrest ih =>
      intro hda haA
      have ha_int : C.nRim ≤ a.val := by
        have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega
      have hba : par a = b := hstep.2.symm
      have hb_int : C.nRim ≤ b.val := isAncestor_not_rim' hx_int hrest
      have hdb_lt : forestDepth C par hrim b < forestDepth C par hrim s1 := by
        have := forestDepth_par hrim ha_int; rw [hba] at this; omega
      have hb_nbr : b ∈ nbrs a := hba ▸ (par_mem_nbrs_symm hnbrs hrim ha_int).1
      rcases hcl a haA b hb_nbr with hrim_b | hbA | hbs1 | hbs2
      · omega
      · obtain ⟨h1, h2⟩ := ih hdb_lt hbA
        exact ⟨isAncestor_step_par' ha_int (hba.symm ▸ h1), h2⟩
      · subst hbs1; omega
      · subst hbs2
        exact ⟨isAncestor_step_par' ha_int (hba.symm ▸ Relation.ReflTransGen.refl), hrest⟩
  exact hmain y hanc_y hdy_lt hyA

/-- **2-Separator Subtree Exclusion (`sepOuts` in `ovl_edge_sec`):**
If `{s1, s2}` separates `inA` from its complement in the interior graph, `inA u = true`,
`inA x = false`, `x ∉ {s1, s2}`, `u ≠ s1`, `s2` is not a strict descendant of `x`, and
`u` is not a strict descendant of `s1`, then `u` cannot be a strict descendant of `x`! -/
private lemma isAncestor_2sep_out {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : checkNbrs C nbrs = true)
    {s1 s2 : Fin C.n} {inA : Fin C.n → Bool}
    (hsep : checkSep2Closed C nbrs s1 s2 inA = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    {u x : Fin C.n} (hx_int : C.nRim ≤ x.val)
    (huA : inA u = true) (hxA : inA x = false)
    (hxs2 : x ≠ s2) (hus1 : u ≠ s1)
    (hno_s2 : ¬ (FinGraph.IsAncestor C.rimVerts par x s2 ∧ s2 ≠ x))
    (hno_us1 : ¬ (FinGraph.IsAncestor C.rimVerts par s1 u ∧ u ≠ s1)) :
    ¬ (FinGraph.IsAncestor C.rimVerts par x u ∧ u ≠ x) := by
  rintro ⟨hanc, _⟩
  have hcl : ∀ v : Fin C.n, inA v = true → ∀ w ∈ nbrs v,
      w.val < C.nRim ∨ inA w = true ∨ w = s1 ∨ w = s2 := by
    intro v hv w hw
    unfold checkSep2Closed at hsep
    have h1 := List.all_eq_true.mp hsep v (List.mem_finRange v)
    simp only [hv, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 w hw
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    tauto
  have hmain : ∀ v : Fin C.n, FinGraph.IsAncestor C.rimVerts par x v →
      inA v = true →
      FinGraph.IsAncestor C.rimVerts par s1 v ∨ FinGraph.IsAncestor C.rimVerts par x s2 := by
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => intro hxT; rw [hxA] at hxT; cases hxT
    | @head a b hstep hrest ih =>
      intro haA
      have ha_int : C.nRim ≤ a.val := by
        have hnot := hstep.1; rw [C.mem_rimVerts] at hnot; omega
      have hba : par a = b := hstep.2.symm
      have hb_int : C.nRim ≤ b.val := isAncestor_not_rim' hx_int hrest
      have hb_nbr : b ∈ nbrs a := hba ▸ (par_mem_nbrs_symm hnbrs hrim ha_int).1
      rcases hcl a haA b hb_nbr with hrim_b | hbA | hbs1 | hbs2
      · omega
      · rcases ih hbA with h1 | h2
        · exact Or.inl (isAncestor_step_par' ha_int (hba.symm ▸ h1))
        · exact Or.inr h2
      · subst hbs1
        exact Or.inl (isAncestor_step_par' ha_int (hba.symm ▸ Relation.ReflTransGen.refl))
      · subst hbs2
        exact Or.inr hrest
  rcases hmain u hanc huA with h1 | h2
  · exact hno_us1 ⟨h1, hus1⟩
  · exact hno_s2 ⟨h2, hxs2.symm⟩

/-! ## Soundness of `edgeWeightInt`, `minSetScoreIntOn`, and `checkSubOrigClause` -/

private lemma abs_mul_pert_le' {a0 b0 δa δb : ℝ} (ha : |δa| ≤ 1) (hb : |δb| ≤ 1) :
    |(a0 + δa) * (b0 + δb) - a0 * b0| ≤ |a0| + |b0| + 1 := by
  have heq : (a0 + δa) * (b0 + δb) - a0 * b0 = a0 * δb + δa * b0 + δa * δb := by ring
  rw [heq]
  calc |a0 * δb + δa * b0 + δa * δb|
      ≤ |a0 * δb + δa * b0| + |δa * δb| := abs_add_le _ _
    _ ≤ (|a0 * δb| + |δa * b0|) + |δa * δb| := by linarith [abs_add_le (a0 * δb) (δa * b0)]
    _ = |a0| * |δb| + |δa| * |b0| + |δa| * |δb| := by simp only [abs_mul]
    _ ≤ |a0| * 1 + 1 * |b0| + 1 * 1 := by
        have h1 : |a0| * |δb| ≤ |a0| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg a0)
        have h2 : |δa| * |b0| ≤ 1 * |b0| := mul_le_mul_of_nonneg_right ha (abs_nonneg b0)
        have h3 : |δa| * |δb| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg δb) zero_le_one
        linarith
    _ = |a0| + |b0| + 1 := by ring

/-- Soundness of on-the-fly `edgeWeightInt` directly from `checkCoordKapFloor` (zero table storage!). -/
private lemma edgeWeightInt_le_rawRat {A B pScale kapScale : ℕ} {C : CapComplex}
    {PR : Fin C.n → RawRat × RawRat} {kapR : Fin C.n → RawRat}
    {px py kap : Fin C.n → ℤ}
    (hbnd : checkCoordKapFloor pScale kapScale C PR kapR px py kap = true)
    (x y z : Fin C.n) (hz_int : C.nRim ≤ z.val) :
    0 < kapScale * pScale * pScale ∧
    ((edgeWeightInt A B px py kap x y z : ℝ) / ((kapScale * pScale * pScale : ℕ) : ℝ)) ≤
      (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))).toR := by
  unfold checkCoordKapFloor at hbnd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbnd
  obtain ⟨⟨hpPos, hkPos⟩, hvb⟩ := hbnd
  have hpR : (0 : ℝ) < (pScale : ℝ) := Nat.cast_pos.mpr hpPos
  have hkR : (0 : ℝ) < (kapScale : ℝ) := Nat.cast_pos.mpr hkPos
  have hdenom_pos_nat : 0 < kapScale * pScale * pScale := Nat.mul_pos (Nat.mul_pos hkPos hpPos) hpPos
  refine ⟨hdenom_pos_nat, ?_⟩
  have hvb' : ∀ v : Fin C.n,
      (0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (kapR v).2) ∧
      ((px v : ℝ) ≤ (PR v).1.toR * (pScale : ℝ) ∧ (PR v).1.toR * (pScale : ℝ) ≤ (px v : ℝ) + 1) ∧
      ((py v : ℝ) ≤ (PR v).2.toR * (pScale : ℝ) ∧ (PR v).2.toR * (pScale : ℝ) ≤ (py v : ℝ) + 1) ∧
      (C.nRim ≤ v.val → (kap v : ℝ) ≤ (kapR v).toR * (kapScale : ℝ) ∧ (kapR v).toR * (kapScale : ℝ) ≤ (kap v : ℝ) + 1) := by
    intro v
    have h := hvb v (List.mem_finRange v)
    obtain ⟨⟨⟨⟨⟨hden, hx1⟩, hx2⟩, hy1⟩, hy2⟩, hk⟩ := h
    have hx1' := RawRat.leB_sound hx1; have hx2' := RawRat.leB_sound hx2
    have hy1' := RawRat.leB_sound hy1; have hy2' := RawRat.leB_sound hy2
    simp only [RawRat.toR, Int.cast_add, Int.cast_one] at hx1' hx2' hy1' hy2'
    refine ⟨hden, ⟨(div_le_iff₀ hpR).mp hx1', (le_div_iff₀ hpR).mp hx2'⟩,
      ⟨(div_le_iff₀ hpR).mp hy1', (le_div_iff₀ hpR).mp hy2'⟩, fun hv => ?_⟩
    simp only [hv, ↓reduceIte, Bool.and_eq_true] at hk
    have hk1' := RawRat.leB_sound hk.1; have hk2' := RawRat.leB_sound hk.2
    simp only [RawRat.toR, Int.cast_add, Int.cast_one] at hk1' hk2'
    exact ⟨(div_le_iff₀ hkR).mp hk1', (le_div_iff₀ hkR).mp hk2'⟩
  have hden_sub : ∀ {a b : RawRat}, 0 < a.2 → 0 < b.2 → 0 < (RawRat.sub a b).2 := fun ha hb => Nat.mul_pos ha hb
  have hnatAbs_cast : ∀ m : ℤ, ((Int.ofNat m.natAbs : ℤ) : ℝ) = |(m : ℝ)| := by
    intro m; rw [Int.ofNat_eq_natCast, Int.cast_natCast, ← Int.cast_abs]; simp
  set δzx : ℝ := ((PR z).1.toR - (PR x).1.toR) * (pScale : ℝ) - ((px z - px x : ℤ) : ℝ)
  set δxy : ℝ := ((PR y).1.toR - (PR x).1.toR) * (pScale : ℝ) - ((px y - px x : ℤ) : ℝ)
  set ηzx : ℝ := ((PR z).2.toR - (PR x).2.toR) * (pScale : ℝ) - ((py z - py x : ℤ) : ℝ)
  set ηxy : ℝ := ((PR y).2.toR - (PR x).2.toR) * (pScale : ℝ) - ((py y - py x : ℤ) : ℝ)
  have hδzx : |δzx| ≤ 1 := abs_le.mpr (by dsimp only [δzx]; push_cast; constructor <;> linarith [(hvb' z).2.1.1, (hvb' z).2.1.2, (hvb' x).2.1.1, (hvb' x).2.1.2])
  have hδxy : |δxy| ≤ 1 := abs_le.mpr (by dsimp only [δxy]; push_cast; constructor <;> linarith [(hvb' y).2.1.1, (hvb' y).2.1.2, (hvb' x).2.1.1, (hvb' x).2.1.2])
  have hηzx : |ηzx| ≤ 1 := abs_le.mpr (by dsimp only [ηzx]; push_cast; constructor <;> linarith [(hvb' z).2.2.1.1, (hvb' z).2.2.1.2, (hvb' x).2.2.1.1, (hvb' x).2.2.1.2])
  have hηxy : |ηxy| ≤ 1 := abs_le.mpr (by dsimp only [ηxy]; push_cast; constructor <;> linarith [(hvb' y).2.2.1.1, (hvb' y).2.2.1.2, (hvb' x).2.2.1.1, (hvb' x).2.2.1.2])
  have hdot_eq : (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x))).toR =
      (A : ℝ) * (((PR z).1.toR - (PR x).1.toR) * ((PR y).1.toR - (PR x).1.toR)) +
      (B : ℝ) * (((PR z).2.toR - (PR x).2.toR) * ((PR y).2.toR - (PR x).2.toR)) := by
    rw [dot2AnisoRaw_toR A B (hden_sub (hvb' z).1.1 (hvb' x).1.1) (hden_sub (hvb' z).1.2.1 (hvb' x).1.2.1)
      (hden_sub (hvb' y).1.1 (hvb' x).1.1) (hden_sub (hvb' y).1.2.1 (hvb' x).1.2.1)]
    simp only [sub2Raw, RawRat.toR_sub (hvb' _).1.1 (hvb' _).1.1, RawRat.toR_sub (hvb' _).1.2.1 (hvb' _).1.2.1]
    ring
  set dotReal := (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x))).toR
  set dot0Z : ℤ := Int.ofNat A * ((px z - px x) * (px y - px x)) + Int.ofNat B * ((py z - py x) * (py y - py x))
  set dotErrZ : ℤ := Int.ofNat A * (Int.ofNat (px z - px x).natAbs + Int.ofNat (px y - px x).natAbs + 1) +
    Int.ofNat B * (Int.ofNat (py z - py x).natAbs + Int.ofNat (py y - py x).natAbs + 1)
  set δd : ℝ := dotReal * ((pScale : ℝ) * (pScale : ℝ)) - (dot0Z : ℝ)
  have hδd : |δd| ≤ (dotErrZ : ℝ) := by
    set ex : ℝ := (((px z - px x : ℤ) : ℝ) + δzx) * (((px y - px x : ℤ) : ℝ) + δxy) -
      ((px z - px x : ℤ) : ℝ) * ((px y - px x : ℤ) : ℝ)
    set ey : ℝ := (((py z - py x : ℤ) : ℝ) + ηzx) * (((py y - py x : ℤ) : ℝ) + ηxy) -
      ((py z - py x : ℤ) : ℝ) * ((py y - py x : ℤ) : ℝ)
    have hdiff : δd = (A : ℝ) * ex + (B : ℝ) * ey := by
      dsimp only [δd, dot0Z, ex, ey, δzx, δxy, ηzx, ηxy]
      rw [hdot_eq]; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    rw [hdiff]
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hx_err : |ex| ≤ |((px z - px x : ℤ) : ℝ)| + |((px y - px x : ℤ) : ℝ)| + 1 :=
      abs_mul_pert_le' hδzx hδxy
    have hy_err : |ey| ≤ |((py z - py x : ℤ) : ℝ)| + |((py y - py x : ℤ) : ℝ)| + 1 :=
      abs_mul_pert_le' hηzx hηxy
    have h1 := mul_le_mul_of_nonneg_left hx_err hA0
    have h2 := mul_le_mul_of_nonneg_left hy_err hB0
    have herr_cast : (dotErrZ : ℝ) =
        (A : ℝ) * (|((px z - px x : ℤ) : ℝ)| + |((px y - px x : ℤ) : ℝ)| + 1) +
        (B : ℝ) * (|((py z - py x : ℤ) : ℝ)| + |((py y - py x : ℤ) : ℝ)| + 1) := by
      dsimp only [dotErrZ]; push_cast
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; simp
    rw [herr_cast]
    calc |(A : ℝ) * ex + (B : ℝ) * ey|
        ≤ |(A : ℝ) * ex| + |(B : ℝ) * ey| := abs_add_le _ _
      _ = (A : ℝ) * |ex| + (B : ℝ) * |ey| := by rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0]
      _ ≤ _ := by linarith
  have hk_bnd := (hvb' z).2.2.2 hz_int
  set δk : ℝ := (kapR z).toR * (kapScale : ℝ) - (kap z : ℝ)
  have hδk_abs : |δk| ≤ 1 := abs_le.mpr ⟨by dsimp only [δk]; linarith [hk_bnd.1], by dsimp only [δk]; linarith [hk_bnd.2]⟩
  have hprod_ge : (edgeWeightInt A B px py kap x y z : ℝ) ≤
      ((kapR z).toR * (kapScale : ℝ)) * (dotReal * ((pScale : ℝ) * (pScale : ℝ))) := by
    have hfac : ((kapR z).toR * (kapScale : ℝ)) * (dotReal * ((pScale : ℝ) * (pScale : ℝ))) -
        (kap z : ℝ) * (dot0Z : ℝ) = (kap z : ℝ) * δd + δk * (dot0Z : ℝ) + δk * δd := by
      dsimp only [δk, δd]; ring
    have h1 : -(|(kap z : ℝ)| * (dotErrZ : ℝ)) ≤ (kap z : ℝ) * δd := by
      have habs : |(kap z : ℝ) * δd| ≤ |(kap z : ℝ)| * (dotErrZ : ℝ) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hδd (abs_nonneg _)
      exact (abs_le.mp habs).1
    have h2 : -|(dot0Z : ℝ)| ≤ δk * (dot0Z : ℝ) := by
      have habs : |δk * (dot0Z : ℝ)| ≤ 1 * |(dot0Z : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδk_abs (abs_nonneg _)
      linarith [(abs_le.mp habs).1]
    have h3 : -(dotErrZ : ℝ) ≤ δk * δd := by
      have habs : |δk * δd| ≤ 1 * (dotErrZ : ℝ) := by
        rw [abs_mul]; exact mul_le_mul hδk_abs hδd (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp habs).1]
    have hcast : (edgeWeightInt A B px py kap x y z : ℝ) =
        (kap z : ℝ) * (dot0Z : ℝ) - (|(kap z : ℝ)| + 1) * (dotErrZ : ℝ) - |(dot0Z : ℝ)| := by
      unfold edgeWeightInt; change ((kap z * dot0Z - (Int.ofNat (kap z).natAbs + 1) * dotErrZ - Int.ofNat dot0Z.natAbs : ℤ) : ℝ) = _
      push_cast; rw [hnatAbs_cast, hnatAbs_cast]
    rw [hcast]; linarith
  have hdenomR : (0 : ℝ) < ((kapScale * pScale * pScale : ℕ) : ℝ) := Nat.cast_pos.mpr hdenom_pos_nat
  rw [RawRat.toR_mul, div_le_iff₀ hdenomR]
  have hprod_eq : ((kapR z).toR * (kapScale : ℝ)) * (dotReal * ((pScale : ℝ) * (pScale : ℝ))) =
      ((kapR z).toR * dotReal) * ((kapScale * pScale * pScale : ℕ) : ℝ) := by push_cast; ring
  rwa [hprod_eq] at hprod_ge

private lemma minSetScoreIntOn_le_sum {n : ℕ} {A B : ℕ} {px py kap : Fin n → ℤ}
    {A_set : List (Fin n)} (hnd : A_set.Nodup)
    (x y : Fin n) (S : Finset (Fin n)) (ins outs : List (Fin n))
    (hS_sub : ∀ z ∈ S, z ∈ A_set ∧ z ≠ x)
    (hins_A : ∀ z ∈ ins, z ∈ A_set ∧ z ≠ x)
    (hins : ∀ z ∈ ins, z ∈ S)
    (houts : ∀ u ∈ outs, u ∉ S)
    (f : Fin n → ℝ) (scale : ℕ) (hscale : 0 < scale)
    (hlo : ∀ z ∈ A_set, z ≠ x → ((edgeWeightInt A B px py kap x y z : ℝ) / (scale : ℝ)) ≤ f z) :
    ((minSetScoreIntOn A B px py kap A_set x y ins outs : ℝ) / (scale : ℝ)) ≤ ∑ z ∈ S, f z := by
  have hsc : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  unfold minSetScoreIntOn
  rw [← List.sum_toFinset _ hnd]
  let gZ : Fin n → ℤ := fun z =>
    if z == x then 0
    else if ins.contains z then edgeWeightInt A B px py kap x y z
    else if outs.contains z then 0
    else min 0 (edgeWeightInt A B px py kap x y z)
  change ((∑ z ∈ A_set.toFinset, gZ z : ℤ) : ℝ) / (scale : ℝ) ≤ ∑ z ∈ S, f z
  rw [Int.cast_sum, Finset.sum_div]
  have hS_sub_fin : S ⊆ A_set.toFinset := fun z hz => List.mem_toFinset.mpr (hS_sub z hz).1
  have hS_eq : ∑ z ∈ S, f z = ∑ z ∈ A_set.toFinset, if z ∈ S then f z else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub_fin]
  rw [hS_eq]
  refine Finset.sum_le_sum fun z hzA => ?_
  have hzA' : z ∈ A_set := List.mem_toFinset.mp hzA
  dsimp only [gZ]
  by_cases hzp : z = x
  · subst hzp
    have hznot : z ∉ S := fun hzS => (hS_sub z hzS).2 rfl
    simp [hznot]
  · have hcond : (z == x) = false := beq_false_of_ne hzp
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hzi : ins.contains z = true
    · have hzS : z ∈ S := hins z (List.contains_iff_mem.mp hzi)
      simp only [hzi, ↓reduceIte, hzS]
      exact hlo z hzA' hzp
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte]
      by_cases hzo : outs.contains z = true
      · have hznot : z ∉ S := houts z (List.contains_iff_mem.mp hzo)
        simp only [hzo, ↓reduceIte, hznot, Int.cast_zero, zero_div, le_refl]
      · simp only [hzo, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hzS
        · have hle : ((min 0 (edgeWeightInt A B px py kap x y z) : ℤ) : ℝ) / (scale : ℝ) ≤
              (edgeWeightInt A B px py kap x y z : ℝ) / (scale : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) hsc.le
          exact le_trans hle (hlo z hzA' hzp)
        · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left _ _) hsc.le

/-- Soundness of `checkSubOrigClause`: every clause accepted by `checkSubOrigClause` is true
under `valOfSubForest C varOf par` whenever `par` is a Mode-A-free rim forest satisfying
`NoSubgraphExitOrEntry C nbrs U fb par` and all child lemmas `childEdges`! -/
theorem checkSubOrigClause_sound {A B pScale kapScale : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (px py kap : Fin C.n → ℤ)
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool)))
    (compGuards : List (List (Fin C.n) × List (Fin C.n)))
    (childEdges : List (List (Fin C.n × Fin C.n)))
    (varOf : ℕ → Option (SubVar C))
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hbnd : checkCoordKapFloor pScale kapScale C PR kapR px py kap = true)
    (hU : checkValidSubU C U = true)
    (hSep2 : sep2.all (fun (s1, s2, inA) => checkSep2Closed C nbrs s1 s2 inA) = true)
    (hCompGuards : compGuards.all (fun (gs, A0) => checkCompGuardClosed C nbrs U gs A0) = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hnoA : NoModeA (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp) par)
    (hnoExit : NoSubgraphExitOrEntry C nbrs U fb par)
    (hChildren : ∀ ce ∈ childEdges, SubgraphDisj par ce)
    (lits : List ℕ)
    (hchk : checkSubOrigClause A B C nbrs px py kap U fb sep2 compGuards childEdges varOf lits = true) :
    ClauseTrue (valOfSubForest C varOf par) lits := by
  classical
  let ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  set ν := valOfSubForest C varOf par
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := fun v =>
    of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
  have hlit_pos : ∀ {l : ℕ} {v : SubVar C},
      Nat.beq (l % 2) 0 = true → varOf (l / 2) = some v →
      (LitTrue ν l ↔ evalSubVar C par v = true) := by
    intro l v hmod hvar
    unfold LitTrue ν valOfSubForest
    rw [hvar, Nat.beq_eq.mp hmod]; simp
  have hlit_neg : ∀ {l : ℕ} {v : SubVar C},
      Nat.beq (l % 2) 0 = false → varOf (l / 2) = some v →
      (LitTrue ν l ↔ evalSubVar C par v = false) := by
    intro l v hmod hvar
    unfold LitTrue ν valOfSubForest
    have hne : l % 2 ≠ 0 := fun h => by rw [h] at hmod; cases hmod
    rw [hvar, decide_eq_false hne]
  have hevalP : ∀ z w, evalSubVar C par (.varP z w) = true ↔ par z = w := by
    intro z w; simp [evalSubVar]
  have hevalD : ∀ z x, evalSubVar C par (.varD z x) = true ↔
      (FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x) := by
    intro z x; simp [evalSubVar]
  unfold checkSubOrigClause at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with (hst | hovl) | hch
  · -- Case 1: Structural clause (`checkSubStructClause`)
    unfold checkSubStructClause at hst
    cases lits with
    | nil => cases hst
    | cons l0 rest =>
      dsimp only at hst
      cases hm0 : Nat.beq (l0 % 2) 0 <;> cases hv0 : varOf (l0 / 2)
      · rw [hm0, hv0] at hst; cases hst
      · rename_i v0; rw [hm0, hv0] at hst
        cases v0 with
        | varD z x =>
          -- `struct_D_asym2`
          cases rest with
          | nil => simp at hst
          | cons l1 rest1 =>
            cases rest1 with
            | cons _ _ => simp at hst
            | nil =>
              simp only [List.map_cons, List.map_nil] at hst
              cases hm1 : Nat.beq (l1 % 2) 0 <;> cases hv1 : varOf (l1 / 2)
              · rw [hm1, hv1] at hst; cases hst
              · rename_i v1; rw [hm1, hv1] at hst
                cases v1 with
                | varP _ _ => cases hst
                | varD x' z' =>
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                  rcases hst with ⟨⟨rfl, rfl⟩, hne⟩
                  by_cases h1 : FinGraph.IsAncestor C.rimVerts par x z ∧ z ≠ x
                  · refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp only [evalSubVar, decide_eq_false_iff_not, not_and]
                    intro h2 _; exact isAncestor_asym' hrim hne h1.1 h2
                  · refine ⟨l0, by simp, (hlit_neg hm0 hv0).mpr ?_⟩
                    simp [evalSubVar, h1]
              · rw [hm1, hv1] at hst; cases hst
              · rw [hm1, hv1] at hst; cases hst
        | varP z w =>
          by_cases hpzw : par z = w
          · cases rest with
            | nil => simp at hst
            | cons l1 rest1 =>
              cases rest1 with
              | nil =>
                simp only [List.map_cons, List.map_nil] at hst
                cases hm1 : Nat.beq (l1 % 2) 0 <;> cases hv1 : varOf (l1 / 2)
                · rw [hm1, hv1] at hst; cases hst
                · rename_i v1; rw [hm1, hv1] at hst
                  cases v1 with
                  | varP z' w' =>
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                    rcases hst with ⟨rfl, hne⟩
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp [evalSubVar, hpzw, hne]
                  | varD z' x =>
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Bool.not_eq_true', List.contains_iff_mem] at hst
                    refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                    simp only [evalSubVar, decide_eq_false_iff_not, not_and]
                    rcases hst with (⟨⟨rfl, hw_rim⟩, hx_int⟩ | ⟨⟨⟨rfl, hzU⟩, hxU⟩, hw_notU⟩) | ⟨⟨hz_int, rfl⟩, rfl⟩
                    · intro hanc hne
                      have hpar := isAncestor_of_ne_par' hanc hne
                      rw [hpzw] at hpar
                      have := isAncestor_not_rim' hx_int hpar
                      omega
                    · intro hanc hne
                      have hpar := isAncestor_of_ne_par' hanc hne
                      rw [hpzw] at hpar
                      have hwU := subtree_subset_of_no_entry hnbrs hrim hnoExit hxU hpar
                      exact Bool.noConfusion (List.contains_iff_mem.mpr hwU ▸ hw_notU : true = false)
                    · intro hanc _
                      rw [← hpzw] at hanc
                      exact isAncestor_not_cycle' hrim hz_int hanc
                · rw [hm1, hv1] at hst; cases hst
                · rename_i v1; rw [hm1, hv1] at hst
                  cases v1 with
                  | varP _ _ => cases hst
                  | varD z' w' =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                    rcases hst with ⟨⟨⟨hz_int, rfl⟩, rfl⟩, hne⟩
                    refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                    rw [hevalD]; exact ⟨isAncestor_step_par' hz_int (hpzw ▸ Relation.ReflTransGen.refl), hne⟩
              | cons l2 rest2 =>
                cases rest2 with
                | cons _ _ => simp at hst
                | nil =>
                  simp only [List.map_cons, List.map_nil] at hst
                  cases hm1 : Nat.beq (l1 % 2) 0 <;> cases hm2 : Nat.beq (l2 % 2) 0
                  · rw [hm1, hm2] at hst
                    cases hv1 : varOf (l1 / 2) <;> cases hv2 : varOf (l2 / 2) <;> simp [hv1, hv2] at hst
                  · cases hv1 : varOf (l1 / 2) with
                    | none => simp [hm1, hm2, hv1] at hst
                    | some v1 =>
                      cases hv2 : varOf (l2 / 2) with
                      | none => simp [hm1, hm2, hv1, hv2] at hst
                      | some v2 =>
                        rw [hm1, hm2, hv1, hv2] at hst
                        cases v1 <;> cases v2 <;> try (dsimp only at hst; cases hst)
                        rename_i a b c d
                        dsimp only at hst
                        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                          bne_iff_ne, List.any_eq_true, Bool.not_eq_true'] at hst
                        rcases hst with (⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hne⟩ | ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hne⟩) |
                            ⟨⟨rfl, hb_int⟩, ⟨⟨s1, s2, inA⟩, hmem_sep, hsep_case⟩⟩
                        · -- `struct_D_dn`
                          by_cases h1 : FinGraph.IsAncestor C.rimVerts par b a ∧ a ≠ b
                          · refine ⟨l2, by simp, (hlit_pos hm2 hv2).mpr ?_⟩
                            rw [hevalD]; exact ⟨isAncestor_step_par' hz_int (hpzw.symm ▸ h1.1), hne⟩
                          · refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                            simp [evalSubVar, h1]
                        · -- `struct_D_up`
                          by_cases h1 : FinGraph.IsAncestor C.rimVerts par b a ∧ a ≠ b
                          · refine ⟨l2, by simp, (hlit_pos hm2 hv2).mpr ?_⟩
                            rw [hevalD]
                            have hwb := isAncestor_of_ne_par' h1.1 h1.2
                            rw [hpzw] at hwb; exact ⟨hwb, hne⟩
                          · refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                            simp [evalSubVar, h1]
                        · -- `struct_D_2sep_2` or `struct_D_2sep_3`
                          have hsep_cl : checkSep2Closed C nbrs s1 s2 inA = true :=
                            List.all_eq_true.mp hSep2 (s1, s2, inA) hmem_sep
                          have hsep_cl_symm : checkSep2Closed C nbrs s2 s1 inA = true := by
                            unfold checkSep2Closed at hsep_cl ⊢
                            rw [List.all_eq_true] at hsep_cl ⊢
                            intro u hu; have h1 := hsep_cl u hu
                            simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 ⊢
                            rcases h1 with h1 | h1
                            · exact Or.inl h1
                            · right; intro v hv; have h2 := h1 v hv; tauto
                          by_cases h1 : FinGraph.IsAncestor C.rimVerts par b a ∧ a ≠ b
                          · refine ⟨l2, by simp, (hlit_pos hm2 hv2).mpr ?_⟩
                            rw [hevalD]
                            rcases hsep_case with ⟨⟨⟨⟨⟨rfl, hcd⟩, hwA⟩, hbA⟩, hbs1⟩, hbs2⟩ |
                                                  ⟨⟨⟨⟨⟨rfl, hcd⟩, hwA⟩, hbA⟩, hbs1⟩, hbs2⟩
                            · obtain ⟨hbr1, hbr2⟩ := isAncestor_2sep_bridge hnbrs hsep_cl hrim hb_int hwA hbA hbs1 hbs2 hpzw h1.1
                              rcases hcd with ⟨⟨rfl, rfl⟩, hne⟩ | ⟨⟨rfl, rfl⟩, hne⟩
                              · exact ⟨hbr2, hne⟩
                              · exact ⟨hbr1, hne⟩
                            · obtain ⟨hbr1, hbr2⟩ := isAncestor_2sep_bridge hnbrs hsep_cl_symm hrim hb_int hwA hbA hbs2 hbs1 hpzw h1.1
                              rcases hcd with ⟨⟨rfl, rfl⟩, hne⟩ | ⟨⟨rfl, rfl⟩, hne⟩
                              · exact ⟨hbr2, hne⟩
                              · exact ⟨hbr1, hne⟩
                          · refine ⟨l1, by simp, (hlit_neg hm1 hv1).mpr ?_⟩
                            simp [evalSubVar, h1]
                  · cases hv1 : varOf (l1 / 2) with
                    | none => simp [hm1, hm2, hv1] at hst
                    | some v1 =>
                      cases hv2 : varOf (l2 / 2) with
                      | none => simp [hm1, hm2, hv1, hv2] at hst
                      | some v2 =>
                        rw [hm1, hm2, hv1, hv2] at hst
                        cases v1 <;> cases v2 <;> try (dsimp only at hst; cases hst)
                        rename_i c d a b
                        dsimp only at hst
                        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hst
                        rcases hst with ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hne⟩ | ⟨⟨⟨⟨hz_int, rfl⟩, rfl⟩, rfl⟩, hne⟩
                        · by_cases h2 : FinGraph.IsAncestor C.rimVerts par b a ∧ a ≠ b
                          · refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                            rw [hevalD]; exact ⟨isAncestor_step_par' hz_int (hpzw.symm ▸ h2.1), hne⟩
                          · refine ⟨l2, by simp, (hlit_neg hm2 hv2).mpr ?_⟩
                            simp [evalSubVar, h2]
                        · by_cases h2 : FinGraph.IsAncestor C.rimVerts par b a ∧ a ≠ b
                          · refine ⟨l1, by simp, (hlit_pos hm1 hv1).mpr ?_⟩
                            rw [hevalD]
                            have hwb := isAncestor_of_ne_par' h2.1 h2.2
                            rw [hpzw] at hwb; exact ⟨hwb, hne⟩
                          · refine ⟨l2, by simp, (hlit_neg hm2 hv2).mpr ?_⟩
                            simp [evalSubVar, h2]
                  · rw [hm1, hm2] at hst
                    cases hv1 : varOf (l1 / 2) <;> cases hv2 : varOf (l2 / 2) <;> simp [hv1, hv2] at hst
          · refine ⟨l0, by simp, (hlit_neg hm0 hv0).mpr ?_⟩
            simp [evalSubVar, hpzw]
      · rw [hm0, hv0] at hst; cases hst
      · rename_i v0; rw [hm0, hv0] at hst
        cases v0 with
        | varD _ _ => cases hst
        | varP z _ =>
          -- `struct_P_alo`
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true,
            Bool.or_eq_true, List.any_eq_true] at hst
          obtain ⟨⟨hz_int, _⟩, hall⟩ := hst
          have hpz_nbr : par z ∈ nbrs z := (par_mem_nbrs_symm hnbrs hrim hz_int).1
          rcases hall (par z) hpz_nbr with hfb | ⟨l, hl, hmod, hvar⟩
          · exact absurd rfl (hnoExit.1 (z, par z) hfb)
          · cases hvl : varOf (l / 2) with
            | none => rw [hvl] at hvar; cases hvar
            | some av =>
              rw [hvl] at hvar
              cases av with
              | varD _ _ => cases hvar
              | varP z' w' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hvar
                rcases hvar with ⟨rfl, rfl⟩
                exact ⟨l, hl, (hlit_pos hmod hvl).mpr (by simp [evalSubVar])⟩
  · -- Case 2: Mode-A `ovl_edge` clause (`checkSubOvlEdge`)
    unfold checkSubOvlEdge at hovl
    cases lits with
    | nil => cases hovl
    | cons l0 rest =>
      dsimp only at hovl
      cases hm0 : Nat.beq (l0 % 2) 0
      · rw [hm0] at hovl
        cases hv0 : varOf (l0 / 2) with
        | none => rw [hv0] at hovl; cases hovl
        | some v0 =>
          rw [hv0] at hovl
          cases v0 with
          | varD _ _ => cases hovl
          | varP x y =>
            by_cases hpxy : par x = y
            · by_cases hx_cond : (decide (C.nRim ≤ x.val) && U.contains x) = true
              · simp only [hx_cond, ↓reduceIte] at hovl
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx_cond
                obtain ⟨hx_int, hxU⟩ := hx_cond
                cases hpt : parseSubEdgeTail varOf x rest with
                | none => rw [hpt] at hovl; cases hovl
                | some io =>
                    rcases io with ⟨ins, outs, sepOuts⟩
                    rw [hpt] at hovl
                    have htail_mem : ∀ (ls : List ℕ) (is os : List (Fin C.n)) (ss : List (Fin C.n × Fin C.n)),
                        parseSubEdgeTail varOf x ls = some (is, os, ss) →
                        (∀ u ∈ is, ∃ l ∈ ls, Nat.beq (l % 2) 0 = false ∧ varOf (l / 2) = some (.varD u x)) ∧
                        (∀ u ∈ os, ∃ l ∈ ls, Nat.beq (l % 2) 0 = true ∧ varOf (l / 2) = some (.varD u x)) ∧
                        (∀ p ∈ ss, ∃ l ∈ ls, Nat.beq (l % 2) 0 = true ∧ varOf (l / 2) = some (.varD p.1 p.2)) := by
                      intro ls; induction ls with
                      | nil => intro is os ss h; simp [parseSubEdgeTail] at h; rcases h with ⟨rfl, rfl, rfl⟩; simp
                      | cons a tl ih =>
                        intro is os ss h; unfold parseSubEdgeTail at h
                        cases htl : parseSubEdgeTail varOf x tl with
                        | none => rw [htl] at h; cases h
                        | some io' =>
                          rcases io' with ⟨is', os', ss'⟩; rw [htl] at h
                          have ⟨ih1, ih2, ih3⟩ := ih is' os' ss' htl
                          cases hva : varOf (a / 2) with
                          | none => rw [hva] at h; cases h
                          | some va =>
                            rw [hva] at h
                            cases va with
                            | varP _ _ => cases h
                            | varD u x' =>
                              dsimp only at h; split_ifs at h with hx' hmod hmod2
                              · have hx_eq : x' = x := beq_iff_eq.mp hx'; subst hx_eq
                                rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hrest⟩
                                rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
                                refine ⟨fun z hz => ?_, fun z hz => ?_, fun p hp => ?_⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih1 z hz; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                                · rcases List.mem_cons.mp hz with rfl | hz'
                                  · exact ⟨a, List.mem_cons_self .., hmod, hva⟩
                                  · obtain ⟨l, hl, h1, h2⟩ := ih2 z hz'; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih3 p hp; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                              · have hx_eq : x' = x := beq_iff_eq.mp hx'; subst hx_eq
                                rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hrest⟩
                                rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
                                have hmodf : Nat.beq (a % 2) 0 = false := Bool.eq_false_iff.mpr hmod
                                refine ⟨fun z hz => ?_, fun z hz => ?_, fun p hp => ?_⟩
                                · rcases List.mem_cons.mp hz with rfl | hz'
                                  · exact ⟨a, List.mem_cons_self .., hmodf, hva⟩
                                  · obtain ⟨l, hl, h1, h2⟩ := ih1 z hz'; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih2 z hz; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih3 p hp; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                              · rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hrest⟩
                                rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
                                refine ⟨fun z hz => ?_, fun z hz => ?_, fun p hp => ?_⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih1 z hz; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                                · obtain ⟨l, hl, h1, h2⟩ := ih2 z hz; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                                · rcases List.mem_cons.mp hp with rfl | hp'
                                  · exact ⟨a, List.mem_cons_self .., hmod2, hva⟩
                                  · obtain ⟨l, hl, h1, h2⟩ := ih3 p hp'; exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
                    obtain ⟨hins_l, houts_l, hsep_l⟩ := htail_mem rest ins outs sepOuts hpt
                    dsimp only at hovl
                    cases hsepOk : (sepOuts.all fun (u, s1) =>
                        sep2.any fun (a, b, inA) =>
                          ((a == s1 && outs.contains b) || (b == s1 && outs.contains a)) &&
                          inA u && !inA x && x != a && x != b && u != s1) with
                    | false => rw [hsepOk] at hovl; simp at hovl
                    | true =>
                      rw [hsepOk] at hovl
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hovl
                      by_contra hfalse
                      have hnot_rest : ∀ l ∈ rest, ¬ LitTrue ν l := fun l hl ht =>
                        hfalse ⟨l, List.mem_cons_of_mem _ hl, ht⟩
                      have hins_in : ∀ u ∈ ins, u ∈ (ac.subtree par x).erase x := by
                        intro u hu
                        obtain ⟨l, hl, hmf, hv⟩ := hins_l u hu
                        have hnt := hnot_rest l hl
                        rw [hlit_neg hmf hv, Bool.not_eq_false, hevalD] at hnt
                        exact Finset.mem_erase.mpr ⟨hnt.2, (ac.mem_subtree_iff par x u).mpr hnt.1⟩
                      have houts_out : ∀ u ∈ outs, u ∉ (ac.subtree par x).erase x := by
                        intro u hu hmem
                        obtain ⟨l, hl, hmt, hv⟩ := houts_l u hu
                        apply hnot_rest l hl
                        rw [hlit_pos hmt hv, hevalD]
                        have ⟨hne, hsub⟩ := Finset.mem_erase.mp hmem
                        exact ⟨(ac.mem_subtree_iff par x u).mp hsub, hne⟩
                      set outsAll := outs ++ sepOuts.map Prod.fst
                      have houtsAll_out : ∀ u ∈ outsAll, u ∉ (ac.subtree par x).erase x := by
                        intro u hu
                        rcases List.mem_append.mp hu with huo | hus
                        · exact houts_out u huo
                        · obtain ⟨⟨u', s1⟩, hmem_s, rfl⟩ := List.mem_map.mp hus
                          have hs_ok := List.all_eq_true.mp hsepOk (u', s1) hmem_s
                          simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                            List.contains_iff_mem, Bool.not_eq_true', bne_iff_ne] at hs_ok
                          obtain ⟨⟨a, b, inA⟩, hmem_sep, ⟨⟨⟨⟨⟨hab, huA⟩, hxA⟩, hxa⟩, hxb⟩, hus1⟩⟩ := hs_ok
                          have hsep_cl : checkSep2Closed C nbrs a b inA = true :=
                            List.all_eq_true.mp hSep2 (a, b, inA) hmem_sep
                          have hno_us1 : ¬ (FinGraph.IsAncestor C.rimVerts par s1 u' ∧ u' ≠ s1) := by
                            intro hanc
                            obtain ⟨l, hl, hmt, hv⟩ := hsep_l (u', s1) hmem_s
                            exact hnot_rest l hl ((hlit_pos hmt hv).mpr ((hevalD u' s1).mpr hanc))
                          intro hmem
                          obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hmem
                          have hanc_u := (ac.mem_subtree_iff par x u').mp hsub
                          rcases hab with ⟨rfl, hb_out⟩ | ⟨rfl, ha_out⟩
                          · have hno_b : ¬ (FinGraph.IsAncestor C.rimVerts par x b ∧ b ≠ x) := fun ⟨h1, h2⟩ =>
                              houts_out b hb_out (Finset.mem_erase.mpr ⟨h2, (ac.mem_subtree_iff par x b).mpr h1⟩)
                            exact isAncestor_2sep_out hnbrs hsep_cl hrim hx_int huA hxA hxb hus1 hno_b hno_us1 ⟨hanc_u, hne⟩
                          · have hsep_cl_symm : checkSep2Closed C nbrs b a inA = true := by
                              unfold checkSep2Closed at hsep_cl ⊢
                              rw [List.all_eq_true] at hsep_cl ⊢
                              intro v hv; have h1 := hsep_cl v hv
                              simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 ⊢
                              rcases h1 with h1 | h1
                              · exact Or.inl h1
                              · right; intro w hw; have h2 := h1 w hw; tauto
                            have hno_a : ¬ (FinGraph.IsAncestor C.rimVerts par x a ∧ a ≠ x) := fun ⟨h1, h2⟩ =>
                              houts_out a ha_out (Finset.mem_erase.mpr ⟨h2, (ac.mem_subtree_iff par x a).mpr h1⟩)
                            exact isAncestor_2sep_out hnbrs hsep_cl_symm hrim hx_int huA hxA hxa hus1 hno_a hno_us1 ⟨hanc_u, hne⟩
                      have hdisj : ¬ ∃ u ∈ ins, u ∈ outsAll := by
                        rintro ⟨u, hui, huo⟩; exact houtsAll_out u huo (hins_in u hui)
                      have hdisj_b : (!(ins.any fun u => outsAll.contains u)) = true := by
                        rw [Bool.not_eq_true', List.any_eq_false]
                        intro u hu; exact fun h => hdisj ⟨u, hu, List.contains_iff_mem.mp h⟩
                      simp only [Bool.false_eq_true, ↓reduceIte, hdisj_b, Bool.not_true] at hovl
                      -- Common finisher for any verified `A_set` containing `(ac.subtree par x).erase x`!
                      have hfinish : ∀ (A_set : List (Fin C.n)),
                          A_set.Nodup → (∀ z ∈ A_set, C.nRim ≤ z.val) →
                          (∀ z ∈ (ac.subtree par x).erase x, z ∈ A_set ∧ z ≠ x) →
                          (ins.all (fun z => A_set.contains z && z != x) &&
                            decide (0 < minSetScoreIntOn A B px py kap A_set x y ins outsAll)) = true → False := by
                        intro A_set hndA hA_int hA_sub hovlA
                        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne,
                          decide_eq_true_eq] at hovlA
                        apply hnoA
                        refine ⟨x, hx_int, ?_⟩
                        unfold AsymptoticCap.edgeScoreLin
                        have hsum_erase : ∑ z ∈ ac.subtree par x, ac.kappa z * inner ℝ (ac.P z - ac.P x) (ac.P (par x) - ac.P x) =
                            ∑ z ∈ (ac.subtree par x).erase x, ac.kappa z * inner ℝ (ac.P z - ac.P x) (ac.P y - ac.P x) := by
                          rw [hpxy, ← Finset.add_sum_erase _ _ ((ac.mem_subtree_iff par x x).mpr Relation.ReflTransGen.refl)]
                          simp
                        rw [hsum_erase]
                        have hsqAB : 0 < Real.sqrt A * Real.sqrt B :=
                          mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB))
                        have hterm : ∀ z ∈ (ac.subtree par x).erase x,
                            ac.kappa z * inner ℝ (ac.P z - ac.P x) (ac.P y - ac.P x) =
                              (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))).toR /
                                (Real.sqrt A * Real.sqrt B) := by
                          intro z hz
                          have hz_int : C.nRim ≤ z.val := hA_int z (hA_sub z hz).1
                          rw [kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap hz_int,
                            RawRat.toR_mul, div_mul_eq_mul_div]
                          congr 1; congr 1
                          have he2_inner : ∀ u v : E2, inner ℝ u v = u 0 * v 0 + u 1 * v 1 := fun u v => by
                            simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
                          rw [he2_inner, dot2AnisoRaw_toR A B
                            (Nat.mul_pos (hden' z).1 (hden' x).1) (Nat.mul_pos (hden' z).2.1 (hden' x).2.1)
                            (Nat.mul_pos (hden' y).1 (hden' x).1) (Nat.mul_pos (hden' y).2.1 (hden' x).2.1)]
                          simp only [ac, ofAnisoRatCap, anisoRawToE2, sub2Raw,
                            PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one]
                          rw [RawRat.toR_sub (hden' z).1 (hden' x).1, RawRat.toR_sub (hden' y).1 (hden' x).1,
                            RawRat.toR_sub (hden' z).2.1 (hden' x).2.1, RawRat.toR_sub (hden' y).2.1 (hden' x).2.1]
                          have hsqA : Real.sqrt A * Real.sqrt A = (A : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg A)
                          have hsqB : Real.sqrt B * Real.sqrt B = (B : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg B)
                          calc (Real.sqrt A * (PR z).1.toR - Real.sqrt A * (PR x).1.toR) *
                                 (Real.sqrt A * (PR y).1.toR - Real.sqrt A * (PR x).1.toR) +
                               (Real.sqrt B * (PR z).2.toR - Real.sqrt B * (PR x).2.toR) *
                                 (Real.sqrt B * (PR y).2.toR - Real.sqrt B * (PR x).2.toR)
                              = (Real.sqrt A * Real.sqrt A) * ((PR z).1.toR - (PR x).1.toR) * ((PR y).1.toR - (PR x).1.toR) +
                                (Real.sqrt B * Real.sqrt B) * ((PR z).2.toR - (PR x).2.toR) * ((PR y).2.toR - (PR x).2.toR) := by ring
                            _ = (A : ℝ) * ((PR z).1.toR - (PR x).1.toR) * ((PR y).1.toR - (PR x).1.toR) +
                                (B : ℝ) * ((PR z).2.toR - (PR x).2.toR) * ((PR y).2.toR - (PR x).2.toR) := by rw [hsqA, hsqB]
                        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
                        apply div_pos _ hsqAB
                        have hsc_pos : 0 < kapScale * pScale * pScale :=
                          (edgeWeightInt_le_rawRat (A := A) (B := B) hbnd x y x hx_int).1
                        have hge := minSetScoreIntOn_le_sum (A := A) (B := B) (px := px) (py := py) (kap := kap)
                          hndA x y ((ac.subtree par x).erase x) ins outsAll
                          hA_sub hovlA.1 hins_in houtsAll_out
                          (fun z => (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))).toR)
                          (kapScale * pScale * pScale) hsc_pos (fun z hzA _ =>
                            (edgeWeightInt_le_rawRat (A := A) (B := B) hbnd x y z (hA_int z hzA)).2)
                        have hpos_sc : (0 : ℝ) < (minSetScoreIntOn A B px py kap A_set x y ins outsAll : ℝ) / ((kapScale * pScale * pScale : ℕ) : ℝ) :=
                          div_pos (by exact_mod_cast hovlA.2) (Nat.cast_pos.mpr hsc_pos)
                        exact lt_of_lt_of_le hpos_sc hge
                      cases hfd : compGuards.find? fun (gs, A0) => A0.contains x && gs.all (fun g => outsAll.contains g) with
                      | none =>
                        rw [hfd] at hovl
                        unfold checkValidSubU at hU
                        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hU
                        exact hfinish U (nodup_of_listNodup hU.1) hU.2 (fun z hz => by
                          obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hz
                          exact ⟨subtree_subset_of_no_entry hnbrs hrim hnoExit hxU ((ac.mem_subtree_iff par x z).mp hsub), hne⟩) hovl
                      | some pair =>
                        rcases pair with ⟨gs, A0⟩
                        rw [hfd] at hovl
                        have hmem_cg := List.mem_of_find?_eq_some hfd
                        have hpred := List.find?_some hfd
                        simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hpred
                        have hcl_A0 : checkCompGuardClosed C nbrs U gs A0 = true :=
                          List.all_eq_true.mp hCompGuards (gs, A0) hmem_cg
                        have hcl_A0' := hcl_A0
                        unfold checkCompGuardClosed at hcl_A0'
                        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcl_A0'
                        exact hfinish A0 (nodup_of_listNodup hcl_A0'.1) (fun z hz => (hcl_A0'.2 z hz).1.1) (fun z hz => by
                          obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hz
                          have hno_gs : ∀ g ∈ gs, ¬ (FinGraph.IsAncestor C.rimVerts par x g ∧ g ≠ x) := by
                            intro g hg ⟨hanc_g, hne_g⟩
                            exact houtsAll_out g (hpred.2 g hg)
                              (Finset.mem_erase.mpr ⟨hne_g, (ac.mem_subtree_iff par x g).mpr hanc_g⟩)
                          exact ⟨subtree_subset_of_closed_avoiding hnbrs hcl_A0 hrim hnoExit hpred.1 hno_gs
                            ((ac.mem_subtree_iff par x z).mp hsub), hne⟩) hovl
              · simp only [Bool.false_eq_true, ↓reduceIte] at hovl
                split_ifs at hovl
            · refine ⟨l0, by simp, (hlit_neg hm0 hv0).mpr ?_⟩
              simp [evalSubVar, hpxy]
      · rw [hm0] at hovl; cases hovl
  · -- Case 3: Child subgraph lemma clause (`checkChildLemmaClause`)
    rw [List.any_eq_true] at hch
    obtain ⟨ce, hce_mem, hce_chk⟩ := hch
    obtain ⟨⟨u, w⟩, huw_mem, hpuw⟩ := hChildren ce hce_mem
    unfold checkChildLemmaClause at hce_chk
    have hcov := List.all_eq_true.mp hce_chk (u, w) huw_mem
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq,
      Bool.not_eq_true', List.any_eq_true] at hcov
    rcases hcov with (hfb | ⟨⟨⟨hu_int, hu_notU⟩, hwU⟩, hu_nbr⟩) | ⟨l, hl, hmatch⟩
    · exact absurd hpuw (hnoExit.1 (u, w) hfb)
    · have hu_notU' : u ∉ U := fun h => Bool.noConfusion (List.contains_iff_mem.mpr h ▸ hu_notU : true = false)
      exact absurd hpuw (hnoExit.2 w hwU u hu_nbr hu_int hu_notU')
    · cases hv : varOf (l / 2) with
      | none => rw [hv] at hmatch; cases hmatch
      | some av =>
        rw [hv] at hmatch
        cases av with
        | varD _ _ => cases hmatch
        | varP u' w' =>
          cases hm : Nat.beq (l % 2) 0
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
            rcases hmatch with ⟨rfl, hne⟩
            refine ⟨l, hl, (hlit_neg hm hv).mpr ?_⟩
            simp [evalSubVar, hpuw, hne]
          · simp only [hm, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hmatch
            rcases hmatch with ⟨rfl, rfl⟩
            refine ⟨l, hl, (hlit_pos hm hv).mpr ?_⟩
            simp [evalSubVar, hpuw]

/-- Range version of `checkSubOrigClause_sound`. -/
theorem checkSubOrigRange_sound {A B pScale kapScale : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (px py kap : Fin C.n → ℤ)
    (U : List (Fin C.n)) (fb : List (Fin C.n × Fin C.n))
    (sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool)))
    (compGuards : List (List (Fin C.n) × List (Fin C.n)))
    (childEdges : List (List (Fin C.n × Fin C.n)))
    (varOf : ℕ → Option (SubVar C))
    (clauseDB : ℕ → ℕ)
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hbnd : checkCoordKapFloor pScale kapScale C PR kapR px py kap = true)
    (hU : checkValidSubU C U = true)
    (hSep2 : sep2.all (fun (s1, s2, inA) => checkSep2Closed C nbrs s1 s2 inA) = true)
    (hCompGuards : compGuards.all (fun (gs, A0) => checkCompGuardClosed C nbrs U gs A0) = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hnoA : NoModeA (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp) par)
    (hnoExit : NoSubgraphExitOrEntry C nbrs U fb par)
    (hChildren : ∀ ce ∈ childEdges, SubgraphDisj par ce) :
    ∀ (count start : ℕ),
      checkSubOrigRange A B C nbrs px py kap U fb sep2 compGuards childEdges varOf clauseDB start count = true →
      ∀ j, start ≤ j → j < start + count →
        ClauseTrue (valOfSubForest C varOf par) (clauseOf clauseDB j) := by
  intro count
  induction count with
  | zero => intro start _ j h1 h2; omega
  | succ count ih =>
    intro start hc j h1 h2
    change (checkSubOrigClause A B C nbrs px py kap U fb sep2 compGuards childEdges varOf (clauseOf clauseDB start) &&
      checkSubOrigRange A B C nbrs px py kap U fb sep2 compGuards childEdges varOf clauseDB (start + 1) count) = true at hc
    rw [Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact checkSubOrigClause_sound gradR nbrs leftF kapR kapDen px py kap U fb sep2 compGuards childEdges
        varOf hgrad hnbrs hleftF hkap hbnd hU hSep2 hCompGuards
        hrim hnoA hnoExit hChildren _ hc.1
    · exact ih (start + 1) hc.2 j (by omega) (by omega)

/-! ## Master Hierarchical DAG Soundness Theorems -/

/-- **Subgraph Lemma Soundness Theorem:**
Proves `SubgraphDisj par outEdges` for EVERY Mode-A-free rim forest `par` from a chunked
pure-RUP LRAT refutation of `(U, fb)` using already-proved child lemmas `childEdges`! -/
theorem subgraph_disj_of_chunked_lrat (ac : AsymptoticCap)
    (nbrs : Fin ac.C.n → List (Fin ac.C.n))
    (U : List (Fin ac.C.n)) (fb : List (Fin ac.C.n × Fin ac.C.n))
    (outEdges : List (Fin ac.C.n × Fin ac.C.n))
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (clauseDB : Nat → Nat) (nOrig nTotal : Nat) (hnTotal : 0 < nTotal)
    (hCov : checkSubgraphCovers ac.C nbrs U fb outEdges = true)
    (hOrig : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par → NoModeA ac par →
      NoSubgraphExitOrEntry ac.C nbrs U fb par →
      ∀ j < nOrig, ClauseTrue (val par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : Nat → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par → NoModeA ac par →
      SubgraphDisj par outEdges := by
  intro par hrim hnoA
  by_contra hnot
  have hnoExit : NoSubgraphExitOrEntry ac.C nbrs U fb par := by
    unfold checkSubgraphCovers at hCov
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at hCov
    refine ⟨fun e he hpe => hnot ⟨e, hCov.1 e he, hpe⟩,
            fun u hu b hb hb_int hb_notU hpbu => ?_⟩
    rcases hCov.2 u hu b hb with (h_rim | h_inU) | h_inE
    · omega
    · exact hb_notU h_inU
    · exact hnot ⟨(b, u), h_inE, hpbu⟩
  have h0 := hOrig par hrim hnoA hnoExit
  have hlast := hReplay (val par) h0 (nTotal - 1) (by omega)
  rw [hEmpty] at hlast
  exact clauseTrue_nil hlast

/-- **Top-Level Global Hierarchical Pure-RUP LRAT `HasNoNet` Theorem:**
At the root node (`U = all interior vertices`, `fb = []`), `NoSubgraphExitOrEntry` holds
automatically for every rim forest, so a chunked pure-RUP LRAT refutation immediately yields
`∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s)`! -/
theorem asymptotic_cap_hasNoNet_of_hier_lrat (ac : AsymptoticCap) (F : CapFrame)
    (nbrs : Fin ac.C.n → List (Fin ac.C.n))
    (U : List (Fin ac.C.n))
    (hU_all : ∀ v : Fin ac.C.n, ac.C.nRim ≤ v.val → v ∈ U)
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (clauseDB : Nat → Nat) (nOrig nTotal : Nat) (hnTotal : 0 < nTotal)
    (hOrig : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par → NoModeA ac par →
      NoSubgraphExitOrEntry ac.C nbrs U [] par →
      ∀ j < nOrig, ClauseTrue (val par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : Nat → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (ac.capFaceFinsets F s) := by
  apply ac.asymptotic_cap_hasNoNet_of_forest_witness F
  intro par hrim
  by_contra hnone
  push Not at hnone
  have hnoA : NoModeA ac par := fun ⟨x, hx, hs⟩ => not_le.mpr hs (hnone.1 x hx)
  have hnoExit : NoSubgraphExitOrEntry ac.C nbrs U [] par :=
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ b _ hb_int hb_notU => absurd (hU_all b hb_int) hb_notU⟩
  have h0 := hOrig par hrim hnoA hnoExit
  have hlast := hReplay (val par) h0 (nTotal - 1) (by omega)
  rw [hEmpty] at hlast
  exact clauseTrue_nil hlast

end Durer.AsymptoticCapBridge

end
