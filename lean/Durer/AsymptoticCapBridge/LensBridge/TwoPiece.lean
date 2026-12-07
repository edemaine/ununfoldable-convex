module

public import Durer.AsymptoticCapBridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# 2-Piece Spanning Forests & 2-Component Asymptotic Overlap Engine (`LensBridge.TwoPiece`)

Extends `Durer.Asymptotic.Frames` and `Durer.Asymptotic.Witnesses` to 2-piece spanning forests
of a 3-rim cap `C` (`C.nRim = 3`), arising in Cases 3–5 (`C-_AB`, `C-_BC`, `C-_CA`) of
`Durer.lens_five_case_reduction`:
- A 2-piece forest `par` is rooted at two rim vertices `{r1, r3}`, with the third rim vertex `r2`
  active and reaching `r1` along the unique bridge trail `P_bridge`.
- Normalizing the development `φ` independently on each connected component of `Fstar` yields a
  single `fr : CapFrames ac (s ^ 2) par` whose Mode A and Mode B overlap certificates apply
  strictly **off the bridge** (`¬ IsAncestor {r1, r3} par x r2` for Mode A; `par v ∉ arc` and
  `¬ ∃ u ∈ arc, par u = v ∧ IsAncestor {r1, r3} par u r2` for Mode B), because the two overlapping
  faces always lie in the **same** hinged component of `Fstar`!
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Finite3D

/-! ## Section 1: 2-Piece Spanning Forests & `parRim` Restriction -/

/-- A 2-piece spanning forest `par` of a 3-rim cap `C` rooted at `{r1, r3}` with active rim vertex
`r2` reaching `r1`. -/
@[expose] def IsTwoPieceForest (C : CapComplex) (r1 r2 r3 : Fin C.n)
    (par : Fin C.n → Fin C.n) : Prop :=
  par r1 = r1 ∧
  par r3 = r3 ∧
  (∀ v : Fin C.n, v ≠ r1 → v ≠ r3 → primalAdj C.intEdges v (par v)) ∧
  (∀ v : Fin C.n, ∃ k < C.n, par^[k] v = r1 ∨ par^[k] v = r3) ∧
  FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 r2

/-- Valid permutation `(r1, r2, r3)` of the 3 rim vertices `{0, 1, 2}` of a 3-rim cap. -/
@[expose] def IsRimTriple (C : CapComplex) (r1 r2 r3 : Fin C.n) : Prop :=
  C.nRim = 3 ∧ r1.val < 3 ∧ r2.val < 3 ∧ r3.val < 3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3

lemma isRimTriple_mem_iff {C : CapComplex} {r1 r2 r3 : Fin C.n}
    (ht : IsRimTriple C r1 r2 r3) (v : Fin C.n) :
    v.val < 3 ↔ v = r1 ∨ v = r2 ∨ v = r3 := by
  rcases ht with ⟨_, h1, h2, h3, h12, h13, h23⟩
  constructor
  · intro hv
    by_contra h
    push Not at h
    have hv1 : v.val ≠ r1.val := fun e => h.1 (Fin.ext e)
    have hv2 : v.val ≠ r2.val := fun e => h.2.1 (Fin.ext e)
    have hv3 : v.val ≠ r3.val := fun e => h.2.2 (Fin.ext e)
    have h12v : r1.val ≠ r2.val := fun e => h12 (Fin.ext e)
    have h13v : r1.val ≠ r3.val := fun e => h13 (Fin.ext e)
    have h23v : r2.val ≠ r3.val := fun e => h23 (Fin.ext e)
    omega
  · rintro (rfl | rfl | rfl) <;> assumption

/-- 1-piece rim-clamped parent map `parRim C par`: fixes all rim vertices and agrees with `par`
on interior vertices. -/
@[expose] def parRim (C : CapComplex) (par : Fin C.n → Fin C.n) (v : Fin C.n) : Fin C.n :=
  if v.val < C.nRim then v else par v

lemma parRim_int {C : CapComplex} (par : Fin C.n → Fin C.n) {v : Fin C.n} (hv : C.nRim ≤ v.val) :
    parRim C par v = par v := by
  unfold parRim; simp [Nat.not_lt.mpr hv]

lemma parRim_rim {C : CapComplex} (par : Fin C.n → Fin C.n) {v : Fin C.n} (hv : v.val < C.nRim) :
    parRim C par v = v := by
  unfold parRim; simp [hv]

/-- Any 2-piece forest `par` clamps to a valid 1-piece `IsRimForest (parRim C par)`. -/
theorem isRimForest_parRim {C : CapComplex} {r1 r2 r3 : Fin C.n} {par : Fin C.n → Fin C.n}
    (ht : IsRimTriple C r1 r2 r3) (h2p : IsTwoPieceForest C r1 r2 r3 par) :
    C.IsRimForest (parRim C par) := by
  refine ⟨fun r hr => parRim_rim par hr, ?_, ?_⟩
  · intro x hx
    rw [parRim_int par hx]
    have hx3 : 3 ≤ x.val := by have := ht.1; omega
    have hx1 : x ≠ r1 := fun h => by subst h; have := ht.2.1; omega
    have hx3' : x ≠ r3 := fun h => by subst h; have := ht.2.2.2.1; omega
    exact h2p.2.2.1 x hx1 hx3'
  · intro v
    obtain ⟨k, hk, hreach⟩ := h2p.2.2.2.1 v
    -- Show by induction on `m` that either `(parRim C par)^[m] v` is already on the rim, or equals `par^[m] v`.
    have hstep : ∀ m : ℕ, ((parRim C par)^[m] v).val < C.nRim ∨ (parRim C par)^[m] v = par^[m] v := by
      intro m
      induction m with
      | zero => right; rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rcases ih with hrim | heq
        · left; rw [parRim_rim par hrim]; exact hrim
        · rw [heq]
          by_cases hr : (par^[m] v).val < C.nRim
          · left; rw [parRim_rim par hr]; exact hr
          · right; exact parRim_int par (Nat.le_of_not_lt hr)
    refine ⟨k, hk, ?_⟩
    rcases hstep k with hrim | heq
    · exact hrim
    · rw [heq, ht.1]
      rcases hreach with h1 | h3
      · rw [h1]; exact ht.2.1
      · rw [h3]; exact ht.2.2.2.1

/-- Depth function for a 2-piece forest `par` (minimum steps to reach `{r1, r3}`). -/
@[expose] noncomputable def twoPieceDepth {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par) (v : Fin C.n) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, par^[k] v = r1 ∨ par^[k] v = r3 from
    let ⟨k, _, hk⟩ := h2p.2.2.2.1 v; ⟨k, hk⟩)

lemma twoPieceDepth_zero_iff {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par) (v : Fin C.n) :
    twoPieceDepth h2p v = 0 ↔ v = r1 ∨ v = r3 := by
  classical
  unfold twoPieceDepth
  rw [Nat.find_eq_zero]
  simp

lemma twoPieceDepth_par {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par)
    {v : Fin C.n} (hv1 : v ≠ r1) (hv3 : v ≠ r3) :
    twoPieceDepth h2p (par v) + 1 = twoPieceDepth h2p v := by
  classical
  set d := twoPieceDepth h2p v
  have hd_spec : par^[d] v = r1 ∨ par^[d] v = r3 :=
    Nat.find_spec (show ∃ k : ℕ, par^[k] v = r1 ∨ par^[k] v = r3 from
      let ⟨k, _, hk⟩ := h2p.2.2.2.1 v; ⟨k, hk⟩)
  have hd_pos : 0 < d := by
    by_contra h0
    have h0' : d = 0 := by omega
    rcases (twoPieceDepth_zero_iff h2p v).mp h0' with rfl | rfl
    · exact hv1 rfl
    · exact hv3 rfl
  have hle : twoPieceDepth h2p (par v) ≤ d - 1 := by
    apply Nat.find_min'
    have heq : par^[d - 1] (par v) = par^[d] v := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, Function.iterate_succ_apply]
    rw [heq]; exact hd_spec
  have hge : d ≤ twoPieceDepth h2p (par v) + 1 := by
    apply Nat.find_min'
    rw [Function.iterate_succ_apply]
    exact Nat.find_spec (show ∃ k : ℕ, par^[k] (par v) = r1 ∨ par^[k] (par v) = r3 from
      let ⟨k, _, hk⟩ := h2p.2.2.2.1 (par v); ⟨k, hk⟩)
  omega

lemma isAncestor2_depth_le {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par)
    {x z : Fin C.n} (h : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z) :
    twoPieceDepth h2p x ≤ twoPieceDepth h2p z := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head a b hstep _ ih =>
    have ha1 : a ≠ r1 := fun e => hstep.1 (by simp [e])
    have ha3 : a ≠ r3 := fun e => hstep.1 (by simp [e])
    have hdp := twoPieceDepth_par h2p ha1 ha3
    rw [← hstep.2] at hdp
    omega

lemma isAncestor2_depth_lt_of_ne {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par)
    {x z : Fin C.n} (h : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z) (hne : z ≠ x) :
    twoPieceDepth h2p x < twoPieceDepth h2p z := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest _ =>
    have ha1 : z ≠ r1 := fun e => hstep.1 (by simp [e])
    have ha3 : z ≠ r3 := fun e => hstep.1 (by simp [e])
    have hdp := twoPieceDepth_par h2p ha1 ha3
    have hle := isAncestor2_depth_le h2p hrest
    rw [← hstep.2] at hdp
    omega

lemma isAncestor2_not_symm {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par)
    {x z : Fin C.n} (h1 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z)
    (h2 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par z x) : x = z := by
  by_contra hne
  have hd1 := isAncestor2_depth_lt_of_ne h2p h1 (Ne.symm hne)
  have hd2 := isAncestor2_depth_lt_of_ne h2p h2 hne
  omega

lemma isAncestor2_unique_child {C : CapComplex} {r1 r2 r3 : Fin C.n}
    {par : Fin C.n → Fin C.n} (h2p : IsTwoPieceForest C r1 r2 r3 par)
    {v u1 u2 z : Fin C.n} (hu1_1 : u1 ≠ r1) (hu1_3 : u1 ≠ r3) (hu2_1 : u2 ≠ r1) (hu2_3 : u2 ≠ r3)
    (hp1 : par u1 = v) (hp2 : par u2 = v)
    (h1 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u1 z)
    (h2 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u2 z) : u1 = u2 := by
  have hiter : ∀ a b, FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par a b →
      par^[twoPieceDepth h2p b - twoPieceDepth h2p a] b = a := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => simp
    | @head c d hstep hrest ih =>
      have hc1 : c ≠ r1 := fun e => hstep.1 (by simp [e])
      have hc3 : c ≠ r3 := fun e => hstep.1 (by simp [e])
      have hdc := twoPieceDepth_par h2p hc1 hc3
      have hle := isAncestor2_depth_le h2p hrest
      rw [hstep.2] at hle ih
      have hsub : twoPieceDepth h2p c - twoPieceDepth h2p a =
          (twoPieceDepth h2p (par c) - twoPieceDepth h2p a) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply, ih]
  have hd1 := twoPieceDepth_par h2p hu1_1 hu1_3
  have hd2 := twoPieceDepth_par h2p hu2_1 hu2_3
  rw [hp1] at hd1; rw [hp2] at hd2
  have heq : twoPieceDepth h2p u1 = twoPieceDepth h2p u2 := by omega
  rw [← hiter u1 z h1, ← hiter u2 z h2, heq]

/-- **Key Subtree Equivalence Off-Bridge:**
For any interior vertex `x` (`3 ≤ x.val`) NOT on `P_bridge` (`¬ IsAncestor {r1, r3} par x r2`),
the 1-piece clamped subtree `ac.subtree (parRim ac.C par) x` is IDENTICAL to the 2-piece subtree
`{z | IsAncestor {r1, r3} par x z}`! -/
theorem mem_subtree_parRim_iff_offBridge (ac : AsymptoticCap) {r1 r2 r3 : Fin ac.C.n}
    {par : Fin ac.C.n → Fin ac.C.n} (ht : IsRimTriple ac.C r1 r2 r3)
    {x : Fin ac.C.n} (_hx : 3 ≤ x.val)
    (hoff : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2) (z : Fin ac.C.n) :
    z ∈ ac.subtree (parRim ac.C par) x ↔
      FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x z := by
  rw [ac.mem_subtree_iff]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hstep _ ih =>
      have ha_int : ac.C.nRim ≤ a.val := by
        have hnot := hstep.1; rw [ac.C.mem_rimVerts] at hnot; omega
      have ha3 : 3 ≤ a.val := by have := ht.1; omega
      have ha_not : a ∉ ({r1, r3} : Finset (Fin ac.C.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => by subst e; have := ht.2.1; omega,
               fun e => by subst e; have := ht.2.2.2.1; omega⟩
      have hb_eq : b = par a := hstep.2.trans (parRim_int par ha_int)
      exact Relation.ReflTransGen.head ⟨ha_not, hb_eq⟩ ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hstep hrest ih =>
      have ha_ne_r2 : a ≠ r2 := fun e => by
        subst e
        exact hoff (Relation.ReflTransGen.head hstep hrest)
      have ha_not3 : ¬ a.val < 3 := by
        intro hlt
        rcases (isRimTriple_mem_iff ht a).mp hlt with rfl | rfl | rfl
        · exact hstep.1 (by simp)
        · exact ha_ne_r2 rfl
        · exact hstep.1 (by simp)
      have ha_int : ac.C.nRim ≤ a.val := by have := ht.1; omega
      have ha_notRim : a ∉ ac.C.rimVerts := by rw [ac.C.mem_rimVerts]; omega
      have hb_eq : b = parRim ac.C par a := hstep.2.trans (parRim_int par ha_int).symm
      exact Relation.ReflTransGen.head ⟨ha_notRim, hb_eq⟩ ih

/-- **Off-Bridge Subtree Identity for 2-Piece `CapFrames`:**
For any `fr : CapFrames ac t par` (with 2-piece `par`) and any interior vertex `x` off the bridge,
`‖B(x, par x, p) - rot90 (∑ z ∈ subtree (parRim par) x, κ_z (p - P_z))‖ ≤ C_S * t`! -/
theorem subtree_identity_offBridge {ac : AsymptoticCap} {t : ℝ}
    {r1 r2 r3 : Fin ac.C.n} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t)
    (ht : IsRimTriple ac.C r1 r2 r3) (h2p : IsTwoPieceForest ac.C r1 r2 r3 par)
    {x : Fin ac.C.n} (hx : 3 ≤ x.val)
    (hoff : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2)
    {p : E2} (hp : ‖p‖ ≤ ac.Rmax) :
    ‖fr.B x (par x) p - rot90 (∑ z ∈ ac.subtree (parRim ac.C par) x, ac.kappa z • (p - ac.P z))‖ ≤
      ac.C_S * t := by
  classical
  have hxRim : ac.C.nRim ≤ x.val := by have := ht.1; omega
  have hrim := isRimForest_parRim ht h2p
  set S := ac.subtree (parRim ac.C par) x
  let g : Fin ac.C.n → Fin ac.C.n → E2 :=
    fun z w => if primalAdj ac.C.intEdges z w then fr.B z w p else 0
  have hvert : ∀ z ∈ S, ∑ w : Fin ac.C.n, g z w = ac.kappa z • rot90 (p - ac.P z) := by
    intro z hz
    have hzi := ac.mem_subtree_interior hxRim hz
    rw [← fr.vertex_identity hzi p]
    unfold AsymptoticCap.nbrsFinset
    rw [Finset.sum_filter]
  have hinner : ∑ z ∈ S, ∑ w ∈ S, g z w = 0 := by
    have hanti : ∀ z ∈ S, ∀ w ∈ S, g w z = -g z w := by
      intro z _ w _
      dsimp only [g]
      by_cases h : primalAdj ac.C.intEdges z w
      · have h' : primalAdj ac.C.intEdges w z := ac.primalAdj_symm h
        simp only [h, h', ↓reduceIte]
        exact fr.B_antisymm h p
      · have h' : ¬ primalAdj ac.C.intEdges w z := fun hw => h (ac.primalAdj_symm hw)
        simp only [h, h', ↓reduceIte, neg_zero]
    have hneg : ∑ z ∈ S, ∑ w ∈ S, g z w = -(∑ z ∈ S, ∑ w ∈ S, g z w) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz => hanti w hw z hz
    have h2 : (2 : ℝ) • (∑ z ∈ S, ∑ w ∈ S, g z w) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have htot : ∑ z ∈ S, ∑ w : Fin ac.C.n, g z w = ∑ q ∈ S ×ˢ (Finset.univ \ S), g q.1 q.2 := by
    rw [Finset.sum_product]
    have hsplit : ∀ z ∈ S, ∑ w : Fin ac.C.n, g z w =
        (∑ w ∈ Finset.univ \ S, g z w) + ∑ w ∈ S, g z w := by
      intro z _; rw [Finset.sum_sdiff (Finset.subset_univ S)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hinner, add_zero]
  have hxS : x ∈ S := ac.self_mem_subtree (parRim ac.C par) x
  have hpx_eq : parRim ac.C par x = par x := parRim_int par hxRim
  have hpxS : par x ∉ S := hpx_eq ▸ ac.par_not_mem_subtree hrim hxRim
  have hq0 : (x, par x) ∈ S ×ˢ (Finset.univ \ S) :=
    Finset.mem_product.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpxS⟩⟩
  have hx_adj : primalAdj ac.C.intEdges x (par x) := hpx_eq ▸ hrim.2.1 x hxRim
  have hgx : g x (par x) = fr.B x (par x) p := by dsimp only [g]; simp [hx_adj]
  have hsum_eq : rot90 (∑ z ∈ S, ac.kappa z • (p - ac.P z)) =
      fr.B x (par x) p + ∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), g q.1 q.2 := by
    rw [rot90_sum]
    have h1 : ∑ z ∈ S, rot90 (ac.kappa z • (p - ac.P z)) = ∑ z ∈ S, ∑ w : Fin ac.C.n, g z w := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [rot90_smul, hvert z hz]
    rw [h1, htot, ← Finset.add_sum_erase _ _ hq0, hgx]
  have hdiff : fr.B x (par x) p - rot90 (∑ z ∈ S, ac.kappa z • (p - ac.P z)) =
      -(∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), g q.1 q.2) := by
    rw [hsum_eq]; abel
  rw [hdiff, norm_neg]
  have hterm : ∀ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), ‖g q.1 q.2‖ ≤ ac.C_B * t := by
    rintro ⟨z, w⟩ hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨hzS, hwS⟩ := Finset.mem_product.mp hmem
    have hwNot : w ∉ S := (Finset.mem_sdiff.mp hwS).2
    dsimp only [g]
    split_ifs with hadj
    · have hne' : (z, w) ≠ (x, parRim ac.C par x) := by rwa [hpx_eq]
      obtain ⟨hp1_r, hp2_r⟩ := ac.not_parentEdge_of_subtree_boundary hrim hxRim hzS hwNot hne'
      have hz_int : ac.C.nRim ≤ z.val := ac.mem_subtree_interior hxRim hzS
      have hp1 : par z ≠ w := by rwa [← parRim_int par hz_int]
      have hp2 : par w ≠ z := by
        intro hpw
        by_cases hw3 : w.val < ac.C.nRim
        · -- `w` is a rim vertex (`r1, r2`, or `r3`). `r1, r3` are fixed, so `w = r2`!
          have hlt3 : w.val < 3 := by have := ht.1; omega
          rcases (isRimTriple_mem_iff ht w).mp hlt3 with hw1 | hw2 | hw3'
          · rw [hw1] at hpw
            have hz_eq : z = r1 := hpw.symm.trans h2p.1
            rw [hz_eq] at hz_int; have := ht.1; have := ht.2.1; omega
          · -- `par r2 = z ∈ S`, hence `IsAncestor {r1, r3} par x r2`, contradicting `hoff`!
            rw [hw2] at hpw
            have hz_anc := (mem_subtree_parRim_iff_offBridge ac ht hx hoff z).mp hzS
            have hr2_not : r2 ∉ ({r1, r3} : Finset (Fin ac.C.n)) := by
              simp [ht.2.2.2.2.1.symm, ht.2.2.2.2.2.2]
            exact hoff (Relation.ReflTransGen.head ⟨hr2_not, hpw.symm⟩ hz_anc)
          · rw [hw3'] at hpw
            have hz_eq : z = r3 := hpw.symm.trans h2p.2.1
            rw [hz_eq] at hz_int; have := ht.1; have := ht.2.2.2.1; omega
        · exact hp2_r ((parRim_int par (Nat.le_of_not_lt hw3)).trans hpw)
      exact fr.hinge_B ht0 hadj hp1 hp2 hp
    · rw [norm_zero]; have := ac.C_B_pos; positivity
  have hcard : (((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card : ℝ) ≤ ac.nVerts ^ 2 := by
    have h1 : ((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card ≤ ac.C.n * ac.C.n := by
      calc ((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card
          ≤ (S ×ˢ (Finset.univ \ S)).card := Finset.card_erase_le
        _ = S.card * (Finset.univ \ S).card := Finset.card_product _ _
        _ ≤ ac.C.n * ac.C.n :=
            Nat.mul_le_mul (by simpa using Finset.card_le_univ S)
              (by simpa using Finset.card_le_univ (Finset.univ \ S))
    have h2 : (((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card : ℝ) ≤ (ac.C.n : ℝ) * (ac.C.n : ℝ) := by
      exact_mod_cast h1
    unfold AsymptoticCap.nVerts; linarith
  calc ‖∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), g q.1 q.2‖
      ≤ ∑ q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), ‖g q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ (S ×ˢ (Finset.univ \ S)).erase (x, par x), (ac.C_B * t) := Finset.sum_le_sum hterm
    _ = (((S ×ˢ (Finset.univ \ S)).erase (x, par x)).card : ℝ) * (ac.C_B * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ac.nVerts ^ 2 * (ac.C_B * t) :=
        mul_le_mul_of_nonneg_right hcard (by have := ac.C_B_pos; positivity)
    _ = ac.C_S * t := by unfold AsymptoticCap.C_S; ring

/-! ## Section 2: Off-Bridge Mode A & Mode B Frame Overlap Lemmas -/

/-- Off-bridge Mode A overlap at the `CapFrames` level for a 2-piece forest `par`. -/
theorem modeA_frames_overlap_offBridge (ac : AsymptoticCap) {t : ℝ}
    {r1 r2 r3 : Fin ac.C.n} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t)
    (ht : IsRimTriple ac.C r1 r2 r3) (h2p : IsTwoPieceForest ac.C r1 r2 r3 par)
    {x : Fin ac.C.n} (hx : 3 ≤ x.val)
    (hoff : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2)
    {margin : ℝ} (hm : 0 < margin)
    (hscore : margin ≤ ac.edgeScoreLin (parRim ac.C par) x)
    (ht_le : t ≤ (ac.modeAThreshold margin) ^ 2) :
    let L := ac.leftFace x (par x)
    let R := ac.rightFace x (par x)
    (interior (convexHull ℝ ({fr.X R (ac.P ac.C.faces[R].1),
                              fr.X R (ac.P ac.C.faces[R].2.1),
                              fr.X R (ac.P ac.C.faces[R].2.2)} : Set E2)) ∩
     interior (convexHull ℝ ({fr.X L (ac.P ac.C.faces[L].1),
                              fr.X L (ac.P ac.C.faces[L].2.1),
                              fr.X L (ac.P ac.C.faces[L].2.2)} : Set E2))).Nonempty := by
  intro L R
  have hxRim : ac.C.nRim ≤ x.val := by have := ht.1; omega
  have hpx_eq : parRim ac.C par x = par x := parRim_int par hxRim
  have hrim := isRimForest_parRim ht h2p
  set y := par x
  have hxy : primalAdj ac.C.intEdges x y := hpx_eq ▸ hrim.2.1 x hxRim
  set l := min (1 / 2 : ℝ) (margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1)))
  have hRpos := ac.Rmax_pos; have hKpos := ac.Kmax_pos; have hDpos := ac.Dmin_pos
  have hE1pos := ac.modeAErr1_pos; have hE2pos := ac.modeAErr2_pos
  have hl_pos : 0 < l := lt_min (by norm_num) (div_pos hm (by positivity))
  have hl_half : l ≤ 1 / 2 := min_le_left _ _
  have htsq : (ac.modeAThreshold margin) ^ 2 =
      min 1 (min (margin / (4 * ac.modeAErr1)) (l * ac.Dmin / (2 * ac.modeAErr2))) := by
    unfold AsymptoticCap.modeAThreshold
    exact Real.sq_sqrt (le_of_lt (lt_min one_pos
      (lt_min (div_pos hm (by positivity)) (div_pos (mul_pos hl_pos hDpos) (by positivity)))))
  rw [htsq] at ht_le
  have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
  have ht_E1 : t * ac.modeAErr1 ≤ margin / 4 := by
    have h1 : t ≤ margin / (4 * ac.modeAErr1) := le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc t * ac.modeAErr1 ≤ (margin / (4 * ac.modeAErr1)) * ac.modeAErr1 :=
          mul_le_mul_of_nonneg_right h1 hE1pos.le
      _ = margin / 4 := by field_simp [hE1pos.ne']
  have ht_E2 : t * ac.modeAErr2 ≤ l * ac.Dmin / 2 := by
    have h1 : t ≤ l * ac.Dmin / (2 * ac.modeAErr2) :=
      le_trans ht_le (le_trans (min_le_right _ _) (min_le_right _ _))
    calc t * ac.modeAErr2 ≤ (l * ac.Dmin / (2 * ac.modeAErr2)) * ac.modeAErr2 :=
          mul_le_mul_of_nonneg_right h1 hE2pos.le
      _ = l * ac.Dmin / 2 := by field_simp [hE2pos.ne']
  set d := ac.P y - ac.P x
  set p := ac.P x + l • d
  have hd_le : ‖d‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le y x
  have hp_le : ‖p‖ ≤ ac.Rmax := by
    have heq : p = (1 - l) • ac.P x + l • ac.P y := by
      dsimp only [p, d]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    calc ‖(1 - l) • ac.P x + l • ac.P y‖
        ≤ ‖(1 - l) • ac.P x‖ + ‖l • ac.P y‖ := norm_add_le _ _
      _ = (1 - l) * ‖ac.P x‖ + l * ‖ac.P y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_pos hl_pos]
      _ ≤ (1 - l) * ac.Rmax + l * ac.Rmax :=
          add_le_add (mul_le_mul_of_nonneg_left (ac.norm_P_le x) (by linarith))
            (mul_le_mul_of_nonneg_left (ac.norm_P_le y) hl_pos.le)
      _ = ac.Rmax := by ring
  set S := ac.subtree (parRim ac.C par) x
  set W : E2 := ∑ z ∈ S, ac.kappa z • (p - ac.P z)
  have hW_norm : ‖W‖ ≤ 2 * ac.Rmax * ac.Kmax := by
    calc ‖W‖ ≤ ∑ z ∈ S, ‖ac.kappa z • (p - ac.P z)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S, |ac.kappa z| * (2 * ac.Rmax) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hpz : ‖p - ac.P z‖ ≤ 2 * ac.Rmax := by
            calc ‖p - ac.P z‖ ≤ ‖p‖ + ‖ac.P z‖ := norm_sub_le _ _
              _ ≤ ac.Rmax + ac.Rmax := add_le_add hp_le (ac.norm_P_le z)
              _ = 2 * ac.Rmax := by ring
          exact mul_le_mul_of_nonneg_left hpz (abs_nonneg _)
      _ = (∑ z ∈ S, |ac.kappa z|) * (2 * ac.Rmax) := (Finset.sum_mul _ _ _).symm
      _ ≤ ac.Kmax * (2 * ac.Rmax) := mul_le_mul_of_nonneg_right (ac.sum_abs_kappa_le S) (by positivity)
      _ = 2 * ac.Rmax * ac.Kmax := by ring
  have hdW : inner ℝ d W ≤ -(margin / 2) := by
    have hexpand : inner ℝ d W =
        -ac.edgeScoreLin (parRim ac.C par) x + l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z := by
      dsimp only [W]; rw [inner_sum]
      have hterm : ∀ z ∈ S, inner ℝ d (ac.kappa z • (p - ac.P z)) =
          -(ac.kappa z * inner ℝ (ac.P z - ac.P x) d) + l * ‖d‖ ^ 2 * ac.kappa z := by
        intro z _
        have hsub : p - ac.P z = -(ac.P z - ac.P x) + l • d := by dsimp only [p]; abel
        rw [real_inner_smul_right, hsub, inner_add_right, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm d (ac.P z - ac.P x)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      unfold AsymptoticCap.edgeScoreLin; rw [hpx_eq]
    have hsum_k : ∑ z ∈ S, ac.kappa z ≤ ac.Kmax :=
      le_trans (Finset.sum_le_sum fun z _ => le_abs_self (ac.kappa z)) (ac.sum_abs_kappa_le S)
    have hnd2 : ‖d‖ ^ 2 ≤ 4 * ac.Rmax ^ 2 := by
      calc ‖d‖ ^ 2 ≤ (2 * ac.Rmax) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
        _ = 4 * ac.Rmax ^ 2 := by ring
    have hlk : l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ margin / 2 := by
      have h1 : l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ l * (4 * ac.Rmax ^ 2 * ac.Kmax + 1) := by
        have ha : ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ 4 * ac.Rmax ^ 2 * ac.Kmax := by
          rcases le_or_gt (∑ z ∈ S, ac.kappa z) 0 with hneg | hpos
          · have : ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
            have hnn : 0 ≤ 4 * ac.Rmax ^ 2 * ac.Kmax := by positivity
            linarith
          · exact mul_le_mul hnd2 hsum_k hpos.le (by positivity)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hl_pos.le
      have h2 : l ≤ margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1)) := min_le_right _ _
      have hden : 0 < 4 * ac.Rmax ^ 2 * ac.Kmax + 1 := by positivity
      calc l * ‖d‖ ^ 2 * ∑ z ∈ S, ac.kappa z
          ≤ l * (4 * ac.Rmax ^ 2 * ac.Kmax + 1) := h1
        _ ≤ (margin / (2 * (4 * ac.Rmax ^ 2 * ac.Kmax + 1))) * (4 * ac.Rmax ^ 2 * ac.Kmax + 1) :=
            mul_le_mul_of_nonneg_right h2 hden.le
        _ = margin / 2 := by field_simp [hden.ne']
    linarith
  set Δ := fr.X L p - fr.X R p
  have hΔ_approx : ‖Δ - t • rot90 W‖ ≤ (ac.C_S + 2 * ac.C_V) * t ^ 2 := by
    have hVdiff : Δ = t • (fr.V L p - fr.V R p) := by
      unfold CapFrames.V; rw [← smul_sub, smul_smul, mul_one_div_cancel ht0.ne', one_smul]; dsimp only [Δ]; abel
    have hsplit : (fr.V L p - fr.V R p) - rot90 W =
        (fr.V L p - fr.U L p) - (fr.V R p - fr.U R p) + (fr.B x y p - rot90 W) := by
      rw [fr.B_line hxy l]; abel
    have h1 := fr.V_sub_U ht0 L hp_le
    have h2 := fr.V_sub_U ht0 R hp_le
    have h3 := subtree_identity_offBridge fr ht0 ht h2p hx hoff hp_le
    have hnorm_v : ‖(fr.V L p - fr.V R p) - rot90 W‖ ≤ (ac.C_S + 2 * ac.C_V) * t := by
      rw [hsplit]
      calc ‖(fr.V L p - fr.U L p) - (fr.V R p - fr.U R p) + (fr.B x y p - rot90 W)‖
          ≤ ‖(fr.V L p - fr.U L p) - (fr.V R p - fr.U R p)‖ + ‖fr.B x y p - rot90 W‖ := norm_add_le _ _
        _ ≤ (‖fr.V L p - fr.U L p‖ + ‖fr.V R p - fr.U R p‖) + ‖fr.B x y p - rot90 W‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (ac.C_V * t + ac.C_V * t) + ac.C_S * t := by linarith
        _ = (ac.C_S + 2 * ac.C_V) * t := by ring
    rw [hVdiff, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖(fr.V L p - fr.V R p) - rot90 W‖ ≤ t * ((ac.C_S + 2 * ac.C_V) * t) :=
          mul_le_mul_of_nonneg_left hnorm_v ht0.le
      _ = (ac.C_S + 2 * ac.C_V) * t ^ 2 := by ring
  have hΔ_norm : ‖Δ‖ ≤ (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t := by
    have hsplit : Δ = t • rot90 W + (Δ - t • rot90 W) := by abel
    rw [hsplit]
    have h1 : ‖t • rot90 W‖ ≤ 2 * ac.Rmax * ac.Kmax * t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, rot90_norm]; nlinarith only [ht0, hW_norm]
    have h2 : (ac.C_S + 2 * ac.C_V) * t ^ 2 ≤ (ac.C_S + 2 * ac.C_V) * t := by
      have hpos : 0 ≤ ac.C_S + 2 * ac.C_V := by have := ac.C_S_pos; have := ac.C_V_pos; positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [ht0, ht1]) hpos
    calc ‖t • rot90 W + (Δ - t • rot90 W)‖
        ≤ ‖t • rot90 W‖ + ‖Δ - t • rot90 W‖ := norm_add_le _ _
      _ ≤ 2 * ac.Rmax * ac.Kmax * t + (ac.C_S + 2 * ac.C_V) * t := by linarith
      _ = (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t := by ring
  have hdL := ac.leftFace_hasDirEdge hxy
  have hdR := ac.rightFace_hasDirEdge hxy
  obtain ⟨h12L, h13L, h23L⟩ := ac.face_corners_ne L
  obtain ⟨h12R, h13R, h23R⟩ := ac.face_corners_ne R
  set wL := succInFace ac.C.faces[L] y
  set wR := succInFace ac.C.faces[R] x
  have hsetR : ({fr.X R (ac.P ac.C.faces[R].1), fr.X R (ac.P ac.C.faces[R].2.1),
      fr.X R (ac.P ac.C.faces[R].2.2)} : Set E2) =
      {fr.X R (ac.P y), fr.X R (ac.P x), fr.X R (ac.P wR)} := by
    have hf := triple_eq_of_hasDirEdge (fun v => fr.X R (ac.P v)) h12R h13R h23R hdR
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  have hsetL : ({fr.X L (ac.P ac.C.faces[L].1), fr.X L (ac.P ac.C.faces[L].2.1),
      fr.X L (ac.P ac.C.faces[L].2.2)} : Set E2) =
      {fr.X L (ac.P x), fr.X L (ac.P y), fr.X L (ac.P wL)} := by
    have hf := triple_eq_of_hasDirEdge (fun v => fr.X L (ac.P v)) h12L h13L h23L hdL
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  rw [hsetR, hsetL]
  have hdetR_ge : ac.Dmin ≤ det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) := by
    rw [fr.det2_X, ← det2_of_hasDirEdge ac.P h12R h13R h23R hdR]
    have hk0 : 0 ≤ flatK t (ac.grad R) := flatK_nonneg ht0.le _
    exact le_trans (ac.Dmin_le_det2 R) (le_mul_of_one_le_left (ac.face_pos R).le (le_add_of_nonneg_right (mul_nonneg hk0 (sq_nonneg _))))
  have hdetL_pos : 0 < det2 (fr.X L (ac.P x)) (fr.X L (ac.P y)) (fr.X L (ac.P wL)) := by
    rw [fr.det2_X, ← det2_of_hasDirEdge ac.P h12L h13L h23L hdL]
    have hk0 : 0 ≤ flatK t (ac.grad L) := flatK_nonneg ht0.le _
    exact mul_pos (by positivity) (ac.face_pos L)
  have hP0_eq : (1 - l - 0) • fr.X L (ac.P x) + l • fr.X L (ac.P y) + (0 : ℝ) • fr.X L (ac.P wL) =
      fr.X L p := by
    simp only [sub_zero, zero_smul, add_zero]
    rw [show p = ac.P x + l • (ac.P y - ac.P x) from rfl, fr.X_affine, sub_smul, one_smul, smul_sub]; abel
  apply nonempty_inter_interior_of_convex_pt (lt_of_lt_of_le hDpos hdetR_ge) hdetL_pos
    hl_pos.le le_rfl (by linarith)
  · rw [hP0_eq]
    set d' := fr.X R (ac.P y) - fr.X R (ac.P x)
    have hdet_eq : det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X L p) = -det2 0 d' Δ := by
      have hXp : fr.X R p = fr.X R (ac.P x) + l • d' := fr.X_affine R (ac.P x) (ac.P y) l
      have hXL : fr.X L p = fr.X R (ac.P x) + l • d' + Δ := by dsimp only [Δ]; rw [← hXp]; abel
      rw [hXL, det2_eq_det2_zero]
      have h1 : fr.X R (ac.P x) - fr.X R (ac.P y) = -d' := by dsimp only [d']; abel
      have h2 : fr.X R (ac.P x) + l • d' + Δ - fr.X R (ac.P y) = (l - 1) • d' + Δ := by
        dsimp only [d']; rw [sub_smul, one_smul]; abel
      rw [h1, h2, det2_zero_add_right, det2_zero_smul_right]
      have hself : det2 0 (-d') d' = 0 := by simp [det2_zero_eq]; ring
      rw [hself, mul_zero, zero_add]; simp [det2_zero_eq]; ring
    rw [hdet_eq, neg_pos]
    have hd'_sub : ‖d' - d‖ ≤ 2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * t := by
      have hlin := fr.norm_lin_sub_le ht0.le R d
      have hd'_eq : d' = rot2 (fr.Φ R).θ (flat t (ac.grad R) d) := fr.X_sub R (ac.P y) (ac.P x)
      rw [hd'_eq]
      have hpos : 0 ≤ (ac.C_rot + ac.Gmax ^ 2) * t := by have := ac.C_rot_pos; positivity
      calc ‖rot2 (fr.Φ R).θ (flat t (ac.grad R) d) - d‖
          ≤ (ac.C_rot + ac.Gmax ^ 2) * t * ‖d‖ := hlin
        _ ≤ (ac.C_rot + ac.Gmax ^ 2) * t * (2 * ac.Rmax) := mul_le_mul_of_nonneg_left hd_le hpos
        _ = 2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * t := by ring
    have hsplit : det2 0 d' Δ =
        det2 0 d (t • rot90 W) + det2 0 d (Δ - t • rot90 W) + det2 0 (d' - d) Δ := by
      have h1 : d' = d + (d' - d) := by abel
      have h2 : Δ = t • rot90 W + (Δ - t • rot90 W) := by abel
      conv_lhs => rw [h1, det2_zero_add_left]; lhs; rw [h2, det2_zero_add_right]
    have hlead : det2 0 d (t • rot90 W) ≤ -(margin / 2) * t := by
      rw [det2_zero_smul_right, det2_zero_rot90]; nlinarith only [ht0, hdW]
    have herr1 : |det2 0 d (Δ - t • rot90 W)| ≤ 2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) * t ^ 2 := by
      calc |det2 0 d (Δ - t • rot90 W)| ≤ ‖d‖ * ‖Δ - t • rot90 W‖ := abs_det2_zero_le _ _
        _ ≤ (2 * ac.Rmax) * ((ac.C_S + 2 * ac.C_V) * t ^ 2) :=
            mul_le_mul hd_le hΔ_approx (norm_nonneg _) (by positivity)
        _ = 2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) * t ^ 2 := by ring
    have herr2 : |det2 0 (d' - d) Δ| ≤
        2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t ^ 2 := by
      calc |det2 0 (d' - d) Δ| ≤ ‖d' - d‖ * ‖Δ‖ := abs_det2_zero_le _ _
        _ ≤ (2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * t) *
            ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) :=
            mul_le_mul hd'_sub hΔ_norm (norm_nonneg _) (by have := ac.C_rot_pos; positivity)
        _ = 2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax *
            (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t ^ 2 := by ring
    have hE1_tot : det2 0 d (Δ - t • rot90 W) + det2 0 (d' - d) Δ ≤ ac.modeAErr1 * t ^ 2 := by
      have ha1 := (abs_le.mp herr1).2; have ha2 := (abs_le.mp herr2).2
      have hEq : ac.modeAErr1 * t ^ 2 =
          2 * ac.Rmax * (ac.C_S + 2 * ac.C_V) * t ^ 2 +
          2 * (ac.C_rot + ac.Gmax ^ 2) * ac.Rmax * (2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t ^ 2 +
          t ^ 2 := by unfold AsymptoticCap.modeAErr1; ring
      linarith [sq_nonneg t]
    have hneg_t : -(margin / 2) * t + ac.modeAErr1 * t ^ 2 < 0 := by
      calc -(margin / 2) * t + ac.modeAErr1 * t ^ 2 = t * (t * ac.modeAErr1 - margin / 2) := by ring
        _ ≤ t * (margin / 4 - margin / 2) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ < 0 := mul_neg_of_pos_of_neg ht0 (by linarith)
    linarith
  · rw [hP0_eq, show fr.X L p = fr.X R p + Δ by dsimp only [Δ]; abel]
    have hsplit : det2 (fr.X R (ac.P x)) (fr.X R (ac.P wR)) (fr.X R p + Δ) =
        l * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) +
        det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ := by
      rw [fr.X_affine R (ac.P x) (ac.P y) l, det2_eq_det2_zero]
      have h1 : fr.X R (ac.P x) + l • (fr.X R (ac.P y) - fr.X R (ac.P x)) + Δ - fr.X R (ac.P x) =
          l • (fr.X R (ac.P y) - fr.X R (ac.P x)) + Δ := by abel
      rw [h1, det2_zero_add_right, det2_zero_smul_right, ← det2_eq_det2_zero, det2_cyclic, det2_cyclic]
    have hedge_norm : ‖fr.X R (ac.P wR) - fr.X R (ac.P x)‖ ≤ (2 + ac.Gmax ^ 2) * ac.Rmax := by
      rw [fr.X_sub, rot2_norm]
      have hf := norm_flat_sub_le ht0.le (ac.grad R) (ac.P wR - ac.P x)
      have hG2 : ‖ac.grad R‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le R) 2
      have hdw : ‖ac.P wR - ac.P x‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le wR x
      have htri : ‖flat t (ac.grad R) (ac.P wR - ac.P x)‖ ≤
          ‖flat t (ac.grad R) (ac.P wR - ac.P x) - (ac.P wR - ac.P x)‖ + ‖ac.P wR - ac.P x‖ := by
        simpa using norm_add_le (flat t (ac.grad R) (ac.P wR - ac.P x) - (ac.P wR - ac.P x)) (ac.P wR - ac.P x)
      have hsub_le : (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P wR - ac.P x‖ ≤ ac.Gmax ^ 2 * ac.Rmax := by
        calc (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P wR - ac.P x‖
            ≤ ((1 / 2) * ac.Gmax ^ 2) * (2 * ac.Rmax) :=
              mul_le_mul (mul_le_mul (by linarith) hG2 (sq_nonneg _) (by norm_num)) hdw (norm_nonneg _) (by positivity)
          _ = ac.Gmax ^ 2 * ac.Rmax := by ring
      linarith
    have herr : |det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ| ≤ ac.modeAErr2 * t := by
      calc |det2 0 (fr.X R (ac.P wR) - fr.X R (ac.P x)) Δ|
          ≤ ‖fr.X R (ac.P wR) - fr.X R (ac.P x)‖ * ‖Δ‖ := abs_det2_zero_le _ _
        _ ≤ ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) :=
            mul_le_mul hedge_norm hΔ_norm (norm_nonneg _) (by positivity)
        _ ≤ ac.modeAErr2 * t := by
            have hEq : ac.modeAErr2 * t =
                ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) + t := by
              unfold AsymptoticCap.modeAErr2; ring
            linarith
    rw [hsplit]
    have hmain : l * ac.Dmin ≤ l * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) :=
      mul_le_mul_of_nonneg_left hdetR_ge hl_pos.le
    have herr_neg := (abs_le.mp herr).1
    have hmul_comm : ac.modeAErr2 * t = t * ac.modeAErr2 := mul_comm _ _
    linarith [mul_pos hl_pos hDpos]
  · rw [hP0_eq, show fr.X L p = fr.X R p + Δ by dsimp only [Δ]; abel]
    have hsplit : det2 (fr.X R (ac.P wR)) (fr.X R (ac.P y)) (fr.X R p + Δ) =
        (1 - l) * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) +
        det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ := by
      have hRp : fr.X R p = (1 - l) • fr.X R (ac.P x) + l • fr.X R (ac.P y) := by
        rw [fr.X_affine R (ac.P x) (ac.P y) l, sub_smul, one_smul, smul_sub]; abel
      rw [hRp, det2_eq_det2_zero]
      have h1 : (1 - l) • fr.X R (ac.P x) + l • fr.X R (ac.P y) + Δ - fr.X R (ac.P wR) =
          (1 - l) • (fr.X R (ac.P x) - fr.X R (ac.P wR)) +
          l • (fr.X R (ac.P y) - fr.X R (ac.P wR)) + Δ := by
        have hsum : (1 - l) • fr.X R (ac.P wR) + l • fr.X R (ac.P wR) = fr.X R (ac.P wR) := by
          rw [← add_smul, show (1 - l) + l = 1 by ring, one_smul]
        rw [smul_sub, smul_sub,
          show (1 - l) • fr.X R (ac.P x) - (1 - l) • fr.X R (ac.P wR) +
              (l • fr.X R (ac.P y) - l • fr.X R (ac.P wR)) + Δ =
              (1 - l) • fr.X R (ac.P x) + l • fr.X R (ac.P y) + Δ -
              ((1 - l) • fr.X R (ac.P wR) + l • fr.X R (ac.P wR)) by abel, hsum]
      rw [h1, det2_zero_add_right, det2_zero_add_right, det2_zero_smul_right, det2_zero_smul_right]
      have hself : det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) (fr.X R (ac.P y) - fr.X R (ac.P wR)) = 0 := by
        simp [det2_zero_eq]; ring
      rw [hself, mul_zero, add_zero, ← det2_eq_det2_zero, det2_cyclic, det2_cyclic]
    have hedge_norm : ‖fr.X R (ac.P y) - fr.X R (ac.P wR)‖ ≤ (2 + ac.Gmax ^ 2) * ac.Rmax := by
      rw [fr.X_sub, rot2_norm]
      have hf := norm_flat_sub_le ht0.le (ac.grad R) (ac.P y - ac.P wR)
      have hG2 : ‖ac.grad R‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le R) 2
      have hdw : ‖ac.P y - ac.P wR‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le y wR
      have htri : ‖flat t (ac.grad R) (ac.P y - ac.P wR)‖ ≤
          ‖flat t (ac.grad R) (ac.P y - ac.P wR) - (ac.P y - ac.P wR)‖ + ‖ac.P y - ac.P wR‖ := by
        simpa using norm_add_le (flat t (ac.grad R) (ac.P y - ac.P wR) - (ac.P y - ac.P wR)) (ac.P y - ac.P wR)
      have hsub_le : (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P y - ac.P wR‖ ≤ ac.Gmax ^ 2 * ac.Rmax := by
        calc (t / 2) * ‖ac.grad R‖ ^ 2 * ‖ac.P y - ac.P wR‖
            ≤ ((1 / 2) * ac.Gmax ^ 2) * (2 * ac.Rmax) :=
              mul_le_mul (mul_le_mul (by linarith) hG2 (sq_nonneg _) (by norm_num)) hdw (norm_nonneg _) (by positivity)
          _ = ac.Gmax ^ 2 * ac.Rmax := by ring
      linarith
    have herr : |det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ| ≤ ac.modeAErr2 * t := by
      calc |det2 0 (fr.X R (ac.P y) - fr.X R (ac.P wR)) Δ|
          ≤ ‖fr.X R (ac.P y) - fr.X R (ac.P wR)‖ * ‖Δ‖ := abs_det2_zero_le _ _
        _ ≤ ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) :=
            mul_le_mul hedge_norm hΔ_norm (norm_nonneg _) (by positivity)
        _ ≤ ac.modeAErr2 * t := by
            have hEq : ac.modeAErr2 * t =
                ((2 + ac.Gmax ^ 2) * ac.Rmax) * ((2 * ac.Rmax * ac.Kmax + ac.C_S + 2 * ac.C_V) * t) + t := by
              unfold AsymptoticCap.modeAErr2; ring
            linarith
    rw [hsplit]
    have hmain : l * ac.Dmin ≤ (1 - l) * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) := by
      calc l * ac.Dmin ≤ (1 - l) * ac.Dmin := mul_le_mul_of_nonneg_right (by linarith) hDpos.le
        _ ≤ (1 - l) * det2 (fr.X R (ac.P y)) (fr.X R (ac.P x)) (fr.X R (ac.P wR)) :=
            mul_le_mul_of_nonneg_left hdetR_ge (by linarith)
    have herr_neg := (abs_le.mp herr).1
    have hmul_comm : ac.modeAErr2 * t = t * ac.modeAErr2 := mul_comm _ _
    linarith [mul_pos hl_pos hDpos]

/-- Off-bridge Mode B displacement approximation for a 2-piece forest `par` under EITHER:
(a) `par v ∉ arc` and no spoke `u ∈ arc` with `par u = v` lies on `P_bridge` (2-piece `ovl_fan2`), OR
(b) `v` and all its `par`-children are off-bridge (lifted sub-cap `K1`/`K2` Mode B witness). -/
theorem disp_approx_offBridge {ac : AsymptoticCap} (spec : ac.VertexFanSpec) {t : ℝ}
    {r1 r2 r3 : Fin ac.C.n} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t)
    (ht : IsRimTriple ac.C r1 r2 r3) (h2p : IsTwoPieceForest ac.C r1 r2 r3 par)
    (hoffB : (par spec.v ∉ spec.arc ∧
      ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2) ∨
      (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par spec.v r2 ∧
       ¬ ∃ u : Fin ac.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2)) :
    ‖(fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par)‖ ≤
      ac.nVerts * ac.C_S * t := by
  have hparv_eq : parRim ac.C par spec.v = par spec.v := parRim_int par spec.hv
  have htel : (spec.arc.map fun u => fr.B spec.v u (ac.P spec.v)).sum =
      fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v) := by
    have hgo : ∀ (l : List (Fin ac.C.n)) (hne : l ≠ []),
        (∀ k (hk : k + 1 < l.length), ac.leftFace spec.v l[k] = ac.rightFace spec.v l[k + 1]) →
        (l.map fun u => fr.B spec.v u (ac.P spec.v)).sum =
          fr.U (ac.leftFace spec.v (l.getLast hne)) (ac.P spec.v) -
          fr.U (ac.rightFace spec.v (l.head hne)) (ac.P spec.v) := by
      intro l
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons a tl ih =>
        intro _ hch
        cases tl with
        | nil => simp [CapFrames.B_at]
        | cons b tl' =>
          have hih := ih (List.cons_ne_nil b tl') (fun k hk => by simpa using hch (k + 1) (Nat.succ_lt_succ hk))
          have h0 : ac.leftFace spec.v a = ac.rightFace spec.v b := by simpa using hch 0 (by simp)
          rw [List.map_cons, List.sum_cons, List.head_cons, List.getLast_cons (List.cons_ne_nil b tl'),
            hih, List.head_cons, fr.B_at, h0]; abel
    rw [hgo spec.arc spec.harc_ne spec.harc_chain, spec.harc_start, spec.harc_end]
  have hmap_sub : ∀ l : List (Fin ac.C.n),
      (l.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u).sum =
      (l.map fun u => fr.B spec.v u (ac.P spec.v)).sum -
      (l.map (ac.spokeMoment (parRim ac.C par) spec.v)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a b ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  have hsum_norm : ∀ (l : List (Fin ac.C.n)) (E : Fin ac.C.n → E2) (B : ℝ),
      (∀ u ∈ l, ‖E u‖ ≤ B) → ‖(l.map E).sum‖ ≤ (l.length : ℝ) * B := by
    intro l E B hB
    induction l with
    | nil => simp
    | cons a b ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hB a (List.mem_cons_self ..)
      have h2 := ih (fun u hu => hB u (List.mem_cons_of_mem _ hu))
      calc ‖E a + (b.map E).sum‖ ≤ ‖E a‖ + ‖(b.map E).sum‖ := norm_add_le _ _
        _ ≤ B + (b.length : ℝ) * B := add_le_add h1 h2
        _ = ((b.length : ℝ) + 1) * B := by ring
  have hspoke_of : ∀ (u : Fin ac.C.n), u ∈ spec.arc ++ spec.rest → par spec.v ≠ u →
      (u ≠ r1 → u ≠ r3 → par u = spec.v → ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2) →
      ‖fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u‖ ≤ ac.C_S * t := by
    intro u hu hne_vu hu_no
    have hadj : primalAdj ac.C.intEdges spec.v u :=
      (ac.mem_nbrsFinset spec.v u).mp ((spec.hall_mem u).mp hu)
    unfold AsymptoticCap.spokeMoment
    split_ifs with hc
    · obtain ⟨hpu_r, hui⟩ := hc
      have hu3 : 3 ≤ u.val := by have := ht.1; omega
      have hpu : par u = spec.v := (parRim_int par hui).symm.trans hpu_r
      have hu1 : u ≠ r1 := fun e => by subst e; have := ht.2.1; omega
      have hu3' : u ≠ r3 := fun e => by subst e; have := ht.2.2.2.1; omega
      have hsub := subtree_identity_offBridge fr ht0 ht h2p hu3 (hu_no hu1 hu3' hpu) (ac.norm_P_le spec.v)
      rw [hpu] at hsub
      rw [fr.B_antisymm (ac.primalAdj_symm hadj) (ac.P spec.v)]
      have hneg_sum : ∑ z ∈ ac.subtree (parRim ac.C par) u, ac.kappa z • (ac.P z - ac.P spec.v) =
          -(∑ z ∈ ac.subtree (parRim ac.C par) u, ac.kappa z • (ac.P spec.v - ac.P z)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← smul_neg, neg_sub]
      have heq : -fr.B u spec.v (ac.P spec.v) -
          rot90 (∑ z ∈ ac.subtree (parRim ac.C par) u, ac.kappa z • (ac.P z - ac.P spec.v)) =
          -(fr.B u spec.v (ac.P spec.v) -
            rot90 (∑ z ∈ ac.subtree (parRim ac.C par) u, ac.kappa z • (ac.P spec.v - ac.P z))) := by
        rw [hneg_sum, rot90_neg]; abel
      rw [heq, norm_neg]; exact hsub
    · have hpu_ne : par u ≠ spec.v := by
        intro hpu
        by_cases hu_int : ac.C.nRim ≤ u.val
        · exact hc ⟨(parRim_int par hu_int).trans hpu, hu_int⟩
        · have hlt3 : u.val < 3 := by have := ht.1; omega
          rcases (isRimTriple_mem_iff ht u).mp hlt3 with hu1 | hu2 | hu3'
          · rw [hu1] at hpu
            have hv_eq : spec.v = r1 := hpu.symm.trans h2p.1
            have hv := spec.hv; rw [hv_eq] at hv; have := ht.1; have := ht.2.1; omega
          · rw [hu2] at hpu hu_no
            exact hu_no ht.2.2.2.2.1.symm ht.2.2.2.2.2.2 hpu Relation.ReflTransGen.refl
          · rw [hu3'] at hpu
            have hv_eq : spec.v = r3 := hpu.symm.trans h2p.2.1
            have hv := spec.hv; rw [hv_eq] at hv; have := ht.1; have := ht.2.2.2.1; omega
      have hb := fr.hinge_B ht0 hadj hne_vu hpu_ne (ac.norm_P_le spec.v)
      rw [sub_zero]
      have hle : ac.C_B ≤ ac.C_S := by
        unfold AsymptoticCap.C_S
        have h3 := ac.three_le_nVerts; have hB := ac.C_B_pos
        have h1 : 1 ≤ ac.nVerts ^ 2 := by nlinarith only [h3]
        nlinarith only [h1, hB]
      nlinarith
  by_cases hpa : par spec.v ∈ spec.arc
  · -- Only possible under `Or.inr ⟨hv_off, hch_off⟩`; sum over `spec.rest` via `vertex_identity`!
    have hch_off : ¬ ∃ u : Fin ac.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2 := by
      rcases hoffB with ⟨hnot, _⟩ | ⟨_, hch⟩
      · exact absurd hpa hnot
      · exact hch
    have hdisp_rest : spec.disp (parRim ac.C par) = -(spec.rest.map (ac.spokeMoment (parRim ac.C par) spec.v)).sum := by
      unfold AsymptoticCap.VertexFanSpec.disp
      rw [hparv_eq]; simp [hpa]
    have hsum_zero : (spec.arc.map fun u => fr.B spec.v u (ac.P spec.v)).sum +
        (spec.rest.map fun u => fr.B spec.v u (ac.P spec.v)).sum = 0 := by
      rw [← List.sum_append, ← List.map_append]
      have hfin : (spec.arc ++ spec.rest).toFinset = ac.nbrsFinset spec.v := by
        ext w; rw [List.mem_toFinset, spec.hall_mem]
      rw [← List.sum_toFinset _ spec.hall_nodup, hfin, fr.vertex_identity spec.hv (ac.P spec.v)]
      simp
    have htel_rest : fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v) =
        -(spec.rest.map fun u => fr.B spec.v u (ac.P spec.v)).sum := by
      rw [← htel]; exact eq_neg_of_add_eq_zero_left hsum_zero
    have hdiff : (fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par) =
        -((spec.rest.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u).sum) := by
      rw [htel_rest, hdisp_rest, hmap_sub]; abel
    have hspoke_rest : ∀ u ∈ spec.rest,
        ‖fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u‖ ≤ ac.C_S * t := by
      intro u hu
      have hne_vu : par spec.v ≠ u := fun h => by
        subst h
        have hdisj := (List.nodup_append.mp spec.hall_nodup).2.2
        exact hdisj _ hpa _ hu rfl
      exact hspoke_of u (List.mem_append_right _ hu) hne_vu (fun h1 h3 hp ha => hch_off ⟨u, h1, h3, hp, ha⟩)
    have hlen_le : (spec.rest.length : ℝ) ≤ ac.nVerts := by
      have hnd := (List.nodup_append.mp spec.hall_nodup).2.1
      have h1 : spec.rest.length ≤ ac.C.n := by
        rw [← List.toFinset_card_of_nodup hnd]; simpa using Finset.card_le_univ spec.rest.toFinset
      unfold AsymptoticCap.nVerts; exact_mod_cast h1
    rw [hdiff, norm_neg]
    calc ‖(spec.rest.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u).sum‖
        ≤ (spec.rest.length : ℝ) * (ac.C_S * t) := hsum_norm spec.rest _ _ hspoke_rest
      _ ≤ ac.nVerts * (ac.C_S * t) := mul_le_mul_of_nonneg_right hlen_le (by have := ac.C_S_pos; positivity)
      _ = ac.nVerts * ac.C_S * t := by ring
  · have hdisp_arc : spec.disp (parRim ac.C par) = (spec.arc.map (ac.spokeMoment (parRim ac.C par) spec.v)).sum := by
      unfold AsymptoticCap.VertexFanSpec.disp
      rw [hparv_eq]; simp [hpa]
    have hspoke_arc : ∀ u ∈ spec.arc,
        ‖fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u‖ ≤ ac.C_S * t := by
      intro u hu
      have hne_vu : par spec.v ≠ u := fun h => hpa (h ▸ hu)
      refine hspoke_of u (List.mem_append_left _ hu) hne_vu (fun h1 h3 hp ha => ?_)
      rcases hoffB with ⟨_, hfa⟩ | ⟨_, hch⟩
      · exact hfa ⟨u, hu, h1, h3, hp, ha⟩
      · exact hch ⟨u, h1, h3, hp, ha⟩
    have hlen_le : (spec.arc.length : ℝ) ≤ ac.nVerts := by
      have hnd := (List.nodup_append.mp spec.hall_nodup).1
      have h1 : spec.arc.length ≤ ac.C.n := by
        rw [← List.toFinset_card_of_nodup hnd]; simpa using Finset.card_le_univ spec.arc.toFinset
      unfold AsymptoticCap.nVerts; exact_mod_cast h1
    have hdiff : (fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par) =
        (spec.arc.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u).sum := by
      rw [hdisp_arc, ← htel, hmap_sub]
    rw [hdiff]
    calc ‖(spec.arc.map fun u => fr.B spec.v u (ac.P spec.v) - ac.spokeMoment (parRim ac.C par) spec.v u).sum‖
        ≤ (spec.arc.length : ℝ) * (ac.C_S * t) := hsum_norm spec.arc _ _ hspoke_arc
      _ ≤ ac.nVerts * (ac.C_S * t) := mul_le_mul_of_nonneg_right hlen_le (by have := ac.C_S_pos; positivity)
      _ = ac.nVerts * ac.C_S * t := by ring

set_option maxHeartbeats 800000 in
/-- Off-bridge Mode B overlap at the `CapFrames` level for a 2-piece forest `par`. -/
theorem modeB_frames_overlap_offBridge (ac : AsymptoticCap) {t : ℝ}
    {r1 r2 r3 : Fin ac.C.n} {par : Fin ac.C.n → Fin ac.C.n}
    (fr : CapFrames ac t par) (ht0 : 0 < t)
    (ht : IsRimTriple ac.C r1 r2 r3) (h2p : IsTwoPieceForest ac.C r1 r2 r3 par)
    (spec : ac.VertexFanSpec)
    (hoffB : (par spec.v ∉ spec.arc ∧
      ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2) ∨
      (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par spec.v r2 ∧
       ¬ ∃ u : Fin ac.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2))
    {marginDet margin : ℝ} (hmd : 0 < marginDet) (hm : 0 < margin)
    (hcone : spec.HasOverlapConeMargin (parRim ac.C par) marginDet margin)
    (ht_le : t ≤ (ac.modeBThreshold marginDet margin) ^ 2) :
    (interior (convexHull ℝ ({fr.X spec.fB (ac.P ac.C.faces[spec.fB].1),
                              fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.1),
                              fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.2)} : Set E2)) ∩
     interior (convexHull ℝ ({fr.X spec.fA (ac.P ac.C.faces[spec.fA].1),
                              fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.1),
                              fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.2)} : Set E2))).Nonempty := by
  have hRpos := ac.Rmax_pos; have hKpos := ac.Kmax_pos; have hDpos := ac.Dmin_pos
  have hnpos : (0 : ℝ) < ac.nVerts := by linarith [ac.three_le_nVerts]
  set B := 2 * ac.Rmax
  set Dmax := 2 * ac.nVerts * ac.Rmax * ac.Kmax
  set cLo := min (margin / (2 * B ^ 2)) ((margin / (2 * B ^ 2)) / (4 * B ^ 2 / marginDet + 1))
  set cHi := Dmax * B / marginDet + margin / (2 * B ^ 2)
  set E_B := 2 * ac.C_V + ac.nVerts * ac.C_S + 8 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax + 1
  set edgeMax := (2 + ac.Gmax ^ 2) * ac.Rmax
  have hcLo_pos : 0 < cLo := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hcHi_pos : 0 < cHi := by positivity
  have hEB_pos : 0 < E_B := by have := ac.C_V_pos; have := ac.C_S_pos; have := ac.C_rot_pos; positivity
  have hedge_pos : 0 < edgeMax := by positivity
  have htsq : (ac.modeBThreshold marginDet margin) ^ 2 =
      min 1 (min (1 / (4 * cHi))
        (min (cLo * ac.Dmin / (2 * edgeMax * E_B)) (ac.Dmin / (4 * edgeMax * E_B)))) := by
    unfold AsymptoticCap.modeBThreshold
    exact Real.sq_sqrt (le_of_lt (lt_min one_pos (lt_min (by positivity)
      (lt_min (div_pos (mul_pos hcLo_pos hDpos) (by positivity)) (div_pos hDpos (by positivity))))))
  rw [htsq] at ht_le
  have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
  have ht_cHi : t * (2 * cHi) ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (4 * cHi) := le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc t * (2 * cHi) ≤ (1 / (4 * cHi)) * (2 * cHi) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [hcHi_pos.ne']; ring
  have ht_err1 : edgeMax * E_B * t ≤ cLo * ac.Dmin / 2 := by
    have h1 : t ≤ cLo * ac.Dmin / (2 * edgeMax * E_B) :=
      le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    calc edgeMax * E_B * t ≤ edgeMax * E_B * (cLo * ac.Dmin / (2 * edgeMax * E_B)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = cLo * ac.Dmin / 2 := by field_simp [hedge_pos.ne', hEB_pos.ne']
  have ht_err2 : edgeMax * E_B * t ^ 2 ≤ ac.Dmin / 4 := by
    have h1 : t ≤ ac.Dmin / (4 * edgeMax * E_B) :=
      le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    calc edgeMax * E_B * t ^ 2 ≤ edgeMax * E_B * t :=
          mul_le_mul_of_nonneg_left (by nlinarith only [ht0, ht1]) (by positivity)
      _ ≤ edgeMax * E_B * (ac.Dmin / (4 * edgeMax * E_B)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ac.Dmin / 4 := by field_simp [hedge_pos.ne', hEB_pos.ne']
  obtain ⟨α₁, α₂, β₁, β₂, hα1_lo, hα2_lo, hβ1_lo, hβ2_lo, hα1_hi, hα2_hi, hβ1_hi, hβ2_hi, hD_eq⟩ :=
    spec.exists_pos_cone_decomp hmd hm hcone
  change cLo ≤ α₁ at hα1_lo; change cLo ≤ α₂ at hα2_lo
  change cLo ≤ β₁ at hβ1_lo; change cLo ≤ β₂ at hβ2_lo
  change α₁ ≤ cHi at hα1_hi; change α₂ ≤ cHi at hα2_hi
  change β₁ ≤ cHi at hβ1_hi; change β₂ ≤ cHi at hβ2_hi
  obtain ⟨h12B, h13B, h23B⟩ := ac.face_corners_ne spec.fB
  obtain ⟨h12A, h13A, h23A⟩ := ac.face_corners_ne spec.fA
  set b1 := succInFace ac.C.faces[spec.fB] spec.v
  set b2 := predInFace ac.C.faces[spec.fB] spec.v
  set a1 := succInFace ac.C.faces[spec.fA] spec.v
  set a2 := predInFace ac.C.faces[spec.fA] spec.v
  have hdB : hasDirEdge ac.C.faces[spec.fB] spec.v b1 := hasDirEdge_succ h12B h13B h23B spec.hfB
  have hdA : hasDirEdge ac.C.faces[spec.fA] spec.v a1 := hasDirEdge_succ h12A h13A h23A spec.hfA
  have hsucc2 : ∀ {f : Fin ac.C.n × Fin ac.C.n × Fin ac.C.n} {v : Fin ac.C.n},
      f.1 ≠ f.2.1 → f.1 ≠ f.2.2 → f.2.1 ≠ f.2.2 → memFace v f →
      succInFace f (succInFace f v) = predInFace f v := by
    intro ⟨u1, u2, u3⟩ v h12 h13 h23 hv
    rcases hv with rfl | rfl | rfl <;> unfold succInFace predInFace <;>
      split_ifs <;> first | rfl | exact absurd rfl ‹_› |
        exact absurd ‹_› h12.symm | exact absurd ‹_› h13.symm | exact absurd ‹_› h23.symm
  have hb2_eq : succInFace ac.C.faces[spec.fB] b1 = b2 := hsucc2 h12B h13B h23B spec.hfB
  have ha2_eq : succInFace ac.C.faces[spec.fA] a1 = a2 := hsucc2 h12A h13A h23A spec.hfA
  have hsetB : ({fr.X spec.fB (ac.P ac.C.faces[spec.fB].1),
                 fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.1),
                 fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.2)} : Set E2) =
      {fr.X spec.fB (ac.P spec.v), fr.X spec.fB (ac.P b1), fr.X spec.fB (ac.P b2)} := by
    have hf := triple_eq_of_hasDirEdge (fun w => fr.X spec.fB (ac.P w)) h12B h13B h23B hdB
    rw [hb2_eq] at hf
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  have hsetA : ({fr.X spec.fA (ac.P ac.C.faces[spec.fA].1),
                 fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.1),
                 fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.2)} : Set E2) =
      {fr.X spec.fA (ac.P spec.v), fr.X spec.fA (ac.P a1), fr.X spec.fA (ac.P a2)} := by
    have hf := triple_eq_of_hasDirEdge (fun w => fr.X spec.fA (ac.P w)) h12A h13A h23A hdA
    rw [ha2_eq] at hf
    simpa only [Finset.coe_insert, Finset.coe_singleton] using congrArg (fun s : Finset E2 => (s : Set E2)) hf
  rw [hsetB, hsetA]
  have hdetB_ge : ac.Dmin ≤ det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
    rw [fr.det2_X, ← hb2_eq, ← det2_of_hasDirEdge ac.P h12B h13B h23B hdB]
    have hk0 := flatK_nonneg ht0.le (ac.grad spec.fB)
    exact le_trans (ac.Dmin_le_det2 spec.fB) (le_mul_of_one_le_left (ac.face_pos spec.fB).le (le_add_of_nonneg_right (mul_nonneg hk0 (sq_nonneg _))))
  have hdetA_pos : 0 < det2 (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fA (ac.P a1)) (fr.X spec.fA (ac.P a2)) := by
    rw [fr.det2_X, ← ha2_eq, ← det2_of_hasDirEdge ac.P h12A h13A h23A hdA]
    have hk0 := flatK_nonneg ht0.le (ac.grad spec.fA)
    exact mul_pos (by positivity) (ac.face_pos spec.fA)
  set qA := ac.P spec.v + t • (β₁ • spec.v1 + β₂ • spec.v2)
  set qB := ac.P spec.v + t • (α₁ • spec.u1 + α₂ • spec.u2)
  set Q := fr.X spec.fA qA
  have hQA_bary : Q = (1 - t * β₁ - t * β₂) • fr.X spec.fA (ac.P spec.v) +
      (t * β₁) • fr.X spec.fA (ac.P a1) + (t * β₂) • fr.X spec.fA (ac.P a2) := by
    have hqA_eq : qA = (1 - t * β₁ - t * β₂) • ac.P spec.v + (t * β₁) • ac.P a1 + (t * β₂) • ac.P a2 := by
      dsimp only [qA, AsymptoticCap.VertexFanSpec.v1, AsymptoticCap.VertexFanSpec.v2, a1, a2]
      rw [smul_add, smul_smul, smul_smul, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel
    rw [show Q = fr.X spec.fA qA from rfl, hqA_eq, fr.X_affine3 _ _ _ _ _ _ _ (by ring)]
  have hQB_bary : fr.X spec.fB qB = (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P spec.v) +
      (t * α₁) • fr.X spec.fB (ac.P b1) + (t * α₂) • fr.X spec.fB (ac.P b2) := by
    have hqB_eq : qB = (1 - t * α₁ - t * α₂) • ac.P spec.v + (t * α₁) • ac.P b1 + (t * α₂) • ac.P b2 := by
      dsimp only [qB, AsymptoticCap.VertexFanSpec.u1, AsymptoticCap.VertexFanSpec.u2, b1, b2]
      rw [smul_add, smul_smul, smul_smul, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel
    rw [hqB_eq, fr.X_affine3 _ _ _ _ _ _ _ (by ring)]
  set δQ := Q - fr.X spec.fB qB
  have hδQ_le : ‖δQ‖ ≤ E_B * t ^ 2 := by
    set wA := β₁ • spec.v1 + β₂ • spec.v2
    set wB := α₁ • spec.u1 + α₂ • spec.u2
    have hQA_lin : Q - fr.X spec.fA (ac.P spec.v) = t • rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) := by
      dsimp only [Q]
      rw [fr.X_sub, show qA - ac.P spec.v = t • wA by dsimp only [qA, wA]; abel, flat_smul, rot2_smul]
    have hQB_lin : fr.X spec.fB qB - fr.X spec.fB (ac.P spec.v) =
        t • rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) := by
      rw [fr.X_sub, show qB - ac.P spec.v = t • wB by dsimp only [qB, wB]; abel, flat_smul, rot2_smul]
    have hsplit : δQ =
        ((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp (parRim ac.C par)) +
        t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA) -
        t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB) := by
      have h1 : ∀ u1 u2 v1 v2 : E2, u1 - u2 = (v1 - v2) + (u1 - v1) - (u2 - v2) := fun _ _ _ _ => by abel
      have hQsplit := h1 Q (fr.X spec.fB qB) (fr.X spec.fA (ac.P spec.v)) (fr.X spec.fB (ac.P spec.v))
      dsimp only [δQ]
      rw [hQsplit, hQA_lin, hQB_lin, ← hD_eq]
      change _ = ((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • (wB - wA)) +
          t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA) -
          t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)
      rw [smul_sub, smul_sub, smul_sub]; abel
    have ht1_err : ‖(fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp (parRim ac.C par)‖ ≤
        (2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 := by
      have hVeq : fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v) =
          t • (fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) := by
        unfold CapFrames.V; rw [← smul_sub, smul_smul, mul_one_div_cancel ht0.ne', one_smul]; abel
      rw [hVeq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hsub2 : (fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par) =
          (fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)) -
          (fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) +
          ((fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par)) := by abel
      have h1 := fr.V_sub_U ht0 spec.fA (ac.norm_P_le spec.v)
      have h2 := fr.V_sub_U ht0 spec.fB (ac.norm_P_le spec.v)
      have h3 := disp_approx_offBridge spec fr ht0 ht h2p hoffB
      have hv_le : ‖(fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par)‖ ≤
          (2 * ac.C_V + ac.nVerts * ac.C_S) * t := by
        rw [hsub2]
        calc ‖(fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)) -
              (fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) +
              ((fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par))‖
            ≤ ‖(fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)) -
               (fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v))‖ +
              ‖(fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par)‖ := norm_add_le _ _
          _ ≤ (‖fr.V spec.fA (ac.P spec.v) - fr.U spec.fA (ac.P spec.v)‖ +
               ‖fr.V spec.fB (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)‖) +
              ‖(fr.U spec.fA (ac.P spec.v) - fr.U spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ (ac.C_V * t + ac.C_V * t) + ac.nVerts * ac.C_S * t := by linarith
          _ = (2 * ac.C_V + ac.nVerts * ac.C_S) * t := by ring
      calc t * ‖(fr.V spec.fA (ac.P spec.v) - fr.V spec.fB (ac.P spec.v)) - spec.disp (parRim ac.C par)‖
          ≤ t * ((2 * ac.C_V + ac.nVerts * ac.C_S) * t) := mul_le_mul_of_nonneg_left hv_le ht0.le
        _ = (2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 := by ring
    have hwA_le : ‖wA‖ ≤ 4 * cHi * ac.Rmax := by
      dsimp only [wA]
      calc ‖β₁ • spec.v1 + β₂ • spec.v2‖ ≤ ‖β₁ • spec.v1‖ + ‖β₂ • spec.v2‖ := norm_add_le _ _
        _ = β₁ * ‖spec.v1‖ + β₂ * ‖spec.v2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le hcLo_pos hβ1_lo), abs_of_pos (lt_of_lt_of_le hcLo_pos hβ2_lo)]
        _ ≤ cHi * (2 * ac.Rmax) + cHi * (2 * ac.Rmax) :=
            add_le_add (mul_le_mul hβ1_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
              (mul_le_mul hβ2_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
        _ = 4 * cHi * ac.Rmax := by ring
    have hwB_le : ‖wB‖ ≤ 4 * cHi * ac.Rmax := by
      dsimp only [wB]
      calc ‖α₁ • spec.u1 + α₂ • spec.u2‖ ≤ ‖α₁ • spec.u1‖ + ‖α₂ • spec.u2‖ := norm_add_le _ _
        _ = α₁ * ‖spec.u1‖ + α₂ * ‖spec.u2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le hcLo_pos hα1_lo), abs_of_pos (lt_of_lt_of_le hcLo_pos hα2_lo)]
        _ ≤ cHi * (2 * ac.Rmax) + cHi * (2 * ac.Rmax) :=
            add_le_add (mul_le_mul hα1_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
              (mul_le_mul hα2_hi (ac.norm_P_sub_le _ _) (norm_nonneg _) hcHi_pos.le)
        _ = 4 * cHi * ac.Rmax := by ring
    have ht2_err : ‖t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA)‖ ≤
        4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hpos : 0 ≤ (ac.C_rot + ac.Gmax ^ 2) * t := by have := ac.C_rot_pos; positivity
      calc t * ‖rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA‖
          ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * ‖wA‖) := mul_le_mul_of_nonneg_left (fr.norm_lin_sub_le ht0.le spec.fA wA) ht0.le
        _ ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * (4 * cHi * ac.Rmax)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwA_le hpos) ht0.le
        _ = 4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by ring
    have ht3_err : ‖t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖ ≤
        4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hpos : 0 ≤ (ac.C_rot + ac.Gmax ^ 2) * t := by have := ac.C_rot_pos; positivity
      calc t * ‖rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB‖
          ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * ‖wB‖) := mul_le_mul_of_nonneg_left (fr.norm_lin_sub_le ht0.le spec.fB wB) ht0.le
        _ ≤ t * ((ac.C_rot + ac.Gmax ^ 2) * t * (4 * cHi * ac.Rmax)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwB_le hpos) ht0.le
        _ = 4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 := by ring
    rw [hsplit]
    calc ‖((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp (parRim ac.C par)) +
          t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA) -
          t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖
        ≤ ‖((fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp (parRim ac.C par)) +
           t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA)‖ +
          ‖t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖ := norm_sub_le _ _
      _ ≤ (‖(fr.X spec.fA (ac.P spec.v) - fr.X spec.fB (ac.P spec.v)) - t • spec.disp (parRim ac.C par)‖ +
           ‖t • (rot2 (fr.Φ spec.fA).θ (flat t (ac.grad spec.fA) wA) - wA)‖) +
          ‖t • (rot2 (fr.Φ spec.fB).θ (flat t (ac.grad spec.fB) wB) - wB)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ E_B * t ^ 2 := by
          have hEq : E_B * t ^ 2 = ((2 * ac.C_V + ac.nVerts * ac.C_S) * t ^ 2 +
              4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2) +
              4 * (ac.C_rot + ac.Gmax ^ 2) * cHi * ac.Rmax * t ^ 2 + t ^ 2 := by
            dsimp only [E_B]; ring
          linarith [sq_nonneg t]
  have hedge_B : ∀ x1 x2 : Fin ac.C.n, ‖fr.X spec.fB (ac.P x1) - fr.X spec.fB (ac.P x2)‖ ≤ edgeMax := by
    intro x1 x2
    rw [fr.X_sub, rot2_norm]
    have hf := norm_flat_sub_le ht0.le (ac.grad spec.fB) (ac.P x1 - ac.P x2)
    have hG2 : ‖ac.grad spec.fB‖ ^ 2 ≤ ac.Gmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ac.norm_grad_le spec.fB) 2
    have hdx : ‖ac.P x1 - ac.P x2‖ ≤ 2 * ac.Rmax := ac.norm_P_sub_le x1 x2
    have htri : ‖flat t (ac.grad spec.fB) (ac.P x1 - ac.P x2)‖ ≤
        ‖flat t (ac.grad spec.fB) (ac.P x1 - ac.P x2) - (ac.P x1 - ac.P x2)‖ + ‖ac.P x1 - ac.P x2‖ := by
      simpa using norm_add_le (flat t (ac.grad spec.fB) (ac.P x1 - ac.P x2) - (ac.P x1 - ac.P x2)) (ac.P x1 - ac.P x2)
    have hsub : (t / 2) * ‖ac.grad spec.fB‖ ^ 2 * ‖ac.P x1 - ac.P x2‖ ≤ ac.Gmax ^ 2 * ac.Rmax := by
      calc (t / 2) * ‖ac.grad spec.fB‖ ^ 2 * ‖ac.P x1 - ac.P x2‖
          ≤ ((1 / 2) * ac.Gmax ^ 2) * (2 * ac.Rmax) :=
            mul_le_mul (mul_le_mul (by linarith) hG2 (sq_nonneg _) (by norm_num)) hdx (norm_nonneg _) (by positivity)
        _ = ac.Gmax ^ 2 * ac.Rmax := by ring
    dsimp only [edgeMax]; linarith
  have hdet_err : ∀ x1 x2 : Fin ac.C.n,
      |det2 0 (fr.X spec.fB (ac.P x2) - fr.X spec.fB (ac.P x1)) δQ| ≤ edgeMax * E_B * t ^ 2 := by
    intro x1 x2
    calc |det2 0 (fr.X spec.fB (ac.P x2) - fr.X spec.fB (ac.P x1)) δQ|
        ≤ ‖fr.X spec.fB (ac.P x2) - fr.X spec.fB (ac.P x1)‖ * ‖δQ‖ := abs_det2_zero_le _ _
      _ ≤ edgeMax * (E_B * t ^ 2) := mul_le_mul (hedge_B x2 x1) hδQ_le (norm_nonneg _) hedge_pos.le
      _ = edgeMax * E_B * t ^ 2 := by ring
  have hQ_eq : Q = fr.X spec.fB qB + δQ := by dsimp only [δQ]; abel
  apply nonempty_inter_interior_of_convex_pt (lt_of_lt_of_le hDpos hdetB_ge) hdetA_pos
    (mul_nonneg ht0.le (le_trans hcLo_pos.le hβ1_lo))
    (mul_nonneg ht0.le (le_trans hcLo_pos.le hβ2_lo))
    (by nlinarith)
  · rw [← hQA_bary, hQ_eq, hQB_bary, det2_eq_det2_zero]
    have h1 : (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P spec.v) +
        (t * α₁) • fr.X spec.fB (ac.P b1) + (t * α₂) • fr.X spec.fB (ac.P b2) + δQ -
        fr.X spec.fB (ac.P spec.v) =
        (t * α₁) • (fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P spec.v)) +
        (t * α₂) • (fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P spec.v)) + δQ := by
      rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel
    rw [h1, det2_zero_add_right, det2_zero_add_right, det2_zero_smul_right, det2_zero_smul_right]
    have hself : det2 0 (fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P spec.v))
        (fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P spec.v)) = 0 := by simp [det2_zero_eq]; ring
    rw [hself, mul_zero, zero_add, ← det2_eq_det2_zero]
    have hmain : t * (cLo * ac.Dmin) ≤ (t * α₂) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hα2_lo hdetB_ge hDpos.le (le_trans hcLo_pos.le hα2_lo)) ht0.le
    have herr_neg := (abs_le.mp (hdet_err spec.v b1)).1
    have hlt : edgeMax * E_B * t ^ 2 < t * (cLo * ac.Dmin) := by
      calc edgeMax * E_B * t ^ 2 = t * (edgeMax * E_B * t) := by ring
        _ ≤ t * (cLo * ac.Dmin / 2) := mul_le_mul_of_nonneg_left ht_err1 ht0.le
        _ < t * (cLo * ac.Dmin) := mul_lt_mul_of_pos_left (by linarith [mul_pos hcLo_pos hDpos]) ht0
    linarith
  · rw [← hQA_bary, hQ_eq, hQB_bary, det2_eq_det2_zero]
    have h1 : (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P spec.v) +
        (t * α₁) • fr.X spec.fB (ac.P b1) + (t * α₂) • fr.X spec.fB (ac.P b2) + δQ -
        fr.X spec.fB (ac.P b1) =
        (1 - t * α₁ - t * α₂) • (fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b1)) +
        (t * α₂) • (fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P b1)) + δQ := by
      have hsum : (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P b1) +
          (t * α₁) • fr.X spec.fB (ac.P b1) + (t * α₂) • fr.X spec.fB (ac.P b1) =
          fr.X spec.fB (ac.P b1) := by
        rw [← add_smul, ← add_smul, show (1 - t * α₁ - t * α₂) + t * α₁ + t * α₂ = 1 by ring, one_smul]
      conv_lhs => rhs; rw [← hsum]
      rw [smul_sub, smul_sub]; abel
    rw [h1, det2_zero_add_right, det2_zero_add_right, det2_zero_smul_right, det2_zero_smul_right]
    have hself : det2 0 (fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P b1))
        (fr.X spec.fB (ac.P b2) - fr.X spec.fB (ac.P b1)) = 0 := by simp [det2_zero_eq]; ring
    rw [hself, mul_zero, add_zero, ← det2_eq_det2_zero, det2_cyclic, det2_cyclic]
    have h1m : 1 / 2 ≤ 1 - t * α₁ - t * α₂ := by nlinarith
    have hmain : (1 / 2) * ac.Dmin ≤ (1 - t * α₁ - t * α₂) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) :=
      mul_le_mul h1m hdetB_ge hDpos.le (by linarith)
    have herr_neg := (abs_le.mp (hdet_err b1 b2)).1
    linarith
  · rw [← hQA_bary, hQ_eq, hQB_bary, det2_eq_det2_zero]
    have h1 : (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P spec.v) +
        (t * α₁) • fr.X spec.fB (ac.P b1) + (t * α₂) • fr.X spec.fB (ac.P b2) + δQ -
        fr.X spec.fB (ac.P b2) =
        (1 - t * α₁ - t * α₂) • (fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b2)) +
        (t * α₁) • (fr.X spec.fB (ac.P b1) - fr.X spec.fB (ac.P b2)) + δQ := by
      have hsum : (1 - t * α₁ - t * α₂) • fr.X spec.fB (ac.P b2) +
          (t * α₁) • fr.X spec.fB (ac.P b2) + (t * α₂) • fr.X spec.fB (ac.P b2) =
          fr.X spec.fB (ac.P b2) := by
        rw [← add_smul, ← add_smul, show (1 - t * α₁ - t * α₂) + t * α₁ + t * α₂ = 1 by ring, one_smul]
      conv_lhs => rhs; rw [← hsum]
      rw [smul_sub, smul_sub]; abel
    rw [h1, det2_zero_add_right, det2_zero_add_right, det2_zero_smul_right, det2_zero_smul_right]
    have hself : det2 0 (fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b2))
        (fr.X spec.fB (ac.P spec.v) - fr.X spec.fB (ac.P b2)) = 0 := by simp [det2_zero_eq]; ring
    rw [hself, mul_zero, zero_add, ← det2_eq_det2_zero, det2_cyclic]
    have hmain : t * (cLo * ac.Dmin) ≤ (t * α₁) * det2 (fr.X spec.fB (ac.P spec.v)) (fr.X spec.fB (ac.P b1)) (fr.X spec.fB (ac.P b2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hα1_lo hdetB_ge hDpos.le (le_trans hcLo_pos.le hα1_lo)) ht0.le
    have herr_neg := (abs_le.mp (hdet_err b2 spec.v)).1
    have hlt : edgeMax * E_B * t ^ 2 < t * (cLo * ac.Dmin) := by
      calc edgeMax * E_B * t ^ 2 = t * (edgeMax * E_B * t) := by ring
        _ ≤ t * (cLo * ac.Dmin / 2) := mul_le_mul_of_nonneg_left ht_err1 ht0.le
        _ < t * (cLo * ac.Dmin) := mul_lt_mul_of_pos_left (by linarith [mul_pos hcLo_pos hDpos]) ht0
    linarith

/-! ## Section 3: 2-Component Frame Extraction & Margin-Free 2-Piece Refutation -/

/-- Normalize `φ` at a single root face `f₀` so `φ' f₀ = flat t (grad f₀) ∘ P`, then propagate
frames along all trails in `Fstar` starting from `f₀`! -/
private lemma exists_component_frames (ac : AsymptoticCap) (F : CapFrame) {s : ℝ} (hs : 0 < s)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hno : ¬ Overlaps (ac.capFaceFinsets F s) φ)
    (Fstar : Finset ac.C.EdgeIdx)
    (hFcard : Fstar.card ≤ ac.C.faces.length)
    (hFhinged : ∀ k ∈ Fstar, Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                       (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)))
    (f₀ : ac.C.FaceIdx) :
    ∃ (φ' : Finset E3 → E3 → E2),
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      ∀ i : ac.C.FaceIdx, ac.C.dualGraph.Reachable Fstar f₀ i →
        ∃ Φi : Rigid2D,
          rotErr Φi.θ ≤ ac.C_rot * s ^ 2 ∧
          ‖Φi.t‖ ≤ ac.C_tau * s ^ 2 ∧
          (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
            φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) =
              Φi.apply (flat (s ^ 2) (ac.grad i) (ac.P v))) := by
  classical
  set t := s ^ 2
  have ht0 : 0 ≤ t := sq_nonneg s
  let a₀ := ac.C.faces[f₀].1; let b₀ := ac.C.faces[f₀].2.1; let c₀ := ac.C.faces[f₀].2.2
  have hf₀_mem : ac.C.faceFinset (ac.pts F s) f₀ ∈ ac.capFaceFinsets F s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ f₀)
  obtain ⟨h12_0, h13_0, h23_0⟩ := ac.face_corners_ne f₀
  have hL0 : 0 < dist (ac.pts F s a₀) (ac.pts F s b₀) := by
    rw [dist_pos]; exact fun h => h12_0 (ac.pts_inj F s h)
  have hflat_ab : dist (flat t (ac.grad f₀) (ac.P a₀)) (flat t (ac.grad f₀) (ac.P b₀)) =
      dist (ac.pts F s a₀) (ac.pts F s b₀) :=
    ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hmem_a0 : ac.pts F s a₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) f₀ a₀).mpr (Or.inl rfl)
  have hmem_b0 : ac.pts F s b₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) f₀ b₀).mpr (Or.inr (Or.inl rfl))
  have hmem_c0 : ac.pts F s c₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff (ac.pts F s) (ac.pts_inj F s) f₀ c₀).mpr (Or.inr (Or.inr rfl))
  have hdev_ab := hdev _ hf₀_mem _ hmem_a0 _ hmem_b0
  obtain ⟨Φ₀, hΦ₀a, hΦ₀b⟩ := exists_rigid_of_dist_eq
    (hdev_ab.trans hflat_ab.symm) (by rw [hdev_ab]; exact hL0)
  let φ1 : Finset E3 → E3 → E2 := fun face q => Φ₀.toAffineIsometryEquiv (φ face q)
  have hpost1 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ)
    Φ₀.toAffineIsometryEquiv
  have hdev1 : IsDevelopment (ac.capFaceFinsets F s) φ1 := hpost1.1 hdev
  have hno1 : ¬ Overlaps (ac.capFaceFinsets F s) φ1 := fun h => hno (hpost1.2.2.mpr h)
  have hdet1_ne : det2 (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                       (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                       (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) ≠ 0 := by
    have hh0 : 0 < triHeight3D (ac.pts F s a₀) (ac.pts F s b₀) (ac.pts F s c₀) := by
      have hdir : hasDirEdge ac.C.faces[f₀] a₀ b₀ := Or.inl ⟨rfl, rfl⟩
      have hsucc : succInFace ac.C.faces[f₀] b₀ = c₀ := by
        unfold succInFace; dsimp only [b₀, c₀]; split_ifs with h1 h2
        · exact absurd h1 h12_0.symm
        · rfl
        · exact absurd rfl h2
      have htri := ac.triHeight3D_face_pos F s f₀ hdir; rwa [hsucc] at htri
    intro h0
    have hda := hdev1 _ hf₀_mem (ac.pts F s a₀) hmem_a0 (ac.pts F s b₀) hmem_b0
    have hdb := hdev1 _ hf₀_mem (ac.pts F s a₀) hmem_a0 (ac.pts F s c₀) hmem_c0
    have hdc := hdev1 _ hf₀_mem (ac.pts F s b₀) hmem_b0 (ac.pts F s c₀) hmem_c0
    set pa := φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀)
    set pb := φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀)
    set pc := φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)
    set L := dist (ac.pts F s a₀) (ac.pts F s b₀)
    have hsq1 : (pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2 = L ^ 2 := by rw [← hda, dist_comm, e2_dist_sq]
    have hsq2 : (pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2 = ‖ac.pts F s c₀ - ac.pts F s a₀‖ ^ 2 := by
      rw [← dist_eq_norm, dist_comm, ← hdb, dist_comm, e2_dist_sq]
    have hsq3 : (pc 0 - pb 0) ^ 2 + (pc 1 - pb 1) ^ 2 = ‖ac.pts F s c₀ - ac.pts F s b₀‖ ^ 2 := by
      rw [← dist_eq_norm, dist_comm, ← hdc, dist_comm, e2_dist_sq]
    have h3d : ‖ac.pts F s c₀ - ac.pts F s b₀‖ ^ 2 =
        ‖ac.pts F s c₀ - ac.pts F s a₀‖ ^ 2 -
        2 * inner ℝ (ac.pts F s c₀ - ac.pts F s a₀) (ac.pts F s b₀ - ac.pts F s a₀) + L ^ 2 := by
      have hsub : ac.pts F s c₀ - ac.pts F s b₀ = (ac.pts F s c₀ - ac.pts F s a₀) - (ac.pts F s b₀ - ac.pts F s a₀) := by abel
      rw [hsub, norm_sub_sq_real, show ‖ac.pts F s b₀ - ac.pts F s a₀‖ = L by rw [← dist_eq_norm, dist_comm]]
    have hdot : (pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1) =
        inner ℝ (ac.pts F s c₀ - ac.pts F s a₀) (ac.pts F s b₀ - ac.pts F s a₀) := by
      have : (pc 0 - pb 0) ^ 2 + (pc 1 - pb 1) ^ 2 =
          ((pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2) + ((pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2) -
          2 * ((pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1)) := by ring
      linarith
    have hlag : ((pb 0 - pa 0) * (pc 0 - pa 0) + (pb 1 - pa 1) * (pc 1 - pa 1)) ^ 2 +
        (det2 pa pb pc) ^ 2 =
        ((pb 0 - pa 0) ^ 2 + (pb 1 - pa 1) ^ 2) * ((pc 0 - pa 0) ^ 2 + (pc 1 - pa 1) ^ 2) := by
      unfold det2; ring
    rw [h0, hdot, hsq1, hsq2] at hlag
    have hrad : ‖ac.pts F s c₀ - ac.pts F s a₀‖ ^ 2 -
        (inner ℝ (ac.pts F s c₀ - ac.pts F s a₀) (ac.pts F s b₀ - ac.pts F s a₀) / L) ^ 2 = 0 := by
      field_simp [hL0.ne']; linarith
    unfold triHeight3D at hh0; dsimp only at hh0
    rw [hrad, Real.sqrt_zero] at hh0; exact lt_irrefl 0 hh0
  have hex_norm : ∃ φ' : Finset E3 → E3 → E2,
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[f₀] →
        φ' (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s v) = flat t (ac.grad f₀) (ac.P v)) := by
    rcases lt_or_gt_of_ne hdet1_ne with hneg | hpos
    · let φ2 : Finset E3 → E3 → E2 := fun face q => reflectXAffineIsometryEquiv (φ1 face q)
      have hpost2 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ1)
        reflectXAffineIsometryEquiv
      have hdev2 : IsDevelopment (ac.capFaceFinsets F s) φ2 := hpost2.1 hdev1
      have hdet2_pos : 0 < det2 (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                                (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                                (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) := by
        simp only [φ2, reflectXAffineIsometryEquiv_apply, det2_reflectX]; linarith
      obtain ⟨Φ₂, hΦ₂a, hΦ₂b, hΦ₂c⟩ := exists_rigid_between_triangles hL0
        (hdev2 _ hf₀_mem _ hmem_a0 _ hmem_b0)
        (hdev2 _ hf₀_mem _ hmem_a0 _ hmem_c0)
        (hdev2 _ hf₀_mem _ hmem_b0 _ hmem_c0)
        hflat_ab
        (ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)))
        (ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
        hdet2_pos (ac.det2_flat_face_pos ht0 f₀)
      let φ' : Finset E3 → E3 → E2 := fun face q => Φ₂.toAffineIsometryEquiv (φ2 face q)
      have hpost3 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ2)
        Φ₂.toAffineIsometryEquiv
      refine ⟨φ', hpost3.1 hdev2, fun A B => (hpost1.2.1 A B).trans ((hpost2.2.1 A B).trans (hpost3.2.1 A B)),
        fun h => hno1 (hpost2.2.2.mpr (hpost3.2.2.mpr h)), ?_⟩
      intro v hv
      rcases hv with rfl | rfl | rfl
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, a₀, t] using hΦ₂a
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, b₀, t] using hΦ₂b
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, c₀, t] using hΦ₂c
    · refine ⟨φ1, hdev1, hpost1.2.1, hno1, ?_⟩
      have ha1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀) = flat t (ac.grad f₀) (ac.P a₀) := by
        simpa [φ1, Rigid2D.toAffineIsometryEquiv_apply] using hΦ₀a
      have hb1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀) = flat t (ac.grad f₀) (ac.P b₀) := by
        simpa [φ1, Rigid2D.toAffineIsometryEquiv_apply] using hΦ₀b
      have hc1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀) = flat t (ac.grad f₀) (ac.P c₀) := by
        have h1 := eq_placeThird2D_of_dist_of_det2_pos
          (hdev1 _ hf₀_mem _ hmem_a0 _ hmem_b0) hL0
          (hdev1 _ hf₀_mem _ hmem_a0 _ hmem_c0)
          (hdev1 _ hf₀_mem _ hmem_b0 _ hmem_c0) hpos
        have h2 := eq_placeThird2D_of_dist_of_det2_pos hflat_ab hL0
          (ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)))
          (ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
          (ac.det2_flat_face_pos ht0 f₀)
        rw [h1, h2, ha1, hb1]
      intro v hv; rcases hv with rfl | rfl | rfl <;> assumption
  obtain ⟨φ', hdev', hhinge_iff, hno', hφ'_root⟩ := hex_norm
  have hwalk_frame : ∀ (i : ac.C.FaceIdx) (P : List ac.C.EdgeIdx),
      ac.C.dualGraph.IsWalk Fstar f₀ i P →
      ∃ Φi : Rigid2D,
        rotErr Φi.θ ≤ (P.length : ℝ) * ac.Gmax ^ 2 * t ∧
        ‖Φi.t‖ ≤ (P.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ∧
        (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
          φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = Φi.apply (flat t (ac.grad i) (ac.P v))) := by
    intro i P hP
    suffices hrev : ∀ (Q : List ac.C.EdgeIdx) (j : ac.C.FaceIdx),
        ac.C.dualGraph.IsWalk Fstar j f₀ Q →
        ∃ Φj : Rigid2D,
          rotErr Φj.θ ≤ (Q.length : ℝ) * ac.Gmax ^ 2 * t ∧
          ‖Φj.t‖ ≤ (Q.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ∧
          (∀ v : Fin ac.C.n, memFace v ac.C.faces[j] →
            φ' (ac.C.faceFinset (ac.pts F s) j) (ac.pts F s v) = Φj.apply (flat t (ac.grad j) (ac.P v))) by
      simpa [List.length_reverse] using hrev P.reverse i hP.reverse
    intro Q
    induction Q with
    | nil =>
      intro j hW; cases hW
      refine ⟨Rigid2D.id, by simp [Rigid2D.id, rotErr_zero], by simp [Rigid2D.id], fun v hv => ?_⟩
      simpa [Rigid2D.apply_id] using hφ'_root v hv
    | cons k Q' ih =>
      intro j hW
      cases hW with
      | @cons _ w _ _ _ hkF hend hQ' =>
        obtain ⟨Φw, hrot_w, htau_w, hφ_w⟩ := ih w hQ'
        set u0 := ac.C.intEdges[k].1; set v0 := ac.C.intEdges[k].2
        have hadj0 : primalAdj ac.C.intEdges u0 v0 := Or.inl (List.getElem_mem k.isLt)
        have hhinged_k := (hhinge_iff _ _).mp (hFhinged k hkF)
        have hex_uv : ∃ u v : Fin ac.C.n,
            primalAdj ac.C.intEdges u v ∧ w = ac.leftFace u v ∧ j = ac.rightFace u v ∧
            Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                      (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
          rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
          · rcases hend with h1 | h2
            · refine ⟨v0, u0, ac.primalAdj_symm hadj0, (Prod.mk.inj h1).2.symm.trans hR2.symm,
                (Prod.mk.inj h1).1.symm.trans hL1.symm, ?_⟩
              change Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u0 v0))
                               (ac.C.faceFinset (ac.pts F s) (ac.leftFace u0 v0))
              rw [hL1, hR2]; exact hinged_symm φ' hhinged_k
            · refine ⟨u0, v0, hadj0, (Prod.mk.inj h2).1.symm.trans hL1.symm,
                (Prod.mk.inj h2).2.symm.trans hR2.symm, ?_⟩
              rw [hL1, hR2]; exact hhinged_k
          · rcases hend with h1 | h2
            · refine ⟨u0, v0, hadj0, (Prod.mk.inj h1).2.symm.trans hL2.symm,
                (Prod.mk.inj h1).1.symm.trans hR1.symm, ?_⟩
              rw [hL2, hR1]; exact hinged_symm φ' hhinged_k
            · refine ⟨v0, u0, ac.primalAdj_symm hadj0, (Prod.mk.inj h2).1.symm.trans hR1.symm,
                (Prod.mk.inj h2).2.symm.trans hL2.symm, ?_⟩
              change Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u0 v0))
                               (ac.C.faceFinset (ac.pts F s) (ac.leftFace u0 v0))
              rw [hL2, hR1]; exact hhinged_k
        obtain ⟨u, v, huv, rfl, rfl, hhinged_LR⟩ := hex_uv
        obtain ⟨heq_u, heq_v⟩ := ac.hinged_eq_endpoints huv hhinged_LR
        have hdL := ac.leftFace_hasDirEdge huv; have hdR := ac.rightFace_hasDirEdge huv
        obtain ⟨h12L, h13L, h23L⟩ := ac.face_corners_ne (ac.leftFace u v)
        obtain ⟨h12R, h13R, h23R⟩ := ac.face_corners_ne (ac.rightFace u v)
        obtain ⟨huL, hvL⟩ := hasDirEdge_mem hdL; obtain ⟨hvR, huR⟩ := hasDirEdge_mem hdR
        set wL := succInFace ac.C.faces[ac.leftFace u v] v
        set wR := succInFace ac.C.faces[ac.rightFace u v] u
        have hdetL_pos : 0 < det2 (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s u))
                                  (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s v))
                                  (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s wL)) := by
          rw [hφ_w u huL, hφ_w v hvL, hφ_w wL (memFace_succInFace _ v), Φw.det2_apply, det2_flat,
            ← det2_of_hasDirEdge ac.P h12L h13L h23L hdL]
          have hk0 : 0 ≤ flatK t (ac.grad (ac.leftFace u v)) := flatK_nonneg ht0 _
          exact mul_pos (by positivity) (ac.face_pos _)
        have hLvu : 0 < dist (ac.pts F s v) (ac.pts F s u) := by
          rw [dist_pos]; exact fun h => (ac.primalAdj_ne huv).symm (ac.pts_inj F s h)
        have hstep := hinge_unfold_unique hdev' hno'
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun h => ac.leftFace_ne_rightFace huv (ac.faceFinset_inj F s h))
          (triple_eq_of_hasDirEdge (ac.pts F s) h12L h13L h23L hdL)
          (triple_eq_of_hasDirEdge (ac.pts F s) h12R h13R h23R hdR)
          heq_u heq_v hLvu (ac.triHeight3D_face_pos F s (ac.rightFace u v) hdR) hdetL_pos
        have hdetR_flat : 0 < det2 (flat t (ac.grad (ac.rightFace u v)) (ac.P v))
                                   (flat t (ac.grad (ac.rightFace u v)) (ac.P u))
                                   (flat t (ac.grad (ac.rightFace u v)) (ac.P wR)) := by
          rw [det2_flat, ← det2_of_hasDirEdge ac.P h12R h13R h23R hdR]
          have hk0 : 0 ≤ flatK t (ac.grad (ac.rightFace u v)) := flatK_nonneg ht0 _
          exact mul_pos (by positivity) (ac.face_pos _)
        obtain ⟨Φj, hΦjv, hΦju, hΦjw⟩ := exists_rigid_between_triangles hLvu
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) hvR huR)
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) hvR (memFace_succInFace _ u))
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) huR (memFace_succInFace _ u))
          (hdev' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvR) _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huR))
          (hdev' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvR) _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr (memFace_succInFace _ u)))
          (hdev' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huR) _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr (memFace_succInFace _ u)))
          hdetR_flat hstep.1
        have hφ_j : ∀ z : Fin ac.C.n, memFace z ac.C.faces[ac.rightFace u v] →
            φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) (ac.pts F s z) =
              Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P z)) := by
          intro z hz
          have hmem3 : z ∈ ({v, u, wR} : Finset (Fin ac.C.n)) := by
            have ht3 := triple_eq_of_hasDirEdge id h12R h13R h23R hdR
            simp only [id_eq] at ht3; rw [← ht3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]; exact hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
          rcases hmem3 with rfl | rfl | rfl
          · exact hΦjv.symm
          · exact hΦju.symm
          · exact hΦjw.symm
        have eu : Φw.apply (flat t (ac.grad (ac.leftFace u v)) (ac.P u)) =
            Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P u)) := by
          rw [← hφ_w u huL, heq_u, hφ_j u huR]
        have ev : Φw.apply (flat t (ac.grad (ac.leftFace u v)) (ac.P v)) =
            Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P v)) := by
          rw [← hφ_w v hvL, heq_v, hφ_j v hvR]
        obtain ⟨hrot_step, htau_step⟩ := ac.trans_step ht0
          (ac.norm_grad_le _) (ac.norm_grad_le _) (ac.norm_P_le u)
          (fun h => ac.primalAdj_ne huv (ac.P_inj h)) eu ev
        exact ⟨Φj, by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith,
          by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith, hφ_j⟩
  refine ⟨φ', hdev', hhinge_iff, hno', fun i hreach => ?_⟩
  obtain ⟨P, hP⟩ := (ac.C.dualGraph.reachable_iff_exists_trail Fstar f₀ i).mp hreach
  obtain ⟨Φi, hrot_i, htau_i, hφ_i⟩ := hwalk_frame i P hP.1
  have hlen : P.length ≤ ac.C.faces.length := by
    have hsub : P.toFinset ⊆ Fstar := fun e he => hP.1.mem_edges (List.mem_toFinset.mp he)
    have hcard_le : P.length ≤ Fstar.card := by
      rw [← List.toFinset_card_of_nodup hP.2]; exact Finset.card_le_card hsub
    omega
  have hlenR : (P.length : ℝ) ≤ ac.mFaces := by unfold AsymptoticCap.mFaces; exact_mod_cast hlen
  refine ⟨Φi, ?_, ?_, hφ_i⟩
  · unfold AsymptoticCap.C_rot
    have : (P.length : ℝ) * ac.Gmax ^ 2 * t ≤ ac.mFaces * ac.Gmax ^ 2 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlenR (sq_nonneg _)) ht0
    linarith
  · unfold AsymptoticCap.C_tau
    have := ac.Rmax_pos
    have : (P.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ≤ ac.mFaces * (2 * ac.Gmax ^ 2 * ac.Rmax * t) :=
      mul_le_mul_of_nonneg_right hlenR (by positivity)
    linarith

/-- **2-Component Frame Extraction:**
Given a non-overlapping development `φ` of `ac.capFaceFinsets F s` (`s > 0`) and an acyclic hinged
dual subgraph `Fstar` with exact complement `par` (`k ∉ Fstar ↔ par e.1 = e.2 ∨ par e.2 = e.1`),
builds a single `fr : CapFrames ac (s ^ 2) par` together with a component-wise normalized
non-overlapping development `φ_comp : ac.C.FaceIdx → Finset E3 → E3 → E2` such that ANY two faces
`i, j` reachable in `Fstar` share the SAME non-overlapping development `φ_comp i = φ_comp j`! -/
theorem exists_frames_of_two_piece (ac : AsymptoticCap) (F : CapFrame) {s : ℝ} (hs : 0 < s)
    (φ : Finset E3 → E3 → E2)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hno : ¬ Overlaps (ac.capFaceFinsets F s) φ)
    (Fstar : Finset ac.C.EdgeIdx) (par : Fin ac.C.n → Fin ac.C.n)
    (hFcard : Fstar.card ≤ ac.C.faces.length)
    (hFhinged : ∀ k ∈ Fstar, Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                       (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)))
    (hcompl : ∀ k : ac.C.EdgeIdx,
      k ∉ Fstar ↔ par ac.C.intEdges[k].1 = ac.C.intEdges[k].2 ∨ par ac.C.intEdges[k].2 = ac.C.intEdges[k].1) :
    ∃ (fr : CapFrames ac (s ^ 2) par) (φ_comp : ac.C.FaceIdx → Finset E3 → E3 → E2),
      (∀ i : ac.C.FaceIdx, ¬ Overlaps (ac.capFaceFinsets F s) (φ_comp i)) ∧
      (∀ i j : ac.C.FaceIdx, ac.C.dualGraph.Reachable Fstar i j → φ_comp i = φ_comp j) ∧
      (∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ_comp i (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = fr.X i (ac.P v)) := by
  classical
  -- Canonical representative `rep i` = minimum face in `i`'s connected component of `Fstar`.
  let compOf (i : ac.C.FaceIdx) : Finset ac.C.FaceIdx :=
    Finset.univ.filter fun j => ac.C.dualGraph.Reachable Fstar i j
  have hcomp_ne : ∀ i : ac.C.FaceIdx, (compOf i).Nonempty := fun i =>
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ac.C.dualGraph.reachable_refl Fstar i⟩⟩
  let rep (i : ac.C.FaceIdx) : ac.C.FaceIdx := (compOf i).min' (hcomp_ne i)
  have hcomp_eq : ∀ i j : ac.C.FaceIdx, ac.C.dualGraph.Reachable Fstar i j → compOf i = compOf j := by
    intro i j hij
    ext k; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik => ac.C.dualGraph.reachable_trans Fstar (ac.C.dualGraph.reachable_symm Fstar hij) hik,
           fun hjk => ac.C.dualGraph.reachable_trans Fstar hij hjk⟩
  have hrep_eq : ∀ i j : ac.C.FaceIdx, ac.C.dualGraph.Reachable Fstar i j → rep i = rep j := by
    intro i j hij; dsimp only [rep]; congr 1; exact hcomp_eq i j hij
  have hrep_reach : ∀ i : ac.C.FaceIdx, ac.C.dualGraph.Reachable Fstar (rep i) i := fun i =>
    ac.C.dualGraph.reachable_symm Fstar (Finset.mem_filter.mp (Finset.min'_mem (compOf i) (hcomp_ne i))).2
  -- Build normalized development `φ_rep r` for each representative `r`.
  have hnorm : ∀ r : ac.C.FaceIdx, ∃ φ' : Finset E3 → E3 → E2,
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      ∀ i : ac.C.FaceIdx, ac.C.dualGraph.Reachable Fstar r i →
        ∃ Φi : Rigid2D,
          rotErr Φi.θ ≤ ac.C_rot * s ^ 2 ∧
          ‖Φi.t‖ ≤ ac.C_tau * s ^ 2 ∧
          (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
            φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) =
              Φi.apply (flat (s ^ 2) (ac.grad i) (ac.P v))) :=
    fun r => exists_component_frames ac F hs φ hdev hno Fstar hFcard hFhinged r
  let φ_rep (r : ac.C.FaceIdx) := (hnorm r).choose
  have hφ_rep := fun r => (hnorm r).choose_spec
  let Φ (i : ac.C.FaceIdx) : Rigid2D := ((hφ_rep (rep i)).2.2.2 i (hrep_reach i)).choose
  have hΦ_spec : ∀ i : ac.C.FaceIdx,
      rotErr (Φ i).θ ≤ ac.C_rot * s ^ 2 ∧
      ‖(Φ i).t‖ ≤ ac.C_tau * s ^ 2 ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ_rep (rep i) (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) =
          (Φ i).apply (flat (s ^ 2) (ac.grad i) (ac.P v))) :=
    fun i => ((hφ_rep (rep i)).2.2.2 i (hrep_reach i)).choose_spec
  let fr : CapFrames ac (s ^ 2) par :=
    { Φ := Φ
      hrot := fun i => (hΦ_spec i).1
      htau := fun i => (hΦ_spec i).2.1
      hinge := by
        intro u v huv hp1 hp2
        obtain ⟨k, hk⟩ := ac.exists_edgeIdx_of_primalAdj huv
        have hkF : k ∈ Fstar := by
          by_contra hknot
          have hpar_e := (hcompl k).mp hknot
          rcases hk with h | h
          · rw [h] at hpar_e; rcases hpar_e with h1 | h2; exact hp1 h1; exact hp2 h2
          · rw [h] at hpar_e; rcases hpar_e with h1 | h2; exact hp2 h1; exact hp1 h2
        have hreach_LR : ac.C.dualGraph.Reachable Fstar (ac.leftFace u v) (ac.rightFace u v) := by
          have h12 := ac.C.dualGraph.reachable_edge hkF
          rcases hk with h | h <;> rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h1 h2; rw [h1, h2]; exact h12
          · rw [h] at h1 h2; rw [h1, h2]; exact ac.C.dualGraph.reachable_symm Fstar h12
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face2 k := h2
            have hR : ac.rightFace u v = ac.C.face1 k := h1
            rw [hL, hR]; exact ac.C.dualGraph.reachable_symm Fstar h12
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face1 k := h2
            have hR : ac.rightFace u v = ac.C.face2 k := h1
            rw [hL, hR]; exact h12
        have hrep_LR : rep (ac.leftFace u v) = rep (ac.rightFace u v) := hrep_eq _ _ hreach_LR
        set φL := φ_rep (rep (ac.leftFace u v))
        have hh_k : Hinged φL
            (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
            (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)) :=
          ((hφ_rep _).2.1 _ _).mp (hFhinged k hkF)
        have hh_LR : Hinged φL
            (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
            (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
          rcases hk with h | h <;> rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h1 h2; rw [h1, h2]; exact hh_k
          · rw [h] at h1 h2; rw [h1, h2]; exact hinged_symm _ hh_k
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face2 k := h2
            have hR : ac.rightFace u v = ac.C.face1 k := h1
            rw [hL, hR]; exact hinged_symm _ hh_k
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face1 k := h2
            have hR : ac.rightFace u v = ac.C.face2 k := h1
            rw [hL, hR]; exact hh_k
        obtain ⟨eu, ev⟩ := ac.hinged_eq_endpoints huv hh_LR
        obtain ⟨huL, hvL⟩ := hasDirEdge_mem (ac.leftFace_hasDirEdge huv)
        obtain ⟨hvR, huR⟩ := hasDirEdge_mem (ac.rightFace_hasDirEdge huv)
        dsimp only [φL] at eu ev
        rw [(hΦ_spec _).2.2 u huL, hrep_LR, (hΦ_spec _).2.2 u huR] at eu
        rw [(hΦ_spec _).2.2 v hvL, hrep_LR, (hΦ_spec _).2.2 v hvR] at ev
        exact ⟨eu, ev⟩ }
  exact ⟨fr, fun i => φ_rep (rep i), fun i => (hφ_rep (rep i)).2.2.1,
    fun i j hij => congrArg φ_rep (hrep_eq i j hij), fun i v hv => (hΦ_spec i).2.2 v hv⟩

/-- Helper: re-root an acyclic 2-piece cut forest `Ecut = univ \ Fstar` at `{r1, r3}` where
`P_bridge` connects `r1` and `r2` (in either direction) and `r3` is disconnected from `r1`,
showing that `k ∈ P_bridge` implies one of `k`'s endpoints is on the `par`-chain from `r2` to `r1`! -/
theorem exists_twoPiece_parent_of_bridge (C : TriRimCap) (Fstar : Finset C.EdgeIdx)
    (P_bridge : List C.EdgeIdx) (r1 r2 r3 : Fin C.n)
    (ht : IsRimTriple C.toCapComplex r1 r2 r3)
    (hFcard : Fstar.card + 2 = C.faces.length)
    (hEacyc : C.primalGraph.IsAcyclic (Finset.univ \ Fstar))
    (hPbridge : C.primalGraph.IsTrail (Finset.univ \ Fstar) r1 r2 P_bridge ∨
                C.primalGraph.IsTrail (Finset.univ \ Fstar) r2 r1 P_bridge)
    (hsep13 : ¬ C.primalGraph.Reachable (Finset.univ \ Fstar) r1 r3) :
    ∃ par : Fin C.n → Fin C.n,
      IsTwoPieceForest C.toCapComplex r1 r2 r3 par ∧
      (∀ k : C.EdgeIdx,
        k ∉ Fstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) ∧
      (∀ k ∈ P_bridge,
        ∃ x : Fin C.n, x ≠ r1 ∧ x ≠ r3 ∧
          (C.intEdges[k] = (x, par x) ∨ C.intEdges[k] = (par x, x)) ∧
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x r2) := by
  classical
  set Ecut : Finset C.EdgeIdx := Finset.univ \ Fstar
  set R2 : Finset (Fin C.n) := {r1, r3}
  have hR2_card : R2.card = 2 := Finset.card_pair ht.2.2.2.2.2.1
  have hEcard : Ecut.card + R2.card = Fintype.card (Fin C.n) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Fstar), Finset.card_univ, Fintype.card_fin,
      hR2_card, Fintype.card_fin, C.euler, C.nRim_eq]
    have := C.three_le_n; have := C.faces_nonempty; omega
  have hEsep : ∀ a ∈ R2, ∀ b ∈ R2, a ≠ b → ¬ C.primalGraph.Reachable Ecut a b := by
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hb']; exact hsep13
    · rw [Finset.mem_singleton.mp ha']; exact fun h => hsep13 (C.primalGraph.reachable_symm Ecut h)
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hne; exact absurd rfl hne
  obtain ⟨par, dist, hpar_root, hpar_nonroot, hiter, hedge_par, hanc_spec⟩ :=
    C.primalGraph.exists_rooted_parent Ecut R2 hEacyc hEcard hEsep
  have hdist_lt : ∀ v : Fin C.n, dist v < C.n := by
    intro v
    have hdist_iter : ∀ j, j ≤ dist v → dist (par^[j] v) + j = dist v := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hle
        have hdj := ih (by omega)
        have hnotR : par^[j] v ∉ R2 := fun hR => by have := (hpar_root _ hR).2; omega
        have hstep := (hpar_nonroot _ hnotR).2
        rw [Function.iterate_succ_apply']; omega
    have hinj : Function.Injective (fun i : Fin (dist v + 1) => par^[i.val] v) := by
      intro a b hab; dsimp only at hab
      have ha := hdist_iter a.val (Nat.lt_succ_iff.mp a.isLt)
      have hb := hdist_iter b.val (Nat.lt_succ_iff.mp b.isLt)
      rw [hab] at ha; exact Fin.ext (by omega)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle; omega
  -- `r2` reaches `r1` in `Ecut` (via `P_bridge`), so `par^[dist r2] r2 = r1`, i.e., `IsAncestor R2 par r1 r2`!
  have hr2_reach_r1 : C.primalGraph.Reachable Ecut r2 r1 := by
    rcases hPbridge with h12 | h21
    · exact C.primalGraph.reachable_symm Ecut ((C.primalGraph.reachable_iff_exists_walk Ecut r1 r2).mpr ⟨P_bridge, h12.1⟩)
    · exact (C.primalGraph.reachable_iff_exists_walk Ecut r2 r1).mpr ⟨P_bridge, h21.1⟩
  have hiter_anc : ∀ (j : ℕ) (v : Fin C.n), j ≤ dist v →
      FinGraph.IsAncestor R2 par (par^[j] v) v := by
    intro j
    induction j with
    | zero => intro v _; exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro v hle
      have hvR : v ∉ R2 := fun hR => by have := (hpar_root v hR).2; omega
      have hdp := (hpar_nonroot v hvR).2
      rw [Function.iterate_succ_apply]
      exact Relation.ReflTransGen.head ⟨hvR, rfl⟩ (ih (par v) (by omega))
  have hiter_reach : ∀ (j : ℕ) (v : Fin C.n), C.primalGraph.Reachable Ecut v (par^[j] v) := by
    intro j; induction j with
    | zero => intro v; exact C.primalGraph.reachable_refl _ _
    | succ j ih =>
      intro v; rw [Function.iterate_succ_apply]
      by_cases hv : v ∈ R2
      · rw [(hpar_root v hv).1]; exact ih v
      · exact Relation.ReflTransGen.head (hpar_nonroot v hv).1 (ih (par v))
  have hr2_anc_r1 : FinGraph.IsAncestor R2 par r1 r2 := by
    obtain ⟨r, hr, hreach⟩ := hiter r2
    have hr_eq : r = r1 := by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · rfl
      · exfalso
        rw [Finset.mem_singleton.mp hr'] at hreach
        have h23 : C.primalGraph.Reachable Ecut r2 r3 := hreach ▸ hiter_reach (dist r2) r2
        exact hsep13 (C.primalGraph.reachable_trans Ecut (C.primalGraph.reachable_symm Ecut hr2_reach_r1) h23)
    rw [← hr_eq, ← hreach]
    exact hiter_anc (dist r2) r2 le_rfl
  have hcompl : ∀ k : C.EdgeIdx,
      k ∉ Fstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1 := by
    intro k
    constructor
    · intro hkF; exact hedge_par k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkF⟩)
    · intro hpar
      have hkE : k ∈ Ecut := by
        rcases hpar with h1 | h2
        · have huR : C.intEdges[k].1 ∉ R2 := fun hr =>
            C.primalGraph.loopless k ((hpar_root _ hr).1.symm.trans h1)
          rcases (hpar_nonroot _ huR).1 with ⟨k', hk'E, hend'⟩
          have heq : k = k' := C.edgeIdx_unique (by
            rcases hend' with h' | h'
            · left; exact Prod.ext (Prod.mk.inj h').1.symm (h1.symm.trans (Prod.mk.inj h').2.symm)
            · right; exact ⟨(Prod.mk.inj h').2.symm, h1.symm.trans (Prod.mk.inj h').1.symm⟩)
          exact heq ▸ hk'E
        · have hvR : C.intEdges[k].2 ∉ R2 := fun hr =>
            C.primalGraph.loopless k (((hpar_root _ hr).1.symm.trans h2).symm)
          rcases (hpar_nonroot _ hvR).1 with ⟨k', hk'E, hend'⟩
          have heq : k = k' := C.edgeIdx_unique (by
            rcases hend' with h' | h'
            · right; exact ⟨h2.symm.trans (Prod.mk.inj h').2.symm, (Prod.mk.inj h').1.symm⟩
            · left; exact Prod.ext (h2.symm.trans (Prod.mk.inj h').1.symm) (Prod.mk.inj h').2.symm)
          exact heq ▸ hk'E
      exact (Finset.mem_sdiff.mp hkE).2
  have h2p : IsTwoPieceForest C.toCapComplex r1 r2 r3 par := by
    refine ⟨(hpar_root r1 (by simp [R2])).1, (hpar_root r3 (by simp [R2])).1, ?_, ?_, hr2_anc_r1⟩
    · intro v hv1 hv3
      have hvR : v ∉ R2 := by simp [R2, hv1, hv3]
      rcases (hpar_nonroot v hvR).1 with ⟨k, _, hend⟩
      have hkmem : C.intEdges[k] ∈ C.intEdges := List.getElem_mem k.isLt
      rcases hend with h | h
      · left; exact h ▸ hkmem
      · right; exact h ▸ hkmem
    · intro v
      obtain ⟨r, hr, hreach⟩ := hiter v
      refine ⟨dist v, hdist_lt v, ?_⟩
      rw [hreach]; simpa [R2] using hr
  refine ⟨par, h2p, hcompl, ?_⟩
  -- For any `k ∈ P_bridge`: removing `k` from `Ecut` disconnects `r1` and `r2`!
  -- By `hanc_spec` applied to the child endpoint `x` of `k`, `k` is the ONLY cut edge separating
  -- `S_x` from `univ \ S_x`. Since `r1 ∉ S_x` (`r1 ∈ R2`) and `P_bridge` crosses `k` once between
  -- `r1` and `r2`, we MUST have `r2 ∈ S_x`, i.e., `IsAncestor R2 par x r2`!
  intro k hkP
  have hkE : k ∈ Ecut := by
    rcases hPbridge with h | h <;> exact h.1.mem_edges hkP
  have hpar_k := hedge_par k hkE
  have hex_x : ∃ x : Fin C.n, x ≠ r1 ∧ x ≠ r3 ∧
      (C.intEdges[k] = (x, par x) ∨ C.intEdges[k] = (par x, x)) := by
    rcases hpar_k with h1 | h2
    · have hxR : C.intEdges[k].1 ∉ R2 := fun hr =>
        C.primalGraph.loopless k ((hpar_root _ hr).1.symm.trans h1)
      simp only [R2, Finset.mem_insert, Finset.mem_singleton, not_or] at hxR
      exact ⟨C.intEdges[k].1, hxR.1, hxR.2, Or.inl (Prod.ext rfl h1.symm)⟩
    · have hxR : C.intEdges[k].2 ∉ R2 := fun hr =>
        C.primalGraph.loopless k (((hpar_root _ hr).1.symm.trans h2).symm)
      simp only [R2, Finset.mem_insert, Finset.mem_singleton, not_or] at hxR
      exact ⟨C.intEdges[k].2, hxR.1, hxR.2, Or.inr (Prod.ext h2.symm rfl)⟩
  obtain ⟨x, hx1, hx3, hkx⟩ := hex_x
  refine ⟨x, hx1, hx3, hkx, ?_⟩
  -- Show `IsAncestor R2 par x r2` by proving `¬ Reachable (Ecut.erase k) r1 r2` vs `x`'s subtree!
  have hxR : x ∉ R2 := by simp [R2, hx1, hx3]
  obtain ⟨hnot_root, _, _, hcut_iff⟩ := hanc_spec x hxR
  -- Every walk in `Ecut` from `r1` to `r2` avoiding `k` preserves membership in `S_x`!
  have hpres : ∀ u v : Fin C.n, C.primalGraph.Reachable (Ecut.erase k) u v →
      (FinGraph.IsAncestor R2 par x u ↔ FinGraph.IsAncestor R2 par x v) := by
    intro u v hreach
    induction hreach with
    | refl => exact Iff.rfl
    | @tail a b _ hab ih =>
      rcases hab with ⟨e, he, hend⟩
      have he_ne : e ≠ k := (Finset.mem_erase.mp he).1
      have heE : e ∈ Ecut := (Finset.mem_erase.mp he).2
      have hnot_cross : ¬ (FinGraph.IsAncestor R2 par x (C.primalGraph.endpts e).1 ↔
          ¬ FinGraph.IsAncestor R2 par x (C.primalGraph.endpts e).2) := by
        rw [hcut_iff e heE]
        intro heq
        apply he_ne
        apply C.edgeIdx_unique
        rcases heq with h1 | h1 <;> rcases hkx with h2 | h2
        · left; exact h1.trans h2.symm
        · right; exact ⟨(congrArg Prod.fst h1).trans (congrArg Prod.snd h2).symm,
                        (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm⟩
        · right; exact ⟨(congrArg Prod.fst h1).trans (congrArg Prod.snd h2).symm,
                        (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm⟩
        · left; exact h1.trans h2.symm
      have hsame : FinGraph.IsAncestor R2 par x (C.primalGraph.endpts e).1 ↔
          FinGraph.IsAncestor R2 par x (C.primalGraph.endpts e).2 := by
        by_cases hA : FinGraph.IsAncestor R2 par x (C.primalGraph.endpts e).1 <;>
        by_cases hB : FinGraph.IsAncestor R2 par x (C.primalGraph.endpts e).2
        · exact ⟨fun _ => hB, fun _ => hA⟩
        · exact absurd ⟨fun _ => hB, fun _ => hA⟩ hnot_cross
        · exact absurd ⟨fun h => absurd h hA, fun h => absurd hB h⟩ hnot_cross
        · exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩
      rcases hend with h1 | h2
      · have ha : (C.primalGraph.endpts e).1 = a := (Prod.mk.inj h1).1
        have hb : (C.primalGraph.endpts e).2 = b := (Prod.mk.inj h1).2
        rw [ha, hb] at hsame
        exact ih.trans hsame
      · have ha : (C.primalGraph.endpts e).2 = a := (Prod.mk.inj h2).2
        have hb : (C.primalGraph.endpts e).1 = b := (Prod.mk.inj h2).1
        rw [ha, hb] at hsame
        exact ih.trans hsame.symm
  -- Split `P_bridge` at its unique occurrence of `k`: the prefix (avoiding `k`) connects one endpoint
  -- of `P_bridge` to one endpoint of `k`, and the suffix (avoiding `k`) connects the other!
  have htrail_split : ∀ {u v : Fin C.n} {Q : List C.EdgeIdx},
      C.primalGraph.IsTrail Ecut u v Q → k ∈ Q →
      (C.primalGraph.Reachable (Ecut.erase k) u (C.primalGraph.endpts k).1 ∧
       C.primalGraph.Reachable (Ecut.erase k) (C.primalGraph.endpts k).2 v) ∨
      (C.primalGraph.Reachable (Ecut.erase k) u (C.primalGraph.endpts k).2 ∧
       C.primalGraph.Reachable (Ecut.erase k) (C.primalGraph.endpts k).1 v) := by
    intro u v Q hQ hkQ
    induction Q generalizing u with
    | nil => cases hkQ
    | cons e Q' ih =>
      rcases List.nodup_cons.mp hQ.2 with ⟨heNot, hnd'⟩
      cases hQ.1 with
      | @cons _ w _ _ _ heE hend hW' =>
        rcases List.mem_cons.mp hkQ with rfl | hk'
        · have hsub : ∀ z ∈ Q', z ∈ Ecut.erase k := fun z hz =>
            Finset.mem_erase.mpr ⟨fun hzk => heNot (hzk ▸ hz), hW'.mem_edges hz⟩
          have hW_er : C.primalGraph.IsWalk (Ecut.erase k) w v Q' := by
            clear hQ hkQ ih hnd' heNot heE hend
            induction hW' with
            | nil x => exact FinGraph.IsWalk.nil x
            | cons hm hnd_e hrest ihr =>
              exact FinGraph.IsWalk.cons (hsub _ (List.mem_cons_self ..)) hnd_e
                (ihr (fun z hz => hsub z (List.mem_cons_of_mem _ hz)))
          have hreach_wv : C.primalGraph.Reachable (Ecut.erase k) w v :=
            (C.primalGraph.reachable_iff_exists_walk _ _ _).mpr ⟨Q', hW_er⟩
          rcases hend with h1 | h2
          · left
            rw [h1]
            exact ⟨C.primalGraph.reachable_refl _ _, hreach_wv⟩
          · right
            rw [h2]
            exact ⟨C.primalGraph.reachable_refl _ _, hreach_wv⟩
        · have he_ne : e ≠ k := fun h => heNot (h ▸ hk')
          have hadj_er : C.primalGraph.adj (Ecut.erase k) u w := ⟨e, Finset.mem_erase.mpr ⟨he_ne, heE⟩, hend⟩
          rcases ih ⟨hW', hnd'⟩ hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨Relation.ReflTransGen.head hadj_er h1, h2⟩
          · right; exact ⟨Relation.ReflTransGen.head hadj_er h1, h2⟩
  have hsplit : (C.primalGraph.Reachable (Ecut.erase k) r1 (C.primalGraph.endpts k).1 ∧
                 C.primalGraph.Reachable (Ecut.erase k) (C.primalGraph.endpts k).2 r2) ∨
                (C.primalGraph.Reachable (Ecut.erase k) r1 (C.primalGraph.endpts k).2 ∧
                 C.primalGraph.Reachable (Ecut.erase k) (C.primalGraph.endpts k).1 r2) := by
    rcases hPbridge with h12 | h21
    · exact htrail_split h12 hkP
    · rcases htrail_split h21 hkP with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨C.primalGraph.reachable_symm _ h2, C.primalGraph.reachable_symm _ h1⟩
      · left; exact ⟨C.primalGraph.reachable_symm _ h2, C.primalGraph.reachable_symm _ h1⟩
  have hcross_k : FinGraph.IsAncestor R2 par x (C.primalGraph.endpts k).1 ↔
      ¬ FinGraph.IsAncestor R2 par x (C.primalGraph.endpts k).2 :=
    (hcut_iff k hkE).mpr hkx
  have hr1_not : ¬ FinGraph.IsAncestor R2 par x r1 := hnot_root r1 (by simp [R2])
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha1 : ¬ FinGraph.IsAncestor R2 par x (C.primalGraph.endpts k).1 :=
      fun h => hr1_not ((hpres _ _ h1).mpr h)
    have ha2 : FinGraph.IsAncestor R2 par x (C.primalGraph.endpts k).2 := by tauto
    exact (hpres _ _ h2).mp ha2
  · have ha2 : ¬ FinGraph.IsAncestor R2 par x (C.primalGraph.endpts k).2 :=
      fun h => hr1_not ((hpres _ _ h1).mpr h)
    have ha1 : FinGraph.IsAncestor R2 par x (C.primalGraph.endpts k).1 := by tauto
    exact (hpres _ _ h2).mp ha1

/-- **Master Margin-Free 2-Piece Refutation Theorem (`twoPiece_no_nonoverlapping_of_witness`):**
For a fixed rim triple `(r1, r2, r3)` on a `TriRimCap` `Cbot` embedded as `ac` in `CapFrame F`,
if EVERY 2-piece forest `par` (`IsTwoPieceForest Cbot.toCapComplex r1 r2 r3 par`) admits EITHER:
- an off-bridge Mode A witness (`3 ≤ x.val ∧ ¬ IsAncestor {r1, r3} par x r2 ∧ 0 < ac.edgeScoreLin (parRim par) x`), OR
- an off-bridge Mode B witness (`spec : VertexFanSpec ac` with `par spec.v ∉ spec.arc`,
  `¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧ IsAncestor {r1, r3} par u r2`,
  and `spec.HasOverlapCone (parRim par)`),
then by finiteness of `Fin ac.C.n → Fin ac.C.n`, there exists `s₀ > 0` such that for ALL `0 < s ≤ s₀`,
NO non-overlapping development `φ` of `ac.capFaceFinsets F s` admits a 2-piece `(Fstar, P_bridge)`
for this rim split! -/
theorem twoPiece_no_nonoverlapping_of_witness (ac : AsymptoticCap)
    (F : CapFrame) (r1 r2 r3 : Fin ac.C.n)
    (ht : IsRimTriple ac.C r1 r2 r3)
    (hwit : ∀ par : Fin ac.C.n → Fin ac.C.n, IsTwoPieceForest ac.C r1 r2 r3 par →
      (∃ x : Fin ac.C.n, 3 ≤ x.val ∧
        ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2 ∧
        0 < ac.edgeScoreLin (parRim ac.C par) x) ∨
      (∃ spec : ac.VertexFanSpec,
        ((par spec.v ∉ spec.arc ∧
          ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
            FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2) ∨
         (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par spec.v r2 ∧
          ¬ ∃ u : Fin ac.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
            FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2)) ∧
        spec.HasOverlapCone (parRim ac.C par))) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (φ : Finset E3 → E3 → E2),
        IsDevelopment (ac.capFaceFinsets F s) φ →
        ¬ Overlaps (ac.capFaceFinsets F s) φ →
        ∀ (Fstar : Finset ac.C.EdgeIdx) (P_bridge : List ac.C.EdgeIdx) (par : Fin ac.C.n → Fin ac.C.n),
          IsTwoPieceForest ac.C r1 r2 r3 par →
          Fstar.card ≤ ac.C.faces.length →
          (∀ k ∈ Fstar, Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                 (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k))) →
          (∀ k : ac.C.EdgeIdx,
            k ∉ Fstar ↔ par ac.C.intEdges[k].1 = ac.C.intEdges[k].2 ∨ par ac.C.intEdges[k].2 = ac.C.intEdges[k].1) →
          (∀ k : ac.C.EdgeIdx, k ∉ P_bridge → ac.C.dualGraph.Reachable Fstar (ac.C.face1 k) (ac.C.face2 k)) →
          (∀ k ∈ P_bridge,
            ∃ x : Fin ac.C.n, x ≠ r1 ∧ x ≠ r3 ∧
              (ac.C.intEdges[k] = (x, par x) ∨ ac.C.intEdges[k] = (par x, x)) ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2) →
          False := by
  classical
  -- Per-forest positive threshold `s_p > 0`!
  have hper : ∀ par : Fin ac.C.n → Fin ac.C.n, ∃ s_p : ℝ, 0 < s_p ∧
      (IsTwoPieceForest ac.C r1 r2 r3 par →
        ∀ {s : ℝ}, 0 < s → s ≤ s_p →
          ∀ {φ : Finset E3 → E3 → E2},
            IsDevelopment (ac.capFaceFinsets F s) φ →
            ¬ Overlaps (ac.capFaceFinsets F s) φ →
            ∀ (Fstar : Finset ac.C.EdgeIdx) (P_bridge : List ac.C.EdgeIdx),
              Fstar.card ≤ ac.C.faces.length →
              (∀ k ∈ Fstar, Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                     (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k))) →
              (∀ k : ac.C.EdgeIdx,
                k ∉ Fstar ↔ par ac.C.intEdges[k].1 = ac.C.intEdges[k].2 ∨ par ac.C.intEdges[k].2 = ac.C.intEdges[k].1) →
              (∀ k : ac.C.EdgeIdx, k ∉ P_bridge → ac.C.dualGraph.Reachable Fstar (ac.C.face1 k) (ac.C.face2 k)) →
              (∀ k ∈ P_bridge,
                ∃ x : Fin ac.C.n, x ≠ r1 ∧ x ≠ r3 ∧
                  (ac.C.intEdges[k] = (x, par x) ∨ ac.C.intEdges[k] = (par x, x)) ∧
                  FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2) →
              False) := by
    intro par
    by_cases h2p : IsTwoPieceForest ac.C r1 r2 r3 par
    · rcases hwit par h2p with
          ⟨x, hx, hoff, hscore⟩ | ⟨spec, hoffB, r₁, hr₁, r₂, hr₂, hd12, hd1D, hdD2⟩
      · refine ⟨ac.modeAThreshold (ac.edgeScoreLin (parRim ac.C par) x), ac.modeAThreshold_pos hscore, ?_⟩
        intro _ s hs0 hs φ hdev hno Fstar P_bridge hFcard hFhinged hcompl hoff_reach hP_anc
        obtain ⟨fr, φ_comp, hno_comp, hsame_comp, hmatch⟩ :=
          exists_frames_of_two_piece ac F hs0 φ hdev hno Fstar par hFcard hFhinged hcompl
        have ht_le : s ^ 2 ≤ (ac.modeAThreshold (ac.edgeScoreLin (parRim ac.C par) x)) ^ 2 :=
          pow_le_pow_left₀ hs0.le hs 2
        have hinter := modeA_frames_overlap_offBridge ac fr (sq_pos_of_pos hs0) ht h2p hx hoff hscore le_rfl ht_le
        -- Show `leftFace x (par x)` and `rightFace x (par x)` are reachable in `Fstar`!
        have hx1 : x ≠ r1 := fun e => by subst e; have := ht.2.1; omega
        have hx3 : x ≠ r3 := fun e => by subst e; have := ht.2.2.2.1; omega
        have hxy : primalAdj ac.C.intEdges x (par x) := h2p.2.2.1 x hx1 hx3
        obtain ⟨k₀, hk₀⟩ := ac.exists_edgeIdx_of_primalAdj hxy
        have hk₀_notP : k₀ ∉ P_bridge := by
          intro hk₀P
          obtain ⟨x', hx'1, hx'3, hkx', hanc'⟩ := hP_anc k₀ hk₀P
          -- Compare unordered edge `(x, par x)` with `(x', par x')`:
          have hpair : (x = x' ∧ par x = par x') ∨ (x = par x' ∧ par x = x') := by
            rcases hk₀ with h1 | h1 <;> rcases hkx' with h2 | h2
            · left; have := h1.symm.trans h2; exact Prod.mk.inj this
            · right; have := h1.symm.trans h2; exact Prod.mk.inj this
            · right; have := h1.symm.trans h2; exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
            · left; have := h1.symm.trans h2; exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
          rcases hpair with ⟨rfl, _⟩ | ⟨heq1, heq2⟩
          · exact hoff hanc'
          · -- `x = par x'` and `par x = x'` gives a 2-cycle, impossible!
            have h1 := twoPieceDepth_par h2p hx1 hx3
            have h2 := twoPieceDepth_par h2p hx'1 hx'3
            rw [heq2] at h1; rw [← heq1] at h2; omega
        have hreach_k₀ := hoff_reach k₀ hk₀_notP
        have hreach_RL : ac.C.dualGraph.Reachable Fstar (ac.rightFace x (par x)) (ac.leftFace x (par x)) := by
          rcases hk₀ with h | h <;> rcases ac.leftFace_rightFace_of_edgeIdx k₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h1 h2; rw [h1, h2]; exact ac.C.dualGraph.reachable_symm Fstar hreach_k₀
          · rw [h] at h1 h2; rw [h1, h2]; exact hreach_k₀
          · rw [h] at h1 h2
            have hL : ac.leftFace x (par x) = ac.C.face2 k₀ := h2
            have hR : ac.rightFace x (par x) = ac.C.face1 k₀ := h1
            rw [hL, hR]; exact hreach_k₀
          · rw [h] at h1 h2
            have hL : ac.leftFace x (par x) = ac.C.face1 k₀ := h2
            have hR : ac.rightFace x (par x) = ac.C.face2 k₀ := h1
            rw [hL, hR]; exact ac.C.dualGraph.reachable_symm Fstar hreach_k₀
        have hcomp_RL := hsame_comp _ _ hreach_RL
        set L := ac.leftFace x (par x); set R := ac.rightFace x (par x)
        apply hno_comp R
        refine ⟨ac.C.faceFinset (ac.pts F s) R, Finset.mem_image_of_mem _ (Finset.mem_univ R),
                ac.C.faceFinset (ac.pts F s) L, Finset.mem_image_of_mem _ (Finset.mem_univ L),
                fun h => (ac.leftFace_ne_rightFace hxy).symm (ac.faceFinset_inj F s h), ?_⟩
        have htR : tile (φ_comp R) (ac.C.faceFinset (ac.pts F s) R) =
            convexHull ℝ ({fr.X R (ac.P ac.C.faces[R].1), fr.X R (ac.P ac.C.faces[R].2.1),
                           fr.X R (ac.P ac.C.faces[R].2.2)} : Set E2) := by
          rw [tile_triple (φ_comp R) (ac.C.faceFinset (ac.pts F s) R) _ _ _ rfl,
            hmatch R _ (Or.inl rfl), hmatch R _ (Or.inr (Or.inl rfl)),
            hmatch R _ (Or.inr (Or.inr rfl))]
        have htL : tile (φ_comp R) (ac.C.faceFinset (ac.pts F s) L) =
            convexHull ℝ ({fr.X L (ac.P ac.C.faces[L].1), fr.X L (ac.P ac.C.faces[L].2.1),
                           fr.X L (ac.P ac.C.faces[L].2.2)} : Set E2) := by
          rw [hcomp_RL, tile_triple (φ_comp L) (ac.C.faceFinset (ac.pts F s) L) _ _ _ rfl,
            hmatch L _ (Or.inl rfl), hmatch L _ (Or.inr (Or.inl rfl)),
            hmatch L _ (Or.inr (Or.inr rfl))]
        rw [htR, htL]; exact hinter
      · set m := min (det2 0 r₁ (spec.disp (parRim ac.C par))) (det2 0 (spec.disp (parRim ac.C par)) r₂)
        have hm : 0 < m := lt_min hd1D hdD2
        refine ⟨ac.modeBThreshold (det2 0 r₁ r₂) m, ac.modeBThreshold_pos hd12 hm, ?_⟩
        intro _ s hs0 hs φ hdev hno Fstar P_bridge hFcard hFhinged hcompl hoff_reach hP_anc
        obtain ⟨fr, φ_comp, hno_comp, hsame_comp, hmatch⟩ :=
          exists_frames_of_two_piece ac F hs0 φ hdev hno Fstar par hFcard hFhinged hcompl
        have ht_le : s ^ 2 ≤ (ac.modeBThreshold (det2 0 r₁ r₂) m) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hcone : spec.HasOverlapConeMargin (parRim ac.C par) (det2 0 r₁ r₂) m :=
          ⟨r₁, hr₁, r₂, hr₂, le_rfl, min_le_left _ _, min_le_right _ _⟩
        have hinter := modeB_frames_overlap_offBridge ac fr (sq_pos_of_pos hs0) ht h2p spec hoffB hd12 hm hcone ht_le
        -- Show every spoke `u ∈ spec.arc` has `Reachable Fstar (rightFace v u) (leftFace v u)`,
        -- so chaining along `spec.arc` gives `Reachable Fstar spec.fB spec.fA`!
        have hspoke_reach : ∀ u ∈ spec.arc,
            ac.C.dualGraph.Reachable Fstar (ac.rightFace spec.v u) (ac.leftFace spec.v u) := by
          intro u hu
          have hvu : primalAdj ac.C.intEdges spec.v u :=
            (ac.mem_nbrsFinset spec.v u).mp ((spec.hall_mem u).mp (List.mem_append_left _ hu))
          obtain ⟨k, hk⟩ := ac.exists_edgeIdx_of_primalAdj hvu
          have hk_notP : k ∉ P_bridge := by
            intro hkP
            obtain ⟨x', hx'1, hx'3, hkx', hanc'⟩ := hP_anc k hkP
            have hpair : (spec.v = x' ∧ u = par x') ∨ (spec.v = par x' ∧ u = x') := by
              rcases hk with h1 | h1 <;> rcases hkx' with h2 | h2
              · left; exact Prod.mk.inj (h1.symm.trans h2)
              · right; exact Prod.mk.inj (h1.symm.trans h2)
              · right; have := h1.symm.trans h2; exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
              · left; have := h1.symm.trans h2; exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
            rcases hpair with ⟨hx'eq, hpu⟩ | ⟨hpu, hx'eq⟩
            · rcases hoffB with ⟨hpa, _⟩ | ⟨hv_off, _⟩
              · exact hpa (hx'eq ▸ hpu ▸ hu)
              · exact hv_off (hx'eq ▸ hanc')
            · rcases hoffB with ⟨_, hfa_r2⟩ | ⟨_, hch_off⟩
              · exact hfa_r2 ⟨x', hx'eq ▸ hu, hx'1, hx'3, hpu.symm, hanc'⟩
              · exact hch_off ⟨x', hx'1, hx'3, hpu.symm, hanc'⟩
          have hrk := hoff_reach k hk_notP
          rcases hk with h | h <;> rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h1 h2; rw [h1, h2]; exact ac.C.dualGraph.reachable_symm Fstar hrk
          · rw [h] at h1 h2; rw [h1, h2]; exact hrk
          · rw [h] at h1 h2
            have hL : ac.leftFace spec.v u = ac.C.face2 k := h2
            have hR : ac.rightFace spec.v u = ac.C.face1 k := h1
            rw [hL, hR]; exact hrk
          · rw [h] at h1 h2
            have hL : ac.leftFace spec.v u = ac.C.face1 k := h2
            have hR : ac.rightFace spec.v u = ac.C.face2 k := h1
            rw [hL, hR]; exact ac.C.dualGraph.reachable_symm Fstar hrk
        have hchain_reach : ∀ (l : List (Fin ac.C.n)) (hne : l ≠ []),
            (∀ u ∈ l, ac.C.dualGraph.Reachable Fstar (ac.rightFace spec.v u) (ac.leftFace spec.v u)) →
            (∀ k (hk : k + 1 < l.length), ac.leftFace spec.v l[k] = ac.rightFace spec.v l[k + 1]) →
            ac.C.dualGraph.Reachable Fstar (ac.rightFace spec.v (l.head hne)) (ac.leftFace spec.v (l.getLast hne)) := by
          intro l; induction l with
          | nil => intro hne; exact absurd rfl hne
          | cons a tl ih =>
            intro _ hr hch
            cases tl with
            | nil => exact hr a (List.mem_cons_self ..)
            | cons b tl' =>
              have ha := hr a (List.mem_cons_self ..)
              have h0 : ac.leftFace spec.v a = ac.rightFace spec.v b := by simpa using hch 0 (by simp)
              have htl := ih (List.cons_ne_nil b tl')
                (fun u hu => hr u (List.mem_cons_of_mem _ hu))
                (fun k hk => by simpa using hch (k + 1) (Nat.succ_lt_succ hk))
              rw [List.head_cons, List.getLast_cons (List.cons_ne_nil b tl')]
              rw [List.head_cons] at htl
              exact ac.C.dualGraph.reachable_trans Fstar (h0 ▸ ha) htl
        have hreach_BA : ac.C.dualGraph.Reachable Fstar spec.fB spec.fA := by
          rw [← spec.harc_start, ← spec.harc_end]
          exact hchain_reach spec.arc spec.harc_ne hspoke_reach spec.harc_chain
        have hcomp_BA := hsame_comp _ _ hreach_BA
        apply hno_comp spec.fB
        refine ⟨ac.C.faceFinset (ac.pts F s) spec.fB, Finset.mem_image_of_mem _ (Finset.mem_univ _),
                ac.C.faceFinset (ac.pts F s) spec.fA, Finset.mem_image_of_mem _ (Finset.mem_univ _),
                fun h => spec.hf_ne (ac.faceFinset_inj F s h), ?_⟩
        have htB : tile (φ_comp spec.fB) (ac.C.faceFinset (ac.pts F s) spec.fB) =
            convexHull ℝ ({fr.X spec.fB (ac.P ac.C.faces[spec.fB].1),
                           fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.1),
                           fr.X spec.fB (ac.P ac.C.faces[spec.fB].2.2)} : Set E2) := by
          rw [tile_triple (φ_comp spec.fB) (ac.C.faceFinset (ac.pts F s) spec.fB) _ _ _ rfl,
            hmatch spec.fB _ (Or.inl rfl),
            hmatch spec.fB _ (Or.inr (Or.inl rfl)), hmatch spec.fB _ (Or.inr (Or.inr rfl))]
        have htA : tile (φ_comp spec.fB) (ac.C.faceFinset (ac.pts F s) spec.fA) =
            convexHull ℝ ({fr.X spec.fA (ac.P ac.C.faces[spec.fA].1),
                           fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.1),
                           fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.2)} : Set E2) := by
          rw [hcomp_BA, tile_triple (φ_comp spec.fA) (ac.C.faceFinset (ac.pts F s) spec.fA) _ _ _ rfl,
            hmatch spec.fA _ (Or.inl rfl),
            hmatch spec.fA _ (Or.inr (Or.inl rfl)), hmatch spec.fA _ (Or.inr (Or.inr rfl))]
        rw [htB, htA]; exact hinter
    · exact ⟨1, one_pos, fun h => absurd h h2p⟩
  let thresh : (Fin ac.C.n → Fin ac.C.n) → ℝ := fun par => (hper par).choose
  have hne : (Finset.univ : Finset (Fin ac.C.n → Fin ac.C.n)).Nonempty := ⟨id, Finset.mem_univ _⟩
  let s₀ : ℝ := Finset.univ.inf' hne thresh
  have hs₀ : 0 < s₀ := (Finset.lt_inf'_iff hne).mpr fun par _ => (hper par).choose_spec.1
  refine ⟨s₀, hs₀, fun s hs0 hs φ hdev hno Fstar P_bridge par h2p hFcard hFhinged hcompl hoff_reach hP_anc => ?_⟩
  exact (hper par).choose_spec.2 h2p hs0 (le_trans hs (Finset.inf'_le thresh (Finset.mem_univ par)))
    hdev hno Fstar P_bridge hFcard hFhinged hcompl hoff_reach hP_anc

end Durer.AsymptoticCapBridge

end
