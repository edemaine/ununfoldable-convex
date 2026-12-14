module

public import Durer.AsymptoticCapBridge.PolygonalCapLift

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Polygonal 2-Strong + 2-Weak Half-Turn Tetrahedron Bridge
(`Durer.AsymptoticCapBridge.PolygonalTwoStrongTwoWeakBridge`)

Master parametric assembly proving `IsConvexPolytope S`, `(facets S).card = polys.length`,
`IsRationalPolytope S`, and `HasNoNet (facets S)` for a half-turn symmetric 4-cap non-triangulated
convex polyhedron with:
- Strong Cap 0 (`cap0Polys`, exact-ℚ coplanar & strictly concave polygons) and half-turn image Cap 1;
- Weak Cap 2 (`cap2Polys`, constant in `s`, exact-ℚ coplanar & `Ival P` strictly convex at `s = 0`)
  paired with guard polygon `g2Poly ∈ cap0Polys` and half-turn image Cap 3 + `g3Poly`.
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Cert Durer.Asymptotic Durer.Interval Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: `RawRat3` Cross Product & Polygonal Pure-Kernel Checkers -/

namespace RawRat3

@[expose] def cross (a b : RawRat3) : RawRat3 :=
  (RawRat.sub (RawRat.mul a.2.1 b.2.2) (RawRat.mul a.2.2 b.2.1),
   RawRat.sub (RawRat.mul a.2.2 b.1) (RawRat.mul a.1 b.2.2),
   RawRat.sub (RawRat.mul a.1 b.2.1) (RawRat.mul a.2.1 b.1))

lemma sub_denPos {a b : RawRat3} (ha : a.denPos = true) (hb : b.denPos = true) :
    (RawRat3.sub a b).denPos = true := by
  have ha' := denPos_spec ha; have hb' := denPos_spec hb
  unfold denPos RawRat3.sub RawRat.sub
  simp only [decide_eq_true_eq]
  exact ⟨Nat.mul_pos ha'.1 hb'.1, Nat.mul_pos ha'.2.1 hb'.2.1, Nat.mul_pos ha'.2.2 hb'.2.2⟩

lemma cross_denPos {a b : RawRat3} (ha : a.denPos = true) (hb : b.denPos = true) :
    (RawRat3.cross a b).denPos = true := by
  have ha' := denPos_spec ha; have hb' := denPos_spec hb
  unfold denPos RawRat3.cross RawRat.sub RawRat.mul
  simp only [decide_eq_true_eq]
  exact ⟨Nat.mul_pos (Nat.mul_pos ha'.2.1 hb'.2.2) (Nat.mul_pos ha'.2.2 hb'.2.1),
         Nat.mul_pos (Nat.mul_pos ha'.2.2 hb'.1) (Nat.mul_pos ha'.1 hb'.2.2),
         Nat.mul_pos (Nat.mul_pos ha'.1 hb'.2.1) (Nat.mul_pos ha'.2.1 hb'.1)⟩

lemma sub_toE3 {a b : RawRat3} (ha : a.denPos = true) (hb : b.denPos = true) :
    (RawRat3.sub a b).toE3 = a.toE3 - b.toE3 := by
  have ha' := denPos_spec ha; have hb' := denPos_spec hb
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [RawRat3.sub, toE3_zero, toE3_one, toE3_two, PiLp.sub_apply,
      RawRat.toR_sub ha'.1 hb'.1, RawRat.toR_sub ha'.2.1 hb'.2.1, RawRat.toR_sub ha'.2.2 hb'.2.2]

lemma cross_toE3 {a b : RawRat3} (ha : a.denPos = true) (hb : b.denPos = true) :
    (RawRat3.cross a b).toE3 = crossR a.toE3 b.toE3 := by
  have ha' := denPos_spec ha; have hb' := denPos_spec hb
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [RawRat3.cross, toE3_zero, crossR_zero, toE3_one, toE3_two]
    rw [RawRat.toR_sub (Nat.mul_pos ha'.2.1 hb'.2.2) (Nat.mul_pos ha'.2.2 hb'.2.1),
      RawRat.toR_mul, RawRat.toR_mul]
  · simp only [RawRat3.cross, toE3_one, crossR_one, toE3_zero, toE3_two]
    rw [RawRat.toR_sub (Nat.mul_pos ha'.2.2 hb'.1) (Nat.mul_pos ha'.1 hb'.2.2),
      RawRat.toR_mul, RawRat.toR_mul]
  · simp only [RawRat3.cross, toE3_two, crossR_two, toE3_zero, toE3_one]
    rw [RawRat.toR_sub (Nat.mul_pos ha'.1 hb'.2.1) (Nat.mul_pos ha'.2.1 hb'.1),
      RawRat.toR_mul, RawRat.toR_mul]

lemma dot_toR {a b : RawRat3} (ha : a.denPos = true) (hb : b.denPos = true) :
    (RawRat3.dot a b).toR = inner ℝ a.toE3 b.toE3 := by
  have ha' := denPos_spec ha; have hb' := denPos_spec hb
  unfold RawRat3.dot
  rw [RawRat.toR_add (Nat.mul_pos (Nat.mul_pos ha'.1 hb'.1) (Nat.mul_pos ha'.2.1 hb'.2.1))
        (Nat.mul_pos ha'.2.2 hb'.2.2),
      RawRat.toR_add (Nat.mul_pos ha'.1 hb'.1) (Nat.mul_pos ha'.2.1 hb'.2.1),
      RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul, inner_E3]
  simp only [toE3_zero, toE3_one, toE3_two]

end RawRat3

/-- Check whether two `List ℕ` have the same element set. -/
@[expose] def samePolyNat (P Q : List ℕ) : Bool :=
  P.all (Q.contains ·) && Q.all (P.contains ·)

/-- Map a global polygon `P : List ℕ` through a vertex permutation `perm : Fin nV → Fin nV`. -/
@[expose] def mapPolyFin {nV : ℕ} (perm : Fin nV → Fin nV) (P : List ℕ) : List ℕ :=
  P.map fun v => if h : v < nV then (perm ⟨v, h⟩).val else v

/-- Map a local cap polygon `P : List (Fin n)` through `vmap : Fin n → Fin nV`. -/
@[expose] def mapCapPolyFin {n nV : ℕ} (vmap : Fin n → Fin nV) (P : List (Fin n)) : List ℕ :=
  P.map fun v => (vmap v).val

/-- Pure-kernel check that every vertex of every Weak Cap 2 polygon has zero lift under both
`cap0Z` and `cap0Z ∘ rhoPerm`, so Weak Cap 2 is IDENTICALLY CONSTANT in `s`! -/
@[expose] def checkWeak2Const {nV : ℕ} (cap2Polys : List (List ℕ))
    (cap0Z : Fin nV → RawRat) (rhoPerm : Fin nV → Fin nV) : Bool :=
  cap2Polys.all fun P =>
    P.all fun v =>
      if h : v < nV then
        let j : Fin nV := ⟨v, h⟩
        RawRat.eqB (cap0Z j) (0, 1) && RawRat.eqB (cap0Z (rhoPerm j)) (0, 1)
      else false

/-- Pure-kernel exact-ℚ coplanarity check for every Weak Cap 2 polygon at `s = 0`. -/
@[expose] def checkWeak2PolyCoplRaw {nV : ℕ} (cap2Polys : List (List ℕ))
    (pts0R : Fin nV → RawRat3) : Bool :=
  cap2Polys.all fun P =>
    if h3 : 3 ≤ P.length then
      let v0 := P[0]'(by omega); let v1 := P[1]'(by omega); let v2 := P[2]'(by omega)
      if hb : v0 < nV ∧ v1 < nV ∧ v2 < nV then
        let p0 := pts0R ⟨v0, hb.1⟩
        let nR := RawRat3.cross (RawRat3.sub (pts0R ⟨v1, hb.2.1⟩) p0)
                                (RawRat3.sub (pts0R ⟨v2, hb.2.2⟩) p0)
        P.all fun v =>
          if hv : v < nV then
            RawRat.eqB (RawRat3.dot nR (RawRat3.sub (pts0R ⟨v, hv⟩) p0)) (0, 1)
          else false
      else false
    else false

/-- Pure-kernel `Ival P` check for every Weak Cap 2 polygon at `s = 0`:
strict half-space `< 0` for `q0I` and all vertices `j ∉ P`, plus strict positivity of
`⟪n_P, crossR ...⟫` on all fan triples `(P[0], P[a], P[b])` (`1 ≤ a < b < k`) and all
cyclic corners `(P[i], P[(i+1)%k], P[(i+2)%k])`! -/
@[expose] def checkWeak2PolyConvexIval {P : ℕ} (nV : ℕ)
    (cap2Polys : List (List ℕ)) (pts0I : Fin nV → Pt3I P) (q0I : Pt3I P) : Bool :=
  cap2Polys.all fun poly =>
    if h3 : 3 ≤ poly.length then
      let v0 := poly[0]'(by omega); let v1 := poly[1]'(by omega); let v2 := poly[2]'(by omega)
      if hb : v0 < nV ∧ v1 < nV ∧ v2 < nV then
        let p0 := pts0I ⟨v0, hb.1⟩
        let nI := cross3I (sub3I (pts0I ⟨v1, hb.2.1⟩) p0) (sub3I (pts0I ⟨v2, hb.2.2⟩) p0)
        let q0Ok := decide ((dot3I nI (sub3I q0I p0)).hi < 0)
        let vertsOk := (List.finRange nV).all fun j =>
          if poly.contains j.val then true
          else decide ((dot3I nI (sub3I (pts0I j) p0)).hi < 0)
        let fanOk := (List.range poly.length).all fun a =>
          (List.range poly.length).all fun b =>
            if h : 1 ≤ a ∧ a < b ∧ b < poly.length then
              let va := poly[a]'(by omega); let vb := poly[b]'h.2.2
              if hab : va < nV ∧ vb < nV then
                decide (0 < (dot3I nI (cross3I (sub3I (pts0I ⟨va, hab.1⟩) p0)
                                               (sub3I (pts0I ⟨vb, hab.2⟩) p0))).lo)
              else false
            else true
        let cornerOk := (List.range poly.length).all fun i =>
          let u := poly.getD i 0
          let v := poly.getD ((i + 1) % poly.length) 0
          let w := poly.getD ((i + 2) % poly.length) 0
          if huvw : u < nV ∧ v < nV ∧ w < nV then
            let pu := pts0I ⟨u, huvw.1⟩
            decide (0 < (dot3I nI (cross3I (sub3I (pts0I ⟨v, huvw.2.1⟩) pu)
                                           (sub3I (pts0I ⟨w, huvw.2.2⟩) pu))).lo)
          else false
        q0Ok && vertsOk && fanOk && cornerOk
      else false
    else false

/-- Pure-kernel exact-ℚ geometry check for Strong Cap 0 polygons:
for each polygon `P = cap0Polys[p]` with gradient `polyGrad0 p`:
- exact coplanarity for all `v ∈ P`,
- strict concavity `<` for all `q ∈ Fin C0.n` with `q ∉ P`,
- strictly positive 2D `det2Raw` on all fan triples `(P[0], P[a], P[b])` (`1 ≤ a < b < k`),
- strictly positive 2D `det2Raw` on all cyclic corners `(P[i], P[(i+1)%k], P[(i+2)%k])`! -/
@[expose] def checkCap0PolyConcaveRaw (C0 : CapComplex)
    (PR0 : Fin C0.n → RawRat × RawRat) (ZR0 : Fin C0.n → RawRat)
    (cap0Polys : List (List (Fin C0.n)))
    (polyGrad0 : Fin cap0Polys.length → RawRat × RawRat) : Bool :=
  (List.finRange cap0Polys.length).all fun p =>
    let P := cap0Polys[p]
    let g := polyGrad0 p
    if h3 : 3 ≤ P.length then
      let v0 := P[0]'(by omega)
      decide (0 < g.1.2 ∧ 0 < g.2.2) &&
      (List.finRange C0.n).all (fun q =>
        let lhs := RawRat.sub (ZR0 q) (ZR0 v0)
        let rhs := RawRat.add
          (RawRat.mul g.1 (RawRat.sub (PR0 q).1 (PR0 v0).1))
          (RawRat.mul g.2 (RawRat.sub (PR0 q).2 (PR0 v0).2))
        if P.contains q then RawRat.eqB lhs rhs else RawRat.ltB lhs rhs) &&
      (List.range P.length).all (fun a =>
        (List.range P.length).all fun b =>
          if h : 1 ≤ a ∧ a < b ∧ b < P.length then
            (det2Raw (PR0 v0) (PR0 (P[a]'(by omega))) (PR0 (P[b]'h.2.2))).pos
          else true) &&
      (List.range P.length).all fun i =>
        let u := P[i % P.length]'(Nat.mod_lt _ (by omega))
        let v := P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega))
        let w := P[(i + 2) % P.length]'(Nat.mod_lt _ (by omega))
        (det2Raw (PR0 u) (PR0 v) (PR0 w)).pos
    else false

/-- Check that at most one pair `(P1, P2) ∈ L1 × L2` shares at least 2 vertex indices. -/
@[expose] def checkAtMostOneSharedPolyEdgePair (L1 L2 : List (List ℕ)) : Bool :=
  let pairs := L1.flatMap fun p1 => (L2.filter fun p2 => sharesPolyEdgeIdx p1 p2).map fun p2 => (p1, p2)
  decide (pairs.length ≤ 1)

/-- Pure-kernel check of the 4-cap polygonal partition & all combinatorial polytope conditions:
- `polys = cap0G ++ cap1G ++ cap2Polys ++ cap3G`,
- all polygons valid (`3 ≤ length`, `Nodup`, vertices `< nV`),
- pairwise distinct vertex sets (each `i ≠ j` has a vertex in `polys[i] \ polys[j]`),
- vertex separation (`∀ u ≠ v < nV, ∃ P ∈ polys, v ∈ P ∧ u ∉ P`),
- opposite polygon across every polygon edge (`hopp`),
- at most 1 shared-edge polygon pair between distinct caps `i < j`,
- unique seam `(g2Poly, w2Poly)` across `(0, 2)` and `(g3Poly, w3Poly)` across `(1, 3)`,
- `cw2Polys` mapped via `vmapW2` has the same polygon sets as `g2Poly :: cap2Polys`! -/
@[expose] def checkPolyTwoStrongTwoWeakPartition {nV : ℕ}
    (C0 CW2 : CapComplex) (vmap0 : Fin C0.n → Fin nV) (vmapW2 : Fin CW2.n → Fin nV)
    (rhoPerm : Fin nV → Fin nV)
    (polys : List (List ℕ))
    (cap0Polys : List (List (Fin C0.n)))
    (cap2Polys : List (List ℕ))
    (cw2Polys : List (List (Fin CW2.n)))
    (g2Poly w2Poly : List ℕ) : Bool :=
  let cap0G := cap0Polys.map (mapCapPolyFin vmap0)
  let cap1G := cap0G.map (mapPolyFin rhoPerm)
  let cap3G := cap2Polys.map (mapPolyFin rhoPerm)
  let g3Poly := mapPolyFin rhoPerm g2Poly
  let w3Poly := mapPolyFin rhoPerm w2Poly
  let caps : Fin 4 → List (List ℕ) := ![cap0G, cap1G, cap2Polys, cap3G]
  let m := polys.length
  let validOk := polys.all fun P =>
    decide (3 ≤ P.length) && listNodup P && P.all (fun v => decide (v < nV))
  let distOk := (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if i == j then true else polys[i].any fun v => !polys[j].contains v
  let sepOk := (List.range nV).all fun u =>
    (List.range nV).all fun v =>
      if u == v then true else polys.any fun P => P.contains v && !P.contains u
  let oppOk := polys.all fun P =>
    (List.range P.length).all fun i =>
      let u := P.getD i 0
      let v := P.getD ((i + 1) % P.length) 0
      let w := P.getD ((i + 2) % P.length) 0
      polys.any fun Q => Q.contains u && Q.contains v && !Q.contains w
  let seamOk := (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      if i.val < j.val then checkAtMostOneSharedPolyEdgePair (caps i) (caps j) else true
  let s02Ok := cap0G.all fun p0 => cap2Polys.all fun p2 =>
    if sharesPolyEdgeIdx p0 p2 then samePolyNat p0 g2Poly && samePolyNat p2 w2Poly else true
  let s13Ok := cap1G.all fun p1 => cap3G.all fun p3 =>
    if sharesPolyEdgeIdx p1 p3 then samePolyNat p1 g3Poly && samePolyNat p3 w3Poly else true
  let cw2G := cw2Polys.map (mapCapPolyFin vmapW2)
  let targetW2 := g2Poly :: cap2Polys
  let cw2Ok := cw2G.all (fun p => targetW2.any (samePolyNat p)) &&
               targetW2.all (fun p => cw2G.any (samePolyNat p))
  (polys == cap0G ++ cap1G ++ cap2Polys ++ cap3G) &&
  !cap0G.isEmpty && !cap2Polys.isEmpty &&
  validOk && distOk && sepOk && oppOk && seamOk &&
  cap2Polys.contains w2Poly && cap0G.contains g2Poly &&
  s02Ok && s13Ok && cw2Ok

/-! ## Section 2: Helper Lemmas for Master Assembly -/

/-- Exact rational `IntMesh` construction with an arbitrary rational interior point `q0`. -/
private lemma exists_intMesh_of_rat_pts_poly {n : ℕ} (pts : Fin n → E3) (q0 : E3)
    (hrat : ∀ i : Fin n, ∀ c : Fin 3, ∃ q : ℚ, pts i c = (q : ℝ))
    (hrat_q0 : ∀ c : Fin 3, ∃ q : ℚ, q0 c = (q : ℝ))
    (tris : List (ℕ × ℕ × ℕ)) :
    ∃ M : IntMesh, M.verts.length = n ∧ M.toE3 M.q0 = q0 ∧ M.tris = tris ∧
      ∀ i : Fin n, M.pt i.val = pts i := by
  classical
  let qpt : Fin n → ℚ × ℚ × ℚ := fun i =>
    ((hrat i 0).choose, (hrat i 1).choose, (hrat i 2).choose)
  let qq0 : ℚ × ℚ × ℚ := ((hrat_q0 0).choose, (hrat_q0 1).choose, (hrat_q0 2).choose)
  have hqpt : ∀ i : Fin n,
      pts i 0 = ((qpt i).1 : ℝ) ∧ pts i 1 = ((qpt i).2.1 : ℝ) ∧ pts i 2 = ((qpt i).2.2 : ℝ) :=
    fun i => ⟨(hrat i 0).choose_spec, (hrat i 1).choose_spec, (hrat i 2).choose_spec⟩
  have hqq0 : q0 0 = (qq0.1 : ℝ) ∧ q0 1 = (qq0.2.1 : ℝ) ∧ q0 2 = (qq0.2.2 : ℝ) :=
    ⟨(hrat_q0 0).choose_spec, (hrat_q0 1).choose_spec, (hrat_q0 2).choose_spec⟩
  let Dq0 : ℕ := qq0.1.den * qq0.2.1.den * qq0.2.2.den
  let D : ℕ := Dq0 * ∏ i : Fin n, ((qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den)
  have hDq0_pos : 0 < Dq0 := Nat.mul_pos (Nat.mul_pos qq0.1.pos qq0.2.1.pos) qq0.2.2.pos
  have hD_pos : 0 < D := Nat.mul_pos hDq0_pos (Finset.prod_pos fun i _ =>
    Nat.mul_pos (Nat.mul_pos (qpt i).1.pos (qpt i).2.1.pos) (qpt i).2.2.pos)
  have hdvd_q0 : qq0.1.den ∣ D ∧ qq0.2.1.den ∣ D ∧ qq0.2.2.den ∣ D := by
    have h1 : Dq0 ∣ D := dvd_mul_right Dq0 _
    exact ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) h1,
           dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) h1,
           dvd_trans (dvd_mul_left _ _) h1⟩
  have hdvd : ∀ i : Fin n, (qpt i).1.den ∣ D ∧ (qpt i).2.1.den ∣ D ∧ (qpt i).2.2.den ∣ D := by
    intro i
    have hprod : (qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (qpt k).1.den * (qpt k).2.1.den * (qpt k).2.2.den)
        (Finset.mem_univ i)) (dvd_mul_left _ Dq0)
    exact ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_mul_left _ _) hprod⟩
  let toZ (q : ℚ) : ℤ := q.num * Int.ofNat (D / q.den)
  have htoZ : ∀ (q : ℚ), q.den ∣ D → ((D : ℝ)⁻¹ * (toZ q : ℝ)) = (q : ℝ) := by
    intro q hdiv
    have hDR : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
    have hqR : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.pos).ne'
    have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    rw [Rat.cast_def]; dsimp only [toZ]; push_cast
    rw [inv_mul_eq_div, div_eq_div_iff hDR hqR]
    calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ)
        = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
      _ = (q.num : ℝ) * (D : ℝ) := by rw [hmulR]
  let verts : List Vec3Z := (List.finRange n).map fun i =>
    (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2)
  let q0Z : Vec3Z := (toZ qq0.1, toZ qq0.2.1, toZ qq0.2.2)
  refine ⟨⟨D, hD_pos, verts, q0Z, tris⟩, by simp [verts], ?_, rfl, fun i => ?_⟩
  · rw [E3_ext_iff]; unfold IntMesh.toE3
    simp only [q0Z, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    exact ⟨(htoZ _ hdvd_q0.1).trans hqq0.1.symm,
           (htoZ _ hdvd_q0.2.1).trans hqq0.2.1.symm,
           (htoZ _ hdvd_q0.2.2).trans hqq0.2.2.symm⟩
  · have hptZ : verts.getD i.val (0, 0, 0) = (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2) := by
      rw [list_getD_eq_getElem _ _ (by simp [verts])]; simp [verts]
    rw [E3_ext_iff]; unfold IntMesh.pt IntMesh.toE3 IntMesh.ptZ
    simp only [hptZ, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    exact ⟨(htoZ _ (hdvd i).1).trans (hqpt i).1.symm,
           (htoZ _ (hdvd i).2.1).trans (hqpt i).2.1.symm,
           (htoZ _ (hdvd i).2.2).trans (hqpt i).2.2.symm⟩

private lemma continuous_crossR_poly {f1 f2 : ℝ → E3} (hf1 : Continuous f1) (hf2 : Continuous f2) :
    Continuous (fun s => crossR (f1 s) (f2 s)) := by
  have hc : ∀ idx : Fin 3, Continuous (fun s => (crossR (f1 s) (f2 s)) idx) := by
    intro idx
    have h1 : ∀ j : Fin 3, Continuous (fun s => f1 s j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf1
    have h2 : ∀ j : Fin 3, Continuous (fun s => f2 s j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf2
    fin_cases idx
    · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
    · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
    · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi hc)

/-- Exact algebraic identity for Cap 0 lifted vertically by `s`:
if `(a, b, c)` lie on the plane `z - z_a = gx * (x - x_a) + gy * (y - y_a)`, then
`crossR (p_b - p_a) (p_c - p_a) = det2_xy(a, b, c) • mkE3 (-s * gx) (-s * gy) 1`! -/
private lemma cap0_crossR_eq_smul {xa ya za xb yb zb xc yc zc gx gy s : ℝ}
    (hgb : zb - za = gx * (xb - xa) + gy * (yb - ya))
    (hgc : zc - za = gx * (xc - xa) + gy * (yc - ya)) :
    crossR (mkE3 xb yb (s * zb) - mkE3 xa ya (s * za))
           (mkE3 xc yc (s * zc) - mkE3 xa ya (s * za)) =
      ((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)) • mkE3 (-s * gx) (-s * gy) 1 := by
  have hzb : s * zb - s * za = s * (gx * (xb - xa) + gy * (yb - ya)) := by linarith [congrArg (s * ·) hgb]
  have hzc : s * zc - s * za = s * (gx * (xc - xa) + gy * (yc - ya)) := by linarith [congrArg (s * ·) hgc]
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [crossR_zero, crossR_one, crossR_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      mkE3_zero, mkE3_one, mkE3_two]; (try rw [hzb, hzc]); ring)

private lemma cap0_intra_det_eq_poly {xa ya za xb yb zb xc yc zc xq yq zq gx gy s : ℝ}
    (hgb : zb - za = gx * (xb - xa) + gy * (yb - ya))
    (hgc : zc - za = gx * (xc - xa) + gy * (yc - ya)) :
    inner ℝ (crossR (mkE3 xb yb (s * zb) - mkE3 xa ya (s * za))
                     (mkE3 xc yc (s * zc) - mkE3 xa ya (s * za)))
            (mkE3 xq yq (s * zq) - mkE3 xa ya (s * za)) =
      s * ((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)) *
        ((zq - za) - (gx * (xq - xa) + gy * (yq - ya))) := by
  rw [cap0_crossR_eq_smul hgb hgc, real_inner_smul_left, inner_E3]
  simp only [PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two]; ring

private lemma sharesPolyEdgeIdx_of_hinged {M : IntMesh} (hnd : M.verts.Nodup)
    {φ : Finset E3 → E3 → E2} {P1 P2 : List ℕ}
    (hP1_bd : ∀ v ∈ P1, v < M.verts.length)
    (hP2_bd : ∀ v ∈ P2, v < M.verts.length)
    (hhing : Hinged φ (M.polyFinset P1) (M.polyFinset P2)) :
    sharesPolyEdgeIdx P1 P2 = true := by
  rcases hhing with ⟨p, q, hpq, hp1, hq1, hp2, hq2, _, _⟩
  have hex : ∀ x : E3, x ∈ M.polyFinset P1 → x ∈ M.polyFinset P2 →
      ∃ idx : ℕ, M.pt idx = x ∧ idx ∈ P1 ∧ idx ∈ P2 := by
    intro x hx1 hx2
    unfold IntMesh.polyFinset at hx1
    rw [List.mem_toFinset, List.mem_map] at hx1
    obtain ⟨v, hv1, rfl⟩ := hx1
    have hv2 : v ∈ P2 := (M.mem_polyFinset_iff hnd hP2_bd (hP1_bd v hv1)).mp hx2
    exact ⟨v, rfl, hv1, hv2⟩
  obtain ⟨ip, hptp, hip1, hip2⟩ := hex p hp1 hp2
  obtain ⟨iq, hptq, hiq1, hiq2⟩ := hex q hq1 hq2
  have hne : ip ≠ iq := fun h => hpq (by rw [← hptp, ← hptq, h])
  unfold sharesPolyEdgeIdx
  rw [decide_eq_true_eq]
  set common := P1.filter fun v => P2.contains v
  have hp_c : ip ∈ common := List.mem_filter.mpr ⟨hip1, List.contains_iff_mem.mpr hip2⟩
  have hq_c : iq ∈ common := List.mem_filter.mpr ⟨hiq1, List.contains_iff_mem.mpr hiq2⟩
  have hsub : ({ip, iq} : Finset ℕ) ⊆ common.toFinset := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
  have hcard : 2 ≤ common.toFinset.card := by
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  exact le_trans hcard (List.toFinset_card_le common)

private lemma polyFinset_eq_of_samePolyNat (M : IntMesh) {P Q : List ℕ}
    (h : samePolyNat P Q = true) : M.polyFinset P = M.polyFinset Q := by
  unfold samePolyNat at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  unfold IntMesh.polyFinset
  ext x
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, List.contains_iff_mem.mp (h.1 v hv), rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, List.contains_iff_mem.mp (h.2 v hv), rfl⟩

/-- Prove `M.checkNormalsSpan3 = true` from three triangles in `M.tris` with linearly independent
normals and `∀ t ∈ M.tris, M.realNormal t ≠ 0`! -/
private lemma checkNormalsSpan3_of_three_poly (M : IntMesh)
    (hnz : ∀ t ∈ M.tris, M.realNormal t ≠ 0)
    (tSpan0 tSpan1 tSpan2 : ℕ × ℕ × ℕ)
    (htSpan0 : tSpan0 ∈ M.tris) (htSpan1 : tSpan1 ∈ M.tris) (htSpan2 : tSpan2 ∈ M.tris)
    (hdet3 : inner ℝ (crossR (M.realNormal tSpan0) (M.realNormal tSpan1)) (M.realNormal tSpan2) ≠ 0) :
    M.checkNormalsSpan3 = true := by
  cases htc : M.tris with
  | nil => rw [htc] at htSpan0; cases htSpan0
  | cons f0 rest =>
    have hsc_ne : ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) ≠ 0 :=
      mul_ne_zero (inv_ne_zero M.scale_pos_real.ne') (inv_ne_zero M.scale_pos_real.ne')
    have hcrossZ_ne_iff : ∀ a b : ℕ × ℕ × ℕ,
        (crossZ (M.faceNormal a) (M.faceNormal b) != (0, 0, 0)) = true ↔
          crossR (M.realNormal a) (M.realNormal b) ≠ 0 := by
      intro a b
      rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
        crossR_smul_left, crossR_smul_right, smul_smul, crossR_toE3Raw]
      have hsc2 := mul_ne_zero hsc_ne hsc_ne
      constructor
      · intro hne h0
        have hz : toE3Raw (crossZ (M.faceNormal a) (M.faceNormal b)) = toE3Raw (0, 0, 0) := by
          rw [(smul_eq_zero.mp h0).resolve_left hsc2, E3_ext_iff]; simp
        exact hne (toE3Raw_injective hz)
      · intro hne h0; apply hne; rw [h0]
        have : toE3Raw (0, 0, 0) = 0 := by rw [E3_ext_iff]; simp
        rw [this, smul_zero]
    have hdotZ_ne_iff : ∀ a b c : ℕ × ℕ × ℕ,
        (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) != 0) = true ↔
          inner ℝ (crossR (M.realNormal a) (M.realNormal b)) (M.realNormal c) ≠ 0 := by
      intro a b c
      rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
        M.realNormal_eq_smul_faceNormal c, crossR_smul_left, crossR_smul_right, smul_smul,
        crossR_toE3Raw, real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
      have hsc3 := mul_ne_zero hsc_ne hsc_ne
      constructor
      · intro hne h0
        have h1 : (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) : ℝ) = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hsc3
          · exact (mul_eq_zero.mp h).resolve_left hsc_ne
        exact hne (Int.cast_eq_zero.mp h1)
      · intro hne h0; apply hne; rw [h0]; simp
    have hf0_ne : M.realNormal f0 ≠ 0 := hnz f0 (by rw [htc]; simp)
    have hex_g1 : ∃ g1 ∈ rest, crossR (M.realNormal f0) (M.realNormal g1) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hcol : ∀ t ∈ M.tris, crossR (M.realNormal f0) (M.realNormal t) = 0 := by
        intro t ht; rw [htc] at ht
        rcases List.mem_cons.mp ht with rfl | hrest
        · rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two] <;> ring
        · exact hnone t hrest
      have hc0 := eq_smul_of_crossR_eq_zero hf0_ne (hcol tSpan0 htSpan0)
      have hc1 := eq_smul_of_crossR_eq_zero hf0_ne (hcol tSpan1 htSpan1)
      apply hdet3
      rw [hc0, hc1, crossR_smul_left, crossR_smul_right, smul_smul]
      have hself : crossR (M.realNormal f0) (M.realNormal f0) = 0 := by
        rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two] <;> ring
      rw [hself, smul_zero, inner_zero_left]
    unfold IntMesh.checkNormalsSpan3
    rw [htc]; simp only [BitTree.getD_ofList]
    change (match rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
      | none => false
      | some f1 => rest.any (fun f2 => dotZ (crossZ (M.faceNormal f0) (M.faceNormal f1)) (M.faceNormal f2) != 0)) = true
    cases hfind : rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
    | none =>
      exfalso; obtain ⟨g1, hg1, hcr⟩ := hex_g1
      exact List.find?_eq_none.mp hfind g1 hg1 ((hcrossZ_ne_iff f0 g1).mpr hcr)
    | some f1 =>
      have hf1_cr : crossR (M.realNormal f0) (M.realNormal f1) ≠ 0 :=
        (hcrossZ_ne_iff f0 f1).mp (List.find?_some (p := fun x => crossZ (M.faceNormal f0) (M.faceNormal x) != (0, 0, 0)) hfind)
      rw [List.any_eq_true]
      set w := crossR (M.realNormal f0) (M.realNormal f1)
      have hw_f0 : inner ℝ w (M.realNormal f0) = 0 := inner_crossR_left _ _
      have hnot_all_zero : ∃ t ∈ ([tSpan0, tSpan1, tSpan2] : List (ℕ × ℕ × ℕ)),
          inner ℝ w (M.realNormal t) ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : inner ℝ (M.realNormal tSpan0) w = 0 := by rw [real_inner_comm]; exact hall tSpan0 (by simp)
        have h1 : inner ℝ (M.realNormal tSpan1) w = 0 := by rw [real_inner_comm]; exact hall tSpan1 (by simp)
        have h2 : inner ℝ (M.realNormal tSpan2) w = 0 := by rw [real_inner_comm]; exact hall tSpan2 (by simp)
        have hcr := cramer_crossR (M.realNormal tSpan0) (M.realNormal tSpan1) (M.realNormal tSpan2) w
        rw [h0, h1, h2] at hcr; simp only [zero_smul, add_zero] at hcr
        have hdet_eq : inner ℝ (M.realNormal tSpan0) (crossR (M.realNormal tSpan1) (M.realNormal tSpan2)) =
            inner ℝ (crossR (M.realNormal tSpan0) (M.realNormal tSpan1)) (M.realNormal tSpan2) := by
          rw [inner_E3, inner_E3]; simp [crossR]; ring
        rw [hdet_eq] at hcr
        exact hf1_cr ((smul_eq_zero.mp hcr).resolve_left hdet3)
      obtain ⟨t, ht_in, hwt_ne⟩ := hnot_all_zero
      have ht_tris : t ∈ M.tris := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in
        rcases ht_in with rfl | rfl | rfl <;> assumption
      rw [htc] at ht_tris
      rcases List.mem_cons.mp ht_tris with rfl | ht_rest
      · exact absurd hw_f0 hwt_ne
      · exact ⟨t, ht_rest, (hdotZ_ne_iff f0 f1 t).mpr hwt_ne⟩

/-! ## Section 3: Master Polygonal 2-Strong + 2-Weak Counterexample Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Master Polygonal 2-Strong + 2-Weak Half-Turn Tetrahedron Counterexample Theorem:**
Produces an EXPLICIT rational strictly convex polygonal polyhedron `S : Finset E3` with
`S.card = nV`, `IsRationalPolytope S`, `IsConvexPolytope S`, `(facets S).card = polys.length`,
and `HasNoNet (facets S)`! -/
theorem polygonal_twoStrongTwoWeak_counterexample {P nV : ℕ} (hnV : 0 < nV)
    (C0 CW2 : CapComplex)
    (PR0 : Fin C0.n → RawRat × RawRat) (ZR0 : Fin C0.n → RawRat)
    (hden0 : checkRawDenPos PR0 ZR0 = true)
    (vmap0 : Fin C0.n → Fin nV) (vmapW2 : Fin CW2.n → Fin nV)
    (cap0Z : Fin nV → RawRat)
    (mR uR q0R : RawRat3) (invU2 : RawRat)
    (pts0R : Fin nV → RawRat3) (pts0I : Fin nV → Pt3I P) (q0I : Pt3I P)
    (rhoPerm : Fin nV → Fin nV)
    (polys : List (List ℕ))
    (cap0Polys : List (List (Fin C0.n)))
    (polyGrad0 : Fin cap0Polys.length → RawRat × RawRat)
    (cap2Polys : List (List ℕ))
    (cw2Polys : List (List (Fin CW2.n)))
    (g2Poly w2Poly : List ℕ)
    (polyDualTree : List (ℕ × ℕ))
    (tSpan0 tSpan1 tSpan2 : ℕ × ℕ × ℕ)
    (htSpan0 : tSpan0 ∈ polys.flatMap polyFanTris)
    (htSpan1 : tSpan1 ∈ polys.flatMap polyFanTris)
    (htSpan2 : tSpan2 ∈ polys.flatMap polyFanTris)
    (hClosed : let tris := polys.flatMap polyFanTris
      let sf := msort lePairNat (fwdEdges tris)
      let sr := msort lePairNat (revEdges tris)
      isStrictlySorted ltPairNat sf && (sf == sr) = true)
    (hPolyDualTree : checkPolyDualTree polys polyDualTree = true)
    (hPart4 : checkPolyTwoStrongTwoWeakPartition C0 CW2 vmap0 vmapW2 rhoPerm
      polys cap0Polys cap2Polys cw2Polys g2Poly w2Poly = true)
    (hHalfTurn : checkHalfTurnAndCap0Data C0 PR0 ZR0 vmap0 cap0Z mR uR q0R invU2 pts0R pts0I q0I rhoPerm = true)
    (hWeak2Const : checkWeak2Const cap2Polys cap0Z rhoPerm = true)
    (hCap0PolyConcave : checkCap0PolyConcaveRaw C0 PR0 ZR0 cap0Polys polyGrad0 = true)
    (hWeak2Copl : checkWeak2PolyCoplRaw cap2Polys pts0R = true)
    (hWeak2Conv : checkWeak2PolyConvexIval nV cap2Polys pts0I q0I = true)
    (hPts0Dist : checkPts0DistinctIval nV pts0I = true)
    (hSpan3 : checkThreeNormalsSpanIval nV pts0I tSpan0 tSpan1 tSpan2 = true)
    (hCap0NoNet : ∃ s_s > 0, ∀ s : ℝ, 0 < s → s ≤ s_s →
      ∀ φ, ¬ IsNet (capPolyFinsets (fun v =>
        CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR) cap0Polys) φ)
    (hWeak2NoNet : ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ, ¬ IsNet (capPolyFinsets (fun v =>
        let j := vmapW2 v
        (pts0R j).toE3 + (s * (cap0Z j).toR) • mkE3 0 0 1 +
          (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 (mkE3 0 0 1)) cw2Polys) φ) :
    ∃ S : Finset E3, S.card = nV ∧ IsRationalPolytope S ∧
      IsConvexPolytope S ∧ (facets S).card = polys.length ∧ HasNoNet (facets S) := by
  classical
  -- Step 1: Unpack `hHalfTurn`, build `iso : E3 ≃ᵢ E3` and parametric family `pts s j`.
  unfold checkHalfTurnAndCap0Data at hHalfTurn
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hHalfTurn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmDen, huDen⟩, hq0Den⟩, hinv⟩, hq0Fix⟩, hq0Mem⟩, hq0ZNeg⟩, hAllVerts⟩, hCap0Match⟩, hNonCap0Z⟩ := hHalfTurn
  have hu_ne : uR.toE3 ≠ 0 := by
    have hinvR := RawRat.eqB_sound hinv
    rw [RawRat.toR_mul, RawRat3.dot_toR huDen huDen, real_inner_self_eq_norm_sq] at hinvR
    intro h0; rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hinvR
    simp [RawRat.toR] at hinvR
  let iso : E3 ≃ᵢ E3 := halfTurnIso mR.toE3 uR.toE3 hu_ne
  let e3 : E3 := mkE3 0 0 1
  let pts : ℝ → Fin nV → E3 := fun s j =>
    (pts0R j).toE3 + (s * (cap0Z j).toR) • e3 +
      (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 e3
  have hcont_pt : ∀ j : Fin nV, Continuous (fun s : ℝ => pts s j) := fun j => by dsimp only [pts]; fun_prop
  have hpts_zero : ∀ j : Fin nV, pts 0 j = (pts0R j).toE3 := fun j => by simp [pts]
  have hpts_mem0 : ∀ j : Fin nV, Mem3 P (pts 0 j) (pts0I j) := fun j => by
    rw [hpts_zero j]; exact mem3_of_checkRawRat3MemIval (hAllVerts j (List.mem_finRange j)).1.1.2
  have hq0_mem : Mem3 P q0R.toE3 q0I := mem3_of_checkRawRat3MemIval hq0Mem
  have hq0_fix : iso q0R.toE3 = q0R.toE3 := by
    change halfTurnE3 mR.toE3 uR.toE3 q0R.toE3 = q0R.toE3
    rw [← halfTurnRaw_toE3 hmDen huDen hq0Den hinv]; exact RawRat3.eqB_sound hq0Fix
  have hrho_inv : ∀ j : Fin nV, rhoPerm (rhoPerm j) = j := fun j =>
    (hAllVerts j (List.mem_finRange j)).1.2
  have hiso_pts0 : ∀ j : Fin nV, iso (pts 0 j) = pts 0 (rhoPerm j) := fun j => by
    rw [hpts_zero j, hpts_zero (rhoPerm j)]
    change halfTurnE3 mR.toE3 uR.toE3 (pts0R j).toE3 = (pts0R (rhoPerm j)).toE3
    rw [← halfTurnRaw_toE3 hmDen huDen (hAllVerts j (List.mem_finRange j)).1.1.1.1 hinv]
    exact RawRat3.eqB_sound (hAllVerts j (List.mem_finRange j)).2
  have hiso_pts : ∀ (s : ℝ) (j : Fin nV), iso (pts s j) = pts s (rhoPerm j) := by
    intro s j
    change halfTurnE3 mR.toE3 uR.toE3 (pts s j) = pts s (rhoPerm j)
    have hsub : pts s j - mR.toE3 = ((pts0R j).toE3 - mR.toE3) +
        ((s * (cap0Z j).toR) • e3 + (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 e3) := by
      dsimp only [pts]; abel
    have hlin : halfTurnLin uR.toE3 (pts s j - mR.toE3) =
        halfTurnLin uR.toE3 ((pts0R j).toE3 - mR.toE3) +
        (s * (cap0Z j).toR) • halfTurnLin uR.toE3 e3 +
        (s * (cap0Z (rhoPerm j)).toR) • e3 := by
      rw [hsub, halfTurnLin_add, halfTurnLin_add, halfTurnLin_smul, halfTurnLin_smul,
        halfTurnLin_involutive hu_ne, add_assoc]
    have h0 := hiso_pts0 j
    rw [hpts_zero j, hpts_zero (rhoPerm j)] at h0
    change mR.toE3 + halfTurnLin uR.toE3 ((pts0R j).toE3 - mR.toE3) = (pts0R (rhoPerm j)).toE3 at h0
    unfold halfTurnE3; rw [hlin, ← add_assoc, ← add_assoc, h0]
    dsimp only [pts]; rw [hrho_inv j]; abel
  have hpts_cap0 : ∀ (s : ℝ) (v : Fin C0.n),
      pts s (vmap0 v) = mkE3 (PR0 v).1.toR (PR0 v).2.toR (s * (ZR0 v).toR) := by
    intro s v
    have hv := hCap0Match v (List.mem_finRange v)
    have hx := RawRat.eqB_sound hv.1.1.1.1
    have hy := RawRat.eqB_sound hv.1.1.1.2
    have hz0 := RawRat.eqB_sound hv.1.1.2
    have hcz := RawRat.eqB_sound hv.1.2
    have hczr := RawRat.eqB_sound hv.2
    have h01 : RawRat.toR (0, 1) = (0 : ℝ) := by simp [RawRat.toR]
    rw [h01] at hz0 hczr
    rw [E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pts, e3, hcz, hczr, mul_zero, zero_smul, add_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RawRat3.toE3_zero, mkE3_zero, hx]
    · simp only [pts, e3, hcz, hczr, mul_zero, zero_smul, add_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RawRat3.toE3_one, mkE3_one, hy]
    · simp only [pts, e3, hcz, hczr, mul_zero, zero_smul, add_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RawRat3.toE3_two, mkE3_two, hz0]; ring
  have hpts_cap0_embed : ∀ (s : ℝ) (v : Fin C0.n),
      pts s (vmap0 v) = CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR := by
    intro s v; rw [hpts_cap0 s v, E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [CapFrame.vertical, CapFrame.embed, anisoRawToE2, e₃,
        mkE2_apply_zero, mkE2_apply_one, mkE3_zero, mkE3_one, mkE3_two]
  have hpts_cap2_const : ∀ P ∈ cap2Polys, ∀ v ∈ P, ∀ hv : v < nV, ∀ s : ℝ,
      pts s ⟨v, hv⟩ = (pts0R ⟨v, hv⟩).toE3 := by
    intro P hP v hv hlt s
    unfold checkWeak2Const at hWeak2Const
    have h := List.all_eq_true.mp (List.all_eq_true.mp hWeak2Const P hP) v hv
    rw [dite_eq_left_of_eq_true (eq_true hlt), Bool.and_eq_true] at h
    have h1 := RawRat.eqB_sound h.1
    have h2 := RawRat.eqB_sound h.2
    have h01 : RawRat.toR (0, 1) = (0 : ℝ) := by simp [RawRat.toR]
    rw [h01] at h1 h2
    simp [pts, h1, h2]
  -- Step 2: Unpack `hPart4`.
  let cap0G := cap0Polys.map (mapCapPolyFin vmap0)
  let cap1G := cap0G.map (mapPolyFin rhoPerm)
  let cap3G := cap2Polys.map (mapPolyFin rhoPerm)
  let g3Poly := mapPolyFin rhoPerm g2Poly
  let w3Poly := mapPolyFin rhoPerm w2Poly
  let caps : Fin 4 → List (List ℕ) := ![cap0G, cap1G, cap2Polys, cap3G]
  unfold checkPolyTwoStrongTwoWeakPartition at hPart4
  dsimp only at hPart4
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hPart4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpolys_eq, hcap0_ne⟩, hcap2_ne⟩, hvalidOk⟩, hdistOk⟩, hsepOk⟩, hoppOk⟩,
    hseamOk⟩, hw2_in⟩, hg2_in⟩, hs02Ok⟩, hs13Ok⟩, hcw2Ok⟩ := hPart4
  have hpoly_valid_nV : ∀ P ∈ polys, 3 ≤ P.length ∧ P.Nodup ∧ ∀ v ∈ P, v < nV := by
    intro P hP
    have h := List.all_eq_true.mp hvalidOk P hP
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1, nodup_of_listNodup h.1.2, h.2⟩
  -- Step 3: Continuity & exact-ℚ thresholds!
  have hcond_dist : ∀ u v : Fin nV, u ≠ v → ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 → pts s u ≠ pts s v := by
    intro u v hne
    unfold checkPts0DistinctIval at hPts0Dist
    simp only [List.all_eq_true] at hPts0Dist
    have h0 : pts 0 u ≠ pts 0 v := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · have h := hPts0Dist u (List.mem_finRange u) v (List.mem_finRange v)
        simp only [hlt, ↓reduceIte] at h
        exact ne_of_disjoint3I (hpts_mem0 u) (hpts_mem0 v) h
      · have h := hPts0Dist v (List.mem_finRange v) u (List.mem_finRange u)
        simp only [hlt, ↓reduceIte] at h
        exact (ne_of_disjoint3I (hpts_mem0 v) (hpts_mem0 u) h).symm
    have hpos : 0 < dist (pts 0 u) (pts 0 v) := dist_pos.mpr h0
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const ((hcont_pt u).dist (hcont_pt v))) 0 hpos
    refine ⟨ε / 2, by positivity, fun s hs0 hs heq => ?_⟩
    have hlt := hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)
    change 0 < dist (pts s u) (pts s v) at hlt
    rw [heq, dist_self] at hlt; exact lt_irrefl 0 hlt
  -- (B) Cap 0 polygons: exact coplanarity, strict intra-cap concavity, fan & corner positivity for ALL `s > 0`!
  have hden0' : ∀ v : Fin C0.n, 0 < (PR0 v).1.2 ∧ 0 < (PR0 v).2.2 ∧ 0 < (ZR0 v).2 := fun v =>
    of_decide_eq_true (List.all_eq_true.mp hden0 v (List.mem_finRange v))
  have hcap0_poly_spec : ∀ p : Fin cap0Polys.length,
      let P := cap0Polys[p]
      ∃ h3 : 3 ≤ P.length,
        let v0 := P[0]'(by omega)
        let gx := (polyGrad0 p).1.toR
        let gy := (polyGrad0 p).2.toR
        (∀ q : Fin C0.n, q ∈ P →
          (ZR0 q).toR - (ZR0 v0).toR = gx * ((PR0 q).1.toR - (PR0 v0).1.toR) + gy * ((PR0 q).2.toR - (PR0 v0).2.toR)) ∧
        (∀ q : Fin C0.n, q ∉ P →
          (ZR0 q).toR - (ZR0 v0).toR < gx * ((PR0 q).1.toR - (PR0 v0).1.toR) + gy * ((PR0 q).2.toR - (PR0 v0).2.toR)) ∧
        (∀ a b : ℕ, 1 ≤ a → (hab : a < b) → (hb : b < P.length) →
          0 < ((PR0 (P[a]'(lt_trans hab hb))).1.toR - (PR0 v0).1.toR) * ((PR0 (P[b]'hb)).2.toR - (PR0 v0).2.toR) -
              ((PR0 (P[a]'(lt_trans hab hb))).2.toR - (PR0 v0).2.toR) * ((PR0 (P[b]'hb)).1.toR - (PR0 v0).1.toR)) ∧
        (∀ i : ℕ, i < P.length →
          let u := P[i % P.length]'(Nat.mod_lt _ (by omega))
          let v := P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega))
          let w := P[(i + 2) % P.length]'(Nat.mod_lt _ (by omega))
          0 < ((PR0 v).1.toR - (PR0 u).1.toR) * ((PR0 w).2.toR - (PR0 u).2.toR) -
              ((PR0 v).2.toR - (PR0 u).2.toR) * ((PR0 w).1.toR - (PR0 u).1.toR)) := by
    intro p
    unfold checkCap0PolyConcaveRaw at hCap0PolyConcave
    have hp := List.all_eq_true.mp hCap0PolyConcave p (List.mem_finRange p)
    dsimp only at hp
    split_ifs at hp with h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨⟨hg1, hg2⟩, hq_all⟩, hfan_all⟩, hcor_all⟩ := hp
    refine ⟨h3, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have h := hq_all q (List.mem_finRange q)
      rw [List.contains_iff_mem.mpr hq] at h; simp only [↓reduceIte] at h
      have hR := RawRat.eqB_sound h
      rw [RawRat.toR_sub (hden0' _).2.2 (hden0' _).2.2,
          RawRat.toR_add (Nat.mul_pos hg1 (Nat.mul_pos (hden0' _).1 (hden0' _).1))
            (Nat.mul_pos hg2 (Nat.mul_pos (hden0' _).2.1 (hden0' _).2.1)),
          RawRat.toR_mul, RawRat.toR_mul,
          RawRat.toR_sub (hden0' _).1 (hden0' _).1, RawRat.toR_sub (hden0' _).2.1 (hden0' _).2.1] at hR
      exact hR
    · intro q hq
      have h := hq_all q (List.mem_finRange q)
      have hcf : cap0Polys[p].contains q = false := Bool.eq_false_iff.mpr fun ht => hq (List.contains_iff_mem.mp ht)
      rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hR := RawRat.ltB_sound h
      rw [RawRat.toR_sub (hden0' _).2.2 (hden0' _).2.2,
          RawRat.toR_add (Nat.mul_pos hg1 (Nat.mul_pos (hden0' _).1 (hden0' _).1))
            (Nat.mul_pos hg2 (Nat.mul_pos (hden0' _).2.1 (hden0' _).2.1)),
          RawRat.toR_mul, RawRat.toR_mul,
          RawRat.toR_sub (hden0' _).1 (hden0' _).1, RawRat.toR_sub (hden0' _).2.1 (hden0' _).2.1] at hR
      exact hR
    · intro a b ha hab hb
      have h := hfan_all a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hb)
      rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hab, hb⟩)] at h
      have hR := RawRat.pos_sound h
      rwa [det2Raw_toR (hden0' _).1 (hden0' _).2.1 (hden0' _).1 (hden0' _).2.1
        (hden0' _).1 (hden0' _).2.1] at hR
    · intro i hi
      have h := hcor_all i (List.mem_range.mpr hi)
      have hR := RawRat.pos_sound h
      rwa [det2Raw_toR (hden0' _).1 (hden0' _).2.1 (hden0' _).1 (hden0' _).2.1
        (hden0' _).1 (hden0' _).2.1] at hR
  -- (C) Cap 0 cross-cap vertices & `q0` near `s = 0`
  have hcap0_normal0 : ∀ p : Fin cap0Polys.length,
      let h3 := (hcap0_poly_spec p).choose
      let v0 := cap0Polys[p][0]'(by omega)
      let v1 := cap0Polys[p][1]'(by omega)
      let v2 := cap0Polys[p][2]'(by omega)
      crossR (pts 0 (vmap0 v1) - pts 0 (vmap0 v0)) (pts 0 (vmap0 v2) - pts 0 (vmap0 v0)) =
      mkE3 0 0 (((PR0 v1).1.toR - (PR0 v0).1.toR) * ((PR0 v2).2.toR - (PR0 v0).2.toR) -
                ((PR0 v1).2.toR - (PR0 v0).2.toR) * ((PR0 v2).1.toR - (PR0 v0).1.toR)) := by
    intro p; dsimp only; rw [hpts_cap0, hpts_cap0, hpts_cap0, E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two, mkE3_zero, mkE3_one, mkE3_two]
  have hcond_cap0_cross : ∀ (p : Fin cap0Polys.length) (j : Fin nV),
      (¬ ∃ v : Fin C0.n, vmap0 v = j) →
      let h3 := (hcap0_poly_spec p).choose
      ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 →
        inner ℝ (crossR (pts s (vmap0 (cap0Polys[p][1]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega))))
                         (pts s (vmap0 (cap0Polys[p][2]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega)))))
                (pts s j - pts s (vmap0 (cap0Polys[p][0]'(by omega)))) < 0 := by
    intro p j hj_not
    have h3 := (hcap0_poly_spec p).choose
    set v0 := cap0Polys[p][0]'(by omega); set v1 := cap0Polys[p][1]'(by omega); set v2 := cap0Polys[p][2]'(by omega)
    let g : ℝ → ℝ := fun s =>
      inner ℝ (crossR (pts s (vmap0 v1) - pts s (vmap0 v0)) (pts s (vmap0 v2) - pts s (vmap0 v0)))
              (pts s j - pts s (vmap0 v0))
    have hg_cont : Continuous g :=
      (continuous_crossR_poly ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _))).inner
        ((hcont_pt j).sub (hcont_pt _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]; rw [hcap0_normal0 p, hpts_zero j, hpts_cap0 0 _, inner_E3]
      simp only [PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two, RawRat3.toE3_two, zero_mul, zero_add, sub_zero]
      have hj_z : (pts0R j).2.2.toR < 0 := by
        have h := hNonCap0Z j (List.mem_finRange j)
        have hfalse : (List.finRange C0.n).any (fun v => vmap0 v == j) = false := by
          rw [Bool.eq_false_iff]; intro ht
          obtain ⟨v, _, hv⟩ := List.any_eq_true.mp ht
          exact hj_not ⟨v, beq_iff_eq.mp hv⟩
        rw [hfalse] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        simpa [RawRat.toR] using RawRat.ltB_sound h
      exact mul_neg_of_pos_of_neg ((hcap0_poly_spec p).choose_spec.2.2.1 1 2 le_rfl (by omega) (by omega)) hj_z
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun s hs0 hs =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
  have hcond_cap0_q0 : ∀ p : Fin cap0Polys.length,
      let h3 := (hcap0_poly_spec p).choose
      ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 →
        inner ℝ (crossR (pts s (vmap0 (cap0Polys[p][1]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega))))
                         (pts s (vmap0 (cap0Polys[p][2]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega)))))
                (q0R.toE3 - pts s (vmap0 (cap0Polys[p][0]'(by omega)))) < 0 := by
    intro p
    have h3 := (hcap0_poly_spec p).choose
    set v0 := cap0Polys[p][0]'(by omega); set v1 := cap0Polys[p][1]'(by omega); set v2 := cap0Polys[p][2]'(by omega)
    let g : ℝ → ℝ := fun s =>
      inner ℝ (crossR (pts s (vmap0 v1) - pts s (vmap0 v0)) (pts s (vmap0 v2) - pts s (vmap0 v0)))
              (q0R.toE3 - pts s (vmap0 v0))
    have hg_cont : Continuous g :=
      (continuous_crossR_poly ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _))).inner
        (continuous_const.sub (hcont_pt _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]; rw [hcap0_normal0 p, hpts_cap0 0 _, inner_E3]
      simp only [PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two, RawRat3.toE3_two, zero_mul, zero_add, sub_zero]
      have hqz : q0R.2.2.toR < 0 := by simpa [RawRat.toR] using RawRat.ltB_sound hq0ZNeg
      exact mul_neg_of_pos_of_neg ((hcap0_poly_spec p).choose_spec.2.2.1 1 2 le_rfl (by omega) (by omega)) hqz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun s hs0 hs =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
  -- (D) Weak Cap 2 polygons near `s = 0` (half-spaces + fan & corner positivity!)
  have hcond_cap2 : ∀ (k : Fin cap2Polys.length),
      ∃ s1 > 0, ∀ s, 0 ≤ s → s ≤ s1 →
        let poly := cap2Polys[k]
        ∀ h3 : 3 ≤ poly.length,
        ∀ hb : poly[0] < nV ∧ poly[1] < nV ∧ poly[2] < nV,
          let p0 := pts s ⟨poly[0], hb.1⟩
          let n_s := crossR (pts s ⟨poly[1], hb.2.1⟩ - p0) (pts s ⟨poly[2], hb.2.2⟩ - p0)
          inner ℝ n_s (q0R.toE3 - p0) < 0 ∧
          (∀ j : Fin nV, j.val ∉ poly → inner ℝ n_s (pts s j - p0) < 0) ∧
          (∀ a b : ℕ, 1 ≤ a → (hab : a < b) → (hbl : b < poly.length) →
            ∀ hab' : poly[a]'(lt_trans hab hbl) < nV ∧ poly[b]'hbl < nV,
              0 < inner ℝ n_s (crossR (pts s ⟨poly[a]'(lt_trans hab hbl), hab'.1⟩ - p0)
                                      (pts s ⟨poly[b]'hbl, hab'.2⟩ - p0))) ∧
          (∀ i : ℕ, i < poly.length →
            let u := poly.getD i 0; let v := poly.getD ((i + 1) % poly.length) 0; let w := poly.getD ((i + 2) % poly.length) 0
            ∀ huvw : u < nV ∧ v < nV ∧ w < nV,
              0 < inner ℝ n_s (crossR (pts s ⟨v, huvw.2.1⟩ - pts s ⟨u, huvw.1⟩)
                                      (pts s ⟨w, huvw.2.2⟩ - pts s ⟨u, huvw.1⟩))) := by
    intro k
    unfold checkWeak2PolyConvexIval at hWeak2Conv
    have hk := List.all_eq_true.mp hWeak2Conv cap2Polys[k] (List.getElem_mem k.isLt)
    dsimp only at hk
    split_ifs at hk with h3 hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
    obtain ⟨⟨⟨hq0_hi, hverts_hi⟩, hfan_lo⟩, hcor_lo⟩ := hk
    set poly := cap2Polys[k]
    have hpoly_mem : poly ∈ cap2Polys := List.getElem_mem k.isLt
    have hconst_v : ∀ v ∈ poly, ∀ hv : v < nV, ∀ s : ℝ, pts s ⟨v, hv⟩ = pts 0 ⟨v, hv⟩ := fun v hv hlt s => by
      rw [hpts_cap2_const poly hpoly_mem v hv hlt s, hpts_zero]
    set p0_0 := pts 0 ⟨poly[0]'(by omega), hb.1⟩
    set n0 := crossR (pts 0 ⟨poly[1]'(by omega), hb.2.1⟩ - p0_0) (pts 0 ⟨poly[2]'(by omega), hb.2.2⟩ - p0_0)
    have hn_const : ∀ s : ℝ,
        crossR (pts s ⟨poly[1]'(by omega), hb.2.1⟩ - pts s ⟨poly[0]'(by omega), hb.1⟩)
               (pts s ⟨poly[2]'(by omega), hb.2.2⟩ - pts s ⟨poly[0]'(by omega), hb.1⟩) = n0 := fun s => by
      rw [hconst_v _ (List.getElem_mem _) hb.1 s, hconst_v _ (List.getElem_mem _) hb.2.1 s,
        hconst_v _ (List.getElem_mem _) hb.2.2 s]
    have hn0_m : Mem3 P n0 (cross3I (sub3I (pts0I ⟨poly[1]'(by omega), hb.2.1⟩) (pts0I ⟨poly[0]'(by omega), hb.1⟩))
        (sub3I (pts0I ⟨poly[2]'(by omega), hb.2.2⟩) (pts0I ⟨poly[0]'(by omega), hb.1⟩))) :=
      mem3_cross (mem3_sub (hpts_mem0 _) (hpts_mem0 _)) (mem3_sub (hpts_mem0 _) (hpts_mem0 _))
    have hq0_0 : inner ℝ n0 (q0R.toE3 - p0_0) < 0 :=
      (mem_dot3I hn0_m (mem3_sub hq0_mem (hpts_mem0 _))).neg_of_hi_neg hq0_hi
    have hv_each : ∀ j : Fin nV, j.val ∉ poly →
        ∃ sj > 0, ∀ s, 0 ≤ s → s ≤ sj → inner ℝ n0 (pts s j - p0_0) < 0 := by
      intro j hjnot
      have hj := hverts_hi j (List.mem_finRange j)
      have hbf : poly.contains j.val = false := Bool.eq_false_iff.mpr fun ht => hjnot (List.contains_iff_mem.mp ht)
      rw [hbf] at hj; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hj
      have h0 := (mem_dot3I hn0_m (mem3_sub (hpts_mem0 j) (hpts_mem0 _))).neg_of_hi_neg hj
      let gj : ℝ → ℝ := fun s => inner ℝ n0 (pts s j - p0_0)
      have hgj_cont : Continuous gj := continuous_const.inner ((hcont_pt j).sub continuous_const)
      obtain ⟨εj, hεj, hbj⟩ := Metric.isOpen_iff.mp (isOpen_lt hgj_cont continuous_const) 0 h0
      refine ⟨εj / 2, by positivity, fun s hs0 hs =>
        hbj (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
    have hne_v : (Finset.univ : Finset (Fin nV)).Nonempty := ⟨⟨0, hnV⟩, Finset.mem_univ _⟩
    let sv_fn : Fin nV → ℝ := fun j => if h : j.val ∉ poly then (hv_each j h).choose else 1
    let sv : ℝ := Finset.univ.inf' hne_v sv_fn
    have hsv_pos : 0 < sv := (Finset.lt_inf'_iff hne_v).mpr fun j _ => by
      dsimp only [sv_fn]
      by_cases h : j.val ∉ poly
      · rw [dite_eq_left_of_eq_true (eq_true h)]; exact (hv_each j h).choose_spec.1
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact one_pos
    refine ⟨sv, hsv_pos, fun s hs0 hs _ _ => ?_⟩
    dsimp only
    rw [hn_const s, hconst_v _ (List.getElem_mem _) hb.1 s]
    refine ⟨hq0_0, fun j hjnot => ?_, fun a b ha hab hbl hab_lt => ?_, fun i hi huvw => ?_⟩
    · have hle : s ≤ (hv_each j hjnot).choose := by
        have hinf := Finset.inf'_le sv_fn (Finset.mem_univ j)
        dsimp only [sv_fn] at hinf; rw [dite_eq_left_of_eq_true (eq_true hjnot)] at hinf
        exact le_trans hs hinf
      exact (hv_each j hjnot).choose_spec.2 s hs0 hle
    · rw [hconst_v _ (List.getElem_mem _) hab_lt.1 s, hconst_v _ (List.getElem_mem _) hab_lt.2 s]
      have hf := hfan_lo a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hbl)
      rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hab, hbl⟩), dite_eq_left_of_eq_true (eq_true hab_lt), decide_eq_true_eq] at hf
      exact (mem_dot3I hn0_m (mem3_cross (mem3_sub (hpts_mem0 _) (hpts_mem0 _))
        (mem3_sub (hpts_mem0 _) (hpts_mem0 _)))).pos_of_lo_pos hf
    · have hu_m : poly.getD i 0 ∈ poly := by rw [list_getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have hv_m : poly.getD ((i + 1) % poly.length) 0 ∈ poly := by
        have hlt := Nat.mod_lt (i + 1) (by omega : 0 < poly.length)
        rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hw_m : poly.getD ((i + 2) % poly.length) 0 ∈ poly := by
        have hlt := Nat.mod_lt (i + 2) (by omega : 0 < poly.length)
        rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      rw [hconst_v _ hu_m huvw.1 s, hconst_v _ hv_m huvw.2.1 s, hconst_v _ hw_m huvw.2.2 s]
      have hc := hcor_lo i (List.mem_range.mpr hi)
      rw [dite_eq_left_of_eq_true (eq_true huvw), decide_eq_true_eq] at hc
      exact (mem_dot3I hn0_m (mem3_cross (mem3_sub (hpts_mem0 _) (hpts_mem0 _))
        (mem3_sub (hpts_mem0 _) (hpts_mem0 _)))).pos_of_lo_pos hc
  -- (E) 3-face normal span near `s = 0`
  have hcond_span : ∃ s_sp > 0, ∀ s, 0 ≤ s → s ≤ s_sp →
      ∀ h0 : tSpan0.1 < nV ∧ tSpan0.2.1 < nV ∧ tSpan0.2.2 < nV,
      ∀ h1 : tSpan1.1 < nV ∧ tSpan1.2.1 < nV ∧ tSpan1.2.2 < nV,
      ∀ h2 : tSpan2.1 < nV ∧ tSpan2.2.1 < nV ∧ tSpan2.2.2 < nV,
        inner ℝ (crossR
          (crossR (pts s ⟨tSpan0.2.1, h0.2.1⟩ - pts s ⟨tSpan0.1, h0.1⟩)
                  (pts s ⟨tSpan0.2.2, h0.2.2⟩ - pts s ⟨tSpan0.1, h0.1⟩))
          (crossR (pts s ⟨tSpan1.2.1, h1.2.1⟩ - pts s ⟨tSpan1.1, h1.1⟩)
                  (pts s ⟨tSpan1.2.2, h1.2.2⟩ - pts s ⟨tSpan1.1, h1.1⟩)))
          (crossR (pts s ⟨tSpan2.2.1, h2.2.1⟩ - pts s ⟨tSpan2.1, h2.1⟩)
                  (pts s ⟨tSpan2.2.2, h2.2.2⟩ - pts s ⟨tSpan2.1, h2.1⟩)) ≠ 0 := by
    unfold checkThreeNormalsSpanIval at hSpan3
    dsimp only at hSpan3
    split_ifs at hSpan3 with hlt
    have hne0 : inner ℝ (crossR
          (crossR (pts 0 ⟨tSpan0.2.1, hlt.2.1⟩ - pts 0 ⟨tSpan0.1, hlt.1⟩)
                  (pts 0 ⟨tSpan0.2.2, hlt.2.2.1⟩ - pts 0 ⟨tSpan0.1, hlt.1⟩))
          (crossR (pts 0 ⟨tSpan1.2.1, hlt.2.2.2.2.1⟩ - pts 0 ⟨tSpan1.1, hlt.2.2.2.1⟩)
                  (pts 0 ⟨tSpan1.2.2, hlt.2.2.2.2.2.1⟩ - pts 0 ⟨tSpan1.1, hlt.2.2.2.1⟩)))
          (crossR (pts 0 ⟨tSpan2.2.1, hlt.2.2.2.2.2.2.2.1⟩ - pts 0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)
                  (pts 0 ⟨tSpan2.2.2, hlt.2.2.2.2.2.2.2.2⟩ - pts 0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)) ≠ 0 := by
      have hm := mem_dot3I
        (mem3_cross
          (mem3_cross (mem3_sub (hpts_mem0 ⟨tSpan0.2.1, hlt.2.1⟩) (hpts_mem0 ⟨tSpan0.1, hlt.1⟩))
                      (mem3_sub (hpts_mem0 ⟨tSpan0.2.2, hlt.2.2.1⟩) (hpts_mem0 ⟨tSpan0.1, hlt.1⟩)))
          (mem3_cross (mem3_sub (hpts_mem0 ⟨tSpan1.2.1, hlt.2.2.2.2.1⟩) (hpts_mem0 ⟨tSpan1.1, hlt.2.2.2.1⟩))
                      (mem3_sub (hpts_mem0 ⟨tSpan1.2.2, hlt.2.2.2.2.2.1⟩) (hpts_mem0 ⟨tSpan1.1, hlt.2.2.2.1⟩))))
        (mem3_cross (mem3_sub (hpts_mem0 ⟨tSpan2.2.1, hlt.2.2.2.2.2.2.2.1⟩) (hpts_mem0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩))
                    (mem3_sub (hpts_mem0 ⟨tSpan2.2.2, hlt.2.2.2.2.2.2.2.2⟩) (hpts_mem0 ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)))
      rcases of_decide_eq_true hSpan3 with hneg | hpos
      · exact (hm.neg_of_hi_neg hneg).ne
      · exact (hm.pos_of_lo_pos hpos).ne'
    let g : ℝ → ℝ := fun s => inner ℝ (crossR
        (crossR (pts s ⟨tSpan0.2.1, hlt.2.1⟩ - pts s ⟨tSpan0.1, hlt.1⟩)
                (pts s ⟨tSpan0.2.2, hlt.2.2.1⟩ - pts s ⟨tSpan0.1, hlt.1⟩))
        (crossR (pts s ⟨tSpan1.2.1, hlt.2.2.2.2.1⟩ - pts s ⟨tSpan1.1, hlt.2.2.2.1⟩)
                (pts s ⟨tSpan1.2.2, hlt.2.2.2.2.2.1⟩ - pts s ⟨tSpan1.1, hlt.2.2.2.1⟩)))
        (crossR (pts s ⟨tSpan2.2.1, hlt.2.2.2.2.2.2.2.1⟩ - pts s ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩)
                (pts s ⟨tSpan2.2.2, hlt.2.2.2.2.2.2.2.2⟩ - pts s ⟨tSpan2.1, hlt.2.2.2.2.2.2.1⟩))
    have hg_cont : Continuous g :=
      (continuous_crossR_poly
        (continuous_crossR_poly ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _)))
        (continuous_crossR_poly ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _)))).inner
        (continuous_crossR_poly ((hcont_pt _).sub (hcont_pt _)) ((hcont_pt _).sub (hcont_pt _)))
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hg_cont continuous_const) 0 hne0
    refine ⟨ε / 2, by positivity, fun s hs0 hs _ _ _ =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)⟩
  -- Step 4: Combine ALL positive thresholds as opaque existentials & pick rational `sq ∈ (0, s_bound)`.
  obtain ⟨s_s, hs_s_pos, hcap0_no⟩ := hCap0NoNet
  obtain ⟨s_w, hs_w_pos, hweak2_no⟩ := hWeak2NoNet
  obtain ⟨s_sp, hs_sp_pos, hsp_ok⟩ := hcond_span
  have hcap0_pos : 0 < cap0Polys.length := by
    cases h : cap0Polys with | nil => simp [h] at hcap0_ne | cons _ _ => simp
  have hcap2_pos : 0 < cap2Polys.length := by
    cases h : cap2Polys with | nil => simp [h] at hcap2_ne | cons _ _ => simp
  have hex_dst : ∃ s_dst > 0, ∀ u v : Fin nV, u ≠ v → ∀ s, 0 ≤ s → s ≤ s_dst → pts s u ≠ pts s v := by
    have hne_vv : (Finset.univ : Finset (Fin nV × Fin nV)).Nonempty := ⟨(⟨0, hnV⟩, ⟨0, hnV⟩), Finset.mem_univ _⟩
    let f : Fin nV × Fin nV → ℝ := fun p => if h : p.1 ≠ p.2 then (hcond_dist p.1 p.2 h).choose else 1
    refine ⟨Finset.univ.inf' hne_vv f, (Finset.lt_inf'_iff hne_vv).mpr fun p _ => ?_, fun u v hne s hs0 hs => ?_⟩
    · dsimp only [f]; split_ifs with h; exact (hcond_dist p.1 p.2 h).choose_spec.1; exact one_pos
    · have hle : Finset.univ.inf' hne_vv f ≤ (hcond_dist u v hne).choose := by
        have h1 := Finset.inf'_le f (Finset.mem_univ (u, v)); dsimp only [f] at h1; rwa [dite_eq_left_of_eq_true (eq_true hne)] at h1
      exact (hcond_dist u v hne).choose_spec.2 s hs0 (le_trans hs hle)
  obtain ⟨s_dst, hs_dst_pos, hdst_ok⟩ := hex_dst
  have hex_q0 : ∃ s_q0 > 0, ∀ p : Fin cap0Polys.length, ∀ s, 0 ≤ s → s ≤ s_q0 →
      let h3 := (hcap0_poly_spec p).choose
      inner ℝ (crossR (pts s (vmap0 (cap0Polys[p][1]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega))))
                       (pts s (vmap0 (cap0Polys[p][2]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega)))))
              (q0R.toE3 - pts s (vmap0 (cap0Polys[p][0]'(by omega)))) < 0 := by
    have hne_p0 : (Finset.univ : Finset (Fin cap0Polys.length)).Nonempty := ⟨⟨0, hcap0_pos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne_p0 (fun p => (hcond_cap0_q0 p).choose),
      (Finset.lt_inf'_iff hne_p0).mpr fun p _ => (hcond_cap0_q0 p).choose_spec.1,
      fun p s hs0 hs => (hcond_cap0_q0 p).choose_spec.2 s hs0
        (le_trans hs (Finset.inf'_le (fun p => (hcond_cap0_q0 p).choose) (Finset.mem_univ p)))⟩
  obtain ⟨s_q0, hs_q0_pos, hq0_cap0_ok⟩ := hex_q0
  have hex_cr : ∃ s_cr > 0, ∀ (p : Fin cap0Polys.length) (j : Fin nV), (¬ ∃ v : Fin C0.n, vmap0 v = j) →
      ∀ s, 0 ≤ s → s ≤ s_cr →
        let h3 := (hcap0_poly_spec p).choose
        inner ℝ (crossR (pts s (vmap0 (cap0Polys[p][1]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega))))
                         (pts s (vmap0 (cap0Polys[p][2]'(by omega))) - pts s (vmap0 (cap0Polys[p][0]'(by omega)))))
                (pts s j - pts s (vmap0 (cap0Polys[p][0]'(by omega)))) < 0 := by
    have hne_pv : (Finset.univ : Finset (Fin cap0Polys.length × Fin nV)).Nonempty :=
      ⟨(⟨0, hcap0_pos⟩, ⟨0, hnV⟩), Finset.mem_univ _⟩
    let f : Fin cap0Polys.length × Fin nV → ℝ := fun x =>
      if h : ¬ ∃ v : Fin C0.n, vmap0 v = x.2 then (hcond_cap0_cross x.1 x.2 h).choose else 1
    refine ⟨Finset.univ.inf' hne_pv f, (Finset.lt_inf'_iff hne_pv).mpr fun x _ => ?_, fun p j hj s hs0 hs => ?_⟩
    · dsimp only [f]
      by_cases h : ¬ ∃ v : Fin C0.n, vmap0 v = x.2
      · rw [dite_eq_left_of_eq_true (eq_true h)]; exact (hcond_cap0_cross x.1 x.2 h).choose_spec.1
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact one_pos
    · have hle : Finset.univ.inf' hne_pv f ≤ (hcond_cap0_cross p j hj).choose := by
        have h1 := Finset.inf'_le f (Finset.mem_univ (p, j)); dsimp only [f] at h1; rwa [dite_eq_left_of_eq_true (eq_true hj)] at h1
      exact (hcond_cap0_cross p j hj).choose_spec.2 s hs0 (le_trans hs hle)
  obtain ⟨s_cr, hs_cr_pos, hcr_ok⟩ := hex_cr
  have hex_c2 : ∃ s_c2 > 0, ∀ (k : Fin cap2Polys.length) (s : ℝ), 0 ≤ s → s ≤ s_c2 →
      let poly := cap2Polys[k]
      ∀ h3 : 3 ≤ poly.length, ∀ hb : poly[0] < nV ∧ poly[1] < nV ∧ poly[2] < nV,
        let p0 := pts s ⟨poly[0], hb.1⟩
        let n_s := crossR (pts s ⟨poly[1], hb.2.1⟩ - p0) (pts s ⟨poly[2], hb.2.2⟩ - p0)
        inner ℝ n_s (q0R.toE3 - p0) < 0 ∧
        (∀ j : Fin nV, j.val ∉ poly → inner ℝ n_s (pts s j - p0) < 0) ∧
        (∀ a b : ℕ, 1 ≤ a → (hab : a < b) → (hbl : b < poly.length) →
          ∀ hab' : poly[a]'(lt_trans hab hbl) < nV ∧ poly[b]'hbl < nV,
            0 < inner ℝ n_s (crossR (pts s ⟨poly[a]'(lt_trans hab hbl), hab'.1⟩ - p0)
                                    (pts s ⟨poly[b]'hbl, hab'.2⟩ - p0))) ∧
        (∀ i : ℕ, i < poly.length →
          let u := poly.getD i 0; let v := poly.getD ((i + 1) % poly.length) 0; let w := poly.getD ((i + 2) % poly.length) 0
          ∀ huvw : u < nV ∧ v < nV ∧ w < nV,
            0 < inner ℝ n_s (crossR (pts s ⟨v, huvw.2.1⟩ - pts s ⟨u, huvw.1⟩)
                                    (pts s ⟨w, huvw.2.2⟩ - pts s ⟨u, huvw.1⟩))) := by
    have hne_p2 : (Finset.univ : Finset (Fin cap2Polys.length)).Nonempty := ⟨⟨0, hcap2_pos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne_p2 (fun k => (hcond_cap2 k).choose),
      (Finset.lt_inf'_iff hne_p2).mpr fun k _ => (hcond_cap2 k).choose_spec.1,
      fun k s hs0 hs => (hcond_cap2 k).choose_spec.2 s hs0
        (le_trans hs (Finset.inf'_le (fun k => (hcond_cap2 k).choose) (Finset.mem_univ k)))⟩
  obtain ⟨s_c2, hs_c2_pos, hc2_ok⟩ := hex_c2
  set s_bound := min s_s (min s_w (min s_sp (min s_dst (min s_q0 (min s_cr s_c2)))))
  have hs_bound_pos : 0 < s_bound :=
    lt_min hs_s_pos (lt_min hs_w_pos (lt_min hs_sp_pos (lt_min hs_dst_pos (lt_min hs_q0_pos (lt_min hs_cr_pos hs_c2_pos)))))
  obtain ⟨sq, hsq_pos, hsq_lt⟩ := exists_rat_btwn hs_bound_pos
  set s : ℝ := (sq : ℝ)
  have hs_pos : 0 < s := hsq_pos
  have hs_nn : 0 ≤ s := hs_pos.le
  have hs_le_s : s ≤ s_s := le_trans hsq_lt.le (min_le_left _ _)
  have hs_le_w : s ≤ s_w := le_trans hsq_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_le_sp : s ≤ s_sp := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hs_le_dst : s ≤ s_dst := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hs_le_q0 : s ≤ s_q0 := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hs_le_cr : s ≤ s_cr := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
  have hs_le_c2 : s ≤ s_c2 := le_trans hsq_lt.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
  -- Step 5: Build exact rational `IntMesh M` with `M.tris = polys.flatMap polyFanTris`!
  have hrat_e3 : ∀ c : Fin 3, ∃ q : ℚ, e3 c = (q : ℝ) := fun c => by
    fin_cases c; exact ⟨0, by simp [e3]⟩; exact ⟨0, by simp [e3]⟩; exact ⟨1, by simp [e3]⟩
  have hrat_ht_e3 : ∀ c : Fin 3, ∃ q : ℚ, halfTurnLin uR.toE3 e3 c = (q : ℝ) := by
    have h := halfTurnE3_rational (m := 0) (u := uR.toE3) (x := e3)
      (fun c => ⟨0, by simp⟩) (RawRat3.toE3_rat uR) hrat_e3
    intro c; obtain ⟨q, hq⟩ := h c; exact ⟨q, by simpa [halfTurnE3] using hq⟩
  have hrat_pts : ∀ j : Fin nV, ∀ c : Fin 3, ∃ q : ℚ, pts s j c = (q : ℝ) := by
    intro j c
    obtain ⟨q0c, hq0c⟩ := RawRat3.toE3_rat (pts0R j) c
    obtain ⟨qe3, hqe3⟩ := hrat_e3 c
    obtain ⟨qht, hqht⟩ := hrat_ht_e3 c
    refine ⟨q0c + sq * (cap0Z j).toQ * qe3 + sq * (cap0Z (rhoPerm j)).toQ * qht, ?_⟩
    dsimp only [pts]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0c, hqe3, hqht,
      ← RawRat.toQ_cast (cap0Z j), ← RawRat.toQ_cast (cap0Z (rhoPerm j))]
    push_cast; ring
  obtain ⟨M, hM_len, hM_q0, hM_tris, hM_pt⟩ :=
    exists_intMesh_of_rat_pts_poly (pts s) q0R.toE3 hrat_pts (RawRat3.toE3_rat q0R) (polys.flatMap polyFanTris)
  have hM_pt_eq : ∀ idx : ℕ, (h : idx < nV) → M.pt idx = pts s ⟨idx, h⟩ := fun idx h => hM_pt ⟨idx, h⟩
  have hpts_inj : Function.Injective (pts s) := fun u v huv => by
    by_contra hne; exact hdst_ok u v hne s hs_nn hs_le_dst huv
  have hM_verts_nodup : M.verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Fin.ext; dsimp only at hab ⊢
    have hpt_eq : M.pt a = M.pt b := by
      unfold IntMesh.pt IntMesh.ptZ
      rw [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb, hab]
    have ha' : a < nV := by omega
    have hb' : b < nV := by omega
    rw [hM_pt ⟨a, ha'⟩, hM_pt ⟨b, hb'⟩] at hpt_eq
    exact congrArg Fin.val (hpts_inj hpt_eq)
  have hM_dist : M.checkVertsDistinct = true := isStrictlySorted_msort_vec3Z_of_nodup M.verts hM_verts_nodup
  have hM_mani : M.checkClosedManifold = true := by unfold IntMesh.checkClosedManifold; rw [hM_tris]; exact hClosed
  -- Symmetry helpers for `mapPolyFin rhoPerm`!
  have hmapPoly_getD : ∀ (P : List ℕ) (i : ℕ), i < P.length → (∀ v ∈ P, v < nV) →
      M.pt ((mapPolyFin rhoPerm P).getD i 0) = iso (M.pt (P.getD i 0)) := by
    intro P i hi hbd
    have hlen : (mapPolyFin rhoPerm P).length = P.length := by simp [mapPolyFin]
    rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ hi]
    simp only [mapPolyFin, List.getElem_map]
    have hlt := hbd _ (List.getElem_mem hi)
    rw [dite_eq_left_of_eq_true (eq_true hlt), hM_pt_eq _ (rhoPerm ⟨P[i], hlt⟩).isLt, hM_pt_eq _ hlt, hiso_pts]
  have hpolyNormal_rho : ∀ P : List ℕ, 3 ≤ P.length → (∀ v ∈ P, v < nV) →
      M.polyNormal (mapPolyFin rhoPerm P) = halfTurnLin uR.toE3 (M.polyNormal P) := by
    intro P h3 hbd
    unfold IntMesh.polyNormal
    rw [hmapPoly_getD P 0 (by omega) hbd, hmapPoly_getD P 1 (by omega) hbd, hmapPoly_getD P 2 (by omega) hbd]
    change crossR (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) = _
    rw [halfTurnE3_sub, halfTurnE3_sub, halfTurnLin_crossR hu_ne]
  have hpoly_inner_rho : ∀ (P : List ℕ) (h3 : 3 ≤ P.length) (hbd : ∀ v ∈ P, v < nV) (x : E3),
      inner ℝ (M.polyNormal (mapPolyFin rhoPerm P)) (x - M.pt ((mapPolyFin rhoPerm P).getD 0 0)) =
        inner ℝ (M.polyNormal P) (iso x - M.pt (P.getD 0 0)) := by
    intro P h3 hbd x
    rw [hpolyNormal_rho P h3 hbd, hmapPoly_getD P 0 (by omega) hbd]
    have hx_sub : x - iso (M.pt (P.getD 0 0)) = halfTurnLin uR.toE3 (iso x - M.pt (P.getD 0 0)) :=
      calc x - iso (M.pt (P.getD 0 0))
          = halfTurnE3 mR.toE3 uR.toE3 (iso x) - halfTurnE3 mR.toE3 uR.toE3 (M.pt (P.getD 0 0)) := by
              rw [show halfTurnE3 mR.toE3 uR.toE3 (iso x) = x from halfTurnE3_involutive hu_ne mR.toE3 x]; rfl
        _ = halfTurnLin uR.toE3 (iso x - M.pt (P.getD 0 0)) := halfTurnE3_sub mR.toE3 uR.toE3 _ _
    rw [hx_sub, halfTurnLin_inner hu_ne]
  have hmem_mapPoly_iff : ∀ (P : List ℕ) (hbd : ∀ v ∈ P, v < nV) (v : ℕ) (hv : v < nV),
      v ∈ mapPolyFin rhoPerm P ↔ (rhoPerm ⟨v, hv⟩).val ∈ P := by
    intro P hbd v hv
    unfold mapPolyFin; rw [List.mem_map]
    constructor
    · rintro ⟨w, hw, hEq⟩
      have hwl := hbd w hw
      rw [dite_eq_left_of_eq_true (eq_true hwl)] at hEq
      have h1 : rhoPerm ⟨w, hwl⟩ = ⟨v, hv⟩ := Fin.ext hEq
      have h2 := congrArg rhoPerm h1; rw [hrho_inv] at h2
      have h3 : (rhoPerm ⟨v, hv⟩).val = w := congrArg Fin.val h2.symm
      rwa [h3]
    · intro hmem
      refine ⟨(rhoPerm ⟨v, hv⟩).val, hmem, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (rhoPerm ⟨v, hv⟩).isLt)]
      simp [hrho_inv]
  -- Step 6: Verify ALL hypotheses of `IntMesh.isConvexPolytope_and_facets_of_poly`!
  -- (a) Cap 0 polygons: coplanarity, strict half-space, q0, fan_pos, corner_pos!
  have hcap0_all : ∀ P ∈ cap0G,
      (∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P) ∧
      (∀ v < nV, v ∉ P → inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P) ∧
      (inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P) ∧
      (∀ t ∈ polyFanTris P, 0 < inner ℝ (M.polyNormal P) (M.realNormal t)) ∧
      (∀ i < P.length, 0 < inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (M.pt (P.getD ((i + 2) % P.length) 0) - M.pt (P.getD i 0)))) := by
    intro P hP
    obtain ⟨Pl, hPl, rfl⟩ := List.mem_map.mp hP
    obtain ⟨pi, hpi, rfl⟩ := List.mem_iff_getElem.mp hPl
    let p : Fin cap0Polys.length := ⟨pi, hpi⟩
    have h3 : 3 ≤ (cap0Polys[pi]'hpi).length := (hcap0_poly_spec p).choose
    obtain ⟨hcopl0, hstrict0, hfan0, hcor0⟩ := (hcap0_poly_spec p).choose_spec
    dsimp only [Fin.getElem_fin, p] at hcopl0 hstrict0 hfan0 hcor0
    let Q := cap0Polys[pi]'hpi
    have hQlen : Q.length = (cap0Polys[pi]'hpi).length := rfl
    set v0 := Q[0]'(by omega); set v1 := Q[1]'(by omega); set v2 := Q[2]'(by omega)
    set gx := (polyGrad0 p).1.toR; set gy := (polyGrad0 p).2.toR
    have hlen_map : (mapCapPolyFin vmap0 Q).length = Q.length := by simp [mapCapPolyFin]
    have hget_map : ∀ i (hi : i < Q.length),
        (mapCapPolyFin vmap0 Q).getD i 0 = (vmap0 (Q[i]'hi)).val := fun i hi => by
      rw [list_getD_eq_getElem _ _ (by omega)]; simp [mapCapPolyFin]
    have hM_pt_cap0 : ∀ v : Fin C0.n, M.pt (vmap0 v).val = mkE3 (PR0 v).1.toR (PR0 v).2.toR (s * (ZR0 v).toR) :=
      fun v => by rw [hM_pt_eq _ (vmap0 v).isLt, hpts_cap0]
    have hnP_eq : M.polyNormal (mapCapPolyFin vmap0 Q) =
        crossR (pts s (vmap0 v1) - pts s (vmap0 v0)) (pts s (vmap0 v2) - pts s (vmap0 v0)) := by
      unfold IntMesh.polyNormal
      rw [hget_map 0 (by omega), hget_map 1 (by omega), hget_map 2 (by omega),
        hM_pt_eq _ (vmap0 _).isLt, hM_pt_eq _ (vmap0 _).isLt, hM_pt_eq _ (vmap0 _).isLt]
    have hoff_eq : M.polyOffset (mapCapPolyFin vmap0 Q) =
        inner ℝ (M.polyNormal (mapCapPolyFin vmap0 Q)) (pts s (vmap0 v0)) := by
      unfold IntMesh.polyOffset; rw [hget_map 0 (by omega), hM_pt_eq _ (vmap0 _).isLt]
    have hdet012 : 0 < ((PR0 v1).1.toR - (PR0 v0).1.toR) * ((PR0 v2).2.toR - (PR0 v0).2.toR) -
        ((PR0 v1).2.toR - (PR0 v0).2.toR) * ((PR0 v2).1.toR - (PR0 v0).1.toR) :=
      hfan0 1 2 le_rfl (by omega) (by omega)
    have hgb1 : (ZR0 v1).toR - (ZR0 v0).toR =
        gx * ((PR0 v1).1.toR - (PR0 v0).1.toR) + gy * ((PR0 v1).2.toR - (PR0 v0).2.toR) :=
      hcopl0 v1 (List.getElem_mem _)
    have hgb2 : (ZR0 v2).toR - (ZR0 v0).toR =
        gx * ((PR0 v2).1.toR - (PR0 v0).1.toR) + gy * ((PR0 v2).2.toR - (PR0 v0).2.toR) :=
      hcopl0 v2 (List.getElem_mem _)
    have hnP_smul : M.polyNormal (mapCapPolyFin vmap0 Q) =
        (((PR0 v1).1.toR - (PR0 v0).1.toR) * ((PR0 v2).2.toR - (PR0 v0).2.toR) -
         ((PR0 v1).2.toR - (PR0 v0).2.toR) * ((PR0 v2).1.toR - (PR0 v0).1.toR)) •
          mkE3 (-s * gx) (-s * gy) 1 := by
      rw [hnP_eq, hpts_cap0, hpts_cap0, hpts_cap0]
      exact cap0_crossR_eq_smul hgb1 hgb2
    have hcross_pos_of_mem : ∀ a b c : Fin C0.n, a ∈ Q → b ∈ Q → c ∈ Q →
        0 < ((PR0 b).1.toR - (PR0 a).1.toR) * ((PR0 c).2.toR - (PR0 a).2.toR) -
            ((PR0 b).2.toR - (PR0 a).2.toR) * ((PR0 c).1.toR - (PR0 a).1.toR) →
        0 < inner ℝ (M.polyNormal (mapCapPolyFin vmap0 Q))
          (crossR (M.pt (vmap0 b).val - M.pt (vmap0 a).val) (M.pt (vmap0 c).val - M.pt (vmap0 a).val)) := by
      intro a b c ha hb hc hdet_abc
      have hba : (ZR0 b).toR - (ZR0 a).toR =
          gx * ((PR0 b).1.toR - (PR0 a).1.toR) + gy * ((PR0 b).2.toR - (PR0 a).2.toR) := by
        linarith [hcopl0 a ha, hcopl0 b hb]
      have hca : (ZR0 c).toR - (ZR0 a).toR =
          gx * ((PR0 c).1.toR - (PR0 a).1.toR) + gy * ((PR0 c).2.toR - (PR0 a).2.toR) := by
        linarith [hcopl0 a ha, hcopl0 c hc]
      rw [hM_pt_cap0 a, hM_pt_cap0 b, hM_pt_cap0 c, cap0_crossR_eq_smul hba hca, hnP_smul,
        real_inner_smul_left, real_inner_smul_right, inner_E3]
      simp only [mkE3_zero, mkE3_one, mkE3_two]
      have hnsq_pos : 0 < (-s * gx) * (-s * gx) + (-s * gy) * (-s * gy) + 1 * 1 := by
        nlinarith [sq_nonneg (s * gx), sq_nonneg (s * gy)]
      exact mul_pos hdet012 (mul_pos hdet_abc hnsq_pos)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      unfold mapCapPolyFin at hv; rw [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [hoff_eq, ← sub_eq_zero, ← inner_sub_right, hnP_eq, hM_pt_eq _ (vmap0 w).isLt,
        hpts_cap0, hpts_cap0, hpts_cap0, hpts_cap0, cap0_intra_det_eq_poly hgb1 hgb2, hcopl0 w hw, sub_self, mul_zero]
    · intro v hv hnot
      rw [hoff_eq, ← sub_lt_zero, ← inner_sub_right, hnP_eq, hM_pt_eq v hv]
      by_cases hmem0 : ∃ q : Fin C0.n, vmap0 q = ⟨v, hv⟩
      · obtain ⟨q, hqv⟩ := hmem0
        rw [← hqv, hpts_cap0, hpts_cap0, hpts_cap0, hpts_cap0, cap0_intra_det_eq_poly hgb1 hgb2]
        have hqnot : q ∉ Q := fun hq => hnot (List.mem_map.mpr ⟨q, hq, congrArg Fin.val hqv⟩)
        exact mul_neg_of_pos_of_neg (mul_pos hs_pos hdet012) (sub_neg.mpr (hstrict0 q hqnot))
      · exact hcr_ok p ⟨v, hv⟩ hmem0 s hs_nn hs_le_cr
    · rw [hoff_eq, ← sub_lt_zero, ← inner_sub_right, hnP_eq]
      change inner ℝ _ (M.toE3 M.q0 - _) < 0; rw [hM_q0]
      exact hq0_cap0_ok p s hs_nn hs_le_q0
    · intro t ht
      rw [mem_polyFanTris_iff] at ht
      obtain ⟨j, hj1, hjlt, rfl⟩ := ht
      rw [hlen_map] at hjlt
      unfold IntMesh.realNormal
      simp only [mapCapPolyFin, List.getElem_map]
      exact hcross_pos_of_mem v0 (Q[j]'(by omega)) (Q[j + 1]'hjlt)
        (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _) (hfan0 j (j + 1) hj1 (by omega) hjlt)
    · intro i hi
      rw [hlen_map] at hi
      have hm0 : i % Q.length = i := Nat.mod_eq_of_lt hi
      have hm1 : (i + 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
      have hm2 : (i + 2) % Q.length < Q.length := Nat.mod_lt _ (by omega)
      rw [hlen_map, hget_map i hi, hget_map ((i + 1) % Q.length) hm1, hget_map ((i + 2) % Q.length) hm2]
      have hQi : Q[i % Q.length]'(Nat.mod_lt _ (by omega)) = Q[i]'hi := by congr 1
      have hci := hcor0 i hi
      rw [hQi] at hci
      exact hcross_pos_of_mem (Q[i]'hi) (Q[(i + 1) % Q.length]'hm1) (Q[(i + 2) % Q.length]'hm2)
        (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _) hci
  -- (b) Weak Cap 2 polygons: coplanarity, strict half-space, q0, fan_pos, corner_pos!
  have hcap2_all : ∀ P ∈ cap2Polys,
      (∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P) ∧
      (∀ v < nV, v ∉ P → inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P) ∧
      (inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P) ∧
      (∀ t ∈ polyFanTris P, 0 < inner ℝ (M.polyNormal P) (M.realNormal t)) ∧
      (∀ i < P.length, 0 < inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (M.pt (P.getD ((i + 2) % P.length) 0) - M.pt (P.getD i 0)))) := by
    intro P hP
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    have hP_polys : cap2Polys[k] ∈ polys := by rw [hpolys_eq]; simp [List.getElem_mem hk]
    obtain ⟨h3, _, hbd⟩ := hpoly_valid_nV _ hP_polys
    have hb0 : cap2Polys[k][0] < nV := hbd _ (List.getElem_mem _)
    have hb1 : cap2Polys[k][1] < nV := hbd _ (List.getElem_mem _)
    have hb2 : cap2Polys[k][2] < nV := hbd _ (List.getElem_mem _)
    obtain ⟨hq0_2, hstrict_2, hfan_2, hcor_2⟩ := hc2_ok ⟨k, hk⟩ s hs_nn hs_le_c2 h3 ⟨hb0, hb1, hb2⟩
    have hn_eq : M.polyNormal cap2Polys[k] =
        crossR (pts s ⟨cap2Polys[k][1], hb1⟩ - pts s ⟨cap2Polys[k][0], hb0⟩)
               (pts s ⟨cap2Polys[k][2], hb2⟩ - pts s ⟨cap2Polys[k][0], hb0⟩) := by
      unfold IntMesh.polyNormal
      rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega),
        list_getD_eq_getElem _ _ (by omega), hM_pt_eq _ hb0, hM_pt_eq _ hb1, hM_pt_eq _ hb2]
    have hoff_eq : M.polyOffset cap2Polys[k] =
        inner ℝ (M.polyNormal cap2Polys[k]) (pts s ⟨cap2Polys[k][0], hb0⟩) := by
      unfold IntMesh.polyOffset; rw [list_getD_eq_getElem _ _ (by omega), hM_pt_eq _ hb0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      unfold checkWeak2PolyCoplRaw at hWeak2Copl
      have hcp := List.all_eq_true.mp hWeak2Copl cap2Polys[k] (List.getElem_mem hk)
      dsimp only at hcp
      rw [dite_eq_left_of_eq_true (eq_true h3), dite_eq_left_of_eq_true (eq_true ⟨hb0, hb1, hb2⟩)] at hcp
      have hv_lt : v < nV := hbd v hv
      have hcv := List.all_eq_true.mp hcp v hv
      rw [dite_eq_left_of_eq_true (eq_true hv_lt)] at hcv
      have hR := RawRat.eqB_sound hcv
      have hd0 := (hAllVerts ⟨cap2Polys[k][0], hb0⟩ (List.mem_finRange _)).1.1.1.1
      have hd1 := (hAllVerts ⟨cap2Polys[k][1], hb1⟩ (List.mem_finRange _)).1.1.1.1
      have hd2 := (hAllVerts ⟨cap2Polys[k][2], hb2⟩ (List.mem_finRange _)).1.1.1.1
      have hdv := (hAllVerts ⟨v, hv_lt⟩ (List.mem_finRange _)).1.1.1.1
      rw [RawRat3.dot_toR (RawRat3.cross_denPos (RawRat3.sub_denPos hd1 hd0) (RawRat3.sub_denPos hd2 hd0))
            (RawRat3.sub_denPos hdv hd0),
          RawRat3.cross_toE3 (RawRat3.sub_denPos hd1 hd0) (RawRat3.sub_denPos hd2 hd0),
          RawRat3.sub_toE3 hd1 hd0, RawRat3.sub_toE3 hd2 hd0, RawRat3.sub_toE3 hdv hd0] at hR
      simp only [RawRat.toR, Int.cast_zero, zero_div] at hR
      rw [hoff_eq, ← sub_eq_zero, ← inner_sub_right, hn_eq, hM_pt_eq v hv_lt,
        hpts_cap2_const _ (List.getElem_mem hk) _ (List.getElem_mem _) hb0 s,
        hpts_cap2_const _ (List.getElem_mem hk) _ (List.getElem_mem _) hb1 s,
        hpts_cap2_const _ (List.getElem_mem hk) _ (List.getElem_mem _) hb2 s,
        hpts_cap2_const _ (List.getElem_mem hk) v hv hv_lt s]
      exact hR
    · intro v hv hnot
      rw [hoff_eq, ← sub_lt_zero, ← inner_sub_right, hn_eq, hM_pt_eq v hv]
      exact hstrict_2 ⟨v, hv⟩ hnot
    · rw [hoff_eq, ← sub_lt_zero, ← inner_sub_right, hn_eq]
      change inner ℝ _ (M.toE3 M.q0 - _) < 0; rw [hM_q0]; exact hq0_2
    · intro t ht
      rw [mem_polyFanTris_iff] at ht
      obtain ⟨j, hj1, hjlt, rfl⟩ := ht
      have hja : cap2Polys[k][j] < nV := hbd _ (List.getElem_mem _)
      have hjb : cap2Polys[k][j + 1] < nV := hbd _ (List.getElem_mem _)
      unfold IntMesh.realNormal
      rw [hn_eq, hM_pt_eq _ hb0, hM_pt_eq _ hja, hM_pt_eq _ hjb]
      exact hfan_2 j (j + 1) hj1 (by omega) hjlt ⟨hja, hjb⟩
    · intro i hi
      have h1 : (i + 1) % cap2Polys[k].length < cap2Polys[k].length := Nat.mod_lt _ (by omega)
      have h2 : (i + 2) % cap2Polys[k].length < cap2Polys[k].length := Nat.mod_lt _ (by omega)
      have hu : cap2Polys[k].getD i 0 < nV := by rw [list_getD_eq_getElem _ _ hi]; exact hbd _ (List.getElem_mem hi)
      have hv : cap2Polys[k].getD ((i + 1) % cap2Polys[k].length) 0 < nV := by
        rw [list_getD_eq_getElem _ _ h1]; exact hbd _ (List.getElem_mem h1)
      have hw : cap2Polys[k].getD ((i + 2) % cap2Polys[k].length) 0 < nV := by
        rw [list_getD_eq_getElem _ _ h2]; exact hbd _ (List.getElem_mem h2)
      rw [hn_eq, hM_pt_eq _ hu, hM_pt_eq _ hv, hM_pt_eq _ hw]
      exact hcor_2 i hi ⟨hu, hv, hw⟩
  -- (c) Transfer (copl, strict, q0, fan_pos, corner_pos) through `mapPolyFin rhoPerm` to Cap 1 and Cap 3!
  have hrho_transfer : ∀ P : List ℕ, 3 ≤ P.length → (∀ v ∈ P, v < nV) →
      (∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P) →
      (∀ v < nV, v ∉ P → inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P) →
      (inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P) →
      (∀ t ∈ polyFanTris P, 0 < inner ℝ (M.polyNormal P) (M.realNormal t)) →
      (∀ i < P.length, 0 < inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (M.pt (P.getD ((i + 2) % P.length) 0) - M.pt (P.getD i 0)))) →
      let Q := mapPolyFin rhoPerm P
      (∀ v ∈ Q, inner ℝ (M.polyNormal Q) (M.pt v) = M.polyOffset Q) ∧
      (∀ v < nV, v ∉ Q → inner ℝ (M.polyNormal Q) (M.pt v) < M.polyOffset Q) ∧
      (inner ℝ (M.polyNormal Q) M.q0E3 < M.polyOffset Q) ∧
      (∀ t ∈ polyFanTris Q, 0 < inner ℝ (M.polyNormal Q) (M.realNormal t)) ∧
      (∀ i < Q.length, 0 < inner ℝ (M.polyNormal Q)
        (crossR (M.pt (Q.getD ((i + 1) % Q.length) 0) - M.pt (Q.getD i 0))
                (M.pt (Q.getD ((i + 2) % Q.length) 0) - M.pt (Q.getD i 0)))) := by
    intro P h3 hbd hcopl hstrict hq0 hfan hcor
    dsimp only
    have hlenQ : (mapPolyFin rhoPerm P).length = P.length := by simp [mapPolyFin]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hbdQ : v < nV := by
        unfold mapPolyFin at hv; rw [List.mem_map] at hv
        obtain ⟨w, hw, rfl⟩ := hv; rw [dite_eq_left_of_eq_true (eq_true (hbd w hw))]; exact (rhoPerm _).isLt
      have hr_in : (rhoPerm ⟨v, hbdQ⟩).val ∈ P := (hmem_mapPoly_iff P hbd v hbdQ).mp hv
      unfold IntMesh.polyOffset
      rw [← sub_eq_zero, ← inner_sub_right, hpoly_inner_rho P h3 hbd, hM_pt_eq v hbdQ, hiso_pts,
        ← hM_pt_eq _ (rhoPerm ⟨v, hbdQ⟩).isLt, inner_sub_right, sub_eq_zero]
      exact hcopl _ hr_in
    · intro v hv hnot
      have hr_not : (rhoPerm ⟨v, hv⟩).val ∉ P := fun h => hnot ((hmem_mapPoly_iff P hbd v hv).mpr h)
      unfold IntMesh.polyOffset
      rw [← sub_lt_zero, ← inner_sub_right, hpoly_inner_rho P h3 hbd, hM_pt_eq v hv, hiso_pts,
        ← hM_pt_eq _ (rhoPerm ⟨v, hv⟩).isLt, inner_sub_right, sub_lt_zero]
      exact hstrict _ (rhoPerm ⟨v, hv⟩).isLt hr_not
    · unfold IntMesh.polyOffset
      rw [← sub_lt_zero, ← inner_sub_right, hpoly_inner_rho P h3 hbd]
      change inner ℝ (M.polyNormal P) (iso (M.toE3 M.q0) - M.pt (P.getD 0 0)) < 0
      rw [hM_q0, hq0_fix, inner_sub_right, sub_lt_zero]
      have : M.q0E3 = q0R.toE3 := hM_q0
      rwa [← this]
    · intro t ht
      rw [mem_polyFanTris_iff] at ht
      obtain ⟨j, hj1, hjlt, rfl⟩ := ht
      rw [hlenQ] at hjlt
      have htm : (P[0]'(by omega), P[j]'(by omega), P[j + 1]'hjlt) ∈ polyFanTris P :=
        (mem_polyFanTris_iff _ _).mpr ⟨j, hj1, hjlt, rfl⟩
      have hreal_rho : M.realNormal ((mapPolyFin rhoPerm P)[0]'(by omega), (mapPolyFin rhoPerm P)[j]'(by omega), (mapPolyFin rhoPerm P)[j + 1]'(by omega)) =
          halfTurnLin uR.toE3 (M.realNormal (P[0]'(by omega), P[j]'(by omega), P[j + 1]'hjlt)) := by
        unfold IntMesh.realNormal
        have hpt_at : ∀ idx (hidx : idx < P.length),
            M.pt ((mapPolyFin rhoPerm P)[idx]'(by omega)) = iso (M.pt (P[idx]'hidx)) := fun idx hidx => by
          rw [← list_getD_eq_getElem _ _ (by omega), ← list_getD_eq_getElem _ _ hidx]
          exact hmapPoly_getD P idx hidx hbd
        rw [hpt_at 0 (by omega), hpt_at j (by omega), hpt_at (j + 1) hjlt]
        change crossR (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) = _
        rw [halfTurnE3_sub, halfTurnE3_sub, halfTurnLin_crossR hu_ne]
      rw [hpolyNormal_rho P h3 hbd, hreal_rho, halfTurnLin_inner hu_ne]
      exact hfan _ htm
    · intro i hi
      rw [hlenQ] at hi ⊢
      rw [hpolyNormal_rho P h3 hbd, hmapPoly_getD P i hi hbd,
        hmapPoly_getD P ((i + 1) % P.length) (Nat.mod_lt _ (by omega)) hbd,
        hmapPoly_getD P ((i + 2) % P.length) (Nat.mod_lt _ (by omega)) hbd]
      change 0 < inner ℝ (halfTurnLin uR.toE3 (M.polyNormal P))
        (crossR (halfTurnE3 _ _ _ - halfTurnE3 _ _ _) (halfTurnE3 _ _ _ - halfTurnE3 _ _ _))
      rw [halfTurnE3_sub, halfTurnE3_sub, halfTurnLin_crossR hu_ne, halfTurnLin_inner hu_ne]
      exact hcor i hi
  -- Combine all 4 caps!
  have hall_polys : ∀ P ∈ polys,
      (∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P) ∧
      (∀ v < nV, v ∉ P → inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P) ∧
      (inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P) ∧
      (∀ t ∈ polyFanTris P, 0 < inner ℝ (M.polyNormal P) (M.realNormal t)) ∧
      (∀ i < P.length, 0 < inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (M.pt (P.getD ((i + 2) % P.length) 0) - M.pt (P.getD i 0)))) := by
    intro P hP
    rw [hpolys_eq] at hP
    simp only [List.mem_append] at hP
    rcases hP with ((h0 | h1) | h2) | h3
    · exact hcap0_all P h0
    · obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp h1
      have hP0_p : P0 ∈ polys := by rw [hpolys_eq]; simp [hP0]
      obtain ⟨h30, _, hbd0⟩ := hpoly_valid_nV P0 hP0_p
      obtain ⟨c1, c2, c3, c4, c5⟩ := hcap0_all P0 hP0
      exact hrho_transfer P0 h30 hbd0 c1 c2 c3 c4 c5
    · exact hcap2_all P h2
    · obtain ⟨P2, hP2, rfl⟩ := List.mem_map.mp h3
      have hP2_p : P2 ∈ polys := by rw [hpolys_eq]; simp [hP2]
      obtain ⟨h32, _, hbd2⟩ := hpoly_valid_nV P2 hP2_p
      obtain ⟨c1, c2, c3, c4, c5⟩ := hcap2_all P2 hP2
      exact hrho_transfer P2 h32 hbd2 c1 c2 c3 c4 c5
  -- Verify `M.checkNormalsSpan3 = true`!
  have hM_span : M.checkNormalsSpan3 = true := by
    apply checkNormalsSpan3_of_three_poly M
    · intro t ht
      rw [hM_tris, List.mem_flatMap] at ht
      obtain ⟨P, hP, htf⟩ := ht
      intro h0
      have hpos := (hall_polys P hP).2.2.2.1 t htf
      rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    · exact hM_tris ▸ htSpan0
    · exact hM_tris ▸ htSpan1
    · exact hM_tris ▸ htSpan2
    · have htri_bd : ∀ t ∈ polys.flatMap polyFanTris, t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV := by
        intro t ht
        obtain ⟨P, hP, htf⟩ := List.mem_flatMap.mp ht
        obtain ⟨_, _, hbd⟩ := hpoly_valid_nV P hP
        obtain ⟨j, _, hjlt, rfl⟩ := (mem_polyFanTris_iff P t).mp htf
        exact ⟨hbd _ (List.getElem_mem _), hbd _ (List.getElem_mem _), hbd _ (List.getElem_mem _)⟩
      have hv0 := htri_bd tSpan0 htSpan0
      have hv1 := htri_bd tSpan1 htSpan1
      have hv2 := htri_bd tSpan2 htSpan2
      unfold IntMesh.realNormal
      rw [hM_pt_eq _ hv0.1, hM_pt_eq _ hv0.2.1, hM_pt_eq _ hv0.2.2,
        hM_pt_eq _ hv1.1, hM_pt_eq _ hv1.2.1, hM_pt_eq _ hv1.2.2,
        hM_pt_eq _ hv2.1, hM_pt_eq _ hv2.2.1, hM_pt_eq _ hv2.2.2]
      exact hsp_ok s hs_nn hs_le_sp hv0 hv1 hv2
  -- Apply `IntMesh.isConvexPolytope_and_facets_of_poly`!
  have hpoly_valid_M : ∀ P ∈ polys, 3 ≤ P.length ∧ P.Nodup ∧ ∀ v ∈ P, v < M.verts.length := fun P hP => by
    rw [hM_len]; exact hpoly_valid_nV P hP
  have hpoly_dist_M : ∀ i j : Fin polys.length, i ≠ j → ∃ v ∈ polys[i], v ∉ polys[j] := by
    intro i j hij
    have h := List.all_eq_true.mp (List.all_eq_true.mp hdistOk i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [hij, ↓reduceIte] at h
    obtain ⟨v, hv, hnot⟩ := List.any_eq_true.mp h
    exact ⟨v, hv, fun hm => by simp at hnot; exact hnot hm⟩
  have hsep_M : ∀ u < M.verts.length, ∀ v < M.verts.length, u ≠ v → ∃ P ∈ polys, v ∈ P ∧ u ∉ P := by
    intro u hu v hv huv
    rw [hM_len] at hu hv
    have h := List.all_eq_true.mp (List.all_eq_true.mp hsepOk u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
    simp only [huv, ↓reduceIte] at h
    obtain ⟨P, hP, hcond⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact ⟨P, hP, List.contains_iff_mem.mp hcond.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at hcond; cases hcond.2⟩
  have hopp_M : ∀ P ∈ polys, ∀ i < P.length,
      ∃ Q ∈ polys, P.getD i 0 ∈ Q ∧ P.getD ((i + 1) % P.length) 0 ∈ Q ∧ P.getD ((i + 2) % P.length) 0 ∉ Q := by
    intro P hP i hi
    have h := List.all_eq_true.mp (List.all_eq_true.mp hoppOk P hP) i (List.mem_range.mpr hi)
    obtain ⟨Q, hQ, hcond⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact ⟨Q, hQ, List.contains_iff_mem.mp hcond.1.1, List.contains_iff_mem.mp hcond.1.2,
      fun hm => by rw [List.contains_iff_mem.mpr hm] at hcond; cases hcond.2⟩
  obtain ⟨hPoly, hFacets, hCard⟩ := M.isConvexPolytope_and_facets_of_poly polys hM_verts_nodup
    hM_tris hM_mani hM_span hpoly_valid_M hpoly_dist_M hsep_M
    (fun P hP => (hall_polys P hP).1)
    (fun P hP v hv => (hall_polys P hP).2.1 v (hM_len ▸ hv))
    (fun P hP => (hall_polys P hP).2.2.1)
    (fun P hP => (hall_polys P hP).2.2.2.1)
    (fun P hP => (hall_polys P hP).2.2.2.2)
    hopp_M
  -- Step 7: Assemble final counterexample & refute `IsNet (facets M.vertSet) φ`!
  refine ⟨M.vertSet, by rw [M.vertSet_card_of_distinct hM_dist, hM_len],
    M.isRationalPolytope_vertSet, hPoly, hCard,
    M.exists_connected_development_of_polyDualTree polys polyDualTree hM_verts_nodup
      hpoly_valid_M hFacets hPolyDualTree, fun φ ⟨hdev, hconn, hno⟩ => ?_⟩
  let Cf : Fin 4 → Finset (Finset E3) := fun k => ((caps k).map M.polyFinset).toFinset
  have hcaps_mem : ∀ (k : Fin 4) (P : List ℕ), P ∈ caps k → P ∈ polys := by
    intro k P hP; rw [hpolys_eq]; simp only [List.mem_append]
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl hP))
    · exact Or.inl (Or.inl (Or.inr hP))
    · exact Or.inl (Or.inr hP)
    · exact Or.inr hP
  have hpart_F : facets M.vertSet = Finset.univ.biUnion Cf := by
    rw [hFacets]; unfold IntMesh.polyFinsets
    rw [hpolys_eq, List.map_append, List.map_append, List.map_append,
      List.toFinset_append, List.toFinset_append, List.toFinset_append]
    ext A; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Cf]
    constructor
    · rintro (((h0 | h1) | h2) | h3)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    · rintro ⟨k, hk⟩; fin_cases k
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
  have hdisj_C : ∀ i j : Fin 4, i ≠ j → Disjoint (Cf i) (Cf j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro A hAi hAj
    obtain ⟨P1, hP1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hAi)
    obtain ⟨P2, hP2, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hAj)
    -- Locate distinct indices `idx1 ≠ idx2` in `polys = cap0G ++ cap1G ++ cap2Polys ++ cap3G`!
    have hidx_of : ∀ (k : Fin 4) (P : List ℕ), P ∈ caps k →
        ∃ idx : Fin polys.length, polys[idx] = P ∧
          (k = 0 → idx.val < cap0G.length) ∧
          (k = 1 → cap0G.length ≤ idx.val ∧ idx.val < cap0G.length + cap1G.length) ∧
          (k = 2 → cap0G.length + cap1G.length ≤ idx.val ∧ idx.val < cap0G.length + cap1G.length + cap2Polys.length) ∧
          (k = 3 → cap0G.length + cap1G.length + cap2Polys.length ≤ idx.val) := by
      intro k P hP
      have hcaps0 : caps 0 = cap0G := rfl
      have hcaps1 : caps 1 = cap1G := rfl
      have hcaps2 : caps 2 = cap2Polys := rfl
      have hcaps3 : caps 3 = cap3G := rfl
      rcases k with ⟨kv, hkv⟩
      interval_cases kv
      · change P ∈ cap0G at hP
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hP
        have hlenP : polys.length = cap0G.length + cap1G.length + cap2Polys.length + cap3G.length := by
          rw [hpolys_eq]; simp only [List.length_append]; rfl
        refine ⟨⟨r, by omega⟩, ?_, fun _ => hr, fun h => by have := congrArg Fin.val h; simp at this,
          fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
        dsimp only [Fin.getElem_fin]
        simp only [hpolys_eq, List.append_assoc]
        rw [List.getElem_append_left hr]
      · change P ∈ cap1G at hP
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hP
        have hlenP : polys.length = cap0G.length + cap1G.length + cap2Polys.length + cap3G.length := by
          rw [hpolys_eq]; simp only [List.length_append]; rfl
        refine ⟨⟨cap0G.length + r, by omega⟩, ?_,
          fun h => by have := congrArg Fin.val h; simp at this, fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩,
          fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
        have hlt1 : cap0G.length + r < (cap0G ++ cap1G).length := by simp only [List.length_append]; omega
        have hlt2 : cap0G.length + r < (cap0G ++ cap1G ++ cap2Polys).length := by simp only [List.length_append]; omega
        dsimp only [Fin.getElem_fin]
        simp only [hpolys_eq]
        rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
          List.getElem_append_right (by omega)]
        simp only [add_tsub_cancel_left]
      · change P ∈ cap2Polys at hP
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hP
        have hlenP : polys.length = cap0G.length + cap1G.length + cap2Polys.length + cap3G.length := by
          rw [hpolys_eq]; simp only [List.length_append]; rfl
        refine ⟨⟨cap0G.length + cap1G.length + r, by omega⟩, ?_,
          fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this,
          fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by have := congrArg Fin.val h; simp at this⟩
        have hlt2 : cap0G.length + cap1G.length + r < (cap0G ++ cap1G ++ cap2Polys).length := by
          simp only [List.length_append]; omega
        have hge2 : (cap0G ++ cap1G).length ≤ cap0G.length + cap1G.length + r := by
          simp only [List.length_append]; omega
        dsimp only [Fin.getElem_fin]
        simp only [hpolys_eq]
        rw [List.getElem_append_left hlt2, List.getElem_append_right hge2]
        simp only [List.length_append, add_tsub_cancel_left]
      · change P ∈ cap3G at hP
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hP
        have hlenP : polys.length = cap0G.length + cap1G.length + cap2Polys.length + cap3G.length := by
          rw [hpolys_eq]; simp only [List.length_append]; rfl
        refine ⟨⟨cap0G.length + cap1G.length + cap2Polys.length + r, by omega⟩, ?_,
          fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this,
          fun h => by have := congrArg Fin.val h; simp at this, fun _ => by dsimp only; omega⟩
        have hge3 : (cap0G ++ cap1G ++ cap2Polys).length ≤ cap0G.length + cap1G.length + cap2Polys.length + r := by
          simp only [List.length_append]; omega
        dsimp only [Fin.getElem_fin]
        simp only [hpolys_eq]
        rw [List.getElem_append_right hge3]
        simp only [List.length_append, add_tsub_cancel_left]; rfl
    obtain ⟨idx1, h1eq, h10, h11, h12, h13⟩ := hidx_of i P1 hP1
    obtain ⟨idx2, h2eq, h20, h21, h22, h23⟩ := hidx_of j P2 hP2
    have hidx_ne : idx1 ≠ idx2 := by
      intro he; subst he
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · have := h10 rfl; have := h21 rfl; omega
      · have := h10 rfl; have := h22 rfl; omega
      · have := h10 rfl; have := h23 rfl; omega
      · have := h11 rfl; have := h20 rfl; omega
      · exact hij rfl
      · have := h11 rfl; have := h22 rfl; omega
      · have := h11 rfl; have := h23 rfl; omega
      · have := h12 rfl; have := h20 rfl; omega
      · have := h12 rfl; have := h21 rfl; omega
      · exact hij rfl
      · have := h12 rfl; have := h23 rfl; omega
      · have := h13 rfl; have := h20 rfl; omega
      · have := h13 rfl; have := h21 rfl; omega
      · have := h13 rfl; have := h22 rfl; omega
      · exact hij rfl
    obtain ⟨v, hv1, hvnot2⟩ := hpoly_dist_M idx1 idx2 hidx_ne
    rw [h1eq] at hv1; rw [h2eq] at hvnot2
    have hv_lt := (hpoly_valid_M P1 (hcaps_mem i P1 hP1)).2.2 v hv1
    have hmem1 : M.pt v ∈ M.polyFinset P1 := (M.mem_polyFinset_iff hM_verts_nodup (hpoly_valid_M P1 (hcaps_mem i P1 hP1)).2.2 hv_lt).mpr hv1
    rw [← hEq, M.mem_polyFinset_iff hM_verts_nodup (hpoly_valid_M P2 (hcaps_mem j P2 hP2)).2.2 hv_lt] at hmem1
    exact hvnot2 hmem1
  have hne_C : ∀ i : Fin 4, (Cf i).Nonempty := by
    intro i
    have h0 : ∃ P, P ∈ cap0G := by
      cases h : cap0Polys with
      | nil => simp [h] at hcap0_ne
      | cons hd _ => exact ⟨mapCapPolyFin vmap0 hd, List.mem_map_of_mem (by simp [h])⟩
    have h2 : ∃ P, P ∈ cap2Polys := by
      cases h : cap2Polys with | nil => simp [h] at hcap2_ne | cons hd _ => exact ⟨hd, by simp⟩
    have hex : ∃ P, P ∈ caps i := by
      fin_cases i
      · exact h0
      · obtain ⟨P, hP⟩ := h0; exact ⟨mapPolyFin rhoPerm P, List.mem_map_of_mem hP⟩
      · exact h2
      · obtain ⟨P, hP⟩ := h2; exact ⟨mapPolyFin rhoPerm P, List.mem_map_of_mem hP⟩
    obtain ⟨P, hP⟩ := hex
    exact ⟨M.polyFinset P, List.mem_toFinset.mpr (List.mem_map_of_mem hP)⟩
  have hedge_C : ∀ i j : Fin 4, i < j →
      ∃ A B : Finset E3, ∀ a ∈ Cf i, ∀ b ∈ Cf j, Hinged φ a b → a = A ∧ b = B := by
    intro i j hij
    have hat := List.all_eq_true.mp (List.all_eq_true.mp hseamOk i (List.mem_finRange i)) j (List.mem_finRange j)
    have hlt : i.val < j.val := hij
    simp only [hlt, ↓reduceIte] at hat
    unfold checkAtMostOneSharedPolyEdgePair at hat
    set pairs := (caps i).flatMap fun p1 => ((caps j).filter fun p2 => sharesPolyEdgeIdx p1 p2).map fun p2 => (p1, p2)
    have hlen : pairs.length ≤ 1 := of_decide_eq_true hat
    cases hp : pairs with
    | nil =>
      refine ⟨∅, ∅, fun a ha b hb hhing => ?_⟩
      obtain ⟨P1, hP1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨P2, hP2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      have hsh := sharesPolyEdgeIdx_of_hinged hM_verts_nodup
        (hpoly_valid_M P1 (hcaps_mem i P1 hP1)).2.2 (hpoly_valid_M P2 (hcaps_mem j P2 hP2)).2.2 hhing
      have hmem : (P1, P2) ∈ pairs := List.mem_flatMap.mpr
        ⟨P1, hP1, List.mem_map.mpr ⟨P2, List.mem_filter.mpr ⟨hP2, hsh⟩, rfl⟩⟩
      rw [hp] at hmem; cases hmem
    | cons hd tl =>
      cases tl with
      | cons _ _ => rw [hp] at hlen; simp at hlen
      | nil =>
        refine ⟨M.polyFinset hd.1, M.polyFinset hd.2, fun a ha b hb hhing => ?_⟩
        obtain ⟨P1, hP1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        obtain ⟨P2, hP2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
        have hsh := sharesPolyEdgeIdx_of_hinged hM_verts_nodup
          (hpoly_valid_M P1 (hcaps_mem i P1 hP1)).2.2 (hpoly_valid_M P2 (hcaps_mem j P2 hP2)).2.2 hhing
        have hmem : (P1, P2) ∈ pairs := List.mem_flatMap.mpr
          ⟨P1, hP1, List.mem_map.mpr ⟨P2, List.mem_filter.mpr ⟨hP2, hsh⟩, rfl⟩⟩
        rw [hp] at hmem
        have heq := List.mem_singleton.mp hmem
        exact ⟨congrArg (fun x => M.polyFinset x.1) heq, congrArg (fun x => M.polyFinset x.2) heq⟩
  have h02_C : ∀ a ∈ Cf 0, ∀ b ∈ Cf 2, Hinged φ a b → a = M.polyFinset g2Poly ∧ b = M.polyFinset w2Poly := by
    intro a ha b hb hhing
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨P2, hP2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    have hsh := sharesPolyEdgeIdx_of_hinged hM_verts_nodup
      (hpoly_valid_M P0 (hcaps_mem 0 P0 hP0)).2.2 (hpoly_valid_M P2 (hcaps_mem 2 P2 hP2)).2.2 hhing
    have h := List.all_eq_true.mp (List.all_eq_true.mp hs02Ok P0 hP0) P2 hP2
    simp only [hsh, ↓reduceIte, Bool.and_eq_true] at h
    exact ⟨polyFinset_eq_of_samePolyNat M h.1, polyFinset_eq_of_samePolyNat M h.2⟩
  have h13_C : ∀ a ∈ Cf 1, ∀ b ∈ Cf 3, Hinged φ a b → a = M.polyFinset g3Poly ∧ b = M.polyFinset w3Poly := by
    intro a ha b hb hhing
    obtain ⟨P1, hP1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨P3, hP3, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    have hsh := sharesPolyEdgeIdx_of_hinged hM_verts_nodup
      (hpoly_valid_M P1 (hcaps_mem 1 P1 hP1)).2.2 (hpoly_valid_M P3 (hcaps_mem 3 P3 hP3)).2.2 hhing
    have h := List.all_eq_true.mp (List.all_eq_true.mp hs13Ok P1 hP1) P3 hP3
    simp only [hsh, ↓reduceIte, Bool.and_eq_true] at h
    exact ⟨polyFinset_eq_of_samePolyNat M h.1, polyFinset_eq_of_samePolyNat M h.2⟩
  have hw2_mem : M.polyFinset w2Poly ∈ Cf 2 :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hw2_in))
  have hw3_mem : M.polyFinset w3Poly ∈ Cf 3 :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem (List.contains_iff_mem.mp hw2_in)))
  -- Apply the 2-Strong + 2-Weak Counting Theorem to the 78 polygonal facets!
  have hfour := two_strong_two_weak_exists_connected (facets M.vertSet) Cf φ
    hpart_F hdisj_C hne_C hconn hedge_C (M.polyFinset g2Poly) (M.polyFinset w2Poly)
    (M.polyFinset g3Poly) (M.polyFinset w3Poly) hw2_mem hw3_mem h02_C h13_C
  have hsub_F : ∀ {S : Finset (Finset E3)}, S ⊆ facets M.vertSet → IsConnected S φ → IsNet S φ := by
    intro S hS hSc
    refine ⟨fun T hT => hdev T (hS hT), hSc, fun ⟨T1, hT1, T2, hT2, hne, hinter⟩ =>
      hno ⟨T1, hS hT1, T2, hS hT2, hne, hinter⟩⟩
  have hCf_sub : ∀ k : Fin 4, Cf k ⊆ facets M.vertSet := fun k => by
    rw [hpart_F]; exact Finset.subset_biUnion_of_mem Cf (Finset.mem_univ k)
  have hcaps0 : caps 0 = cap0G := rfl
  have hcaps1 : caps 1 = cap1G := rfl
  have hcaps2 : caps 2 = cap2Polys := rfl
  have hcaps3 : caps 3 = cap3G := rfl
  have hCf0_eq : Cf 0 = capPolyFinsets (fun v =>
      CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR) cap0Polys := by
    ext A; simp only [Cf, hcaps0, cap0G, capPolyFinsets, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨Pl, hPl, rfl⟩, rfl⟩
      refine ⟨Pl, hPl, ?_⟩
      unfold capPolyFinset IntMesh.polyFinset mapCapPolyFin
      rw [List.map_map]; congr 1; apply List.map_congr_left
      intro v _; simp only [Function.comp_apply, hM_pt_eq _ (vmap0 v).isLt, hpts_cap0_embed]
    · rintro ⟨Pl, hPl, rfl⟩
      refine ⟨mapCapPolyFin vmap0 Pl, ⟨Pl, hPl, rfl⟩, ?_⟩
      unfold capPolyFinset IntMesh.polyFinset mapCapPolyFin
      rw [List.map_map]; congr 1; apply List.map_congr_left
      intro v _; simp only [Function.comp_apply, hM_pt_eq _ (vmap0 v).isLt, hpts_cap0_embed]
  have hiso_polyFinset : ∀ P : List ℕ, (∀ v ∈ P, v < nV) →
      (M.polyFinset P).image iso = M.polyFinset (mapPolyFin rhoPerm P) := by
    intro P hbd
    unfold IntMesh.polyFinset mapPolyFin
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hlt := hbd v hv
      refine ⟨(rhoPerm ⟨v, hlt⟩).val, ⟨v, hv, by simp [hlt]⟩, ?_⟩
      rw [hM_pt_eq _ (rhoPerm ⟨v, hlt⟩).isLt, hM_pt_eq _ hlt, hiso_pts]
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hlt := hbd v hv
      refine ⟨M.pt v, ⟨v, hv, rfl⟩, ?_⟩
      simp only [dite_eq_left_of_eq_true (eq_true hlt)]
      rw [hM_pt_eq _ (rhoPerm ⟨v, hlt⟩).isLt, hM_pt_eq _ hlt, hiso_pts]
  have hCf1_eq : Cf 1 = (Cf 0).image (Finset.image iso) := by
    ext A; simp only [Cf, hcaps1, hcaps0, cap1G, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨P0, hP0, rfl⟩, rfl⟩
      have hbd0 := (hpoly_valid_nV P0 (hcaps_mem 0 P0 hP0)).2.2
      exact ⟨M.polyFinset P0, ⟨P0, hP0, rfl⟩, hiso_polyFinset P0 hbd0⟩
    · rintro ⟨_, ⟨P0, hP0, rfl⟩, rfl⟩
      have hbd0 := (hpoly_valid_nV P0 (hcaps_mem 0 P0 hP0)).2.2
      exact ⟨mapPolyFin rhoPerm P0, ⟨P0, hP0, rfl⟩, (hiso_polyFinset P0 hbd0).symm⟩
  have hW2_eq : insert (M.polyFinset g2Poly) (Cf 2) =
      capPolyFinsets (fun v => pts s (vmapW2 v)) cw2Polys := by
    have hcw1 := List.all_eq_true.mp hcw2Ok.1
    have hcw2 := List.all_eq_true.mp hcw2Ok.2
    ext A
    simp only [Finset.mem_insert, Cf, hcaps2, capPolyFinsets, List.mem_toFinset, List.mem_map]
    constructor
    · intro hA
      have hmem_t : ∃ P ∈ g2Poly :: cap2Polys, M.polyFinset P = A := by
        rcases hA with rfl | ⟨P, hP, rfl⟩
        · exact ⟨g2Poly, List.mem_cons_self .., rfl⟩
        · exact ⟨P, List.mem_cons_of_mem _ hP, rfl⟩
      obtain ⟨P, hP, rfl⟩ := hmem_t
      obtain ⟨Q, hQ, hsame⟩ := List.any_eq_true.mp (hcw2 P hP)
      obtain ⟨Ql, hQl, rfl⟩ := List.mem_map.mp hQ
      refine ⟨Ql, hQl, ?_⟩
      rw [polyFinset_eq_of_samePolyNat M hsame]
      unfold capPolyFinset IntMesh.polyFinset mapCapPolyFin
      rw [List.map_map]; congr 1; apply List.map_congr_left
      intro v _; simp only [Function.comp_apply, hM_pt_eq _ (vmapW2 v).isLt]
    · rintro ⟨Ql, hQl, rfl⟩
      obtain ⟨P, hP, hsame⟩ := List.any_eq_true.mp (hcw1 (mapCapPolyFin vmapW2 Ql) (List.mem_map_of_mem hQl))
      have hEq : capPolyFinset (fun v => pts s (vmapW2 v)) Ql = M.polyFinset P := by
        rw [← polyFinset_eq_of_samePolyNat M hsame]
        unfold capPolyFinset IntMesh.polyFinset mapCapPolyFin
        rw [List.map_map]; congr 1; apply List.map_congr_left
        intro v _; simp only [Function.comp_apply, hM_pt_eq _ (vmapW2 v).isLt]
      rw [hEq]
      rcases List.mem_cons.mp hP with rfl | hP2
      · exact Or.inl rfl
      · exact Or.inr ⟨P, hP2, rfl⟩
  have hW3_eq : insert (M.polyFinset g3Poly) (Cf 3) =
      (insert (M.polyFinset g2Poly) (Cf 2)).image (Finset.image iso) := by
    have hbd_g2 := (hpoly_valid_nV g2Poly (hcaps_mem 0 g2Poly (List.contains_iff_mem.mp hg2_in))).2.2
    ext A; simp only [Finset.mem_insert, Finset.mem_image, Cf, hcaps3, hcaps2, cap3G, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (rfl | ⟨_, ⟨P2, hP2, rfl⟩, rfl⟩)
      · exact ⟨M.polyFinset g2Poly, Or.inl rfl, hiso_polyFinset g2Poly hbd_g2⟩
      · have hbd2 := (hpoly_valid_nV P2 (hcaps_mem 2 P2 hP2)).2.2
        exact ⟨M.polyFinset P2, Or.inr ⟨P2, hP2, rfl⟩, hiso_polyFinset P2 hbd2⟩
    · rintro ⟨_, rfl | ⟨P2, hP2, rfl⟩, rfl⟩
      · exact Or.inl (hiso_polyFinset g2Poly hbd_g2)
      · have hbd2 := (hpoly_valid_nV P2 (hcaps_mem 2 P2 hP2)).2.2
        exact Or.inr ⟨mapPolyFin rhoPerm P2, ⟨P2, hP2, rfl⟩, (hiso_polyFinset P2 hbd2).symm⟩
  rcases hfour with hc0 | hc1 | hcw2 | hcw3
  · exact hcap0_no s hs_pos hs_le_s φ (hCf0_eq ▸ hsub_F (hCf_sub 0) hc0)
  · have hsub1 : (Cf 0).image (Finset.image iso) ⊆ facets M.vertSet := hCf1_eq ▸ hCf_sub 1
    exact hcap0_no s hs_pos hs_le_s (pullbackDev iso φ)
      ⟨pullbackDev_isDevelopment iso (hCf0_eq ▸ hsub1) hdev,
       pullbackDev_isConnected iso (by rw [← hCf0_eq, ← hCf1_eq]; exact hc1),
       fun hov => hno (pullbackDev_overlaps_imp iso (hCf0_eq ▸ hsub1) hov)⟩
  · have hsubW2 : insert (M.polyFinset g2Poly) (Cf 2) ⊆ facets M.vertSet :=
      Finset.insert_subset_iff.mpr ⟨hCf_sub 0 (List.mem_toFinset.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hg2_in))), hCf_sub 2⟩
    exact hweak2_no s hs_nn hs_le_w φ (hW2_eq ▸ hsub_F hsubW2 hcw2)
  · have hsubW3 : insert (M.polyFinset g3Poly) (Cf 3) ⊆ facets M.vertSet :=
      Finset.insert_subset_iff.mpr ⟨hCf_sub 1 (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem (List.contains_iff_mem.mp hg2_in)))), hCf_sub 3⟩
    have hsub3 : (insert (M.polyFinset g2Poly) (Cf 2)).image (Finset.image iso) ⊆ facets M.vertSet :=
      hW3_eq ▸ hsubW3
    exact hweak2_no s hs_nn hs_le_w (pullbackDev iso φ)
      ⟨pullbackDev_isDevelopment iso (hW2_eq ▸ hsub3) hdev,
       pullbackDev_isConnected iso (by rw [← hW2_eq, ← hW3_eq]; exact hcw3),
       fun hov => hno (pullbackDev_overlaps_imp iso (hW2_eq ▸ hsub3) hov)⟩

/-- Prove `CapPolysPlanarConvex` on `cw2Polys = [g2] ++ cap2` for ALL `s : ℝ` directly from the
pure-kernel checks `hHalfTurn`, `hWeak2Const`, `hCap0Geom`, `hWeak2Copl`, `hWeak2Conv`! -/
theorem capPolysPlanarConvex_cw2_of_checks {P nV : ℕ}
    (C0 CW2 : CapComplex)
    (PR0 : Fin C0.n → RawRat × RawRat) (ZR0 : Fin C0.n → RawRat)
    (hden0 : checkRawDenPos PR0 ZR0 = true)
    (vmap0 : Fin C0.n → Fin nV) (vmapW2 : Fin CW2.n → Fin nV)
    (cap0Z : Fin nV → RawRat)
    (mR uR q0R : RawRat3) (invU2 : RawRat)
    (pts0R : Fin nV → RawRat3) (pts0I : Fin nV → Pt3I P) (q0I : Pt3I P)
    (rhoPerm : Fin nV → Fin nV)
    (cap0Polys : List (List (Fin C0.n)))
    (polyGrad0 : Fin cap0Polys.length → RawRat × RawRat)
    (cap2Polys : List (List ℕ))
    (cw2Polys : List (List (Fin CW2.n)))
    (hHalfTurn : checkHalfTurnAndCap0Data C0 PR0 ZR0 vmap0 cap0Z mR uR q0R invU2 pts0R pts0I q0I rhoPerm = true)
    (hWeak2Const : checkWeak2Const cap2Polys cap0Z rhoPerm = true)
    (hCap0Geom : checkCap0PolysGeomRaw C0 PR0 ZR0 cap0Polys polyGrad0 = true)
    (hWeak2Copl : checkWeak2PolyCoplRaw cap2Polys pts0R = true)
    (hWeak2Conv : checkWeak2PolyConvexIval nV cap2Polys pts0I q0I = true)
    (hCap0Ne : 0 < cap0Polys.length)
    (hMapEq : (cw2Polys.map (mapCapPolyFin vmapW2) ==
      (mapCapPolyFin vmap0 (cap0Polys[0]'hCap0Ne)) :: cap2Polys) = true)
    (s : ℝ) :
    CapPolysPlanarConvex (fun v =>
      let j := vmapW2 v
      (pts0R j).toE3 + (s * (cap0Z j).toR) • mkE3 0 0 1 +
        (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 (mkE3 0 0 1)) cw2Polys := by
  let ptsG : Fin nV → E3 := fun j =>
    (pts0R j).toE3 + (s * (cap0Z j).toR) • mkE3 0 0 1 +
      (s * (cap0Z (rhoPerm j)).toR) • halfTurnLin uR.toE3 (mkE3 0 0 1)
  unfold checkHalfTurnAndCap0Data at hHalfTurn
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hHalfTurn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hAllVerts⟩, hCap0Match⟩, _⟩ := hHalfTurn
  have hpts_mem0 : ∀ j : Fin nV, Mem3 P (pts0R j).toE3 (pts0I j) := fun j =>
    mem3_of_checkRawRat3MemIval (hAllVerts j (List.mem_finRange j)).1.1.2
  have hpts_cap0_embed : ∀ v : Fin C0.n,
      ptsG (vmap0 v) = CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR0 v)) (ZR0 v).toR := by
    intro v
    have hv := hCap0Match v (List.mem_finRange v)
    have hx := RawRat.eqB_sound hv.1.1.1.1
    have hy := RawRat.eqB_sound hv.1.1.1.2
    have hz0 := RawRat.eqB_sound hv.1.1.2
    have hcz := RawRat.eqB_sound hv.1.2
    have hczr := RawRat.eqB_sound hv.2
    have h01 : RawRat.toR (0, 1) = (0 : ℝ) := by simp [RawRat.toR]
    rw [h01] at hz0 hczr
    rw [E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [ptsG, hcz, hczr, hx, hy, hz0, RawRat3.toE3_zero, RawRat3.toE3_one, RawRat3.toE3_two,
        CapFrame.vertical, CapFrame.embed, anisoRawToE2, e₃,
        mkE2_apply_zero, mkE2_apply_one, mkE3_zero, mkE3_one, mkE3_two]
  have hmap := beq_iff_eq.mp hMapEq
  have hlen_cw2 : cw2Polys.length = cap2Polys.length + 1 := by
    have := congrArg List.length hmap; simp at this; omega
  intro ⟨pi, hpi⟩ h3
  dsimp only [Fin.getElem_fin] at h3 ⊢
  cases pi with
  | zero =>
    have h0eq : mapCapPolyFin vmapW2 (cw2Polys[0]'hpi) = mapCapPolyFin vmap0 (cap0Polys[0]'hCap0Ne) := by
      have := congrArg (fun l => l[0]?) hmap
      simp [List.getElem?_eq_getElem hpi] at this
      exact this
    have hlen0 : (cw2Polys[0]'hpi).length = (cap0Polys[0]'hCap0Ne).length := by
      have := congrArg List.length h0eq; simp [mapCapPolyFin] at this; exact this
    have hget0 : ∀ i (hi : i < (cw2Polys[0]'hpi).length),
        vmapW2 ((cw2Polys[0]'hpi)[i]'hi) = vmap0 ((cap0Polys[0]'hCap0Ne)[i]'(hlen0 ▸ hi)) := by
      intro i hi
      have := congrArg (fun l => l[i]?) h0eq
      simp [mapCapPolyFin, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen0 ▸ hi)] at this
      exact Fin.ext this
    have hc0 := capPolysPlanarConvex_of_checkCap0PolysGeomRaw hden0 polyGrad0 hCap0Geom s ⟨0, hCap0Ne⟩ (hlen0 ▸ h3)
    obtain ⟨n, hn_ne, hcopl0, hpos0⟩ := hc0
    refine ⟨n, hn_ne, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      change inner ℝ n (ptsG (vmapW2 ((cw2Polys[0]'hpi)[i]'hi)) - ptsG (vmapW2 ((cw2Polys[0]'hpi)[0]'(by omega)))) = 0
      rw [hget0 i hi, hget0 0 (by omega), hpts_cap0_embed, hpts_cap0_embed]
      exact hcopl0 _ (List.getElem_mem _)
    · intro a b ha hab hb
      change (0 : ℝ) < inner ℝ n (crossR
        (ptsG (vmapW2 ((cw2Polys[0]'hpi)[a]'(lt_trans hab hb))) - ptsG (vmapW2 ((cw2Polys[0]'hpi)[0]'(by omega))))
        (ptsG (vmapW2 ((cw2Polys[0]'hpi)[b]'hb)) - ptsG (vmapW2 ((cw2Polys[0]'hpi)[0]'(by omega)))))
      rw [hget0 0 (by omega), hget0 a (lt_trans hab hb), hget0 b hb,
        hpts_cap0_embed, hpts_cap0_embed, hpts_cap0_embed]
      exact hpos0 a b ha hab (hlen0 ▸ hb)
  | succ k =>
    have hk_lt : k < cap2Polys.length := by omega
    have hkeq : mapCapPolyFin vmapW2 (cw2Polys[k + 1]'hpi) = cap2Polys[k]'hk_lt := by
      have := congrArg (fun l => l[k + 1]?) hmap
      simp [List.getElem?_eq_getElem hpi, List.getElem?_eq_getElem hk_lt] at this
      exact this
    have hlenk : (cw2Polys[k + 1]'hpi).length = (cap2Polys[k]'hk_lt).length := by
      have := congrArg List.length hkeq; simp [mapCapPolyFin] at this; exact this
    have hgetk : ∀ i (hi : i < (cw2Polys[k + 1]'hpi).length),
        (vmapW2 ((cw2Polys[k + 1]'hpi)[i]'hi)).val = (cap2Polys[k]'hk_lt)[i]'(hlenk ▸ hi) := by
      intro i hi
      have := congrArg (fun l => l[i]?) hkeq
      simp [mapCapPolyFin, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenk ▸ hi)] at this
      exact this
    have hconst : ∀ i (hi : i < (cw2Polys[k + 1]'hpi).length),
        ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[i]'hi)) = (pts0R (vmapW2 ((cw2Polys[k + 1]'hpi)[i]'hi))).toE3 := by
      intro i hi
      unfold checkWeak2Const at hWeak2Const
      have hmem : (vmapW2 ((cw2Polys[k + 1]'hpi)[i]'hi)).val ∈ cap2Polys[k]'hk_lt := by
        rw [hgetk i hi]; exact List.getElem_mem _
      have hc := List.all_eq_true.mp (List.all_eq_true.mp hWeak2Const _ (List.getElem_mem hk_lt)) _ hmem
      rw [dite_eq_left_of_eq_true (eq_true (vmapW2 _).isLt), Bool.and_eq_true] at hc
      have h1 := RawRat.eqB_sound hc.1; have h2 := RawRat.eqB_sound hc.2
      have h01 : RawRat.toR (0, 1) = (0 : ℝ) := by simp [RawRat.toR]
      rw [h01] at h1 h2
      simp [ptsG, h1, h2]
    let poly := cap2Polys[k]'hk_lt
    have h3p : 3 ≤ poly.length := hlenk ▸ h3
    have hb0 : poly[0] < nV := by rw [← hgetk 0 (by omega)]; exact (vmapW2 _).isLt
    have hb1 : poly[1] < nV := by rw [← hgetk 1 (by omega)]; exact (vmapW2 _).isLt
    have hb2 : poly[2] < nV := by rw [← hgetk 2 (by omega)]; exact (vmapW2 _).isLt
    set p0 := (pts0R ⟨poly[0], hb0⟩).toE3
    set n0 := crossR ((pts0R ⟨poly[1], hb1⟩).toE3 - p0) ((pts0R ⟨poly[2], hb2⟩).toE3 - p0)
    have hfin_eq : ∀ i (hi : i < (cw2Polys[k + 1]'hpi).length) (hlt : poly[i]'(hlenk ▸ hi) < nV),
        vmapW2 ((cw2Polys[k + 1]'hpi)[i]'hi) = ⟨poly[i]'(hlenk ▸ hi), hlt⟩ := fun i hi _ =>
      Fin.ext (hgetk i hi)
    have hfan_pos : ∀ a b : ℕ, 1 ≤ a → (hab : a < b) → (hb : b < (cw2Polys[k + 1]'hpi).length) →
        (0 : ℝ) < inner ℝ n0 (crossR
          (ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[a]'(lt_trans hab hb))) - ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[0]'(by omega))))
          (ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[b]'hb)) - ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[0]'(by omega))))) := by
      intro a b ha hab hb
      have hba : poly[a]'(hlenk ▸ lt_trans hab hb) < nV := by rw [← hgetk a (lt_trans hab hb)]; exact (vmapW2 _).isLt
      have hbb : poly[b]'(hlenk ▸ hb) < nV := by rw [← hgetk b hb]; exact (vmapW2 _).isLt
      rw [hconst a (lt_trans hab hb), hconst b hb, hconst 0 (by omega),
        hfin_eq a (lt_trans hab hb) hba, hfin_eq b hb hbb, hfin_eq 0 (by omega) hb0]
      unfold checkWeak2PolyConvexIval at hWeak2Conv
      have hck := List.all_eq_true.mp hWeak2Conv poly (List.getElem_mem hk_lt)
      dsimp only at hck
      rw [dite_eq_left_of_eq_true (eq_true h3p), dite_eq_left_of_eq_true (eq_true ⟨hb0, hb1, hb2⟩)] at hck
      simp only [Bool.and_eq_true, List.all_eq_true] at hck
      have hf := hck.1.2 a (List.mem_range.mpr (hlenk ▸ lt_trans hab hb)) b (List.mem_range.mpr (hlenk ▸ hb))
      rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hab, hlenk ▸ hb⟩),
        dite_eq_left_of_eq_true (eq_true ⟨hba, hbb⟩), decide_eq_true_eq] at hf
      have hn0_m := mem3_cross (mem3_sub (hpts_mem0 ⟨poly[1], hb1⟩) (hpts_mem0 ⟨poly[0], hb0⟩))
        (mem3_sub (hpts_mem0 ⟨poly[2], hb2⟩) (hpts_mem0 ⟨poly[0], hb0⟩))
      exact (mem_dot3I hn0_m (mem3_cross (mem3_sub (hpts_mem0 ⟨poly[a]'(hlenk ▸ lt_trans hab hb), hba⟩) (hpts_mem0 ⟨poly[0], hb0⟩))
        (mem3_sub (hpts_mem0 ⟨poly[b]'(hlenk ▸ hb), hbb⟩) (hpts_mem0 ⟨poly[0], hb0⟩)))).pos_of_lo_pos hf
    have hn0_ne : n0 ≠ 0 := by
      intro h0
      have hp := hfan_pos 1 2 le_rfl (by omega) (by omega)
      rw [h0, inner_zero_left] at hp; exact lt_irrefl 0 hp
    refine ⟨n0, hn0_ne, ?_, hfan_pos⟩
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hbi : poly[i]'(hlenk ▸ hi) < nV := by rw [← hgetk i hi]; exact (vmapW2 _).isLt
    change inner ℝ n0 (ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[i]'hi)) - ptsG (vmapW2 ((cw2Polys[k + 1]'hpi)[0]'(by omega)))) = 0
    rw [hconst i hi, hconst 0 (by omega), hfin_eq i hi hbi, hfin_eq 0 (by omega) hb0]
    unfold checkWeak2PolyCoplRaw at hWeak2Copl
    have hcp := List.all_eq_true.mp hWeak2Copl poly (List.getElem_mem hk_lt)
    dsimp only at hcp
    rw [dite_eq_left_of_eq_true (eq_true h3p), dite_eq_left_of_eq_true (eq_true ⟨hb0, hb1, hb2⟩)] at hcp
    have hcv := List.all_eq_true.mp hcp (poly[i]'(hlenk ▸ hi)) (List.getElem_mem _)
    rw [dite_eq_left_of_eq_true (eq_true hbi)] at hcv
    have hR := RawRat.eqB_sound hcv
    have hd0 := (hAllVerts ⟨poly[0], hb0⟩ (List.mem_finRange _)).1.1.1.1
    have hd1 := (hAllVerts ⟨poly[1], hb1⟩ (List.mem_finRange _)).1.1.1.1
    have hd2 := (hAllVerts ⟨poly[2], hb2⟩ (List.mem_finRange _)).1.1.1.1
    have hdi := (hAllVerts ⟨poly[i]'(hlenk ▸ hi), hbi⟩ (List.mem_finRange _)).1.1.1.1
    rw [RawRat3.dot_toR (RawRat3.cross_denPos (RawRat3.sub_denPos hd1 hd0) (RawRat3.sub_denPos hd2 hd0))
          (RawRat3.sub_denPos hdi hd0),
        RawRat3.cross_toE3 (RawRat3.sub_denPos hd1 hd0) (RawRat3.sub_denPos hd2 hd0),
        RawRat3.sub_toE3 hd1 hd0, RawRat3.sub_toE3 hd2 hd0, RawRat3.sub_toE3 hdi hd0] at hR
    simpa [RawRat.toR] using hR

end Durer.AsymptoticCapBridge

end
