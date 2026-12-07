module

public import Durer.AsymptoticCapBridge
public import Durer.Interval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Large Regular-Tetrahedron Asymptotic Bridge (`Durer.AsymptoticCapBridge.LargeTetBridge`)

Provides two reusable geometric speedups for large `V_4`-symmetric 4-cap regular tetrahedra
(such as the `2,116v / 4,228f` `151.8474°` `SNSF-Q86` champion):

1. **Discrete Local-to-Global Concavity Theorem (`checkBaryCap0LocalRaw_sound`):**
   Certifies global strict concavity (`∀ i q, q ∉ face i → baryDet3 f_i q < 0`, `O(|F|·|V|)` pairs)
   from ONLY the `O(|E|)` local interior-edge strict-concavity inequalities plus a pure-kernel
   oriented-triangulation edge-cancellation check (reducing `558,096` 466-bit 3D determinants down
   to `3,168` edge checks!).
2. **Asymptotic `h → 0⁺` Regular-Tetrahedron Master Theorem with `MaxFaceAngleLT`
   (`regTet_asymptotic_counterexample_with_angle`):**
   Extends `regTet_asymptotic_counterexample` to simultaneously certify
   `MaxFaceAngleLT (faces S) θ` from a flat (`h = 0`) zero-GCD `RawRat` cosine check on `cap0`
   via continuity of `InnerProductGeometry.angle` as `h → 0⁺` and `V_4` isometry invariance,
   together with verified interval-arithmetic bounds `cos_152_deg_le` and `cos_15185_deg_le`.
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge Durer.Interval

/-! ## Section 1: Discrete Local-to-Global Concavity Theorem -/

section LocalToGlobalConcavity

/-- Forward directed edges `(a, b), (b, c), (c, a)` of a `CapComplex` as `ℕ × ℕ` pairs. -/
@[expose] def capFwdEdgesNat (C0 : CapComplex) : List (ℕ × ℕ) :=
  C0.faces.flatMap fun (a, b, c) => [(a.val, b.val), (b.val, c.val), (c.val, a.val)]

/-- Reverse directed edges `(b, a), (c, b), (a, c)` of a `CapComplex` as `ℕ × ℕ` pairs. -/
@[expose] def capRevEdgesNat (C0 : CapComplex) : List (ℕ × ℕ) :=
  C0.faces.flatMap fun (a, b, c) => [(b.val, a.val), (c.val, b.val), (a.val, c.val)]

/-- Pure-kernel check that `C0` is a valid oriented triangulation of the 3-rim triangle `(0, 1, 2)`:
all directed edges are distinct, interior directed edges pair oppositely, the 3 unmatched boundary
edges are `(0, 1), (1, 2), (2, 0)`, every vertex belongs to at least one face, and every non-rim
directed face edge `(u, v)` lies in `nbrs u`. -/
@[expose] def checkCapTriangulationMesh (C0 : CapComplex) (nbrs : Fin C0.n → List (Fin C0.n)) : Bool :=
  let fwd := capFwdEdgesNat C0
  let rev := capRevEdgesNat C0
  let sFwd := msort lePairNat (fwd ++ [(1, 0), (2, 1), (0, 2)])
  let sRev := msort lePairNat (rev ++ [(0, 1), (1, 2), (2, 0)])
  let vertCov := checkMinDegree C0.n (C0.faces.map fun (a, b, c) => (a.val, b.val, c.val)) 1
  let nbrCov := C0.faces.all fun (a, b, c) =>
    let ok (u v : Fin C0.n) : Bool :=
      (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 0) ||
      (nbrs u).contains v
    ok a b && ok b c && ok c a
  (C0.nRim == 3) &&
  isStrictlySorted ltPairNat sFwd &&
  (sFwd == sRev) &&
  vertCov &&
  nbrCov

/-- Pure-kernel `O(|E|)` check of local strict concavity across every directed interior edge
`(u, v)` (`v ∈ nbrs u`), checking that the opposite vertex `d = succInFace (leftF v u) u` of the
adjacent face `leftF v u` lies strictly below the plane of `leftF u v`. -/
@[expose] def checkLocalConcaveRaw (C0 : CapComplex)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length) : Bool :=
  (List.finRange C0.n).all fun u =>
    (nbrs u).all fun v =>
      let f1 := C0.faces[leftF u v]
      let f2 := C0.faces[leftF v u]
      let d := succInFace f2 u
      (RawRat.neg (baryDet3Raw (baryR f1.1) (ZR f1.1) (baryR f1.2.1) (ZR f1.2.1)
        (baryR f1.2.2) (ZR f1.2.2) (baryR d) (ZR d))).pos

/-- Fast `O(|V| + |F| + |E|)` zero-GCD check of all barycentric + local-concavity hypotheses
for a 3-rim regular-tetrahedron cap (avoiding the `O(|F|·|V|)` quadratic concavity loop!). -/
@[expose] def checkBaryCap0LocalRaw (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length) : Bool :=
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
  let ccwOk := (List.finRange C0.faces.length).all fun i =>
    (baryDet2Raw (baryR C0.faces[i].1) (baryR C0.faces[i].2.1) (baryR C0.faces[i].2.2)).pos
  denOk && rimOk && sumOk && intOk && ccwOk &&
    checkCapTriangulationMesh C0 nbrs &&
    checkLeftF C0 nbrs leftF &&
    checkLocalConcaveRaw C0 baryR ZR nbrs leftF

/-! ### Helper 2D Geometry for the Local-to-Global Concavity Proof -/

private abbrev P2 := ℝ × ℝ

private def detP (a b c : P2) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def baryP2 (b : ℚ × ℚ × ℚ) : P2 := ((b.2.1 : ℝ), (b.2.2 : ℝ))

private def inTriOpenP (a b c x : P2) : Prop :=
  0 < detP a b x ∧ 0 < detP b c x ∧ 0 < detP c a x

private def inTriClosedP (a b c x : P2) : Prop :=
  0 ≤ detP a b x ∧ 0 ≤ detP b c x ∧ 0 ≤ detP c a x

private noncomputable def planeEval (a : P2) (za : ℝ) (b : P2) (zb : ℝ) (c : P2) (zc : ℝ) (x : P2) : ℝ :=
  (detP b c x * za + detP c a x * zb + detP a b x * zc) / detP a b c

private lemma detP_swap (a b x : P2) : detP b a x = -detP a b x := by
  unfold detP; ring

private lemma detP_cyc (a b c : P2) : detP b c a = detP a b c := by
  unfold detP; ring

private lemma detP_cyc2 (a b c : P2) : detP c a b = detP a b c := by
  unfold detP; ring

private lemma detP_two_zero_eq {p1 p2 p3 y : P2}
    (hDne : detP p1 p2 p3 ≠ 0) (h01 : detP p1 p2 y = 0) (h02 : detP p2 p3 y = 0) :
    y = p2 := by
  have hid1 : detP p1 p2 p3 * (y.1 - p2.1) = 0 := by
    unfold detP at h01 h02 ⊢
    linear_combination (p3.1 - p2.1) * h01 - (p2.1 - p1.1) * h02
  have hid2 : detP p1 p2 p3 * (y.2 - p2.2) = 0 := by
    unfold detP at h01 h02 ⊢
    linear_combination (p3.2 - p2.2) * h01 - (p2.2 - p1.2) * h02
  exact Prod.ext (by linarith [(mul_eq_zero.mp hid1).resolve_left hDne])
    (by linarith [(mul_eq_zero.mp hid2).resolve_left hDne])

private lemma detP_sum (a b c x : P2) :
    detP b c x + detP c a x + detP a b x = detP a b c := by
  unfold detP; ring

private lemma detP_cramer (a b c x d : P2) :
    detP x (x.1 + d.1, x.2 + d.2) a * detP b c x +
    detP x (x.1 + d.1, x.2 + d.2) b * detP c a x +
    detP x (x.1 + d.1, x.2 + d.2) c * detP a b x = 0 := by
  unfold detP; ring

private lemma detP_self_left (a b : P2) : detP a a b = 0 := by unfold detP; ring
private lemma detP_self_right (a b : P2) : detP a b b = 0 := by unfold detP; ring
private lemma detP_self_outer (a b : P2) : detP a b a = 0 := by unfold detP; ring

private lemma detP_comb (a b x y : P2) (t : ℝ) :
    detP a b ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      (1 - t) * detP a b x + t * detP a b y := by
  unfold detP; ring

private lemma planeEval_a {a b c : P2} {za zb zc : ℝ} (hD : detP a b c ≠ 0) :
    planeEval a za b zb c zc a = za := by
  unfold planeEval
  rw [detP_cyc, detP_self_right, detP_self_outer]
  field_simp [hD]; ring

private lemma planeEval_b {a b c : P2} {za zb zc : ℝ} (hD : detP a b c ≠ 0) :
    planeEval a za b zb c zc b = zb := by
  have hD' : detP b c a ≠ 0 := by rwa [detP_cyc]
  unfold planeEval
  rw [detP_self_outer, detP_cyc c a b, detP_cyc b c a, detP_self_right]
  field_simp [hD']; ring

private lemma planeEval_c {a b c : P2} {za zb zc : ℝ} (hD : detP a b c ≠ 0) :
    planeEval a za b zb c zc c = zc := by
  unfold planeEval
  rw [detP_self_right, detP_self_outer]
  field_simp [hD]; ring

private lemma planeEval_cyc {a b c x : P2} {za zb zc : ℝ} :
    planeEval b zb c zc a za x = planeEval a za b zb c zc x := by
  unfold planeEval
  rw [detP_cyc a b c]
  ring

private lemma planeEval_cyc2 {a b c x : P2} {za zb zc : ℝ} :
    planeEval c zc a za b zb x = planeEval a za b zb c zc x := by
  rw [planeEval_cyc, planeEval_cyc]

private lemma planeEval_comb (a b c x y : P2) (za zb zc t : ℝ) :
    planeEval a za b zb c zc ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      (1 - t) * planeEval a za b zb c zc x + t * planeEval a za b zb c zc y := by
  unfold planeEval
  rw [detP_comb, detP_comb, detP_comb]
  ring

private lemma planeEval_baryDet3 (a b c q : ℚ × ℚ × ℚ) (za zb zc zq : ℚ)
    (hD : 0 < detP (baryP2 a) (baryP2 b) (baryP2 c)) :
    detP (baryP2 a) (baryP2 b) (baryP2 c) * ((zq : ℝ) - planeEval (baryP2 a) za (baryP2 b) zb (baryP2 c) zc (baryP2 q)) =
      (baryDet3 a za b zb c zc q zq : ℝ) := by
  unfold planeEval baryDet3 detP baryP2
  have hDne : ((b.2.1 : ℝ) - (a.2.1 : ℝ)) * ((c.2.2 : ℝ) - (a.2.2 : ℝ)) -
      ((b.2.2 : ℝ) - (a.2.2 : ℝ)) * ((c.2.1 : ℝ) - (a.2.1 : ℝ)) ≠ 0 := by
    unfold detP baryP2 at hD; exact hD.ne'
  push_cast
  field_simp [hDne]
  ring

/-- Local plane comparison across a shared edge `(u, v)`:
if `L1` and `L2` agree at `u` and `v`, and `L2 d < L1 d` at a point `d` with `detP v u d > 0`,
then for ANY point `x` with `detP v u x > 0`, `L2 x < L1 x`! -/
private lemma plane_strict_lt_of_side {u v c d x : P2} {zu zv zc zd : ℝ}
    (hD1 : 0 < detP u v c) (hD2 : 0 < detP v u d)
    (hloc : zd < planeEval u zu v zv c zc d)
    (hside : 0 < detP v u x) :
    planeEval v zv u zu d zd x < planeEval u zu v zv c zc x := by
  -- Express `L1 x - L2 x` as a positive multiple of `detP v u x`!
  -- Both `L1` and `L2` are affine and equal at `u` and `v`, so `L1 x - L2 x = (detP v u x / detP v u d) * (L1 d - zd)`.
  have hident : planeEval u zu v zv c zc x - planeEval v zv u zu d zd x =
      (detP v u x / detP v u d) * (planeEval u zu v zv c zc d - zd) := by
    unfold planeEval detP
    have h1 : (v.1 - u.1) * (c.2 - u.2) - (v.2 - u.2) * (c.1 - u.1) ≠ 0 := by
      unfold detP at hD1; exact hD1.ne'
    have h2 : (u.1 - v.1) * (d.2 - v.2) - (u.2 - v.2) * (d.1 - v.1) ≠ 0 := by
      unfold detP at hD2; exact hD2.ne'
    field_simp [h1, h2]
    ring
  have hpos : 0 < (detP v u x / detP v u d) * (planeEval u zu v zv c zc d - zd) :=
    mul_pos (div_pos hside hD2) (sub_pos.mpr hloc)
  linarith

/-- Signed crossing indicator of the open ray `t ↦ x + t • d` (`t > 0`) with directed edge `u → v`. -/
private noncomputable def rayCross (x d u v : P2) : ℤ := by
  classical
  let su := detP x (x.1 + d.1, x.2 + d.2) u
  let sv := detP x (x.1 + d.1, x.2 + d.2) v
  let side := detP u v x
  exact if su < 0 ∧ 0 < sv ∧ 0 < side then -1
        else if sv < 0 ∧ 0 < su ∧ side < 0 then 1
        else 0

private lemma rayCross_antisymm (x d u v : P2) :
    rayCross x d u v + rayCross x d v u = 0 := by
  classical
  unfold rayCross
  have hsw : detP v u x = -detP u v x := detP_swap u v x
  set su := detP x (x.1 + d.1, x.2 + d.2) u
  set sv := detP x (x.1 + d.1, x.2 + d.2) v
  set s := detP u v x
  rw [hsw]
  by_cases h1 : su < 0 ∧ 0 < sv ∧ 0 < s
  · have h1b : ¬ (sv < 0 ∧ 0 < su ∧ s < 0) := fun h => by linarith [h1.1, h.2.1]
    have h2 : ¬ (sv < 0 ∧ 0 < su ∧ 0 < -s) := fun h => by linarith [h1.1, h.2.1]
    have h3 : su < 0 ∧ 0 < sv ∧ -s < 0 := ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩
    simp [h1, h1b, h2, h3]
  · by_cases h2 : sv < 0 ∧ 0 < su ∧ s < 0
    · have h3 : sv < 0 ∧ 0 < su ∧ 0 < -s := ⟨h2.1, h2.2.1, by linarith [h2.2.2]⟩
      simp [h1, h2, h3]
    · have h3 : ¬ (sv < 0 ∧ 0 < su ∧ 0 < -s) := fun h => h2 ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      have h4 : ¬ (su < 0 ∧ 0 < sv ∧ -s < 0) := fun h => h1 ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      simp [h1, h2, h3, h4]

open Classical in
private lemma rayCross_tri_sum {x d a b c : P2}
    (hD : 0 < detP a b c)
    (hsa : detP x (x.1 + d.1, x.2 + d.2) a ≠ 0)
    (hsb : detP x (x.1 + d.1, x.2 + d.2) b ≠ 0)
    (hsc : detP x (x.1 + d.1, x.2 + d.2) c ≠ 0)
    (hab : detP a b x ≠ 0) (hbc : detP b c x ≠ 0) (hca : detP c a x ≠ 0) :
    rayCross x d a b + rayCross x d b c + rayCross x d c a =
      if inTriOpenP a b c x then -1 else 0 := by
  classical
  have hcram := detP_cramer a b c x d
  have hsum := detP_sum a b c x
  unfold rayCross inTriOpenP
  set sa := detP x (x.1 + d.1, x.2 + d.2) a
  set sb := detP x (x.1 + d.1, x.2 + d.2) b
  set sc := detP x (x.1 + d.1, x.2 + d.2) c
  set dab := detP a b x
  set dbc := detP b c x
  set dca := detP c a x
  rcases lt_or_gt_of_ne hsa with ha | ha <;>
    rcases lt_or_gt_of_ne hsb with hb | hb <;>
    rcases lt_or_gt_of_ne hsc with hc | hc <;>
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hca with h3 | h3
  all_goals
    simp only [ha, hb, hc, h1, h2, h3, lt_asymm ha, lt_asymm hb, lt_asymm hc,
      lt_asymm h1, lt_asymm h2, lt_asymm h3, and_self, and_true, true_and, and_false, false_and,
      ↓reduceIte]
    first | rfl | (exfalso; nlinarith)

/-- Every nonempty open rectangle `(x₀ - δ, x₀ + δ) × (y₀ - δ, y₀ + δ)` contains a point avoiding
finitely many nontrivial affine equations `α_k * x + β_k * y = γ_k` (`(α_k, β_k) ≠ (0, 0)`). -/
private lemma exists_in_ball_avoid_lines {x₀ : P2} {δ : ℝ} (hδ : 0 < δ)
    (lines : List (ℝ × ℝ × ℝ))
    (hnt : ∀ l ∈ lines, l.1 ≠ 0 ∨ l.2.1 ≠ 0) :
    ∃ x : P2, |x.1 - x₀.1| < δ ∧ |x.2 - x₀.2| < δ ∧
      ∀ l ∈ lines, l.1 * x.1 + l.2.1 * x.2 ≠ l.2.2 := by
  -- First pick `x₁ ∈ (x₀.1 - δ, x₀.1 + δ)` avoiding the finite set of vertical lines `l.2.1 = 0`.
  let badX : Finset ℝ :=
    (lines.filterMap fun l => if l.1 ≠ 0 ∧ l.2.1 = 0 then some (l.2.2 / l.1) else none).toFinset
  have hinfX : (Set.Ioo (x₀.1 - δ) (x₀.1 + δ)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨x1, hx1_mem, hx1_not⟩ := (hinfX.sdiff badX.finite_toSet).nonempty
  -- Next pick `x₂ ∈ (x₀.2 - δ, x₀.2 + δ)` avoiding all remaining lines (`l.2.1 ≠ 0`) at `x = x1`.
  let badY : Finset ℝ :=
    (lines.filterMap fun l => if l.2.1 ≠ 0 then some ((l.2.2 - l.1 * x1) / l.2.1) else none).toFinset
  have hinfY : (Set.Ioo (x₀.2 - δ) (x₀.2 + δ)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨x2, hx2_mem, hx2_not⟩ := (hinfY.sdiff badY.finite_toSet).nonempty
  refine ⟨(x1, x2), abs_lt.mpr ⟨by linarith [hx1_mem.1], by linarith [hx1_mem.2]⟩,
    abs_lt.mpr ⟨by linarith [hx2_mem.1], by linarith [hx2_mem.2]⟩, fun l hl heq => ?_⟩
  dsimp only at heq
  by_cases h2 : l.2.1 = 0
  · have h1 : l.1 ≠ 0 := (hnt l hl).resolve_right (not_not.mpr h2)
    apply hx1_not
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filterMap]
    refine ⟨l, hl, ?_⟩
    simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.some.injEq]
    rw [h2, zero_mul, add_zero] at heq
    exact (div_eq_iff h1).mpr (by linarith)
  · apply hx2_not
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filterMap]
    refine ⟨l, hl, ?_⟩
    simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq]
    exact (div_eq_iff h2).mpr (by linarith)

/-- Given `x₁` and `x₀` with `inTriOpenP a b c x₀`, there exists `x₀'` with `inTriOpenP a b c x₀'`
such that no point `P2 v` (with `P2 v ≠ x₁`) lies on the line through `x₀'` and `x₁`. -/
private lemma exists_perturb_avoid_verts {a b c x₀ x₁ : P2}
    (hopen : inTriOpenP a b c x₀) (pts : List P2) (hne : ∀ p ∈ pts, p ≠ x₁) :
    ∃ x₀' : P2, inTriOpenP a b c x₀' ∧ ∀ p ∈ pts, detP x₀' x₁ p ≠ 0 := by
  -- `inTriOpenP a b c` is open, so there is `δ > 0` such that the `δ`-box around `x₀` stays inside.
  let f1 : P2 → ℝ := fun x => detP a b x
  let f2 : P2 → ℝ := fun x => detP b c x
  let f3 : P2 → ℝ := fun x => detP c a x
  have hlip : ∀ (u v x y : P2), |detP u v x - detP u v y| ≤
      (|v.2 - u.2| + |v.1 - u.1|) * max |x.1 - y.1| |x.2 - y.2| := by
    intro u v x y
    have hsub : detP u v x - detP u v y = (v.1 - u.1) * (x.2 - y.2) - (v.2 - u.2) * (x.1 - y.1) := by
      unfold detP; ring
    rw [hsub]
    calc |(v.1 - u.1) * (x.2 - y.2) - (v.2 - u.2) * (x.1 - y.1)|
        ≤ |(v.1 - u.1) * (x.2 - y.2)| + |(v.2 - u.2) * (x.1 - y.1)| := abs_sub _ _
      _ = |v.1 - u.1| * |x.2 - y.2| + |v.2 - u.2| * |x.1 - y.1| := by rw [abs_mul, abs_mul]
      _ ≤ |v.1 - u.1| * max |x.1 - y.1| |x.2 - y.2| + |v.2 - u.2| * max |x.1 - y.1| |x.2 - y.2| := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = (|v.2 - u.2| + |v.1 - u.1|) * max |x.1 - y.1| |x.2 - y.2| := by ring
  set M := (|b.2 - a.2| + |b.1 - a.1|) + (|c.2 - b.2| + |c.1 - b.1|) + (|a.2 - c.2| + |a.1 - c.1|) + 1
  have hM : 0 < M := by positivity
  set m := min (detP a b x₀) (min (detP b c x₀) (detP c a x₀))
  have hm : 0 < m := lt_min hopen.1 (lt_min hopen.2.1 hopen.2.2)
  set δ := m / M
  have hδ : 0 < δ := div_pos hm hM
  -- Line `detP x x₁ p = 0` is `(p.2 - x₁.2) * x.1 + (x₁.1 - p.1) * x.2 = x₁.1 * p.2 - x₁.2 * p.1`.
  let lines : List (ℝ × ℝ × ℝ) := pts.map fun p => (p.2 - x₁.2, x₁.1 - p.1, x₁.1 * p.2 - x₁.2 * p.1)
  have hnt : ∀ l ∈ lines, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    by_contra h0
    push Not at h0
    apply hne p hp
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨x₀', hx1, hx2, havoid⟩ := exists_in_ball_avoid_lines (x₀ := x₀) hδ lines hnt
  have hmax : max |x₀'.1 - x₀.1| |x₀'.2 - x₀.2| < δ := max_lt hx1 hx2
  refine ⟨x₀', ⟨?_, ?_, ?_⟩, fun p hp heq => ?_⟩
  · have h := hlip a b x₀' x₀
    have h1 : (|b.2 - a.2| + |b.1 - a.1|) * max |x₀'.1 - x₀.1| |x₀'.2 - x₀.2| < m := by
      calc _ ≤ (|b.2 - a.2| + |b.1 - a.1|) * δ := by gcongr
        _ < M * δ := by
            apply mul_lt_mul_of_pos_right _ hδ
            have : 0 ≤ |c.2 - b.2| + |c.1 - b.1| := by positivity
            have : 0 ≤ |a.2 - c.2| + |a.1 - c.1| := by positivity
            dsimp only [M]; linarith
        _ = m := by dsimp only [δ]; field_simp [hM.ne']
    have h2 : m ≤ detP a b x₀ := min_le_left _ _
    linarith [(abs_lt.mp (lt_of_le_of_lt h h1)).1]
  · have h := hlip b c x₀' x₀
    have h1 : (|c.2 - b.2| + |c.1 - b.1|) * max |x₀'.1 - x₀.1| |x₀'.2 - x₀.2| < m := by
      calc _ ≤ (|c.2 - b.2| + |c.1 - b.1|) * δ := by gcongr
        _ < M * δ := by
            apply mul_lt_mul_of_pos_right _ hδ
            have : 0 ≤ |b.2 - a.2| + |b.1 - a.1| := by positivity
            have : 0 ≤ |a.2 - c.2| + |a.1 - c.1| := by positivity
            dsimp only [M]; linarith
        _ = m := by dsimp only [δ]; field_simp [hM.ne']
    have h2 : m ≤ detP b c x₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [(abs_lt.mp (lt_of_le_of_lt h h1)).1]
  · have h := hlip c a x₀' x₀
    have h1 : (|a.2 - c.2| + |a.1 - c.1|) * max |x₀'.1 - x₀.1| |x₀'.2 - x₀.2| < m := by
      calc _ ≤ (|a.2 - c.2| + |a.1 - c.1|) * δ := by gcongr
        _ < M * δ := by
            apply mul_lt_mul_of_pos_right _ hδ
            have : 0 ≤ |b.2 - a.2| + |b.1 - a.1| := by positivity
            have : 0 ≤ |c.2 - b.2| + |c.1 - b.1| := by positivity
            dsimp only [M]; linarith
        _ = m := by dsimp only [δ]; field_simp [hM.ne']
    have h2 : m ≤ detP c a x₀ := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [(abs_lt.mp (lt_of_le_of_lt h h1)).1]
  · apply havoid (p.2 - x₁.2, x₁.1 - p.1, x₁.1 * p.2 - x₁.2 * p.1) (List.mem_map_of_mem hp)
    unfold detP at heq; linarith

private lemma detP_bary_ident (a b c u v y : P2) :
    detP a b c * detP u v y =
      detP b c y * detP u v a + detP c a y * detP u v b + detP a b y * detP u v c := by
  unfold detP; ring

private lemma detP_collinear_zero {a b c u v : P2} (hD : 0 < detP a b c) (huv : u ≠ v)
    (h1 : detP u v a = 0) (h2 : detP u v b = 0) (h3 : detP u v c = 0) : False := by
  have hmul1 : (v.1 - u.1) * detP a b c = 0 := by
    unfold detP at h1 h2 h3 ⊢
    linear_combination (c.1 - b.1) * h1 + (a.1 - c.1) * h2 + (b.1 - a.1) * h3
  have hmul2 : (v.2 - u.2) * detP a b c = 0 := by
    unfold detP at h1 h2 h3 ⊢
    linear_combination (c.2 - b.2) * h1 + (a.2 - c.2) * h2 + (b.2 - a.2) * h3
  have hdx : v.1 - u.1 = 0 := (mul_eq_zero.mp hmul1).resolve_right hD.ne'
  have hdy : v.2 - u.2 = 0 := (mul_eq_zero.mp hmul2).resolve_right hD.ne'
  exact huv (Prod.ext (by linarith) (by linarith))

private lemma detP_pos_of_inTriOpenP {a b c u v y : P2}
    (hD : 0 < detP a b c) (hy : inTriOpenP a b c y) (huv : u ≠ v)
    (h1 : 0 ≤ detP u v a) (h2 : 0 ≤ detP u v b) (h3 : 0 ≤ detP u v c) :
    0 < detP u v y := by
  have hnot0 : ¬ (detP u v a = 0 ∧ detP u v b = 0 ∧ detP u v c = 0) :=
    fun ⟨e1, e2, e3⟩ => detP_collinear_zero hD huv e1 e2 e3
  have hpos : 0 < detP a b c * detP u v y := by
    rw [detP_bary_ident]
    have t1 : 0 ≤ detP b c y * detP u v a := mul_nonneg hy.2.1.le h1
    have t2 : 0 ≤ detP c a y * detP u v b := mul_nonneg hy.2.2.le h2
    have t3 : 0 ≤ detP a b y * detP u v c := mul_nonneg hy.1.le h3
    by_cases hc1 : 0 < detP u v a
    · have s1 := mul_pos hy.2.1 hc1; linarith
    · by_cases hc2 : 0 < detP u v b
      · have s2 := mul_pos hy.2.2 hc2; linarith
      · have hc3 : 0 < detP u v c := by
          by_contra h3'; apply hnot0; exact ⟨by linarith, by linarith, by linarith⟩
        have s3 := mul_pos hy.1 hc3; linarith
  by_contra hle; push Not at hle
  linarith [mul_nonpos_of_nonneg_of_nonpos hD.le hle]

private lemma cap_dir_edge_unique (C0 : CapComplex)
    (hfwd_nd : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Nodup)
    (i j : C0.FaceIdx) (u v : Fin C0.n)
    (hi : Durer.Asymptotic.hasDirEdge C0.faces[i] u v)
    (hj : Durer.Asymptotic.hasDirEdge C0.faces[j] u v) : i = j := by
  classical
  by_contra hne
  have hnd_fwd : (capFwdEdgesNat C0).Nodup := (List.nodup_append.mp hfwd_nd).1
  let g : Fin C0.n × Fin C0.n × Fin C0.n → List (ℕ × ℕ) := fun (a, b, c) =>
    [(a.val, b.val), (b.val, c.val), (c.val, a.val)]
  have htri_in : ∀ (k : C0.FaceIdx), Durer.Asymptotic.hasDirEdge C0.faces[k] u v →
      (u.val, v.val) ∈ g C0.faces[k] := by
    intro k hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [g]
  have hcount_flatMap : ∀ {α β : Type} [BEq β] [LawfulBEq β] (l : List α) (fn : α → List β) (x : β),
      (l.flatMap fn).count x = (l.map fun a => (fn a).count x).sum := by
    intro α β _ _ l fn x
    induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, List.count_append, ih]
  have hcnt_le1 : (capFwdEdgesNat C0).count (u.val, v.val) ≤ 1 := List.nodup_iff_count_le_one.mp hnd_fwd _
  have hsum_eq : (capFwdEdgesNat C0).count (u.val, v.val) =
      ∑ k : C0.FaceIdx, (g C0.faces[k]).count (u.val, v.val) := by
    unfold capFwdEdgesNat
    rw [hcount_flatMap]
    have hfin : (C0.faces.map fun a => (g a).count (u.val, v.val)) =
        (List.finRange C0.faces.length).map fun k => (g C0.faces[k]).count (u.val, v.val) := by
      apply List.ext_getElem <;> simp
    rw [hfin, ← Fin.sum_univ_def]
  have h1 : 1 ≤ (g C0.faces[i]).count (u.val, v.val) := List.count_pos_iff.mpr (htri_in i hi)
  have h2 : 1 ≤ (g C0.faces[j]).count (u.val, v.val) := List.count_pos_iff.mpr (htri_in j hj)
  have hge2 : 2 ≤ ∑ k : C0.FaceIdx, (g C0.faces[k]).count (u.val, v.val) := by
    calc 2 ≤ (g C0.faces[i]).count (u.val, v.val) + (g C0.faces[j]).count (u.val, v.val) := by omega
      _ = ∑ k ∈ ({i, j} : Finset C0.FaceIdx), (g C0.faces[k]).count (u.val, v.val) := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ k : C0.FaceIdx, (g C0.faces[k]).count (u.val, v.val) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

set_option maxHeartbeats 600000 in
private lemma cap_open_triangles_disjoint (C0 : CapComplex) (h3 : 3 < C0.n)
    (P : Fin C0.n → P2)
    (hdet_pos : ∀ i : C0.FaceIdx, 0 < detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2))
    (hP0 : P ⟨0, by omega⟩ = (0, 0))
    (hP1 : P ⟨1, by omega⟩ = (1, 0))
    (hP2 : P ⟨2, by omega⟩ = (0, 1))
    (hP_in_Delta : ∀ v : Fin C0.n, inTriClosedP (0, 0) (1, 0) (0, 1) (P v))
    (hperm_edges : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Perm
      (capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)]))
    (i j : C0.FaceIdx) (x : P2)
    (hi : inTriOpenP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2) x)
    (hj : inTriOpenP (P C0.faces[j].1) (P C0.faces[j].2.1) (P C0.faces[j].2.2) x) :
    i = j := by
  classical
  let inOpen : C0.FaceIdx → P2 → Prop := fun k y =>
    inTriOpenP (P C0.faces[k].1) (P C0.faces[k].2.1) (P C0.faces[k].2.2) y
  have hi : inOpen i x := hi
  have hj : inOpen j x := hj
  by_contra hne
  -- `inOpen i ∩ inOpen j` is nonempty open, so pick `y ∈ inOpen i ∩ inOpen j` avoiding all edge lines,
  -- AND pick direction `d ≠ 0` such that `y + ℝ • d` avoids all vertices `P v`!
  -- Even simpler: pick `y` in a small box around `x` avoiding all edge lines AND all horizontal lines
  -- `y.2 = (P v).2` (so `d = (1, 0)` avoids ALL vertices `P v`!!)!
  let edgeLines : List (ℝ × ℝ × ℝ) :=
    (C0.faces.flatMap fun (a, b, c) => [(a, b), (b, c), (c, a)]).map fun (u, v) =>
      ((P v).2 - (P u).2, (P u).1 - (P v).1, (P u).1 * (P v).2 - (P u).2 * (P v).1)
  let rimLines : List (ℝ × ℝ × ℝ) :=
    [(0, 1, 0), (1, 1, 1), (1, 0, 0)]
  let horizLines : List (ℝ × ℝ × ℝ) :=
    (List.finRange C0.n).map fun v => (0, 1, (P v).2)
  let allLines := edgeLines ++ rimLines ++ horizLines
  have hnt : ∀ l ∈ allLines, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
    intro l hl
    simp only [allLines, List.mem_append, edgeLines, rimLines, horizLines, List.mem_map,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (⟨⟨u, v⟩, ⟨f, hf, he⟩, rfl⟩ | hrim) | ⟨v, _, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hDk : 0 < detP (P C0.faces[k].1) (P C0.faces[k].2.1) (P C0.faces[k].2.2) := hdet_pos ⟨k, hk⟩
      have huv : P u ≠ P v := by
        intro heq
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [heq, detP_self_left] at hDk; exact lt_irrefl 0 hDk
        · rw [heq, detP_self_right] at hDk; exact lt_irrefl 0 hDk
        · rw [heq, detP_self_outer] at hDk; exact lt_irrefl 0 hDk
      by_contra h0; push Not at h0
      exact huv (Prod.ext (by linarith) (by linarith))
    · rcases hrim with rfl | rfl | rfl <;> norm_num
    · right; norm_num
  -- Pick `δ > 0` keeping `y` inside both `inOpen i` and `inOpen j`!
  have hlip : ∀ (u v p q : P2), |detP u v p - detP u v q| ≤
      (|v.2 - u.2| + |v.1 - u.1|) * max |p.1 - q.1| |p.2 - q.2| := by
    intro u v p q
    have hsub : detP u v p - detP u v q = (v.1 - u.1) * (p.2 - q.2) - (v.2 - u.2) * (p.1 - q.1) := by
      unfold detP; ring
    rw [hsub]
    calc |(v.1 - u.1) * (p.2 - q.2) - (v.2 - u.2) * (p.1 - q.1)|
        ≤ |v.1 - u.1| * |p.2 - q.2| + |v.2 - u.2| * |p.1 - q.1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |v.1 - u.1| * max |p.1 - q.1| |p.2 - q.2| + |v.2 - u.2| * max |p.1 - q.1| |p.2 - q.2| := by
          gcongr; exact le_max_right _ _; exact le_max_left _ _
      _ = (|v.2 - u.2| + |v.1 - u.1|) * max |p.1 - q.1| |p.2 - q.2| := by ring
  let epsOf (k : C0.FaceIdx) (hk : inOpen k x) : ℝ :=
    let a := P C0.faces[k].1; let b := P C0.faces[k].2.1; let c := P C0.faces[k].2.2
    min (detP a b x) (min (detP b c x) (detP c a x)) /
      ((|b.2 - a.2| + |b.1 - a.1|) + (|c.2 - b.2| + |c.1 - b.1|) + (|a.2 - c.2| + |a.1 - c.1|) + 1)
  have heps_pos : ∀ k hk, 0 < epsOf k hk := fun k hk => by
    dsimp only [epsOf]
    exact div_pos (lt_min hk.1 (lt_min hk.2.1 hk.2.2)) (by positivity)
  set δ := min (epsOf i hi) (epsOf j hj)
  have hδ : 0 < δ := lt_min (heps_pos i hi) (heps_pos j hj)
  obtain ⟨y, hy1, hy2, havoid⟩ := exists_in_ball_avoid_lines (x₀ := x) hδ allLines hnt
  have hin_box : ∀ k (hk : inOpen k x), |y.1 - x.1| < epsOf k hk → |y.2 - x.2| < epsOf k hk → inOpen k y := by
    intro k hk h1 h2
    have hmax := max_lt h1 h2
    let a := P C0.faces[k].1; let b := P C0.faces[k].2.1; let c := P C0.faces[k].2.2
    set M := (|b.2 - a.2| + |b.1 - a.1|) + (|c.2 - b.2| + |c.1 - b.1|) + (|a.2 - c.2| + |a.1 - c.1|) + 1
    have hM : 0 < M := by positivity
    set m := min (detP a b x) (min (detP b c x) (detP c a x))
    have hstep : ∀ u v : P2, (|v.2 - u.2| + |v.1 - u.1|) < M → m ≤ detP u v x → 0 < detP u v y := by
      intro u v hlt hm
      have h := hlip u v y x
      have hlt1 : (|v.2 - u.2| + |v.1 - u.1|) * max |y.1 - x.1| |y.2 - x.2| < m := by
        calc _ ≤ (|v.2 - u.2| + |v.1 - u.1|) * (m / M) := by gcongr
          _ < M * (m / M) := mul_lt_mul_of_pos_right hlt (div_pos (lt_min hk.1 (lt_min hk.2.1 hk.2.2)) hM)
          _ = m := by field_simp [hM.ne']
      linarith [(abs_lt.mp (lt_of_le_of_lt h hlt1)).1]
    refine ⟨hstep a b ?_ (min_le_left _ _),
            hstep b c ?_ (le_trans (min_le_right _ _) (min_le_left _ _)),
            hstep c a ?_ (le_trans (min_le_right _ _) (min_le_right _ _))⟩
    · have : 0 ≤ |c.2 - b.2| + |c.1 - b.1| := by positivity
      have : 0 ≤ |a.2 - c.2| + |a.1 - c.1| := by positivity
      dsimp only [M]; linarith
    · have : 0 ≤ |b.2 - a.2| + |b.1 - a.1| := by positivity
      have : 0 ≤ |a.2 - c.2| + |a.1 - c.1| := by positivity
      dsimp only [M]; linarith
    · have : 0 ≤ |b.2 - a.2| + |b.1 - a.1| := by positivity
      have : 0 ≤ |c.2 - b.2| + |c.1 - b.1| := by positivity
      dsimp only [M]; linarith
  have hyi : inOpen i y := hin_box i hi (lt_of_lt_of_le hy1 (min_le_left _ _)) (lt_of_lt_of_le hy2 (min_le_left _ _))
  have hyj : inOpen j y := hin_box j hj (lt_of_lt_of_le hy1 (min_le_right _ _)) (lt_of_lt_of_le hy2 (min_le_right _ _))
  -- `y ∈ inOpen i` implies `y ∈ intΔ` (convex combination of vertices in `Δ` with positive weights, plus avoids `∂Δ`)!
  have hy_Delta : inTriOpenP (0, 0) (1, 0) (0, 1) y := by
    -- Since `y` is a convex combination of `P a, P b, P c ∈ Δ`, `y ∈ Δ`; and `y` avoids `rimLines`!
    have hconv_det : ∀ u v : P2,
        0 ≤ detP u v (P C0.faces[i].1) → 0 ≤ detP u v (P C0.faces[i].2.1) → 0 ≤ detP u v (P C0.faces[i].2.2) →
        0 ≤ detP u v y := by
      intro u v h1 h2 h3
      have hDi := hdet_pos i
      have hnn : 0 ≤ detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2) * detP u v y := by
        rw [detP_bary_ident]
        exact add_nonneg (add_nonneg (mul_nonneg hyi.2.1.le h1) (mul_nonneg hyi.2.2.le h2))
          (mul_nonneg hyi.1.le h3)
      by_contra hlt; push Not at hlt
      linarith [mul_neg_of_pos_of_neg hDi hlt]
    have hd1 : 0 ≤ detP (0, 0) (1, 0) y :=
      hconv_det _ _ (hP_in_Delta _).1 (hP_in_Delta _).1 (hP_in_Delta _).1
    have hd2 : 0 ≤ detP (1, 0) (0, 1) y :=
      hconv_det _ _ (hP_in_Delta _).2.1 (hP_in_Delta _).2.1 (hP_in_Delta _).2.1
    have hd3 : 0 ≤ detP (0, 1) (0, 0) y :=
      hconv_det _ _ (hP_in_Delta _).2.2 (hP_in_Delta _).2.2 (hP_in_Delta _).2.2
    have hne1 : detP (0, 0) (1, 0) y ≠ 0 := fun h => havoid (0, 1, 0)
      (by simp [allLines, rimLines]) (by unfold detP at h; linarith)
    have hne2 : detP (1, 0) (0, 1) y ≠ 0 := fun h => havoid (1, 1, 1)
      (by simp [allLines, rimLines]) (by unfold detP at h; linarith)
    have hne3 : detP (0, 1) (0, 0) y ≠ 0 := fun h => havoid (1, 0, 0)
      (by simp [allLines, rimLines]) (by unfold detP at h; linarith)
    exact ⟨lt_of_le_of_ne hd1 hne1.symm, lt_of_le_of_ne hd2 hne2.symm, lt_of_le_of_ne hd3 hne3.symm⟩
  -- Now sum `rayCross y (1, 0)` over `capFwdEdgesNat C0`!
  let d : P2 := (1, 0)
  let Pnat : ℕ → P2 := fun k => if hk : k < C0.n then P ⟨k, hk⟩ else (0, 0)
  have hPnat : ∀ v : Fin C0.n, Pnat v.val = P v := fun v => by simp [Pnat, v.isLt]
  let w : ℕ × ℕ → ℤ := fun e => rayCross y d (Pnat e.1) (Pnat e.2)
  have hs_ne : ∀ v : Fin C0.n, detP y (y.1 + d.1, y.2 + d.2) (P v) ≠ 0 := by
    intro v heq
    apply havoid (0, 1, (P v).2) (by
      simp only [allLines, horizLines, List.mem_append, List.mem_map]
      exact Or.inr ⟨v, List.mem_finRange v, rfl⟩)
    unfold detP at heq; dsimp only [d] at heq; linarith
  have hedge_ne : ∀ (k : C0.FaceIdx),
      detP (P C0.faces[k].1) (P C0.faces[k].2.1) y ≠ 0 ∧
      detP (P C0.faces[k].2.1) (P C0.faces[k].2.2) y ≠ 0 ∧
      detP (P C0.faces[k].2.2) (P C0.faces[k].1) y ≠ 0 := by
    intro k
    have hsub : ∀ u v : Fin C0.n, (u, v) = (C0.faces[k].1, C0.faces[k].2.1) ∨
        (u, v) = (C0.faces[k].2.1, C0.faces[k].2.2) ∨ (u, v) = (C0.faces[k].2.2, C0.faces[k].1) →
        detP (P u) (P v) y ≠ 0 := by
      intro u v huv heq
      apply havoid ((P v).2 - (P u).2, (P u).1 - (P v).1, (P u).1 * (P v).2 - (P u).2 * (P v).1) (by
        simp only [allLines, edgeLines, List.mem_append, List.mem_map, List.mem_flatMap]
        left; left
        refine ⟨(u, v), ⟨C0.faces[k], List.getElem_mem k.isLt, ?_⟩, rfl⟩
        rcases huv with h | h | h <;> simp [h])
      unfold detP at heq; linarith
    exact ⟨hsub _ _ (Or.inl rfl), hsub _ _ (Or.inr (Or.inl rfl)), hsub _ _ (Or.inr (Or.inr rfl))⟩
  -- Sum of `w` over `capFwdEdgesNat C0` equals `-(#{k | inOpen k y})`!
  have hsum_fwd : ((capFwdEdgesNat C0).map w).sum =
      ∑ k : C0.FaceIdx, (if inOpen k y then (-1 : ℤ) else 0) := by
    have hfm : ∀ l : List (Fin C0.n × Fin C0.n × Fin C0.n),
        ((l.flatMap fun (a, b, c) => [(a.val, b.val), (b.val, c.val), (c.val, a.val)]).map w).sum =
        (l.map fun (a, b, c) => w (a.val, b.val) + w (b.val, c.val) + w (c.val, a.val)).sum := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
        rcases t with ⟨a, b, c⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, add_zero, ih]
        ring
    unfold capFwdEdgesNat
    rw [hfm]
    have hidx : (C0.faces.map fun (a, b, c) => w (a.val, b.val) + w (b.val, c.val) + w (c.val, a.val)) =
        (List.finRange C0.faces.length).map fun k : C0.FaceIdx =>
          if inOpen k y then (-1 : ℤ) else 0 := by
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp only [List.getElem_map, List.getElem_finRange]
        let k : C0.FaceIdx := ⟨m, by simpa using hm1⟩
        change rayCross y d (Pnat C0.faces[k].1.val) (Pnat C0.faces[k].2.1.val) +
               rayCross y d (Pnat C0.faces[k].2.1.val) (Pnat C0.faces[k].2.2.val) +
               rayCross y d (Pnat C0.faces[k].2.2.val) (Pnat C0.faces[k].1.val) = _
        rw [hPnat, hPnat, hPnat]
        have hne_k := hedge_ne k
        exact rayCross_tri_sum (hdet_pos k) (hs_ne _) (hs_ne _) (hs_ne _) hne_k.1 hne_k.2.1 hne_k.2.2
    rw [hidx]
    have hfin_sum : ((List.finRange C0.faces.length).map fun k : C0.FaceIdx =>
        if inOpen k y then (-1 : ℤ) else 0).sum =
        ∑ k : C0.FaceIdx, (if inOpen k y then (-1 : ℤ) else 0) := by
      rw [← List.sum_toFinset _ (List.nodup_finRange _)]
      congr 1; ext k; simp
    exact hfin_sum
  -- Sum of `w` over `capRevEdgesNat C0` equals `-((capFwdEdgesNat C0).map w).sum`!
  have hsum_rev : ((capRevEdgesNat C0).map w).sum = -((capFwdEdgesNat C0).map w).sum := by
    have hgo : ∀ l : List (Fin C0.n × Fin C0.n × Fin C0.n),
        ((l.flatMap fun (a, b, c) => [(b.val, a.val), (c.val, b.val), (a.val, c.val)]).map w).sum +
        ((l.flatMap fun (a, b, c) => [(a.val, b.val), (b.val, c.val), (c.val, a.val)]).map w).sum = 0 := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
        rcases t with ⟨a, b, c⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, add_zero]
        have h1 := rayCross_antisymm y d (Pnat a.val) (Pnat b.val)
        have h2 := rayCross_antisymm y d (Pnat b.val) (Pnat c.val)
        have h3 := rayCross_antisymm y d (Pnat c.val) (Pnat a.val)
        dsimp only [w]
        linarith
    unfold capRevEdgesNat capFwdEdgesNat
    linarith [hgo C0.faces]
  -- Rim sum `w (0, 1) + w (1, 2) + w (2, 0) = -1`!
  have hrim_sum : w (0, 1) + w (1, 2) + w (2, 0) = -1 := by
    have h0 : Pnat 0 = (0, 0) := by rw [← hP0]; exact hPnat ⟨0, by omega⟩
    have h1 : Pnat 1 = (1, 0) := by rw [← hP1]; exact hPnat ⟨1, by omega⟩
    have h2 : Pnat 2 = (0, 1) := by rw [← hP2]; exact hPnat ⟨2, by omega⟩
    dsimp only [w]; rw [h0, h1, h2]
    have hD012 : 0 < detP ((0, 0) : P2) (1, 0) (0, 1) := by unfold detP; norm_num
    have hs0 := hs_ne ⟨0, by omega⟩; rw [hP0] at hs0
    have hs1 := hs_ne ⟨1, by omega⟩; rw [hP1] at hs1
    have hs2 := hs_ne ⟨2, by omega⟩; rw [hP2] at hs2
    rw [rayCross_tri_sum hD012 hs0 hs1 hs2 hy_Delta.1.ne' hy_Delta.2.1.ne' hy_Delta.2.2.ne',
      if_pos hy_Delta]
  have hrim_rev : w (1, 0) + w (2, 1) + w (0, 2) = 1 := by
    have h1 := rayCross_antisymm y d (Pnat 0) (Pnat 1)
    have h2 := rayCross_antisymm y d (Pnat 1) (Pnat 2)
    have h3 := rayCross_antisymm y d (Pnat 2) (Pnat 0)
    dsimp only [w] at hrim_sum ⊢
    linarith
  -- Permutation invariance of `List.sum`!
  have heq_perm : ((capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).map w).sum =
      ((capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)]).map w).sum :=
    (hperm_edges.map w).sum_eq
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at heq_perm
  have hsum_neg1 : ∑ k : C0.FaceIdx, (if inOpen k y then (-1 : ℤ) else 0) = -1 := by
    linarith [hsum_fwd, hsum_rev, hrim_sum, hrim_rev, heq_perm]
  -- Yet BOTH `i` and `j` (`i ≠ j`) contribute `-1`, so the sum is `≤ -2`!
  have hle_neg2 : ∑ k : C0.FaceIdx, (if inOpen k y then (-1 : ℤ) else 0) ≤ -2 := by
    have hnonpos : ∀ k : C0.FaceIdx, (if inOpen k y then (-1 : ℤ) else 0) ≤ 0 := fun k => by
      split_ifs <;> omega
    have hsub : ({i, j} : Finset C0.FaceIdx) ⊆ Finset.univ := Finset.subset_univ _
    have hsplit : ∑ k : C0.FaceIdx, (if inOpen k y then (-1 : ℤ) else 0) =
        (∑ k ∈ ({i, j} : Finset C0.FaceIdx), (if inOpen k y then (-1 : ℤ) else 0)) +
        (∑ k ∈ Finset.univ \ ({i, j} : Finset C0.FaceIdx), (if inOpen k y then (-1 : ℤ) else 0)) :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    have hrest : ∑ k ∈ Finset.univ \ ({i, j} : Finset C0.FaceIdx), (if inOpen k y then (-1 : ℤ) else 0) ≤ 0 :=
      Finset.sum_nonpos fun k _ => hnonpos k
    rw [hsplit, Finset.sum_pair hne, if_pos hyi, if_pos hyj]
    omega
  omega

set_option maxHeartbeats 800000 in
private lemma cap_weak_concavity_open (C0 : CapComplex) (h3 : 3 < C0.n)
    (P : Fin C0.n → P2) (Z : Fin C0.n → ℝ)
    (hdet_pos : ∀ i : C0.FaceIdx, 0 < detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2))
    (hP0 : P ⟨0, by omega⟩ = (0, 0))
    (hP1 : P ⟨1, by omega⟩ = (1, 0))
    (hP2 : P ⟨2, by omega⟩ = (0, 1))
    (hP_in_Delta : ∀ v : Fin C0.n, inTriClosedP (0, 0) (1, 0) (0, 1) (P v))
    (hvert_in_face : ∀ v : Fin C0.n, ∃ j : C0.FaceIdx, memFace v C0.faces[j])
    (hedge_adj : ∀ (i : C0.FaceIdx) (u v : Fin C0.n),
      Durer.Asymptotic.hasDirEdge C0.faces[i] u v →
      ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) →
      ∃ (j : C0.FaceIdx) (d : Fin C0.n),
        Durer.Asymptotic.hasDirEdge C0.faces[j] v u ∧
        (C0.faces[j] = (v, u, d) ∨ C0.faces[j] = (u, d, v) ∨ C0.faces[j] = (d, v, u)) ∧
        Z d < planeEval (P C0.faces[i].1) (Z C0.faces[i].1) (P C0.faces[i].2.1) (Z C0.faces[i].2.1)
                        (P C0.faces[i].2.2) (Z C0.faces[i].2.2) (P d))
    (hopen_disj : ∀ (i j : C0.FaceIdx) (x : P2),
      inTriOpenP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2) x →
      inTriOpenP (P C0.faces[j].1) (P C0.faces[j].2.1) (P C0.faces[j].2.2) x → i = j)
    (i j : C0.FaceIdx) (x : P2)
    (hx_j : inTriOpenP (P C0.faces[j].1) (P C0.faces[j].2.1) (P C0.faces[j].2.2) x) :
    planeEval (P C0.faces[j].1) (Z C0.faces[j].1) (P C0.faces[j].2.1) (Z C0.faces[j].2.1)
              (P C0.faces[j].2.2) (Z C0.faces[j].2.2) x ≤
    planeEval (P C0.faces[i].1) (Z C0.faces[i].1) (P C0.faces[i].2.1) (Z C0.faces[i].2.1)
              (P C0.faces[i].2.2) (Z C0.faces[i].2.2) x := by
  classical
  let inOpen : C0.FaceIdx → P2 → Prop := fun k y =>
    inTriOpenP (P C0.faces[k].1) (P C0.faces[k].2.1) (P C0.faces[k].2.2) y
  let inClosed : C0.FaceIdx → P2 → Prop := fun k y =>
    inTriClosedP (P C0.faces[k].1) (P C0.faces[k].2.1) (P C0.faces[k].2.2) y
  let L : C0.FaceIdx → P2 → ℝ := fun k y =>
    planeEval (P C0.faces[k].1) (Z C0.faces[k].1) (P C0.faces[k].2.1) (Z C0.faces[k].2.1)
              (P C0.faces[k].2.2) (Z C0.faces[k].2.2) y
  have hx_j : inOpen j x := hx_j
  show L j x ≤ L i x
  -- First show `x` is not equal to any vertex `P v` (since `inOpen j x` and `∀ v, P v ∉ inOpen j`? No,
  -- just check if `x = P v`, wait: perturb `x`? We only need `x ≠ P v` for all `v`, which holds by
  -- `hopen_disj` — wait: even simpler, if `x = P v`, take any `y` in `inOpen j` close to `x`, no!
  -- Actually, we can prove `∀ x, inOpen j x → (∀ v, P v ≠ x) → L j x ≤ L i x`, and then for arbitrary
  -- `x ∈ inOpen j` take `y ∈ inOpen j` close to `x` avoiding the finite set `{P v}` and pass to limit!
  -- Even simpler: prove `∀ v, P v ≠ x` directly! Every vertex `v` lies in some face `k`; if `P v = x ∈ inOpen j`,
  -- then `inOpen k` meets `inOpen j` (taking `(1-t) P v + t * centroid k` for tiny `t > 0`), so `k = j`,
  -- contradicting `inOpen j (P v)` since `detP = 0` at every vertex of `j`!!
  have hx_ne_v : ∀ v : Fin C0.n, P v ≠ x := by
    intro v hvx
    obtain ⟨k, hvk⟩ := hvert_in_face v
    -- Let `c_k` be the centroid of face `k`; for tiny `t ∈ (0, 1)`, `y_t = (1-t) P v + t c_k` lies in
    -- `inOpen k` AND in `inOpen j` (since `x = P v ∈ inOpen j` is open)!
    let a := P C0.faces[k].1; let b := P C0.faces[k].2.1; let c := P C0.faces[k].2.2
    let ck : P2 := ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
    have hck_open : inOpen k ck := by
      have hDk := hdet_pos k
      dsimp only [inOpen, inTriOpenP, ck]
      refine ⟨?_, ?_, ?_⟩ <;> (unfold detP at hDk ⊢; linarith)
    have hv_cl : inClosed k (P v) := by
      dsimp only [inClosed, inTriClosedP]
      have hDk := hdet_pos k
      rcases hvk with rfl | rfl | rfl
      · exact ⟨by rw [detP_self_outer], by rw [detP_cyc]; exact hDk.le, by rw [detP_self_right]⟩
      · exact ⟨by rw [detP_self_right], by rw [detP_self_outer], by rw [detP_cyc2]; exact hDk.le⟩
      · exact ⟨hDk.le, by rw [detP_self_right], by rw [detP_self_outer]⟩
    -- Pick `t ∈ (0, 1)` small enough so `(1-t) x + t ck ∈ inOpen j`!
    let aj := P C0.faces[j].1; let bj := P C0.faces[j].2.1; let cj := P C0.faces[j].2.2
    have hex_t : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        inOpen j ((1 - t) * x.1 + t * ck.1, (1 - t) * x.2 + t * ck.2) := by
      let g1 (t : ℝ) := (1 - t) * detP aj bj x + t * detP aj bj ck
      let g2 (t : ℝ) := (1 - t) * detP bj cj x + t * detP bj cj ck
      let g3 (t : ℝ) := (1 - t) * detP cj aj x + t * detP cj aj ck
      have hg1 : Continuous g1 := by fun_prop
      have hg2 : Continuous g2 := by fun_prop
      have hg3 : Continuous g3 := by fun_prop
      have hopen_t : IsOpen {t : ℝ | 0 < g1 t ∧ 0 < g2 t ∧ 0 < g3 t} :=
        (isOpen_lt continuous_const hg1).inter
          ((isOpen_lt continuous_const hg2).inter (isOpen_lt continuous_const hg3))
      have h0 : (0 : ℝ) ∈ {t : ℝ | 0 < g1 t ∧ 0 < g2 t ∧ 0 < g3 t} :=
        ⟨by simpa [g1, aj, bj] using hx_j.1, by simpa [g2, bj, cj] using hx_j.2.1, by simpa [g3, cj, aj] using hx_j.2.2⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_t 0 h0
      let t0 : ℝ := min (ε / 2) (1 / 2)
      have ht0_pos : 0 < t0 := lt_min (by positivity) (by norm_num)
      refine ⟨t0, ht0_pos, by linarith [min_le_right (ε / 2) (1 / 2)], ?_⟩
      have hmem : t0 ∈ {t : ℝ | 0 < g1 t ∧ 0 < g2 t ∧ 0 < g3 t} := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
        linarith [min_le_left (ε / 2) (1 / 2)])
      simpa only [Set.mem_ofPred_eq, g1, g2, g3, inOpen, inTriOpenP, detP_comb, aj, bj, cj] using hmem
    obtain ⟨t, ht0, ht1, hyj⟩ := hex_t
    set y : P2 := ((1 - t) * x.1 + t * ck.1, (1 - t) * x.2 + t * ck.2)
    have hyk : inOpen k y := by
      dsimp only [inOpen, inTriOpenP, y]
      rw [← hvx, detP_comb, detP_comb, detP_comb]
      refine ⟨by nlinarith [hv_cl.1, hck_open.1],
              by nlinarith [hv_cl.2.1, hck_open.2.1],
              by nlinarith [hv_cl.2.2, hck_open.2.2]⟩
    have hkj : k = j := hopen_disj k j y hyk hyj
    subst hkj
    rcases hvk with rfl | rfl | rfl
    · have := hx_j.1; rw [← hvx, detP_self_outer] at this; exact lt_irrefl 0 this
    · have := hx_j.1; rw [← hvx, detP_self_right] at this; exact lt_irrefl 0 this
    · have := hx_j.2.1; rw [← hvx, detP_self_right] at this; exact lt_irrefl 0 this
  -- Pick `x₀ ∈ inOpen i` such that the line through `x₀` and `x` avoids ALL vertices `P v`!
  let ci : P2 :=
    (((P C0.faces[i].1).1 + (P C0.faces[i].2.1).1 + (P C0.faces[i].2.2).1) / 3,
     ((P C0.faces[i].1).2 + (P C0.faces[i].2.1).2 + (P C0.faces[i].2.2).2) / 3)
  have hci_open : inOpen i ci := by
    have hDi := hdet_pos i
    dsimp only [inOpen, inTriOpenP, ci]
    refine ⟨?_, ?_, ?_⟩ <;> (unfold detP at hDi ⊢; linarith)
  obtain ⟨x₀, hx₀_open, havoid_v⟩ := exists_perturb_avoid_verts hci_open
    ((List.finRange C0.n).map P) (fun p hp => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp; exact hx_ne_v v)
  have havoid_all : ∀ v : Fin C0.n, detP x₀ x (P v) ≠ 0 := fun v =>
    havoid_v (P v) (List.mem_map_of_mem (List.mem_finRange v))
  let γ : ℝ → P2 := fun t => ((1 - t) * x₀.1 + t * x.1, (1 - t) * x₀.2 + t * x.2)
  -- Both `x₀` and `x` lie in `Δ`, so `γ(t) ∈ intΔ` for all `t ∈ (0, 1)` (in fact `x₀ ∈ inOpen i` and
  -- `x ∈ inOpen j` lie in `intΔ` too — well, at least in `Δ`! Actually, if `y ∈ inOpen k`, then for
  -- every rim edge `e` of `Δ`, `0 < detP e y` because the 3 vertices of `k` cannot ALL lie on `e`!).
  have hinOpen_intDelta : ∀ (k : C0.FaceIdx) (y : P2), inOpen k y → inTriOpenP (0, 0) (1, 0) (0, 1) y := fun k y hy =>
    ⟨detP_pos_of_inTriOpenP (hdet_pos k) hy (by simp) (hP_in_Delta _).1 (hP_in_Delta _).1 (hP_in_Delta _).1,
     detP_pos_of_inTriOpenP (hdet_pos k) hy (by simp) (hP_in_Delta _).2.1 (hP_in_Delta _).2.1 (hP_in_Delta _).2.1,
     detP_pos_of_inTriOpenP (hdet_pos k) hy (by simp) (hP_in_Delta _).2.2 (hP_in_Delta _).2.2 (hP_in_Delta _).2.2⟩
  have hx₀_intD := hinOpen_intDelta i x₀ hx₀_open
  have hx_intD := hinOpen_intDelta j x hx_j
  -- Ray-marching strong induction on `n = (Finset.univ.filter fun k => L k x < L f x).card`!
  have hmarch : ∀ (n : ℕ) (f : C0.FaceIdx) (t : ℝ),
      (Finset.univ.filter fun k : C0.FaceIdx => L k x < L f x).card = n →
      0 ≤ t → t < 1 →
      (∃ ε > 0, ∀ s, t < s → s < t + ε → inOpen f (γ s)) →
      L j x ≤ L f x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f t hcard ht0 ht1 ⟨ε, hε, hstep⟩
      by_cases hfj : f = j
      · subst hfj; exact le_rfl
      · -- Since `f ≠ j` and `x ∈ inOpen j`, `¬ inClosed f x`!
        set s₀ := min (t + ε / 2) ((t + 1) / 2)
        have hs₀_gt : t < s₀ := lt_min (by linarith) (by linarith)
        have hs₀_lt1 : s₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hs₀_open : inOpen f (γ s₀) := hstep s₀ hs₀_gt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        have hnot_cl : ¬ inClosed f x := by
          intro hcl
          have hex_l : ∃ r : ℝ, s₀ < r ∧ r < 1 ∧ inOpen j (γ r) := by
            let aj := P C0.faces[j].1; let bj := P C0.faces[j].2.1; let cj := P C0.faces[j].2.2
            have hopen_r : IsOpen {r : ℝ | 0 < detP aj bj (γ r) ∧ 0 < detP bj cj (γ r) ∧ 0 < detP cj aj (γ r)} := by
              have hc : ∀ u v : P2, Continuous (fun r : ℝ => detP u v (γ r)) := fun u v => by
                have : (fun r : ℝ => detP u v (γ r)) = fun r => (1 - r) * detP u v x₀ + r * detP u v x := by
                  funext r; exact detP_comb u v x₀ x r
                rw [this]; fun_prop
              exact (isOpen_lt continuous_const (hc aj bj)).inter
                ((isOpen_lt continuous_const (hc bj cj)).inter (isOpen_lt continuous_const (hc cj aj)))
            have h1 : (1 : ℝ) ∈ {r : ℝ | 0 < detP aj bj (γ r) ∧ 0 < detP bj cj (γ r) ∧ 0 < detP cj aj (γ r)} := by
              have hγ1 : γ 1 = x := by ext <;> simp [γ]
              simpa [hγ1, aj, bj, cj, inOpen, inTriOpenP] using hx_j
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_r 1 h1
            let r : ℝ := max ((s₀ + 1) / 2) (1 - δ / 2)
            have hr_gt : s₀ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            have hr_lt1 : r < 1 := max_lt (by linarith) (by linarith)
            refine ⟨r, hr_gt, hr_lt1, ?_⟩
            have hmem : r ∈ {r : ℝ | 0 < detP aj bj (γ r) ∧ 0 < detP bj cj (γ r) ∧ 0 < detP cj aj (γ r)} := hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [le_max_right ((s₀ + 1) / 2) (1 - δ / 2)], by linarith⟩)
            exact hmem
          obtain ⟨r, hr0, hr1, hyj⟩ := hex_l
          -- Show `γ r ∈ inOpen f` since `γ r` is a strict convex comb of `γ s₀ ∈ inOpen f` and `x ∈ inClosed f`!
          have hyf : inOpen f (γ r) := by
            have hlam : ∀ u v : P2, 0 < detP u v (γ s₀) → 0 ≤ detP u v x → 0 < detP u v (γ r) := by
              intro u v h1 h2
              have hlin : detP u v (γ r) = ((1 - r) / (1 - s₀)) * detP u v (γ s₀) + ((r - s₀) / (1 - s₀)) * detP u v x := by
                dsimp only [γ]; rw [detP_comb, detP_comb]
                have hne : (1 - s₀) ≠ 0 := by linarith
                field_simp [hne]; ring
              rw [hlin]
              have hc1 : 0 < (1 - r) / (1 - s₀) := div_pos (by linarith) (by linarith)
              have hc2 : 0 ≤ (r - s₀) / (1 - s₀) := div_nonneg (by linarith) (by linarith)
              nlinarith
            exact ⟨hlam _ _ hs₀_open.1 hcl.1, hlam _ _ hs₀_open.2.1 hcl.2.1, hlam _ _ hs₀_open.2.2 hcl.2.2⟩
          exact hfj (hopen_disj f j (γ r) hyf hyj)
        -- Since `¬ inClosed f x`, at least one of the 3 edge-dets of `f` at `x` is `< 0`!
        -- For each edge `e` with `detP e x < 0`, the unique root `t_e ∈ (s₀, 1)` where `detP e (γ t_e) = 0` is
        -- `t_e = detP e x₀ / (detP e x₀ - detP e x)`! Pick the MINIMUM such root `t'`!
        let e1 := (C0.faces[f].1, C0.faces[f].2.1)
        let e2 := (C0.faces[f].2.1, C0.faces[f].2.2)
        let e3 := (C0.faces[f].2.2, C0.faces[f].1)
        let dVal (e : Fin C0.n × Fin C0.n) (s : ℝ) : ℝ := detP (P e.1) (P e.2) (γ s)
        have hdVal_lin : ∀ e s, dVal e s = (1 - s) * detP (P e.1) (P e.2) x₀ + s * detP (P e.1) (P e.2) x :=
          fun e s => detP_comb (P e.1) (P e.2) x₀ x s
        have hdVal_s0 : 0 < dVal e1 s₀ ∧ 0 < dVal e2 s₀ ∧ 0 < dVal e3 s₀ := hs₀_open
        have hroot_of_neg : ∀ e, 0 < dVal e s₀ → detP (P e.1) (P e.2) x < 0 →
            ∃ te : ℝ, s₀ < te ∧ te < 1 ∧ dVal e te = 0 ∧
              (∀ s, s < te → 0 < dVal e s) ∧ (∀ s, te < s → dVal e s < 0) := by
          intro e hs0_pos hx_neg
          have hdiff : dVal e s₀ - detP (P e.1) (P e.2) x > 0 := by linarith
          -- `dVal e s = ((1 - s)/(1 - s₀)) * dVal e s₀ + ((s - s₀)/(1 - s₀)) * detP e x`
          set te := (s₀ * (-detP (P e.1) (P e.2) x) + 1 * dVal e s₀) / (dVal e s₀ - detP (P e.1) (P e.2) x)
          have hlin : ∀ s, dVal e s = ((te - s) / (1 - s₀)) * (dVal e s₀ - detP (P e.1) (P e.2) x) := by
            intro s
            rw [hdVal_lin e s]
            have hls0 := hdVal_lin e s₀
            have hne1 : 1 - s₀ ≠ 0 := by linarith
            have hne2 : dVal e s₀ - detP (P e.1) (P e.2) x ≠ 0 := hdiff.ne'
            dsimp only [te]
            field_simp [hne1, hne2]
            rw [hls0]
            ring
          refine ⟨te, ?_, ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
          · dsimp only [te]; rw [lt_div_iff₀ hdiff]; nlinarith
          · dsimp only [te]; rw [div_lt_iff₀ hdiff]; nlinarith
          · rw [hlin te]; simp
          · rw [hlin s]; exact mul_pos (div_pos (by linarith) (by linarith)) hdiff
          · rw [hlin s]; exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by linarith)) hdiff
        -- Pick the exit edge `(u, v)` with minimum exit parameter `t' ∈ (s₀, 1)`!
        -- All 3 edges have `dVal e t' ≥ 0`, the exit edge has `dVal (u,v) t' = 0` and `detP u v x < 0`,
        -- and the other 2 edges MUST have `dVal > 0` at `t'` (otherwise `γ t'` is a vertex, contradicting `havoid_all`)!
        have hex_exit : ∃ (u v : Fin C0.n) (t' : ℝ),
            Durer.Asymptotic.hasDirEdge C0.faces[f] u v ∧
            s₀ < t' ∧ t' < 1 ∧
            detP (P u) (P v) (γ t') = 0 ∧
            detP (P u) (P v) x < 0 ∧
            (∀ w : Fin C0.n, w = C0.faces[f].1 ∨ w = C0.faces[f].2.1 ∨ w = C0.faces[f].2.2 →
              w ≠ u → w ≠ v → 0 < detP (P v) (P w) (γ t') ∧ 0 < detP (P w) (P u) (γ t')) := by
          let negEdges : List (Fin C0.n × Fin C0.n) :=
            [e1, e2, e3].filter fun e => decide (detP (P e.1) (P e.2) x < 0)
          have hne_neg : negEdges ≠ [] := by
            intro hnil
            apply hnot_cl
            have hge : ∀ e ∈ [e1, e2, e3], 0 ≤ detP (P e.1) (P e.2) x := by
              intro e he
              by_contra hlt; push Not at hlt
              have hmem : e ∈ negEdges := List.mem_filter.mpr ⟨he, decide_eq_true hlt⟩
              rw [hnil] at hmem; cases hmem
            exact ⟨hge e1 (by simp), hge e2 (by simp), hge e3 (by simp)⟩
          -- Compute explicit root `rootOf e` for any `e ∈ negEdges`!
          let rootOf (e : Fin C0.n × Fin C0.n) : ℝ :=
            (s₀ * (-detP (P e.1) (P e.2) x) + dVal e s₀) / (dVal e s₀ - detP (P e.1) (P e.2) x)
          have hneg_fin : negEdges.toFinset.Nonempty := by
            cases hne : negEdges with
            | nil => exact absurd hne hne_neg
            | cons hd tl => exact ⟨hd, List.mem_toFinset.mpr (by simp)⟩
          obtain ⟨eMin, heMin_mem, heMin_le⟩ := Finset.exists_min_image negEdges.toFinset rootOf hneg_fin
          have heMin_f := List.mem_filter.mp (List.mem_toFinset.mp heMin_mem)
          have heMin_neg : detP (P eMin.1) (P eMin.2) x < 0 := of_decide_eq_true heMin_f.2
          have heMin_s0 : 0 < dVal eMin s₀ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at heMin_f
            rcases heMin_f.1 with rfl | rfl | rfl
            · exact hdVal_s0.1
            · exact hdVal_s0.2.1
            · exact hdVal_s0.2.2
          set t' := rootOf eMin
          have ht'_props : s₀ < t' ∧ t' < 1 ∧ dVal eMin t' = 0 := by
            have hdiff : dVal eMin s₀ - detP (P eMin.1) (P eMin.2) x > 0 := by linarith
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [t', rootOf]; rw [lt_div_iff₀ hdiff]; nlinarith
            · dsimp only [t', rootOf]; rw [div_lt_iff₀ hdiff]; nlinarith
            · rw [hdVal_lin eMin t']
              have hls0 := hdVal_lin eMin s₀
              have hne1 : 1 - s₀ ≠ 0 := by linarith
              have hne2 : dVal eMin s₀ - detP (P eMin.1) (P eMin.2) x ≠ 0 := hdiff.ne'
              dsimp only [t', rootOf]; rw [hls0] at hne2 ⊢; field_simp [hne1, hne2]; ring
          -- Every edge `e ∈ [e1, e2, e3]` has `0 ≤ dVal e t'`!
          have hall_nn : ∀ e ∈ [e1, e2, e3], 0 ≤ dVal e t' := by
            intro e he
            have he_s0 : 0 < dVal e s₀ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl
              · exact hdVal_s0.1
              · exact hdVal_s0.2.1
              · exact hdVal_s0.2.2
            by_cases hneg : detP (P e.1) (P e.2) x < 0
            · have hle : t' ≤ rootOf e := heMin_le e (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he, decide_eq_true hneg⟩))
              have hdiff : dVal e s₀ - detP (P e.1) (P e.2) x > 0 := by linarith
              have hlin : dVal e t' = ((rootOf e - t') / (1 - s₀)) * (dVal e s₀ - detP (P e.1) (P e.2) x) := by
                rw [hdVal_lin e t']
                have hls0 := hdVal_lin e s₀
                have hne1 : 1 - s₀ ≠ 0 := by linarith
                have hne2 : dVal e s₀ - detP (P e.1) (P e.2) x ≠ 0 := hdiff.ne'
                dsimp only [rootOf]; field_simp [hne1, hne2]; rw [hls0]; ring
              rw [hlin]
              exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hdiff.le
            · push Not at hneg
              have hlin : dVal e t' = ((1 - t') / (1 - s₀)) * dVal e s₀ + ((t' - s₀) / (1 - s₀)) * detP (P e.1) (P e.2) x := by
                rw [hdVal_lin e t']
                have hls0 := hdVal_lin e s₀
                have hne1 : 1 - s₀ ≠ 0 := by linarith
                rw [hls0]; field_simp [hne1]; ring
              rw [hlin]
              exact add_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) he_s0.le)
                (mul_nonneg (div_nonneg (by linarith) (by linarith)) hneg)
          -- No OTHER edge can vanish at `t'`, because two edges of `f` meeting at vertex `q` both
          -- vanishing at `γ t'` forces `γ t' = P q`, contradicting `havoid_all q`!
          have htwo_zero_imp : ∀ (p1 p2 p3 : Fin C0.n),
              detP (P p1) (P p2) (P p3) ≠ 0 →
              detP (P p1) (P p2) (γ t') = 0 → detP (P p2) (P p3) (γ t') = 0 → False := by
            intro p1 p2 p3 hDne h01 h02
            have hγ_eq : γ t' = P p2 := detP_two_zero_eq hDne h01 h02
            apply havoid_all p2
            rw [← hγ_eq]; unfold detP γ; ring
          have hDf := hdet_pos f
          have hdir_eMin : Durer.Asymptotic.hasDirEdge C0.faces[f] eMin.1 eMin.2 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at heMin_f
            rcases heMin_f.1 with h | h | h
            · rw [h]; exact Or.inl ⟨rfl, rfl⟩
            · rw [h]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · rw [h]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          refine ⟨eMin.1, eMin.2, t', hdir_eMin, ht'_props.1, ht'_props.2.1, ht'_props.2.2, heMin_neg, ?_⟩
          intro w hw hwu hwv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heMin_f
          rcases heMin_f.1 with h | h | h
          · rw [h] at hwu hwv ht'_props ⊢
            dsimp only [e1] at hwu hwv ht'_props ⊢
            have hw_eq : w = C0.faces[f].2.2 := by rcases hw with rfl | rfl | rfl <;> tauto
            subst hw_eq
            have hnn2 := hall_nn e2 (by simp)
            have hnn3 := hall_nn e3 (by simp)
            refine ⟨lt_of_le_of_ne hnn2 (fun h0 => htwo_zero_imp _ _ _ hDf.ne' ht'_props.2.2 h0.symm),
                    lt_of_le_of_ne hnn3 (fun h0 => htwo_zero_imp _ _ _ (by rw [detP_cyc, detP_cyc]; exact hDf.ne') h0.symm ht'_props.2.2)⟩
          · rw [h] at hwu hwv ht'_props ⊢
            dsimp only [e2] at hwu hwv ht'_props ⊢
            have hw_eq : w = C0.faces[f].1 := by rcases hw with rfl | rfl | rfl <;> tauto
            subst hw_eq
            have hnn3 := hall_nn e3 (by simp)
            have hnn1 := hall_nn e1 (by simp)
            refine ⟨lt_of_le_of_ne hnn3 (fun h0 => htwo_zero_imp _ _ _ (by rw [detP_cyc]; exact hDf.ne') ht'_props.2.2 h0.symm),
                    lt_of_le_of_ne hnn1 (fun h0 => htwo_zero_imp _ _ _ hDf.ne' h0.symm ht'_props.2.2)⟩
          · rw [h] at hwu hwv ht'_props ⊢
            dsimp only [e3] at hwu hwv ht'_props ⊢
            have hw_eq : w = C0.faces[f].2.1 := by rcases hw with rfl | rfl | rfl <;> tauto
            subst hw_eq
            have hnn1 := hall_nn e1 (by simp)
            have hnn2 := hall_nn e2 (by simp)
            refine ⟨lt_of_le_of_ne hnn1 (fun h0 => htwo_zero_imp _ _ _ (by rw [detP_cyc, detP_cyc]; exact hDf.ne') ht'_props.2.2 h0.symm),
                    lt_of_le_of_ne hnn2 (fun h0 => htwo_zero_imp _ _ _ (by rw [detP_cyc]; exact hDf.ne') h0.symm ht'_props.2.2)⟩
        obtain ⟨u, v, t', hdir_uv, ht'_gt, ht'_lt1, hdet_t', hdet_x_neg, hother_pos⟩ := hex_exit
        -- `(u, v)` CANNOT be a CCW rim edge `(0,1), (1,2), (2,0)`, because `γ t' ∈ intΔ`!
        have hnotRim : ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) := by
          have hγt'_intD : inTriOpenP (0, 0) (1, 0) (0, 1) (γ t') := by
            dsimp only [inTriOpenP, γ]
            rw [detP_comb, detP_comb, detP_comb]
            have ht'0 : 0 < t' := by linarith
            refine ⟨by nlinarith [hx₀_intD.1, hx_intD.1],
                    by nlinarith [hx₀_intD.2.1, hx_intD.2.1],
                    by nlinarith [hx₀_intD.2.2, hx_intD.2.2]⟩
          rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
          · have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
            have hv' : v = ⟨1, by omega⟩ := Fin.ext hv
            rw [hu', hv', hP0, hP1] at hdet_t'; linarith [hγt'_intD.1]
          · have hu' : u = ⟨1, by omega⟩ := Fin.ext hu
            have hv' : v = ⟨2, by omega⟩ := Fin.ext hv
            rw [hu', hv', hP1, hP2] at hdet_t'; linarith [hγt'_intD.2.1]
          · have hu' : u = ⟨2, by omega⟩ := Fin.ext hu
            have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
            rw [hu', hv', hP2, hP0] at hdet_t'; linarith [hγt'_intD.2.2]
        -- Get adjacent face `f'` across `(u, v)` with opposite vertex `d` and local strict concavity!
        obtain ⟨f', d, hdir_vu, hf'_tri, hloc_d⟩ := hedge_adj f u v hdir_uv hnotRim
        -- Step A: `L f' x < L f x`!
        have hL_drop : L f' x < L f x := by
          -- Rewrite `L f` and `L f'` in cyclic order `(u, v, c)` and `(v, u, d)`!
          have hf_cyc : ∃ c : Fin C0.n, (C0.faces[f] = (u, v, c) ∨ C0.faces[f] = (v, c, u) ∨ C0.faces[f] = (c, u, v)) := by
            rcases hf_eq : C0.faces[f] with ⟨a, b, c⟩
            rw [hf_eq] at hdir_uv
            rcases hdir_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨c, Or.inl rfl⟩
            · exact ⟨a, Or.inr (Or.inr rfl)⟩
            · exact ⟨b, Or.inr (Or.inl rfl)⟩
          obtain ⟨c, hc_tri⟩ := hf_cyc
          have hLf_eq : ∀ y : P2, L f y = planeEval (P u) (Z u) (P v) (Z v) (P c) (Z c) y := fun y => by
            dsimp only [L]
            rcases hc_tri with h | h | h
            · rw [h]
            · rw [h]; exact planeEval_cyc
            · rw [h]; exact planeEval_cyc2
          have hLf'_eq : ∀ y : P2, L f' y = planeEval (P v) (Z v) (P u) (Z u) (P d) (Z d) y := fun y => by
            dsimp only [L]
            rcases hf'_tri with h | h | h
            · rw [h]
            · rw [h]; exact planeEval_cyc
            · rw [h]; exact planeEval_cyc2
          have hD1 : 0 < detP (P u) (P v) (P c) := by
            have h := hdet_pos f
            rcases hc_tri with he | he | he <;> rw [he] at h <;> dsimp only at h
            · exact h
            · rwa [detP_cyc] at h
            · rwa [detP_cyc2] at h
          have hD2 : 0 < detP (P v) (P u) (P d) := by
            have h := hdet_pos f'
            rcases hf'_tri with he | he | he <;> rw [he] at h <;> dsimp only at h
            · exact h
            · rwa [detP_cyc] at h
            · rwa [detP_cyc2] at h
          rw [hLf_eq, hLf'_eq]
          change Z d < L f (P d) at hloc_d
          rw [hLf_eq] at hloc_d
          exact plane_strict_lt_of_side hD1 hD2 hloc_d (by rw [detP_swap]; linarith)
        -- Step B: `γ t'` lies STRICTLY inside open segment `(P u, P v)`, so for `s` slightly above `t'`, `γ s ∈ inOpen f'`!
        have hstep' : ∃ ε' > 0, ∀ s, t' < s → s < t' + ε' → inOpen f' (γ s) := by
          have hD2 : 0 < detP (P v) (P u) (P d) := by
            have h := hdet_pos f'
            rcases hf'_tri with he | he | he <;> rw [he] at h <;> dsimp only at h
            · exact h
            · rwa [detP_cyc] at h
            · rwa [detP_cyc2] at h
          -- Because `γ t'` is strictly on the segment `(P u, P v)`:
          -- Show `0 < detP (P u) (P d) (γ t')` and `0 < detP (P d) (P v) (γ t')`!
          -- Wait: `γ t' = (1 - α) P u + α P v` with `0 < α < 1`!
          -- How do we know `0 < α < 1`? From `hother_pos c`!
          have hf_c : ∃ c : Fin C0.n, (c = C0.faces[f].1 ∨ c = C0.faces[f].2.1 ∨ c = C0.faces[f].2.2) ∧
              c ≠ u ∧ c ≠ v ∧ 0 < detP (P u) (P v) (P c) := by
            have hDf := hdet_pos f
            have hne_pair : C0.faces[f].1 ≠ C0.faces[f].2.1 ∧ C0.faces[f].2.1 ≠ C0.faces[f].2.2 ∧
                C0.faces[f].2.2 ≠ C0.faces[f].1 := by
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
              · rw [h, detP_self_left] at hDf; exact lt_irrefl 0 hDf
              · rw [h, detP_self_right] at hDf; exact lt_irrefl 0 hDf
              · rw [h, detP_self_outer] at hDf; exact lt_irrefl 0 hDf
            rcases hdir_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨C0.faces[f].2.2, Or.inr (Or.inr rfl), by rw [← h1]; exact hne_pair.2.2,
                by rw [← h2]; exact hne_pair.2.1.symm, by rw [← h1, ← h2]; exact hDf⟩
            · exact ⟨C0.faces[f].1, Or.inl rfl, by rw [← h1]; exact hne_pair.1,
                by rw [← h2]; exact hne_pair.2.2.symm, by rw [← h1, ← h2, detP_cyc]; exact hDf⟩
            · exact ⟨C0.faces[f].2.1, Or.inr (Or.inl rfl), by rw [← h1]; exact hne_pair.2.1,
                by rw [← h2]; exact hne_pair.1.symm, by rw [← h1, ← h2, detP_cyc, detP_cyc]; exact hDf⟩
          obtain ⟨c, hc_mem, hcu, hcv, hDuc⟩ := hf_c
          have ⟨hpos_vc, hpos_cu⟩ := hother_pos c hc_mem hcu hcv
          -- Since `detP u v (γ t') = 0`, `detP u d (γ t') / detP v u d = detP c u (γ t') / detP u v c > 0`
          -- and `detP d v (γ t') / detP v u d = detP v c (γ t') / detP u v c > 0`!
          have hid_ud : detP (P u) (P v) (P c) * detP (P u) (P d) (γ t') =
              detP (P v) (P u) (P d) * detP (P c) (P u) (γ t') := by
            unfold detP at hdet_t' ⊢
            linear_combination
              (((P d).1 - (P u).1) * ((P c).2 - (P u).2) - ((P d).2 - (P u).2) * ((P c).1 - (P u).1)) * hdet_t'
          have hid_dv : detP (P u) (P v) (P c) * detP (P d) (P v) (γ t') =
              detP (P v) (P u) (P d) * detP (P v) (P c) (γ t') := by
            unfold detP at hdet_t' ⊢
            linear_combination
              (((P c).1 - (P v).1) * ((P d).2 - (P v).2) - ((P c).2 - (P v).2) * ((P d).1 - (P v).1)) * hdet_t'
          have hpos_ud : 0 < detP (P u) (P d) (γ t') := by
            have hmul : 0 < detP (P u) (P v) (P c) * detP (P u) (P d) (γ t') := by
              rw [hid_ud]; exact mul_pos hD2 hpos_cu
            by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hDuc.le hle]
          have hpos_dv : 0 < detP (P d) (P v) (γ t') := by
            have hmul : 0 < detP (P u) (P v) (P c) * detP (P d) (P v) (γ t') := by
              rw [hid_dv]; exact mul_pos hD2 hpos_vc
            by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hDuc.le hle]
          -- For `s > t'`, `detP v u (γ s) = ((s - t') / (1 - t')) * detP v u x > 0`!
          have hpos_vu : ∀ s, t' < s → 0 < detP (P v) (P u) (γ s) := by
            intro s hs
            have hlin : detP (P v) (P u) (γ s) = ((s - t') / (1 - t')) * detP (P v) (P u) x := by
              dsimp only [γ]; rw [detP_comb]
              have h0 : (1 - t') * detP (P v) (P u) x₀ + t' * detP (P v) (P u) x = 0 := by
                rw [← detP_comb, detP_swap, hdet_t', neg_zero]
              have hne : 1 - t' ≠ 0 := by linarith
              field_simp [hne]; linear_combination (1 - s) * h0
            rw [hlin]
            exact mul_pos (div_pos (by linarith) (by linarith)) (by rw [detP_swap]; linarith)
          -- By continuity of `detP u d (γ s)` and `detP d v (γ s)` at `t'`, they stay `> 0` on `(t', t' + ε')`!
          have hcont_lin : ∀ p q : P2, Continuous (fun s : ℝ => detP p q (γ s)) := fun p q => by
            have : (fun s : ℝ => detP p q (γ s)) = fun s => (1 - s) * detP p q x₀ + s * detP p q x := by
              funext s; exact detP_comb p q x₀ x s
            rw [this]; fun_prop
          have hopen_s : IsOpen {s : ℝ | 0 < detP (P u) (P d) (γ s) ∧ 0 < detP (P d) (P v) (γ s)} :=
            (isOpen_lt continuous_const (hcont_lin _ _)).inter (isOpen_lt continuous_const (hcont_lin _ _))
          obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp hopen_s t' ⟨hpos_ud, hpos_dv⟩
          refine ⟨ε', hε', fun s hs1 hs2 => ?_⟩
          have hm := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
          have h1 := hpos_vu s hs1
          have h2 := hm.1
          have h3 := hm.2
          dsimp only [inOpen, inTriOpenP]
          rcases hf'_tri with he | he | he <;> rw [he]
          · exact ⟨h1, h2, h3⟩
          · exact ⟨h2, h3, h1⟩
          · exact ⟨h3, h1, h2⟩
        -- Step C: Apply IH to `f'` (whose `filter` card is strictly smaller than `f`'s)!
        have hsub_ss : (Finset.univ.filter fun k : C0.FaceIdx => L k x < L f' x) ⊂
            (Finset.univ.filter fun k : C0.FaceIdx => L k x < L f x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun k hk => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_univ k, lt_trans hk.2 hL_drop⟩
          · have hf'_in : f' ∈ Finset.univ.filter (fun k : C0.FaceIdx => L k x < L f x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ f', hL_drop⟩
            rw [← heq, Finset.mem_filter] at hf'_in
            exact lt_irrefl _ hf'_in.2
        have hcard' : (Finset.univ.filter fun k : C0.FaceIdx => L k x < L f' x).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hsub_ss
        have hres := ih _ hcard' f' t' rfl (by linarith) ht'_lt1 hstep'
        linarith
  -- Start the march at `t = 0`, `f = i`!
  have hstep0 : ∃ ε > 0, ∀ s, 0 < s → s < 0 + ε → inOpen i (γ s) := by
    have hcont_lin : ∀ p q : P2, Continuous (fun s : ℝ => detP p q (γ s)) := fun p q => by
      have : (fun s : ℝ => detP p q (γ s)) = fun s => (1 - s) * detP p q x₀ + s * detP p q x := by
        funext s; exact detP_comb p q x₀ x s
      rw [this]; fun_prop
    have hopen_s : IsOpen {s : ℝ | 0 < detP (P C0.faces[i].1) (P C0.faces[i].2.1) (γ s) ∧
        0 < detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (γ s) ∧
        0 < detP (P C0.faces[i].2.2) (P C0.faces[i].1) (γ s)} :=
      (isOpen_lt continuous_const (hcont_lin _ _)).inter
        ((isOpen_lt continuous_const (hcont_lin _ _)).inter (isOpen_lt continuous_const (hcont_lin _ _)))
    have hγ0 : γ 0 = x₀ := by ext <;> simp [γ]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_s 0 (by simpa [hγ0, inOpen, inTriOpenP] using hx₀_open)
    exact ⟨ε, hε, fun s hs1 hs2 => hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs1]; linarith)⟩
  exact hmarch (Finset.univ.filter fun k : C0.FaceIdx => L k x < L i x).card i 0 rfl le_rfl zero_lt_one hstep0

set_option maxHeartbeats 400000 in
private lemma cap_not_inClosed_of_not_mem (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryQ : Fin C0.n → ℚ × ℚ × ℚ)
    (hsum : ∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1)
    (hint : ∀ v : Fin C0.n, 3 ≤ v.val → 0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2)
    (hP_inj : Function.Injective (fun v : Fin C0.n => baryP2 (baryQ v)))
    (hdet_pos : ∀ i : C0.FaceIdx,
      0 < detP (baryP2 (baryQ C0.faces[i].1)) (baryP2 (baryQ C0.faces[i].2.1)) (baryP2 (baryQ C0.faces[i].2.2)))
    (hP0 : baryP2 (baryQ ⟨0, by omega⟩) = (0, 0))
    (hP1 : baryP2 (baryQ ⟨1, by omega⟩) = (1, 0))
    (hP2 : baryP2 (baryQ ⟨2, by omega⟩) = (0, 1))
    (hvert_in_face : ∀ v : Fin C0.n, ∃ j : C0.FaceIdx, memFace v C0.faces[j])
    (hedge_adj_top : ∀ (i : C0.FaceIdx) (u v : Fin C0.n),
      Durer.Asymptotic.hasDirEdge C0.faces[i] u v →
      ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) →
      ∃ (j : C0.FaceIdx) (d : Fin C0.n),
        Durer.Asymptotic.hasDirEdge C0.faces[j] v u ∧
        (C0.faces[j] = (v, u, d) ∨ C0.faces[j] = (u, d, v) ∨ C0.faces[j] = (d, v, u)))
    (hopen_disj : ∀ (i j : C0.FaceIdx) (x : P2),
      inTriOpenP (baryP2 (baryQ C0.faces[i].1)) (baryP2 (baryQ C0.faces[i].2.1)) (baryP2 (baryQ C0.faces[i].2.2)) x →
      inTriOpenP (baryP2 (baryQ C0.faces[j].1)) (baryP2 (baryQ C0.faces[j].2.1)) (baryP2 (baryQ C0.faces[j].2.2)) x → i = j)
    (i : C0.FaceIdx) (q : Fin C0.n)
    (hq1 : q ≠ C0.faces[i].1) (hq2 : q ≠ C0.faces[i].2.1) (hq3 : q ≠ C0.faces[i].2.2) :
    ¬ inTriClosedP (baryP2 (baryQ C0.faces[i].1)) (baryP2 (baryQ C0.faces[i].2.1))
        (baryP2 (baryQ C0.faces[i].2.2)) (baryP2 (baryQ q)) := by
  let P : Fin C0.n → P2 := fun v => baryP2 (baryQ v)
  have hP0' : P ⟨0, by omega⟩ = (0, 0) := hP0
  have hP1' : P ⟨1, by omega⟩ = (1, 0) := hP1
  have hP2' : P ⟨2, by omega⟩ = (0, 1) := hP2
  let inOpen : C0.FaceIdx → P2 → Prop := fun k x =>
    inTriOpenP (P C0.faces[k].1) (P C0.faces[k].2.1) (P C0.faces[k].2.2) x
  let inClosed : C0.FaceIdx → P2 → Prop := fun k x =>
    inTriClosedP (P C0.faces[k].1) (P C0.faces[k].2.1) (P C0.faces[k].2.2) x
  intro hcl
  have hDi := hdet_pos i
  have hne_q : P q ≠ P C0.faces[i].1 ∧ P q ≠ P C0.faces[i].2.1 ∧ P q ≠ P C0.faces[i].2.2 :=
    ⟨fun h => hq1 (hP_inj h), fun h => hq2 (hP_inj h), fun h => hq3 (hP_inj h)⟩
  have htwo_z : ∀ (p1 p2 p3 : Fin C0.n), detP (P p1) (P p2) (P p3) ≠ 0 →
      detP (P p1) (P p2) (P q) = 0 → detP (P p2) (P p3) (P q) = 0 → P q = P p2 :=
    fun _ _ _ hDne h01 h02 => detP_two_zero_eq hDne h01 h02
  obtain ⟨j, hqj⟩ := hvert_in_face q
  have hji : j ≠ i := by
    intro heq; subst heq
    rcases hqj with rfl | rfl | rfl <;> tauto
  let aj := P C0.faces[j].1; let bj := P C0.faces[j].2.1; let cj := P C0.faces[j].2.2
  let cj_mid : P2 := ((aj.1 + bj.1 + cj.1) / 3, (aj.2 + bj.2 + cj.2) / 3)
  have hcj_open : inOpen j cj_mid := by
    have hDj := hdet_pos j
    dsimp only [inOpen, inTriOpenP, cj_mid]
    refine ⟨?_, ?_, ?_⟩ <;> (unfold detP at hDj ⊢; linarith)
  have hq_clj : inClosed j (P q) := by
    have hDj := hdet_pos j
    dsimp only [inClosed, inTriClosedP]
    rcases hqj with rfl | rfl | rfl
    · exact ⟨by rw [detP_self_outer], by rw [detP_cyc]; exact hDj.le, by rw [detP_self_right]⟩
    · exact ⟨by rw [detP_self_right], by rw [detP_self_outer], by rw [detP_cyc2]; exact hDj.le⟩
    · exact ⟨hDj.le, by rw [detP_self_right], by rw [detP_self_outer]⟩
  by_cases hopen_i : inOpen i (P q)
  · have hex_t : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        inOpen i ((1 - t) * (P q).1 + t * cj_mid.1, (1 - t) * (P q).2 + t * cj_mid.2) := by
      have hcont : ∀ u v : P2, Continuous (fun t : ℝ => (1 - t) * detP u v (P q) + t * detP u v cj_mid) :=
        fun _ _ => by fun_prop
      have ho : IsOpen {t : ℝ | 0 < (1 - t) * detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P q) + t * detP (P C0.faces[i].1) (P C0.faces[i].2.1) cj_mid ∧
          0 < (1 - t) * detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (P q) + t * detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) cj_mid ∧
          0 < (1 - t) * detP (P C0.faces[i].2.2) (P C0.faces[i].1) (P q) + t * detP (P C0.faces[i].2.2) (P C0.faces[i].1) cj_mid} :=
        (isOpen_lt continuous_const (hcont _ _)).inter
          ((isOpen_lt continuous_const (hcont _ _)).inter (isOpen_lt continuous_const (hcont _ _)))
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 (⟨by simpa using hopen_i.1, by simpa using hopen_i.2.1, by simpa using hopen_i.2.2⟩)
      let t : ℝ := min (ε / 2) (1 / 2)
      have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
      refine ⟨t, ht0, by linarith [min_le_right (ε / 2) (1 / 2)], ?_⟩
      have hm : t ∈ {t : ℝ | 0 < (1 - t) * detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P q) + t * detP (P C0.faces[i].1) (P C0.faces[i].2.1) cj_mid ∧
          0 < (1 - t) * detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (P q) + t * detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) cj_mid ∧
          0 < (1 - t) * detP (P C0.faces[i].2.2) (P C0.faces[i].1) (P q) + t * detP (P C0.faces[i].2.2) (P C0.faces[i].1) cj_mid} :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [min_le_left (ε / 2) (1 / 2)])
      simpa only [Set.mem_ofPred_eq, inOpen, inTriOpenP, detP_comb] using hm
    obtain ⟨t, ht0, ht1, hyi⟩ := hex_t
    set y : P2 := ((1 - t) * (P q).1 + t * cj_mid.1, (1 - t) * (P q).2 + t * cj_mid.2)
    have hyj : inOpen j y := by
      dsimp only [inOpen, inTriOpenP, y]; rw [detP_comb, detP_comb, detP_comb]
      exact ⟨by nlinarith [hq_clj.1, hcj_open.1], by nlinarith [hq_clj.2.1, hcj_open.2.1], by nlinarith [hq_clj.2.2, hcj_open.2.2]⟩
    exact hji (hopen_disj j i y hyj hyi)
  · have hex_e : ∃ (u v c : Fin C0.n),
        Durer.Asymptotic.hasDirEdge C0.faces[i] u v ∧
        (C0.faces[i] = (u, v, c) ∨ C0.faces[i] = (v, c, u) ∨ C0.faces[i] = (c, u, v)) ∧
        detP (P u) (P v) (P q) = 0 ∧ 0 < detP (P v) (P c) (P q) ∧ 0 < detP (P c) (P u) (P q) := by
      by_cases h1 : detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P q) = 0
      · have h2 : 0 < detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (P q) :=
          lt_of_le_of_ne hcl.2.1 (fun h0 => hne_q.2.1 (htwo_z _ _ _ hDi.ne' h1 h0.symm))
        have h3 : 0 < detP (P C0.faces[i].2.2) (P C0.faces[i].1) (P q) :=
          lt_of_le_of_ne hcl.2.2 (fun h0 => hne_q.1 (htwo_z _ _ _ (by rw [detP_cyc, detP_cyc]; exact hDi.ne') h0.symm h1))
        exact ⟨_, _, _, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, h1, h2, h3⟩
      · have h1p : 0 < detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P q) := lt_of_le_of_ne hcl.1 (Ne.symm h1)
        by_cases h2 : detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (P q) = 0
        · have h3 : 0 < detP (P C0.faces[i].2.2) (P C0.faces[i].1) (P q) :=
            lt_of_le_of_ne hcl.2.2 (fun h0 => hne_q.2.2 (htwo_z _ _ _ (by rw [detP_cyc]; exact hDi.ne') h2 h0.symm))
          exact ⟨_, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl), h2, h3, h1p⟩
        · have h2p : 0 < detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (P q) := lt_of_le_of_ne hcl.2.1 (Ne.symm h2)
          have h3 : detP (P C0.faces[i].2.2) (P C0.faces[i].1) (P q) = 0 := by
            by_contra h3ne; exact hopen_i ⟨h1p, h2p, lt_of_le_of_ne hcl.2.2 (Ne.symm h3ne)⟩
          exact ⟨_, _, _, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl rfl), h3, h1p, h2p⟩
    obtain ⟨u, v, c, hdir_uv, hi_tri, hdet_uv0, hpos_vc, hpos_cu⟩ := hex_e
    have hnotRim : ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) := by
      intro hrim
      by_cases hq_ge3 : 3 ≤ q.val
      · have hiq := hint q hq_ge3
        have h0 : (0 : ℝ) < (baryQ q).1 := by exact_mod_cast hiq.1
        have h1 : (0 : ℝ) < (baryQ q).2.1 := by exact_mod_cast hiq.2.1
        have h2 : (0 : ℝ) < (baryQ q).2.2 := by exact_mod_cast hiq.2.2
        have hsr : ((baryQ q).1 : ℝ) + ((baryQ q).2.1 : ℝ) + ((baryQ q).2.2 : ℝ) = 1 := by exact_mod_cast hsum q
        rcases hrim with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [show u = ⟨0, by omega⟩ from Fin.ext hu, show v = ⟨1, by omega⟩ from Fin.ext hv, hP0', hP1'] at hdet_uv0
          unfold detP P baryP2 at hdet_uv0; linarith
        · rw [show u = ⟨1, by omega⟩ from Fin.ext hu, show v = ⟨2, by omega⟩ from Fin.ext hv, hP1', hP2'] at hdet_uv0
          unfold detP P baryP2 at hdet_uv0; linarith
        · rw [show u = ⟨2, by omega⟩ from Fin.ext hu, show v = ⟨0, by omega⟩ from Fin.ext hv, hP2', hP0'] at hdet_uv0
          unfold detP P baryP2 at hdet_uv0; linarith
      · have hq_lt3 : q.val < 3 := by omega
        have hq_uv : q ≠ u ∧ q ≠ v := by
          rcases hi_tri with h | h | h <;> rw [h] at hq1 hq2 hq3 <;> exact ⟨by tauto, by tauto⟩
        rcases q with ⟨qv, hqv⟩
        simp only at hq_lt3
        match qv with
        | 0 =>
          rcases hrim with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hq_uv.1 (Fin.ext hu.symm)
          · rw [show u = ⟨1, by omega⟩ from Fin.ext hu, show v = ⟨2, by omega⟩ from Fin.ext hv,
              hP1', hP2', hP0'] at hdet_uv0; unfold detP at hdet_uv0; norm_num at hdet_uv0
          · exact hq_uv.2 (Fin.ext hv.symm)
        | 1 =>
          rcases hrim with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hq_uv.2 (Fin.ext hv.symm)
          · exact hq_uv.1 (Fin.ext hu.symm)
          · rw [show u = ⟨2, by omega⟩ from Fin.ext hu, show v = ⟨0, by omega⟩ from Fin.ext hv,
              hP2', hP0', hP1'] at hdet_uv0; unfold detP at hdet_uv0; norm_num at hdet_uv0
        | 2 =>
          rcases hrim with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [show u = ⟨0, by omega⟩ from Fin.ext hu, show v = ⟨1, by omega⟩ from Fin.ext hv,
              hP0', hP1', hP2'] at hdet_uv0; unfold detP at hdet_uv0; norm_num at hdet_uv0
          · exact hq_uv.2 (Fin.ext hv.symm)
          · exact hq_uv.1 (Fin.ext hu.symm)
        | _ + 3 => omega
    obtain ⟨i', d, _, hi'_tri⟩ := hedge_adj_top i u v hdir_uv hnotRim
    have hji' : j ≠ i' := by
      intro heq; subst heq
      have hDi' := hdet_pos j
      have hq_uv : q ≠ u ∧ q ≠ v := by
        rcases hi_tri with h | h | h <;> rw [h] at hq1 hq2 hq3 <;> exact ⟨by tauto, by tauto⟩
      rcases hi'_tri with h | h | h <;> rw [h] at hqj hDi' <;> dsimp only at hDi'
      · rcases hqj with rfl | rfl | rfl
        · exact hq_uv.2 rfl
        · exact hq_uv.1 rfl
        · rw [detP_swap] at hdet_uv0; linarith
      · rcases hqj with rfl | rfl | rfl
        · exact hq_uv.1 rfl
        · rw [detP_cyc, detP_swap] at hDi'; linarith
        · exact hq_uv.2 rfl
      · rcases hqj with rfl | rfl | rfl
        · rw [detP_cyc2, detP_swap] at hDi'; linarith
        · exact hq_uv.2 rfl
        · exact hq_uv.1 rfl
    have hex_z : ∃ z : P2, inOpen j z ∧ detP (P u) (P v) z ≠ 0 := by
      by_cases h0 : detP (P u) (P v) cj_mid ≠ 0
      · exact ⟨cj_mid, hcj_open, h0⟩
      · push Not at h0
        have huv_ne : P u ≠ P v := by
          intro heq
          have hDuc : 0 < detP (P u) (P v) (P c) := by
            rcases hi_tri with h | h | h <;> rw [h] at hDi <;> dsimp only at hDi
            · exact hDi
            · rwa [detP_cyc] at hDi
            · rwa [detP_cyc2] at hDi
          rw [heq, detP_self_left] at hDuc; exact lt_irrefl 0 hDuc
        let lines : List (ℝ × ℝ × ℝ) :=
          [((P v).2 - (P u).2, (P u).1 - (P v).1, (P u).1 * (P v).2 - (P u).2 * (P v).1)]
        have hnt : ∀ l ∈ lines, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
          intro l hl; simp only [lines, List.mem_singleton] at hl; subst hl
          by_contra h; push Not at h; exact huv_ne (Prod.ext (by linarith) (by linarith))
        set M := (|bj.2 - aj.2| + |bj.1 - aj.1|) + (|cj.2 - bj.2| + |cj.1 - bj.1|) + (|aj.2 - cj.2| + |aj.1 - cj.1|) + 1
        have hM : 0 < M := by positivity
        set m := min (detP aj bj cj_mid) (min (detP bj cj cj_mid) (detP cj aj cj_mid))
        have hm : 0 < m := lt_min hcj_open.1 (lt_min hcj_open.2.1 hcj_open.2.2)
        obtain ⟨z, hz1, hz2, hav⟩ := exists_in_ball_avoid_lines (x₀ := cj_mid) (div_pos hm hM) lines hnt
        have hlip : ∀ (p1 p2 p q : P2), |detP p1 p2 p - detP p1 p2 q| ≤
            (|p2.2 - p1.2| + |p2.1 - p1.1|) * max |p.1 - q.1| |p.2 - q.2| := by
          intro p1 p2 p q
          have hsub : detP p1 p2 p - detP p1 p2 q = (p2.1 - p1.1) * (p.2 - q.2) - (p2.2 - p1.2) * (p.1 - q.1) := by
            unfold detP; ring
          rw [hsub]
          calc |(p2.1 - p1.1) * (p.2 - q.2) - (p2.2 - p1.2) * (p.1 - q.1)|
              ≤ |p2.1 - p1.1| * |p.2 - q.2| + |p2.2 - p1.2| * |p.1 - q.1| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
            _ ≤ |p2.1 - p1.1| * max |p.1 - q.1| |p.2 - q.2| + |p2.2 - p1.2| * max |p.1 - q.1| |p.2 - q.2| := by
                gcongr; exact le_max_right _ _; exact le_max_left _ _
            _ = (|p2.2 - p1.2| + |p2.1 - p1.1|) * max |p.1 - q.1| |p.2 - q.2| := by ring
        have hstep : ∀ p1 p2 : P2, (|p2.2 - p1.2| + |p2.1 - p1.1|) < M → m ≤ detP p1 p2 cj_mid → 0 < detP p1 p2 z := by
          intro p1 p2 hlt hle
          have h := hlip p1 p2 z cj_mid
          have hmax := max_lt hz1 hz2
          have h1 : (|p2.2 - p1.2| + |p2.1 - p1.1|) * max |z.1 - cj_mid.1| |z.2 - cj_mid.2| < m := by
            calc _ ≤ (|p2.2 - p1.2| + |p2.1 - p1.1|) * (m / M) := by gcongr
              _ < M * (m / M) := mul_lt_mul_of_pos_right hlt (div_pos hm hM)
              _ = m := by field_simp [hM.ne']
          linarith [(abs_lt.mp (lt_of_le_of_lt h h1)).1]
        have hM1 : |bj.2 - aj.2| + |bj.1 - aj.1| < M := by
          have : 0 ≤ |cj.2 - bj.2| + |cj.1 - bj.1| := by positivity
          have : 0 ≤ |aj.2 - cj.2| + |aj.1 - cj.1| := by positivity
          dsimp only [M]; linarith
        have hM2 : |cj.2 - bj.2| + |cj.1 - bj.1| < M := by
          have : 0 ≤ |bj.2 - aj.2| + |bj.1 - aj.1| := by positivity
          have : 0 ≤ |aj.2 - cj.2| + |aj.1 - cj.1| := by positivity
          dsimp only [M]; linarith
        have hM3 : |aj.2 - cj.2| + |aj.1 - cj.1| < M := by
          have : 0 ≤ |bj.2 - aj.2| + |bj.1 - aj.1| := by positivity
          have : 0 ≤ |cj.2 - bj.2| + |cj.1 - bj.1| := by positivity
          dsimp only [M]; linarith
        refine ⟨z, ⟨hstep aj bj hM1 (min_le_left _ _),
                    hstep bj cj hM2 (le_trans (min_le_right _ _) (min_le_left _ _)),
                    hstep cj aj hM3 (le_trans (min_le_right _ _) (min_le_right _ _))⟩,
          fun h => hav _ (List.mem_singleton.mpr rfl) (by unfold detP at h; linarith)⟩
    obtain ⟨z, hz_open, hz_ne⟩ := hex_z
    have hDuc : 0 < detP (P u) (P v) (P c) := by
      rcases hi_tri with h | h | h <;> rw [h] at hDi <;> dsimp only at hDi
      · exact hDi
      · rwa [detP_cyc] at hDi
      · rwa [detP_cyc2] at hDi
    have hD2 : 0 < detP (P v) (P u) (P d) := by
      have h := hdet_pos i'
      rcases hi'_tri with he | he | he <;> rw [he] at h <;> dsimp only at h
      · exact h
      · rwa [detP_cyc] at h
      · rwa [detP_cyc2] at h
    have hpos_ud : 0 < detP (P u) (P d) (P q) := by
      have hid : detP (P u) (P v) (P c) * detP (P u) (P d) (P q) =
          detP (P v) (P u) (P d) * detP (P c) (P u) (P q) := by
        unfold detP at hdet_uv0 ⊢
        linear_combination (((P d).1 - (P u).1) * ((P c).2 - (P u).2) - ((P d).2 - (P u).2) * ((P c).1 - (P u).1)) * hdet_uv0
      have hmul : 0 < detP (P u) (P v) (P c) * detP (P u) (P d) (P q) := by rw [hid]; exact mul_pos hD2 hpos_cu
      by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hDuc.le hle]
    have hpos_dv : 0 < detP (P d) (P v) (P q) := by
      have hid : detP (P u) (P v) (P c) * detP (P d) (P v) (P q) =
          detP (P v) (P u) (P d) * detP (P v) (P c) (P q) := by
        unfold detP at hdet_uv0 ⊢
        linear_combination (((P c).1 - (P v).1) * ((P d).2 - (P v).2) - ((P c).2 - (P v).2) * ((P d).1 - (P v).1)) * hdet_uv0
      have hmul : 0 < detP (P u) (P v) (P c) * detP (P d) (P v) (P q) := by rw [hid]; exact mul_pos hD2 hpos_vc
      by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hDuc.le hle]
    have hcont_t : ∀ p1 p2 : P2, Continuous (fun t : ℝ => (1 - t) * detP p1 p2 (P q) + t * detP p1 p2 z) :=
      fun _ _ => by fun_prop
    have ho : IsOpen {t : ℝ | 0 < (1 - t) * detP (P v) (P c) (P q) + t * detP (P v) (P c) z ∧
        0 < (1 - t) * detP (P c) (P u) (P q) + t * detP (P c) (P u) z ∧
        0 < (1 - t) * detP (P u) (P d) (P q) + t * detP (P u) (P d) z ∧
        0 < (1 - t) * detP (P d) (P v) (P q) + t * detP (P d) (P v) z} :=
      (isOpen_lt continuous_const (hcont_t _ _)).inter
        ((isOpen_lt continuous_const (hcont_t _ _)).inter
          ((isOpen_lt continuous_const (hcont_t _ _)).inter (isOpen_lt continuous_const (hcont_t _ _))))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 (by simp [hpos_vc, hpos_cu, hpos_ud, hpos_dv])
    set t := min (ε / 2) (1 / 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by linarith [min_le_right (ε / 2) (1 / 2)]
    set y : P2 := ((1 - t) * (P q).1 + t * z.1, (1 - t) * (P q).2 + t * z.2)
    have hm := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [min_le_left (ε / 2) (1 / 2)])
    simp only [Set.mem_ofPred_eq] at hm
    have hyj : inOpen j y := by
      dsimp only [inOpen, inTriOpenP, y]; rw [detP_comb, detP_comb, detP_comb]
      exact ⟨by nlinarith [hq_clj.1, hz_open.1], by nlinarith [hq_clj.2.1, hz_open.2.1], by nlinarith [hq_clj.2.2, hz_open.2.2]⟩
    rcases lt_or_gt_of_ne hz_ne with hneg | hpos
    · have hyi' : inOpen i' y := by
        have h1 : 0 < detP (P v) (P u) y := by
          dsimp only [y]; rw [detP_comb, detP_swap, hdet_uv0, detP_swap]; nlinarith
        have h2 : 0 < detP (P u) (P d) y := by dsimp only [y]; rw [detP_comb]; exact hm.2.2.1
        have h3 : 0 < detP (P d) (P v) y := by dsimp only [y]; rw [detP_comb]; exact hm.2.2.2
        dsimp only [inOpen, inTriOpenP]
        rcases hi'_tri with h | h | h <;> rw [h]
        · exact ⟨h1, h2, h3⟩
        · exact ⟨h2, h3, h1⟩
        · exact ⟨h3, h1, h2⟩
      exact hji' (hopen_disj j i' y hyj hyi')
    · have hyi : inOpen i y := by
        have h1 : 0 < detP (P u) (P v) y := by
          dsimp only [y]; rw [detP_comb, hdet_uv0]; nlinarith
        have h2 : 0 < detP (P v) (P c) y := by dsimp only [y]; rw [detP_comb]; exact hm.1
        have h3 : 0 < detP (P c) (P u) y := by dsimp only [y]; rw [detP_comb]; exact hm.2.1
        dsimp only [inOpen, inTriOpenP]
        rcases hi_tri with h | h | h <;> rw [h]
        · exact ⟨h1, h2, h3⟩
        · exact ⟨h2, h3, h1⟩
        · exact ⟨h3, h1, h2⟩
      exact hji (hopen_disj j i y hyj hyi)

set_option maxHeartbeats 400000 in
/-- **Discrete Local-to-Global Concavity Theorem (abstract exact-ℚ version):**
On any positively oriented triangulation `C0` of the 3-rim triangle `(0, 1, 2)` whose vertices
lie in the closed simplex (interior vertices strictly inside) and every interior edge satisfies
strict local concavity, EVERY face plane lies strictly above EVERY non-incident vertex! -/
theorem global_concave_of_local_edges (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryQ : Fin C0.n → ℚ × ℚ × ℚ) (ZQ : Fin C0.n → ℚ)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length)
    (hmesh : checkCapTriangulationMesh C0 nbrs = true)
    (hleftF : checkLeftF C0 nbrs leftF = true)
    (hr0 : baryQ ⟨0, by omega⟩ = (1, 0, 0))
    (hr1 : baryQ ⟨1, by omega⟩ = (0, 1, 0))
    (hr2 : baryQ ⟨2, by omega⟩ = (0, 0, 1))
    (hsum : ∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1)
    (hint : ∀ v : Fin C0.n, 3 ≤ v.val → 0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2)
    (hinj : Function.Injective baryQ)
    (hccw : ∀ i : C0.FaceIdx,
      0 < baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2))
    (hloc : ∀ (u : Fin C0.n) (v : Fin C0.n), v ∈ nbrs u →
      let f1 := C0.faces[leftF u v]
      let f2 := C0.faces[leftF v u]
      let d := succInFace f2 u
      baryDet3 (baryQ f1.1) (ZQ f1.1) (baryQ f1.2.1) (ZQ f1.2.1)
               (baryQ f1.2.2) (ZQ f1.2.2) (baryQ d) (ZQ d) < 0) :
    ∀ (i : C0.FaceIdx) (q : Fin C0.n),
      q ≠ C0.faces[i].1 → q ≠ C0.faces[i].2.1 → q ≠ C0.faces[i].2.2 →
      baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
               (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
               (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2)
               (baryQ q) (ZQ q) < 0 := by
  classical
  let P : Fin C0.n → P2 := fun v => baryP2 (baryQ v)
  let Z : Fin C0.n → ℝ := fun v => (ZQ v : ℝ)
  let fP : C0.FaceIdx → P2 × P2 × P2 := fun i => (P C0.faces[i].1, P C0.faces[i].2.1, P C0.faces[i].2.2)
  let inOpen : C0.FaceIdx → P2 → Prop := fun i x => inTriOpenP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2) x
  let inClosed : C0.FaceIdx → P2 → Prop := fun i x => inTriClosedP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2) x
  let L : C0.FaceIdx → P2 → ℝ := fun i x =>
    planeEval (P C0.faces[i].1) (Z C0.faces[i].1) (P C0.faces[i].2.1) (Z C0.faces[i].2.1)
              (P C0.faces[i].2.2) (Z C0.faces[i].2.2) x
  have hP_inj : Function.Injective P := by
    intro u v huv
    apply hinj
    have h1 : ((baryQ u).2.1 : ℝ) = ((baryQ v).2.1 : ℝ) := congrArg Prod.fst huv
    have h2 : ((baryQ u).2.2 : ℝ) = ((baryQ v).2.2 : ℝ) := congrArg Prod.snd huv
    have h1q : (baryQ u).2.1 = (baryQ v).2.1 := Rat.cast_injective h1
    have h2q : (baryQ u).2.2 = (baryQ v).2.2 := Rat.cast_injective h2
    have h0q : (baryQ u).1 = (baryQ v).1 := by linarith [hsum u, hsum v]
    exact Prod.ext h0q (Prod.ext h1q h2q)
  have hdet_pos : ∀ i : C0.FaceIdx, 0 < detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P C0.faces[i].2.2) := by
    intro i
    have h := hccw i
    have hR : (0 : ℝ) < (baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2) : ℝ) := by
      exact_mod_cast h
    simpa [P, baryP2, detP, baryDet2] using hR
  have hP0 : P ⟨0, by omega⟩ = (0, 0) := by simp [P, baryP2, hr0]
  have hP1 : P ⟨1, by omega⟩ = (1, 0) := by simp [P, baryP2, hr1]
  have hP2 : P ⟨2, by omega⟩ = (0, 1) := by simp [P, baryP2, hr2]
  have hP_in_Delta : ∀ v : Fin C0.n, inTriClosedP (0, 0) (1, 0) (0, 1) (P v) := by
    intro v
    by_cases hv : v.val < 3
    · rcases v with ⟨vv, hvv⟩
      simp only at hv
      match vv with
      | 0 => simp [inTriClosedP, detP, hP0]
      | 1 => simp [inTriClosedP, detP, hP1]
      | 2 => simp [inTriClosedP, detP, hP2]
      | _ + 3 => omega
    · have hi := hint v (Nat.le_of_not_lt hv)
      have hs := hsum v
      have h0 : (0 : ℝ) < (baryQ v).1 := by exact_mod_cast hi.1
      have h1 : (0 : ℝ) < (baryQ v).2.1 := by exact_mod_cast hi.2.1
      have h2 : (0 : ℝ) < (baryQ v).2.2 := by exact_mod_cast hi.2.2
      have hsr : ((baryQ v).1 : ℝ) + ((baryQ v).2.1 : ℝ) + ((baryQ v).2.2 : ℝ) = 1 := by exact_mod_cast hs
      simp only [inTriClosedP, detP, P, baryP2]
      refine ⟨by linarith, by linarith, by linarith⟩
  -- Unpack `checkCapTriangulationMesh`!
  unfold checkCapTriangulationMesh at hmesh
  simp only [Bool.and_eq_true, beq_iff_eq] at hmesh
  obtain ⟨⟨⟨⟨hnRim3, hsFwd_strict⟩, hsFwd_eq⟩, hvertCov⟩, hnbrCov⟩ := hmesh
  have hperm_edges : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Perm
      (capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)]) :=
    (msort_perm lePairNat _).symm.trans (hsFwd_eq ▸ msort_perm lePairNat _)
  have hfwd_nd : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Nodup :=
    (msort_perm lePairNat _).nodup_iff.mp
      (nodup_of_isStrictlySorted ltPairNat ltPairNat_irrefl ltPairNat_trans _ hsFwd_strict)
  -- Every vertex `v` belongs to some face `j`.
  have hvert_in_face : ∀ v : Fin C0.n, ∃ j : C0.FaceIdx, memFace v C0.faces[j] := by
    intro v
    unfold checkMinDegree at hvertCov
    have hcnt := checkSortedRunsGE_spec 1 C0.n 0 _ hvertCov v.val (Nat.zero_le _) (by omega)
    have hcnt' : 1 ≤ (vertIncidences (C0.faces.map fun (a, b, c) => (a.val, b.val, c.val))).count v.val := by
      rwa [(msort_perm _ _).count_eq] at hcnt
    have hmem : v.val ∈ vertIncidences (C0.faces.map fun (a, b, c) => (a.val, b.val, c.val)) :=
      List.count_pos_iff.mp (by omega)
    simp only [vertIncidences, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨_, ⟨f, hf, rfl⟩, hv_eq⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    refine ⟨⟨j, hj⟩, ?_⟩
    rcases hv_eq with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  -- Unique face having directed edge `(u, v)`!
  have hdir_unique : ∀ (i j : C0.FaceIdx) (u v : Fin C0.n),
      Durer.Asymptotic.hasDirEdge C0.faces[i] u v →
      Durer.Asymptotic.hasDirEdge C0.faces[j] u v → i = j :=
    cap_dir_edge_unique C0 hfwd_nd
  -- For any face `i` and directed edge `(u, v)` of `i` that is NOT one of the 3 CCW rim edges,
  -- `v ∈ nbrs u`, `leftF u v = i`, and `leftF v u` has directed edge `(v, u)` and local concavity!
  have hedge_adj : ∀ (i : C0.FaceIdx) (u v : Fin C0.n),
      Durer.Asymptotic.hasDirEdge C0.faces[i] u v →
      ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) →
      ∃ (j : C0.FaceIdx) (d : Fin C0.n),
        Durer.Asymptotic.hasDirEdge C0.faces[j] v u ∧
        (C0.faces[j] = (v, u, d) ∨ C0.faces[j] = (u, d, v) ∨ C0.faces[j] = (d, v, u)) ∧
        Z d < L i (P d) := by
    intro i u v hdir hnotRim
    have hcov := List.all_eq_true.mp hnbrCov C0.faces[i] (List.getElem_mem i.isLt)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
    have hv_in : v ∈ nbrs u := by
      have hok : ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) ∨
          (nbrs u).contains v = true := by
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [or_assoc] using hcov.1.1
        · simpa [or_assoc] using hcov.1.2
        · simpa [or_assoc] using hcov.2
      exact List.contains_iff_mem.mp (hok.resolve_left hnotRim)
    have hdir_lfu : Durer.Asymptotic.hasDirEdge C0.faces[leftF u v] u v :=
      (hasDirEdgeB_iff _ _ _).mp
        (List.all_eq_true.mp (List.all_eq_true.mp hleftF u (List.mem_finRange u)) v hv_in)
    have hi_eq : leftF u v = i := hdir_unique (leftF u v) i u v hdir_lfu hdir
    -- Also `u ∈ nbrs v` because `(u, v)` appears in `capFwdEdgesNat C0` and is not a rim edge, so
    -- `(u, v)` appears in `capRevEdgesNat C0`, meaning `(v, u)` appears in `capFwdEdgesNat C0`!
    have huv_rev : (u.val, v.val) ∈ capRevEdgesNat C0 := by
      have huv_fwd : (u.val, v.val) ∈ capFwdEdgesNat C0 := by
        unfold capFwdEdgesNat
        rw [List.mem_flatMap]
        refine ⟨C0.faces[i], List.getElem_mem i.isLt, ?_⟩
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hmem := hperm_edges.subset (List.mem_append_left _ huv_fwd)
      rcases List.mem_append.mp hmem with h1 | h2
      · exact h1
      · exfalso; apply hnotRim
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        exact h2
    obtain ⟨f', hf', hvu_in⟩ := List.mem_flatMap.mp huv_rev
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hf'
    have hvu_dir : Durer.Asymptotic.hasDirEdge C0.faces[(⟨j', hj'⟩ : C0.FaceIdx)] v u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hvu_in
      rcases hvu_in with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩)
    have hu_in_v : u ∈ nbrs v := by
      have hcov' := List.all_eq_true.mp hnbrCov C0.faces[(⟨j', hj'⟩ : C0.FaceIdx)] (List.getElem_mem hj')
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov'
      have hnotRim_vu : ¬ ((v.val = 0 ∧ u.val = 1) ∨ (v.val = 1 ∧ u.val = 2) ∨ (v.val = 2 ∧ u.val = 0)) := by
        -- If `(v, u)` were `(0, 1)`, `(1, 2)`, or `(2, 0)`, then `(u, v)` would be `(1, 0)`, `(2, 1)`, `(0, 2)`,
        -- contradicting `hfwd_nd` since `(u, v) ∈ capFwdEdgesNat C0`!
        intro hbad
        have huv_fwd : (u.val, v.val) ∈ capFwdEdgesNat C0 := by
          unfold capFwdEdgesNat
          rw [List.mem_flatMap]
          refine ⟨C0.faces[i], List.getElem_mem i.isLt, ?_⟩
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have huv_r : (u.val, v.val) ∈ ([(1, 0), (2, 1), (0, 2)] : List (ℕ × ℕ)) := by
          rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        exact (List.nodup_append.mp hfwd_nd).2.2 _ huv_fwd _ huv_r rfl
      have hok : ((v.val = 0 ∧ u.val = 1) ∨ (v.val = 1 ∧ u.val = 2) ∨ (v.val = 2 ∧ u.val = 0)) ∨
          (nbrs v).contains u = true := by
        rcases hvu_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [or_assoc] using hcov'.1.1
        · simpa [or_assoc] using hcov'.1.2
        · simpa [or_assoc] using hcov'.2
      exact List.contains_iff_mem.mp (hok.resolve_left hnotRim_vu)
    have hdir_lfv : Durer.Asymptotic.hasDirEdge C0.faces[leftF v u] v u :=
      (hasDirEdgeB_iff _ _ _).mp
        (List.all_eq_true.mp (List.all_eq_true.mp hleftF v (List.mem_finRange v)) u hu_in_v)
    let j := leftF v u
    let d := succInFace C0.faces[j] u
    have hj_tri : C0.faces[j] = (v, u, d) ∨ C0.faces[j] = (u, d, v) ∨ C0.faces[j] = (d, v, u) := by
      have hDj := hdet_pos j
      rcases hf : C0.faces[j] with ⟨a, b, c⟩
      rw [hf] at hdir_lfv hDj
      dsimp only at hDj
      have hab : a ≠ b := fun h => by rw [h, detP_self_left] at hDj; exact lt_irrefl 0 hDj
      have hbc : b ≠ c := fun h => by rw [h, detP_self_right] at hDj; exact lt_irrefl 0 hDj
      have hca : c ≠ a := fun h => by rw [h, detP_self_outer] at hDj; exact lt_irrefl 0 hDj
      dsimp only [d]; rw [hf]
      rcases hdir_lfv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp [succInFace, hab.symm]
      · right; right; simp [succInFace, hca, hbc.symm]
      · right; left; simp [succInFace]
    have hloc_uv := hloc u v hv_in
    dsimp only at hloc_uv
    simp only [hi_eq] at hloc_uv
    have hlocR : (baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
        (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
        (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) (baryQ d) (ZQ d) : ℝ) < 0 := by
      exact_mod_cast hloc_uv
    rw [← planeEval_baryDet3 _ _ _ _ _ _ _ _ (hdet_pos i)] at hlocR
    have hZlt : Z d < L i (P d) := by
      have hDi := hdet_pos i
      have hsub : Z d - L i (P d) < 0 := by
        by_contra hge; push Not at hge
        linarith [mul_nonneg hDi.le hge]
      linarith
    exact ⟨j, d, hdir_lfv, hj_tri, hZlt⟩
  -- Step 1 & 2 via extracted standalone helpers!
  have hopen_disj : ∀ (i j : C0.FaceIdx) (x : P2), inOpen i x → inOpen j x → i = j :=
    cap_open_triangles_disjoint C0 h3 P hdet_pos hP0 hP1 hP2 hP_in_Delta hperm_edges
  have hweak_open : ∀ (i j : C0.FaceIdx) (x : P2), inOpen j x → L j x ≤ L i x :=
    cap_weak_concavity_open C0 h3 P Z hdet_pos hP0 hP1 hP2 hP_in_Delta hvert_in_face hedge_adj hopen_disj
  -- Step 3: Weak inequality at EVERY vertex `q` (`∀ i q, Z q ≤ L i (P q)`) by taking `t → 0⁺` inside a face containing `q`!
  have hweak_vert : ∀ (i : C0.FaceIdx) (q : Fin C0.n), Z q ≤ L i (P q) := by
    intro i q
    obtain ⟨j, hqj⟩ := hvert_in_face q
    let a := P C0.faces[j].1; let b := P C0.faces[j].2.1; let c := P C0.faces[j].2.2
    let cj : P2 := ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
    have hcj_open : inOpen j cj := by
      have hDj := hdet_pos j
      dsimp only [inOpen, inTriOpenP, cj]
      refine ⟨?_, ?_, ?_⟩ <;> (unfold detP at hDj ⊢; linarith)
    have hq_cl : inClosed j (P q) := by
      have hDj := hdet_pos j
      dsimp only [inClosed, inTriClosedP]
      rcases hqj with rfl | rfl | rfl
      · exact ⟨by rw [detP_self_outer], by rw [detP_cyc]; exact hDj.le, by rw [detP_self_right]⟩
      · exact ⟨by rw [detP_self_right], by rw [detP_self_outer], by rw [detP_cyc2]; exact hDj.le⟩
      · exact ⟨hDj.le, by rw [detP_self_right], by rw [detP_self_outer]⟩
    have hLj_q : L j (P q) = Z q := by
      have hDj := (hdet_pos j).ne'
      dsimp only [L]
      rcases hqj with rfl | rfl | rfl
      · exact planeEval_a hDj
      · exact planeEval_b hDj
      · exact planeEval_c hDj
    -- For every `t ∈ (0, 1)`, `(1 - t) * (L j (P q) - L i (P q)) + t * (L j cj - L i cj) ≤ 0`!
    have hfor_t : ∀ t : ℝ, 0 < t → t < 1 →
        (1 - t) * (Z q - L i (P q)) + t * (L j cj - L i cj) ≤ 0 := by
      intro t ht0 ht1
      set y : P2 := ((1 - t) * (P q).1 + t * cj.1, (1 - t) * (P q).2 + t * cj.2)
      have hy_open : inOpen j y := by
        dsimp only [inOpen, inTriOpenP, y]
        rw [detP_comb, detP_comb, detP_comb]
        refine ⟨by nlinarith [hq_cl.1, hcj_open.1],
                by nlinarith [hq_cl.2.1, hcj_open.2.1],
                by nlinarith [hq_cl.2.2, hcj_open.2.2]⟩
      have hle := hweak_open i j y hy_open
      have h1 : L j y = (1 - t) * Z q + t * L j cj := by
        rw [← hLj_q]; exact planeEval_comb _ _ _ _ _ _ _ _ t
      have h2 : L i y = (1 - t) * L i (P q) + t * L i cj :=
        planeEval_comb _ _ _ _ _ _ _ _ t
      linarith
    by_contra hgt; push Not at hgt
    set gap := Z q - L i (P q)
    set M := |L j cj - L i cj| + 1
    set t := min (1 / 2) (gap / (2 * M))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle := hfor_t t ht0 ht1
    have h1 : 1 - t ≥ 1 / 2 := by linarith [min_le_left (1 / 2) (gap / (2 * M))]
    have h2 : t * (L j cj - L i cj) > -(t * M) := by
      have hltM : -(L j cj - L i cj) < M := by linarith [neg_le_abs (L j cj - L i cj)]
      nlinarith
    have h3 : t * M ≤ gap / 2 := by
      have htM : t ≤ gap / (2 * M) := min_le_right _ _
      have hMpos : 0 < M := by positivity
      calc t * M ≤ (gap / (2 * M)) * M := by gcongr
        _ = gap / 2 := by field_simp [hMpos.ne']
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    have h1g : gap / 2 ≤ (1 - t) * gap := by nlinarith
    have hle' : (1 - t) * gap + t * (L j cj - L i cj) ≤ 0 := hle
    linarith
  -- Step 4: For `q ∉ face i`, prove `¬ inClosed i (P q)`, hence some non-rim edge `(u, v)` of `i` has
  -- `detP (P u) (P v) (P q) < 0`, giving `Z q ≤ L i₁ (P q) < L i (P q)`!
  intro i q hq1 hq2 hq3
  have hnot_cl : ¬ inClosed i (P q) :=
    cap_not_inClosed_of_not_mem C0 h3 baryQ hsum hint hP_inj hdet_pos hP0 hP1 hP2 hvert_in_face
      (fun i u v h1 h2 => by obtain ⟨j, d, h3, h4, _⟩ := hedge_adj i u v h1 h2; exact ⟨j, d, h3, h4⟩)
      hopen_disj i q hq1 hq2 hq3
  -- Since `¬ inClosed i (P q)`, some directed edge `(u, v)` of `i` has `detP (P u) (P v) (P q) < 0`!
  have hex_neg : ∃ (u v c : Fin C0.n),
      Durer.Asymptotic.hasDirEdge C0.faces[i] u v ∧
      (C0.faces[i] = (u, v, c) ∨ C0.faces[i] = (v, c, u) ∨ C0.faces[i] = (c, u, v)) ∧
      detP (P u) (P v) (P q) < 0 := by
    by_cases h1 : detP (P C0.faces[i].1) (P C0.faces[i].2.1) (P q) < 0
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, h1⟩
    · by_cases h2 : detP (P C0.faces[i].2.1) (P C0.faces[i].2.2) (P q) < 0
      · exact ⟨_, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl), h2⟩
      · have h3 : detP (P C0.faces[i].2.2) (P C0.faces[i].1) (P q) < 0 := by
          by_contra h3'; push Not at h1 h2 h3'; exact hnot_cl ⟨h1, h2, h3'⟩
        exact ⟨_, _, _, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl rfl), h3⟩
  obtain ⟨u, v, c, hdir_uv, hi_tri, hneg_uv⟩ := hex_neg
  -- `(u, v)` cannot be a rim edge since `P q ∈ Δ` (`detP ≥ 0` on all 3 rim edges)!
  have hnotRim : ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)) := by
    have hqD := hP_in_Delta q
    rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · rw [show u = ⟨0, by omega⟩ from Fin.ext hu, show v = ⟨1, by omega⟩ from Fin.ext hv, hP0, hP1] at hneg_uv
      linarith [hqD.1]
    · rw [show u = ⟨1, by omega⟩ from Fin.ext hu, show v = ⟨2, by omega⟩ from Fin.ext hv, hP1, hP2] at hneg_uv
      linarith [hqD.2.1]
    · rw [show u = ⟨2, by omega⟩ from Fin.ext hu, show v = ⟨0, by omega⟩ from Fin.ext hv, hP2, hP0] at hneg_uv
      linarith [hqD.2.2]
  obtain ⟨i₁, d, _, hi₁_tri, hloc_d⟩ := hedge_adj i u v hdir_uv hnotRim
  have hLf_eq : ∀ y : P2, L i y = planeEval (P u) (Z u) (P v) (Z v) (P c) (Z c) y := fun y => by
    dsimp only [L]
    rcases hi_tri with h | h | h
    · rw [h]
    · rw [h]; exact planeEval_cyc
    · rw [h]; exact planeEval_cyc2
  have hLf1_eq : ∀ y : P2, L i₁ y = planeEval (P v) (Z v) (P u) (Z u) (P d) (Z d) y := fun y => by
    dsimp only [L]
    rcases hi₁_tri with h | h | h
    · rw [h]
    · rw [h]; exact planeEval_cyc
    · rw [h]; exact planeEval_cyc2
  have hD1 : 0 < detP (P u) (P v) (P c) := by
    have h := hdet_pos i
    rcases hi_tri with he | he | he <;> rw [he] at h <;> dsimp only at h
    · exact h
    · rwa [detP_cyc] at h
    · rwa [detP_cyc2] at h
  have hD2 : 0 < detP (P v) (P u) (P d) := by
    have h := hdet_pos i₁
    rcases hi₁_tri with he | he | he <;> rw [he] at h <;> dsimp only at h
    · exact h
    · rwa [detP_cyc] at h
    · rwa [detP_cyc2] at h
  have hdrop : L i₁ (P q) < L i (P q) := by
    rw [hLf_eq, hLf1_eq]
    rw [hLf_eq] at hloc_d
    exact plane_strict_lt_of_side hD1 hD2 hloc_d (by rw [detP_swap]; linarith)
  have hZq_lt : Z q < L i (P q) := lt_of_le_of_lt (hweak_vert i₁ q) hdrop
  have hdet3R : (baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
      (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
      (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) (baryQ q) (ZQ q) : ℝ) < 0 := by
    rw [← planeEval_baryDet3 _ _ _ _ _ _ _ _ (hdet_pos i)]
    exact mul_neg_of_pos_of_neg (hdet_pos i) (by linarith)
  exact_mod_cast hdet3R

private lemma rawRat_toQ_eq_of_eqB' {a b : RawRat} (h : RawRat.eqB a b = true) :
    a.toQ = b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.eqB_sound h

private lemma rawRat_toQ_pos_of_pos' {a : RawRat} (h : a.pos = true) : 0 < a.toQ := by
  have hR : (0 : ℝ) < (a.toQ : ℝ) := by rw [RawRat.toQ_cast]; exact RawRat.pos_sound h
  exact_mod_cast hR

private lemma rawRat_toQ_add' {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    (RawRat.add a b).toQ = a.toQ + b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add, RawRat.toQ_cast, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_add ha hb

private lemma rawRat_toQ_sub' {a b : RawRat} (ha : 0 < a.2) (hb : 0 < b.2) :
    (RawRat.sub a b).toQ = a.toQ - b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_sub, RawRat.toQ_cast, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_sub ha hb

private lemma rawRat_toQ_mul' (a b : RawRat) : (RawRat.mul a b).toQ = a.toQ * b.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, RawRat.toQ_cast, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_mul a b

private lemma rawRat_toQ_neg' (a : RawRat) : (RawRat.neg a).toQ = -a.toQ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_neg, RawRat.toQ_cast, RawRat.toQ_cast]
  exact RawRat.toR_neg a

/-- Soundness of `checkBaryCap0LocalRaw`: extracts ALL 11 exact-ℚ hypotheses needed by
`regTet_asymptotic_counterexample` (including global strict concavity!) from ONLY the `O(|E|)`
local interior-edge checks! -/
theorem checkBaryCap0LocalRaw_sound (C0 : CapComplex) (h3 : 3 < C0.n)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat) (ZR : Fin C0.n → RawRat)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length)
    (hinj : Function.Injective (fun v : Fin C0.n => ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)))
    (hchk : checkBaryCap0LocalRaw C0 h3 baryR ZR nbrs leftF = true) :
    let baryQ : Fin C0.n → ℚ × ℚ × ℚ := fun v => ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)
    let ZQ : Fin C0.n → ℚ := fun v => (ZR v).toQ
    baryQ ⟨0, by omega⟩ = (1, 0, 0) ∧
    baryQ ⟨1, by omega⟩ = (0, 1, 0) ∧
    baryQ ⟨2, by omega⟩ = (0, 0, 1) ∧
    ZQ ⟨0, by omega⟩ = 0 ∧
    ZQ ⟨1, by omega⟩ = 0 ∧
    ZQ ⟨2, by omega⟩ = 0 ∧
    (∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1) ∧
    (∀ v : Fin C0.n, 3 ≤ v.val → 0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2 ∧ 0 < ZQ v) ∧
    Function.Injective baryQ ∧
    (∀ i : C0.FaceIdx, 0 < baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2)) ∧
    (∀ i : C0.FaceIdx, ∀ q : Fin C0.n, q ≠ C0.faces[i].1 → q ≠ C0.faces[i].2.1 → q ≠ C0.faces[i].2.2 →
      baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
               (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
               (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2)
               (baryQ q) (ZQ q) < 0) := by
  intro baryQ ZQ
  unfold checkBaryCap0LocalRaw at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hden, hrim⟩, hsum⟩, hint⟩, hccw⟩, hmesh⟩, hleftF⟩, hloc⟩ := hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hden hsum hint hccw
  have hden' : ∀ v : Fin C0.n, 0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2 ∧ 0 < (ZR v).2 :=
    fun v => hden v (List.mem_finRange v)
  have h01 : RawRat.toQ (0, 1) = (0 : ℚ) := by simp [RawRat.toQ]
  have h11 : RawRat.toQ (1, 1) = (1 : ℚ) := by simp [RawRat.toQ]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr00, hr01⟩, hr02⟩, hr10⟩, hr11⟩, hr12⟩, hr20⟩, hr21⟩, hr22⟩, hz0⟩, hz1⟩, hz2⟩ := hrim
  have hr0_eq : baryQ ⟨0, by omega⟩ = (1, 0, 0) :=
    Prod.ext ((rawRat_toQ_eq_of_eqB' hr00).trans h11)
      (Prod.ext ((rawRat_toQ_eq_of_eqB' hr01).trans h01) ((rawRat_toQ_eq_of_eqB' hr02).trans h01))
  have hr1_eq : baryQ ⟨1, by omega⟩ = (0, 1, 0) :=
    Prod.ext ((rawRat_toQ_eq_of_eqB' hr10).trans h01)
      (Prod.ext ((rawRat_toQ_eq_of_eqB' hr11).trans h11) ((rawRat_toQ_eq_of_eqB' hr12).trans h01))
  have hr2_eq : baryQ ⟨2, by omega⟩ = (0, 0, 1) :=
    Prod.ext ((rawRat_toQ_eq_of_eqB' hr20).trans h01)
      (Prod.ext ((rawRat_toQ_eq_of_eqB' hr21).trans h01) ((rawRat_toQ_eq_of_eqB' hr22).trans h11))
  have hsum_q : ∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1 := fun v => by
    have hs := rawRat_toQ_eq_of_eqB' (hsum v (List.mem_finRange v))
    rw [rawRat_toQ_add' (Nat.mul_pos (hden' v).1 (hden' v).2.1) (hden' v).2.2.1,
      rawRat_toQ_add' (hden' v).1 (hden' v).2.1, h11] at hs
    exact hs
  have hint_q : ∀ v : Fin C0.n, 3 ≤ v.val → 0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2 ∧ 0 < ZQ v := by
    intro v hv
    have hi := hint v (List.mem_finRange v)
    simp only [Nat.not_lt.mpr hv, ↓reduceIte, Bool.and_eq_true] at hi
    exact ⟨rawRat_toQ_pos_of_pos' hi.1.1.1, rawRat_toQ_pos_of_pos' hi.1.1.2,
           rawRat_toQ_pos_of_pos' hi.1.2, rawRat_toQ_pos_of_pos' hi.2⟩
  have hccw_q : ∀ i : C0.FaceIdx,
      0 < baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2) := by
    intro i
    have hc := rawRat_toQ_pos_of_pos' (hccw i (List.mem_finRange i))
    unfold baryDet2Raw at hc
    have hd := fun v => hden' v
    rw [rawRat_toQ_sub' (Nat.mul_pos (Nat.mul_pos (hd _).2.1 (hd _).2.1) (Nat.mul_pos (hd _).2.2.1 (hd _).2.2.1))
          (Nat.mul_pos (Nat.mul_pos (hd _).2.2.1 (hd _).2.2.1) (Nat.mul_pos (hd _).2.1 (hd _).2.1)),
      rawRat_toQ_mul', rawRat_toQ_mul',
      rawRat_toQ_sub' (hd _).2.1 (hd _).2.1, rawRat_toQ_sub' (hd _).2.2.1 (hd _).2.2.1,
      rawRat_toQ_sub' (hd _).2.2.1 (hd _).2.2.1, rawRat_toQ_sub' (hd _).2.1 (hd _).2.1] at hc
    exact hc
  have hloc_q : ∀ (u v : Fin C0.n), v ∈ nbrs u →
      let f1 := C0.faces[leftF u v]
      let f2 := C0.faces[leftF v u]
      let d := succInFace f2 u
      baryDet3 (baryQ f1.1) (ZQ f1.1) (baryQ f1.2.1) (ZQ f1.2.1)
               (baryQ f1.2.2) (ZQ f1.2.2) (baryQ d) (ZQ d) < 0 := by
    intro u v hv
    unfold checkLocalConcaveRaw at hloc
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hloc u (List.mem_finRange u)) v hv
    have hpos := rawRat_toQ_pos_of_pos' hc
    rw [rawRat_toQ_neg'] at hpos
    have hdet_eq : (baryDet3Raw (baryR C0.faces[leftF u v].1) (ZR C0.faces[leftF u v].1)
        (baryR C0.faces[leftF u v].2.1) (ZR C0.faces[leftF u v].2.1)
        (baryR C0.faces[leftF u v].2.2) (ZR C0.faces[leftF u v].2.2)
        (baryR (succInFace C0.faces[leftF v u] u)) (ZR (succInFace C0.faces[leftF v u] u))).toQ =
      baryDet3 (baryQ C0.faces[leftF u v].1) (ZQ C0.faces[leftF u v].1)
               (baryQ C0.faces[leftF u v].2.1) (ZQ C0.faces[leftF u v].2.1)
               (baryQ C0.faces[leftF u v].2.2) (ZQ C0.faces[leftF u v].2.2)
               (baryQ (succInFace C0.faces[leftF v u] u)) (ZQ (succInFace C0.faces[leftF v u] u)) := by
      have hd := fun w => hden' w
      have hpos_sub : ∀ {x y : RawRat}, 0 < x.2 → 0 < y.2 → 0 < (RawRat.sub x y).2 :=
        fun hx hy => Nat.mul_pos hx hy
      have hpos_mul : ∀ {x y : RawRat}, 0 < x.2 → 0 < y.2 → 0 < (RawRat.mul x y).2 :=
        fun hx hy => Nat.mul_pos hx hy
      unfold baryDet3Raw baryDet3
      dsimp only
      repeat first
        | rw [rawRat_toQ_add' (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)))) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.1 (hd _).2.1))))) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.1 (hd _).2.1))))]
        | rw [rawRat_toQ_sub' (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)))) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.1 (hd _).2.1))))]
        | rw [rawRat_toQ_sub' (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.2.1 (hd _).2.2.1))]
        | rw [rawRat_toQ_sub' (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.2 (hd _).2.2.2)) (hpos_mul (hpos_sub (hd _).2.2.2 (hd _).2.2.2) (hpos_sub (hd _).2.1 (hd _).2.1))]
        | rw [rawRat_toQ_sub' (hpos_mul (hpos_sub (hd _).2.1 (hd _).2.1) (hpos_sub (hd _).2.2.1 (hd _).2.2.1)) (hpos_mul (hpos_sub (hd _).2.2.1 (hd _).2.2.1) (hpos_sub (hd _).2.1 (hd _).2.1))]
        | rw [rawRat_toQ_mul']
        | rw [rawRat_toQ_sub' (hd _).2.1 (hd _).2.1]
        | rw [rawRat_toQ_sub' (hd _).2.2.1 (hd _).2.2.1]
        | rw [rawRat_toQ_sub' (hd _).2.2.2 (hd _).2.2.2]
    linarith
  exact ⟨hr0_eq, hr1_eq, hr2_eq, (rawRat_toQ_eq_of_eqB' hz0).trans h01,
    (rawRat_toQ_eq_of_eqB' hz1).trans h01, (rawRat_toQ_eq_of_eqB' hz2).trans h01,
    hsum_q, hint_q, hinj, hccw_q,
    global_concave_of_local_edges C0 h3 baryQ ZQ nbrs leftF hmesh hleftF hr0_eq hr1_eq hr2_eq
      hsum_q (fun v hv => ⟨(hint_q v hv).1, (hint_q v hv).2.1, (hint_q v hv).2.2.1⟩) hinj hccw_q hloc_q⟩

/-- Recover `Function.Injective baryQ` directly from `ofAnisoRatCap 2 6` injectivity (`ac.P_inj`)! -/
theorem baryQ_injective_of_anisoPR {n : ℕ}
    (baryR : Fin n → RawRat × RawRat × RawRat)
    (hbden : ∀ v : Fin n, 0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2)
    (_hsum : ∀ v : Fin n, (baryR v).1.toQ + (baryR v).2.1.toQ + (baryR v).2.2.toQ = 1)
    (hPR_inj : Function.Injective (fun v : Fin n => anisoRawToE2 2 6 (baryToPQRaw (baryR v)))) :
    Function.Injective (fun v : Fin n => ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)) := by
  intro u v huv
  apply hPR_inj
  have h1 : (baryR u).1.toQ = (baryR v).1.toQ := congrArg Prod.fst huv
  have h2 : (baryR u).2.1.toQ = (baryR v).2.1.toQ := congrArg (fun p => p.2.1) huv
  have h3 : (baryR u).2.2.toQ = (baryR v).2.2.toQ := congrArg (fun p => p.2.2) huv
  have h1R : (baryR u).1.toR = (baryR v).1.toR := by rw [← RawRat.toQ_cast, ← RawRat.toQ_cast, h1]
  have h2R : (baryR u).2.1.toR = (baryR v).2.1.toR := by rw [← RawRat.toQ_cast, ← RawRat.toQ_cast, h2]
  have h3R : (baryR u).2.2.toR = (baryR v).2.2.toR := by rw [← RawRat.toQ_cast, ← RawRat.toQ_cast, h3]
  apply e2_ext <;>
    simp only [anisoRawToE2, baryToPQRaw, mkE2_apply_zero, mkE2_apply_one,
      RawRat.toR_sub (hbden _).2.2 (hbden _).2.1,
      RawRat.toR_sub (hbden _).1 (show 0 < ((1, 3) : RawRat).2 by decide), h1R, h2R, h3R]

end LocalToGlobalConcavity

end Durer.AsymptoticCapBridge

end
