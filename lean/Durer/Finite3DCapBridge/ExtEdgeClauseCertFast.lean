module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Fast Pure-Kernel Extended-Edge (`ext_edge`) Clause Certificates

Certifies extended uncut-path face-overlap clauses (`f_L' -> f_T` across cut edge `(x, p)` with
active uncut dual-path edges `pe`), combining:
- `EdgeClauseCertFast`'s witness-free `O(1)` octagonal distance bound `dqOct`, `FD.cwFan` neighbor
  lookup, `2 sin(x/2) ≤ x` (`Real.sin_le`), and `mOv := min G.m 10`,
- `CutTreeBuild.hinge_state_step_propagate` along the active uncut dual paths `rSteps` (`fR -> fT`)
  and `lSteps` (`fL -> fLp`), and
- `Finite3DOverlap.overlaps_of_ival_general_tri_witness` (`checkGeneralTriWitnessIval`).
-/

namespace Durer.Finite3DCapBridge

open Durer Durer.Interval Durer.Cert Durer.Finite3D

/-! ## 1. Extended-Edge Certificate Structures & Pure-Kernel Checkers -/

/-- An active uncut interior edge `(u, v)` along the dual paths of an `ext_edge` clause,
with fan indices `ku?` (when `u` is interior) and `kv?` (when `v` is interior). -/
structure ExtActiveEdge (C : CapComplex) where
  u : Fin C.n
  v : Fin C.n
  ku? : Option ℕ
  kv? : Option ℕ

/-- One uncut hinge step crossing directed edge `edgeIdx` of the current face to `nxtFace` with
opposite vertex `w'` and certified height witness `cy`. -/
structure ExtHingeStep (P : ℕ) (C : CapComplex) where
  edgeIdx : Fin 3
  nxtFace : C.FaceIdx
  w' : Fin C.n
  cy : Ival P

/-- Interval state while walking an uncut hinge chain. -/
structure ExtHingeStateI (P : ℕ) (C : CapComplex) where
  fi : C.FaceIdx
  a : Fin C.n
  b : Fin C.n
  c : Fin C.n
  paI : Pt2I P
  pbI : Pt2I P
  pcI : Pt2I P

/-- Fast witness-free certificate for an `ext_edge` clause `(x, p, ins, outs, activeEdges, fT, fLp)`. -/
structure ExtEdgeClauseCertFast (P : ℕ) (C : CapComplex) where
  x : Fin C.n
  p : Fin C.n
  ins : List (Fin C.n)
  outs : List (Fin C.n)
  barS : List (Fin C.n)
  activeEdges : List (ExtActiveEdge C)
  fT : C.FaceIdx
  fLp : C.FaceIdx
  rSteps : List (ExtHingeStep P C)
  lSteps : List (ExtHingeStep P C)
  vacuous : Bool
  useRb : Bool
  useGlob : Bool
  fanFp? : Option (FanFpCert P C)
  α : ℤ
  β : ℤ

/-- Check whether undirected edge `{u, v}` belongs to `active`. -/
@[expose] def edgeInActive {C : CapComplex} (active : List (ExtActiveEdge C)) (u v : Fin C.n) : Bool :=
  active.any fun e => (e.u == u && e.v == v) || (e.u == v && e.v == u)

/-- Pure-kernel interval propagation along an uncut hinge path using `placeThird2DI`. -/
@[expose] def runExtHingeI {P : ℕ} (C : CapComplex) (G : CapGeomData P C)
    (active : List (ExtActiveEdge C)) :
    ExtHingeStateI P C → List (ExtHingeStep P C) → Option (ExtHingeStateI P C)
  | st, [] => some st
  | st, step :: rest =>
    let (u, v, puI, pvI) := match step.edgeIdx with
      | ⟨0, _⟩ => (st.a, st.b, st.paI, st.pbI)
      | ⟨1, _⟩ => (st.b, st.c, st.pbI, st.pcI)
      | ⟨2, _⟩ => (st.c, st.a, st.pcI, st.paI)
    let L_I := G.dist3I v u
    if edgeInActive active u v &&
       (st.fi != step.nxtFace) &&
       isCyclicTriple C.faces[step.nxtFace] v u step.w' &&
       checkPlaceThird2DCy (G.ptsI v) (G.ptsI u) (G.ptsI step.w') L_I step.cy then
      let pwI := placeThird2DI (G.ptsI v) (G.ptsI u) (G.ptsI step.w') pvI puI L_I step.cy
      runExtHingeI C G active ⟨step.nxtFace, v, u, step.w', pvI, puI, pwI⟩ rest
    else none

/-- Fast pure-kernel checker for `ExtEdgeClauseCertFast`. -/
@[expose] def checkExtEdgeClauseCertFast {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (S : EdgeRefSummary P C) (cert : ExtEdgeClauseCertFast P C) : Bool :=
  let barS := cert.barS
  let barS_no_x := barS.filter fun v => v != S.x
  let basicOk :=
    (cert.x == S.x) && (cert.p == S.p) &&
    listNodup cert.ins && listNodup barS && barS.contains S.x &&
    barS.all (fun v => decide (C.nRim ≤ v.val)) &&
    barS.all (fun v => (FD.cwFan v).all fun u =>
      decide (u.val < C.nRim ∨ u == S.p ∨ u == S.x ∨ cert.outs.contains u ∨ barS.contains u))
  if !basicOk then false
  else if cert.vacuous then
    cert.ins.any fun z => (z == S.x) || cert.outs.contains z || !barS.contains z
  else
    let insOk := cert.ins.all fun z => (z != S.x) && barS.contains z
    let rbOpt : Option ℤ :=
      if cert.useRb then computeRbBoundFast C FD G S barS barS_no_x else none
    let rbValid : Bool := if cert.useRb then rbOpt.isSome else true
    let globValid : Bool := if cert.useGlob then S.M_glob_hi?.isSome else true
    let hasBound : Bool := barS_no_x.isEmpty || cert.useRb || cert.useGlob
    let M_init (z : Fin C.n) : ℤ :=
      match rbOpt, (if cert.useGlob then S.M_glob_hi? else none) with
      | some m_rb, some m_g => min (m_rb + S.δ0_hi z) (m_g z)
      | some m_rb, none => m_rb + S.δ0_hi z
      | none, some m_g => m_g z
      | none, none => 0
    let initNonneg : Bool := barS_no_x.all fun z => decide (0 ≤ M_init z)
    let fanFpOk : Bool :=
      match cert.fanFp? with
      | none => true
      | some ffp => checkFanFpFast C FD G S S.x S.p barS_no_x M_init ffp
    let M_final (z : Fin C.n) : ℤ :=
      match cert.fanFp? with
      | none => M_init z
      | some ffp =>
        if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
    let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
    let halfΘ := Θ_no_x.divNat 2
    let thetaOk := decide (0 ≤ Θ_no_x.lo ∧ Θ_no_x.hi ≤ G.piI.lo ∧ 2 * halfΘ.hi ≤ G.piI.lo)
    let e_tot_hi := computeEtotFast C G S barS_no_x M_final
    let th_lo_I := (G.K_I S.x).add (sumIval (cert.ins.map fun z => G.K_I z))
    let th_hi_I := (G.K_I S.x).add Θ_no_x
    let th_I : Ival P := ⟨th_lo_I.lo, th_hi_I.hi⟩
    let dx_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dxEx_I z else hullZero (S.dxEx_I z))
    let dp_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dpEx_I z else hullZero (S.dpEx_I z))
    let dx_I := dx_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩
    let dp_I := dp_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩
    let stR0 : ExtHingeStateI P C :=
      ⟨S.fR, S.p, S.x, S.wR, (S.L_I, Ival.zero P), (Ival.zero P, Ival.zero P), (S.aR_I, S.hR_I.neg)⟩
    let stL0 : ExtHingeStateI P C :=
      ⟨S.fL, S.x, S.p, S.wL, (Ival.zero P, Ival.zero P), (S.L_I, Ival.zero P), (S.aL_I, S.hL_I)⟩
    let mOv := min G.m 10
    let ovOk :=
      if cert.fT == cert.fLp then false
      else
        match runExtHingeI C G cert.activeEdges stR0 cert.rSteps,
              runExtHingeI C G cert.activeEdges stL0 cert.lSteps with
        | some stT, some stL =>
          (stT.fi == cert.fT) && (stL.fi == cert.fLp) &&
          checkGeneralTriWitnessIval mOv G.piI
            stT.paI.1 stT.paI.2 stT.pbI.1 stT.pbI.2 stT.pcI.1 stT.pcI.2
            stL.paI.1 stL.paI.2 stL.pbI.1 stL.pbI.2 stL.pcI.1 stL.pcI.2
            th_I dx_I dp_I.neg (Ival.pt P cert.α) (Ival.pt P cert.β)
        | _, _ => false
    insOk && rbValid && globValid && hasBound && initNonneg && fanFpOk && thetaOk && ovOk

/-! ## 2. Soundness Helpers for Fast Bounds & Hinge-Chain Propagation -/

private lemma isCyclicTriple_opposite_false_ext {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c d : Fin n} (h12 : f.1 ≠ f.2.1) (h23 : f.2.1 ≠ f.2.2) (h31 : f.2.2 ≠ f.1)
    (h1 : isCyclicTriple f a b c = true) (h2 : isCyclicTriple f d b a = true) : False := by
  unfold isCyclicTriple at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with (⟨⟨p1, p2⟩, p3⟩ | ⟨⟨p1, p2⟩, p3⟩) | ⟨⟨p1, p2⟩, p3⟩ <;>
    rcases h2 with (⟨⟨q1, q2⟩, q3⟩ | ⟨⟨q1, q2⟩, q3⟩) | ⟨⟨q1, q2⟩, q3⟩ <;>
    simp_all

private lemma isCyclicTriple_third_unique_ext {n : ℕ} {f : Fin n × Fin n × Fin n}
    {a b c d : Fin n} (_h12 : f.1 ≠ f.2.1) (h23 : f.2.1 ≠ f.2.2) (h31 : f.2.2 ≠ f.1)
    (h1 : isCyclicTriple f a b c = true) (h2 : isCyclicTriple f d a b = true) : d = c := by
  unfold isCyclicTriple at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with (⟨⟨p1, p2⟩, p3⟩ | ⟨⟨p1, p2⟩, p3⟩) | ⟨⟨p1, p2⟩, p3⟩ <;>
    rcases h2 with (⟨⟨q1, q2⟩, q3⟩ | ⟨⟨q1, q2⟩, q3⟩) | ⟨⟨q1, q2⟩, q3⟩ <;>
    simp_all

private lemma triHeight3D_pos_of_isCyclicTriple {P : ℕ} {C : CapComplex} {FD : CapFanData C}
    {pts : Fin C.n → E3} {G : CapGeomData P C} (hG : CapGeomSound C FD pts G)
    {fi : C.FaceIdx} {a b c : Fin C.n} (hcyc : isCyclicTriple C.faces[fi] a b c = true) :
    0 < triHeight3D (pts a) (pts b) (pts c) := by
  have hh := hG.hheight_face fi
  unfold isCyclicTriple at hcyc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcyc
  rcases hcyc with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · rw [← h1, ← h2, ← h3]; exact hh.1
  · rw [← h3, ← h1, ← h2]; exact hh.2.2
  · rw [← h2, ← h3, ← h1]; exact hh.2.1

private lemma hinged_shared_edge_eq {φ : Finset E3 → E3 → E2}
    {A B : Finset E3} {p q r s : E3}
    (hA : A = {p, q, r}) (hB : B = {q, p, s}) (hne : A ≠ B) (hpq : p ≠ q)
    (hH : Hinged φ A B) :
    φ A p = φ B p ∧ φ A q = φ B q := by
  rcases hH with ⟨x, y, hxy, hxA, hyA, hxB, hyB, hφx, hφy⟩
  have hmem_pq : ∀ z ∈ A, z ∈ B → z = p ∨ z = q := by
    intro z hzA hzB
    rw [hA] at hzA; rw [hB] at hzB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
    rcases hzA with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hzB with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exfalso; apply hne; rw [hA, hB]; ext t; simp; tauto
  rcases hmem_pq x hxA hxB with rfl | rfl <;> rcases hmem_pq y hyA hyB with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨hφx, hφy⟩
  · exact ⟨hφy, hφx⟩
  · exact absurd rfl hxy

set_option maxHeartbeats 600000 in
private lemma runExtHingeI_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    {φ' : Finset E3 → E3 → E2} {Tstar : Finset C.EdgeIdx}
    (hdev' : IsDevelopment (C.faceFinsets pts) φ')
    (hno' : ¬ Overlaps (C.faceFinsets pts) φ')
    (hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (active : List (ExtActiveEdge C))
    (hactive_uncut : ∀ e ∈ active, ∃ k : C.EdgeIdx,
      (C.intEdges[k] = (e.u, e.v) ∨ C.intEdges[k] = (e.v, e.u)) ∧ k ∈ Tstar)
    (Φ : Rigid2D) :
    ∀ (steps : List (ExtHingeStep P C)) (stI : ExtHingeStateI P C) (st : HingeState)
      (stEndI : ExtHingeStateI P C),
      isCyclicTriple C.faces[stI.fi] stI.a stI.b stI.c = true →
      st.a = pts stI.a → st.b = pts stI.b → st.c = pts stI.c →
      Mem2 P st.pa stI.paI → Mem2 P st.pb stI.pbI → Mem2 P st.pc stI.pcI →
      0 < det2 st.pa st.pb st.pc →
      φ' (C.faceFinset pts stI.fi) (pts stI.a) = Φ.apply st.pa →
      φ' (C.faceFinset pts stI.fi) (pts stI.b) = Φ.apply st.pb →
      φ' (C.faceFinset pts stI.fi) (pts stI.c) = Φ.apply st.pc →
      runExtHingeI C G active stI steps = some stEndI →
      ∃ stEnd : HingeState,
        isCyclicTriple C.faces[stEndI.fi] stEndI.a stEndI.b stEndI.c = true ∧
        stEnd.a = pts stEndI.a ∧ stEnd.b = pts stEndI.b ∧ stEnd.c = pts stEndI.c ∧
        Mem2 P stEnd.pa stEndI.paI ∧ Mem2 P stEnd.pb stEndI.pbI ∧ Mem2 P stEnd.pc stEndI.pcI ∧
        0 < det2 stEnd.pa stEnd.pb stEnd.pc ∧
        φ' (C.faceFinset pts stEndI.fi) (pts stEndI.a) = Φ.apply stEnd.pa ∧
        φ' (C.faceFinset pts stEndI.fi) (pts stEndI.b) = Φ.apply stEnd.pb ∧
        φ' (C.faceFinset pts stEndI.fi) (pts stEndI.c) = Φ.apply stEnd.pc
  | [], stI, st, stEndI, hcyc, ha, hb, hc, hpa, hpb, hpc, hdet, hφa, hφb, hφc, hrun => by
    unfold runExtHingeI at hrun
    have heq := Option.some.inj hrun
    subst heq
    exact ⟨st, hcyc, ha, hb, hc, hpa, hpb, hpc, hdet, hφa, hφb, hφc⟩
  | step :: rest, stI, st, stEndI, hcyc, ha, hb, hc, hpa, hpb, hpc, hdet, hφa, hφb, hφc, hrun => by
    unfold runExtHingeI at hrun
    dsimp only at hrun
    split_ifs at hrun with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      obtain ⟨⟨⟨hact, hne_f⟩, hcyc_nxt⟩, hcy_chk⟩ := hcond
      -- Extract edge `(u, v)` and `puI, pvI` selected by `step.edgeIdx`
      set uv := match step.edgeIdx with
        | ⟨0, _⟩ => (stI.a, stI.b, stI.paI, stI.pbI)
        | ⟨1, _⟩ => (stI.b, stI.c, stI.pbI, stI.pcI)
        | ⟨2, _⟩ => (stI.c, stI.a, stI.pcI, stI.paI)
      set u : Fin C.n := uv.1
      set v : Fin C.n := uv.2.1
      set puI : Pt2I P := uv.2.2.1
      set pvI : Pt2I P := uv.2.2.2
      have hact' : edgeInActive active u v = true := hact
      unfold edgeInActive at hact'
      simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hact'
      obtain ⟨e, he_mem, he_uv⟩ := hact'
      obtain ⟨k, hk_eq, hk_T⟩ := hactive_uncut e he_mem
      have hk_uv : C.intEdges[k] = (u, v) ∨ C.intEdges[k] = (v, u) := by
        rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hk_eq; exact hk_eq
        · rw [h1, h2] at hk_eq; rcases hk_eq with h | h; exact Or.inr h; exact Or.inl h
      have hadj_vu : primalAdj C.intEdges v u := by
        rcases hk_uv with h | h
        · exact Or.inr (h ▸ List.getElem_mem k.isLt)
        · exact Or.inl (h ▸ List.getElem_mem k.isLt)
      have hdist_vu := hG.hdist_adj_mem v u hadj_vu
      have hL_pos : 0 < dist (pts v) (pts u) := hdist_vu.1.pos_of_lo_pos hdist_vu.2
      have hvu_ne : pts v ≠ pts u := fun heq => by rw [heq, dist_self] at hL_pos; exact lt_irrefl _ hL_pos
      have hh'_pos : 0 < triHeight3D (pts v) (pts u) (pts step.w') :=
        triHeight3D_pos_of_isCyclicTriple hG hcyc_nxt
      have hf_eq : C.faceFinset pts stI.fi = {st.a, st.b, st.c} := by
        rw [ha, hb, hc]; exact face3_eq_of_isCyclicTriple pts hcyc
      have hg_eq : C.faceFinset pts step.nxtFace = {pts v, pts u, pts step.w'} :=
        face3_eq_of_isCyclicTriple pts hcyc_nxt
      have hst'_eq : (st.step step.edgeIdx (pts step.w')).a = pts v ∧
          (st.step step.edgeIdx (pts step.w')).b = pts u ∧
          (st.step step.edgeIdx (pts step.w')).c = pts step.w' ∧
          Mem2 P (st.step step.edgeIdx (pts step.w')).pa pvI ∧
          Mem2 P (st.step step.edgeIdx (pts step.w')).pb puI ∧
          Mem2 P (st.step step.edgeIdx (pts step.w')).pc
            (placeThird2DI (G.ptsI v) (G.ptsI u) (G.ptsI step.w') pvI puI (G.dist3I v u) step.cy) ∧
          edgeInFace (u, v) C.faces[stI.fi] := by
        have hstep_cases : ∀ (ei : Fin 3), step.edgeIdx = ei →
            (st.step step.edgeIdx (pts step.w')).a = pts v ∧
            (st.step step.edgeIdx (pts step.w')).b = pts u ∧
            (st.step step.edgeIdx (pts step.w')).c = pts step.w' ∧
            Mem2 P (st.step step.edgeIdx (pts step.w')).pa pvI ∧
            Mem2 P (st.step step.edgeIdx (pts step.w')).pb puI ∧
            Mem2 P (st.step step.edgeIdx (pts step.w')).pc
              (placeThird2DI (G.ptsI v) (G.ptsI u) (G.ptsI step.w') pvI puI (G.dist3I v u) step.cy) ∧
            edgeInFace (u, v) C.faces[stI.fi] := by
          intro ei hei
          fin_cases ei
          · have hu_eq : u = stI.a := by simp [u, uv, hei]
            have hv_eq : v = stI.b := by simp [v, uv, hei]
            have hpu_eq : puI = stI.paI := by simp [puI, uv, hei]
            have hpv_eq : pvI = stI.pbI := by simp [pvI, uv, hei]
            rw [hei]
            refine ⟨by simp [HingeState.step, hb, hv_eq], by simp [HingeState.step, ha, hu_eq],
              by simp [HingeState.step], by simpa [HingeState.step, hpv_eq] using hpb,
              by simpa [HingeState.step, hpu_eq] using hpa, ?_, ?_⟩
            · dsimp only [HingeState.step]
              rw [hb, ha, ← hv_eq, ← hu_eq]
              exact mem2_placeThird2D_of_check (hG.hpts v) (hG.hpts u) (hG.hpts step.w')
                (hpv_eq ▸ hpb) (hpu_eq ▸ hpa) hdist_vu.1 hcy_chk
            · rw [hu_eq, hv_eq]
              exact ⟨memFace_of_isCyclicTriple hcyc (Or.inl rfl), memFace_of_isCyclicTriple hcyc (Or.inr (Or.inl rfl))⟩
          · have hu_eq : u = stI.b := by simp [u, uv, hei]
            have hv_eq : v = stI.c := by simp [v, uv, hei]
            have hpu_eq : puI = stI.pbI := by simp [puI, uv, hei]
            have hpv_eq : pvI = stI.pcI := by simp [pvI, uv, hei]
            rw [hei]
            refine ⟨by simp [HingeState.step, hc, hv_eq], by simp [HingeState.step, hb, hu_eq],
              by simp [HingeState.step], by simpa [HingeState.step, hpv_eq] using hpc,
              by simpa [HingeState.step, hpu_eq] using hpb, ?_, ?_⟩
            · dsimp only [HingeState.step]
              rw [hc, hb, ← hv_eq, ← hu_eq]
              exact mem2_placeThird2D_of_check (hG.hpts v) (hG.hpts u) (hG.hpts step.w')
                (hpv_eq ▸ hpc) (hpu_eq ▸ hpb) hdist_vu.1 hcy_chk
            · rw [hu_eq, hv_eq]
              exact ⟨memFace_of_isCyclicTriple hcyc (Or.inr (Or.inl rfl)), memFace_of_isCyclicTriple hcyc (Or.inr (Or.inr rfl))⟩
          · have hu_eq : u = stI.c := by simp [u, uv, hei]
            have hv_eq : v = stI.a := by simp [v, uv, hei]
            have hpu_eq : puI = stI.pcI := by simp [puI, uv, hei]
            have hpv_eq : pvI = stI.paI := by simp [pvI, uv, hei]
            rw [hei]
            refine ⟨by simp [HingeState.step, ha, hv_eq], by simp [HingeState.step, hc, hu_eq],
              by simp [HingeState.step], by simpa [HingeState.step, hpv_eq] using hpa,
              by simpa [HingeState.step, hpu_eq] using hpc, ?_, ?_⟩
            · dsimp only [HingeState.step]
              rw [ha, hc, ← hv_eq, ← hu_eq]
              exact mem2_placeThird2D_of_check (hG.hpts v) (hG.hpts u) (hG.hpts step.w')
                (hpv_eq ▸ hpa) (hpu_eq ▸ hpc) hdist_vu.1 hcy_chk
            · rw [hu_eq, hv_eq]
              exact ⟨memFace_of_isCyclicTriple hcyc (Or.inr (Or.inr rfl)), memFace_of_isCyclicTriple hcyc (Or.inl rfl)⟩
        exact hstep_cases step.edgeIdx rfl
      obtain ⟨hsa, hsb, hsc, hmpa, hmpb, hmpc, he_in_fi⟩ := hst'_eq
      have he_k_fi : edgeInFace C.intEdges[k] C.faces[stI.fi] := by
        rcases hk_uv with h | h
        · rw [h]; exact he_in_fi
        · rw [h]; exact ⟨he_in_fi.2, he_in_fi.1⟩
      have he_k_nxt : edgeInFace C.intEdges[k] C.faces[step.nxtFace] := by
        have hvu_nxt : edgeInFace (v, u) C.faces[step.nxtFace] :=
          ⟨memFace_of_isCyclicTriple hcyc_nxt (Or.inl rfl), memFace_of_isCyclicTriple hcyc_nxt (Or.inr (Or.inl rfl))⟩
        rcases hk_uv with h | h
        · rw [h]; exact ⟨hvu_nxt.2, hvu_nxt.1⟩
        · rw [h]; exact hvu_nxt
      have hH_fi_nxt : Hinged φ' (C.faceFinset pts stI.fi) (C.faceFinset pts step.nxtFace) := by
        have h1 := (C.edgeInFace_iff_eq_face1_or_face2 k stI.fi).mp he_k_fi
        have h2 := (C.edgeInFace_iff_eq_face1_or_face2 k step.nxtFace).mp he_k_nxt
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_f
        · rw [h1, h2]; exact hhinged' k hk_T
        · rw [h1, h2]
          rcases hhinged' k hk_T with ⟨p0, q0, hne0, h1a, h2a, h1b, h2b, hfa, hfb⟩
          exact ⟨p0, q0, hne0, h1b, h2b, h1a, h2a, hfa.symm, hfb.symm⟩
        · exact absurd (h1.trans h2.symm) hne_f
      have hne_fin : C.faceFinset pts stI.fi ≠ C.faceFinset pts step.nxtFace :=
        fun heq => hne_f (hG.hface_inj heq)
      have hf_uv_eq : ∃ w0 : E3, C.faceFinset pts stI.fi = {pts u, pts v, w0} := by
        have hcase : ∀ (ei : Fin 3), step.edgeIdx = ei → ∃ w0 : E3, C.faceFinset pts stI.fi = {pts u, pts v, w0} := by
          intro ei hei
          fin_cases ei
          · refine ⟨st.c, ?_⟩
            have hu_eq : u = stI.a := by dsimp only [u, uv]; rw [hei]
            have hv_eq : v = stI.b := by dsimp only [v, uv]; rw [hei]
            rw [hf_eq, hu_eq, hv_eq, ha, hb]
          · refine ⟨st.a, ?_⟩
            have hu_eq : u = stI.b := by dsimp only [u, uv]; rw [hei]
            have hv_eq : v = stI.c := by dsimp only [v, uv]; rw [hei]
            rw [hf_eq, hu_eq, hv_eq, hb, hc]
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine ⟨st.b, ?_⟩
            have hu_eq : u = stI.c := by dsimp only [u, uv]; rw [hei]
            have hv_eq : v = stI.a := by dsimp only [v, uv]; rw [hei]
            rw [hf_eq, hu_eq, hv_eq, hc, ha]
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hcase step.edgeIdx rfl
      obtain ⟨w0, hfw0⟩ := hf_uv_eq
      have ⟨hφ_u, hφ_v⟩ := hinged_shared_edge_eq hfw0 hg_eq hne_fin hvu_ne.symm hH_fi_nxt
      have hprop := hinge_state_step_propagate hdev' hno' Φ st step.edgeIdx (pts step.w')
        (hf_eq ▸ cap_faceFinset_mem C pts stI.fi) hdet
        (by rw [← hf_eq, ha]; exact hφa)
        (by rw [← hf_eq, hb]; exact hφb)
        (by rw [← hf_eq, hc]; exact hφc)
        (by rw [hsa, hsb, hsc, ← hg_eq]; exact cap_faceFinset_mem C pts step.nxtFace)
        (by rw [hsa, hsb, hsc, ← hf_eq, ← hg_eq]; exact hne_fin)
        (by rw [hsa, hsb, hsc, ← hf_eq, ← hg_eq]; exact hφ_v)
        (by rw [hsa, hsb, hsc, ← hf_eq, ← hg_eq]; exact hφ_u)
        (by rw [hsa, hsb]; exact hL_pos)
        (by rw [hsa, hsb, hsc]; exact hh'_pos)
      exact runExtHingeI_sound C FD pts G hG hdev' hno' hhinged' active hactive_uncut Φ
        rest ⟨step.nxtFace, v, u, step.w', pvI, puI,
          placeThird2DI (G.ptsI v) (G.ptsI u) (G.ptsI step.w') pvI puI (G.dist3I v u) step.cy⟩
        (st.step step.edgeIdx (pts step.w')) stEndI
        hcyc_nxt hsa hsb hsc hmpa hmpb hmpc hprop.1
        (by have h := hprop.2.1; rw [hsa, hsb, hsc, ← hg_eq] at h; exact h)
        (by have h := hprop.2.2.1; rw [hsa, hsb, hsc, ← hg_eq] at h; exact h)
        (by have h := hprop.2.2.2; rw [hsa, hsb, hsc, ← hg_eq] at h; exact h)
        hrun

/-! ## 3. Reused Fast Bound Soundness Lemmas (Mirroring `EdgeClauseCertFast`) -/

private lemma computeRbBoundFast_sound' {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev' : IsDevelopment (C.faceFinsets pts) φ')
    (hno' : ¬ Overlaps (C.faceFinsets pts) φ')
    (hpos_all' : ∀ fi : C.FaceIdx, 0 < det2 (φ' (C.faceFinset pts fi) (pts C.faces[fi].1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (hrim : C.IsRimForest par) (hTconn : C.dualGraph.Connected Tstar)
    (hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2)))
    {par0 : Fin C.n → Fin C.n} (hrim0 : C.IsRimForest par0)
    {U0 : C.FaceIdx → Fin C.n → E2} (hU0_ref : IsRefUnfolding C FD pts par0 U0)
    (hx_int : C.nRim ≤ S.x.val) (hpar_x : par S.x = S.p)
    (hfR_def : FD.dirEdgeFace S.p S.x = some S.fR)
    (hanchor' : ∀ v : Fin C.n, memFace v C.faces[S.fR] → φ' (C.faceFinset pts S.fR) (pts v) = U0 S.fR v)
    {q0 : Fin C.n → E2}
    (hδ0_nn : ∀ v : Fin C.n, C.nRim ≤ v.val → 0 ≤ S.δ0_hi v)
    (hδ0_le : ∀ v : Fin C.n, C.nRim ≤ v.val → ∀ fi : C.FaceIdx, memFace v C.faces[fi] →
      ‖U0 fi v - q0 v‖ ≤ (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P)
    (hf0_spec : ∀ w : Fin C.n, C.nRim ≤ w.val → ∀ k : C.EdgeIdx, isCutEdgeOnPath C par0 w k → k ∈ S.f0Paths w)
    {barS : List (Fin C.n)}
    (hbar_nd : barS.Nodup) (_hx_bar : S.x ∈ barS)
    (hbar_int : ∀ v ∈ barS, C.nRim ≤ v.val)
    (hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ∈ barS)
    (hdq_valid : ∀ w ∈ barS.filter (fun v => v != S.x), ∀ u ∈ barS,
      ‖q0 w - q0 u‖ ≤ (dqOct S w u : ℝ) / (2 : ℝ) ^ P)
    {m_rb : ℤ}
    (hrbEq : computeRbBoundFast C FD G S barS (barS.filter fun v => v != S.x) = some m_rb) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ ((m_rb + S.δ0_hi z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
  classical
  let barS_no_x := barS.filter fun v => v != S.x
  have hbar_no_x_nd : barS_no_x.Nodup := hbar_nd.filter _
  have hbar_no_x_fin : barS_no_x.toFinset = barS.toFinset.erase S.x := by
    apply Finset.ext; intro v; simp [barS_no_x, bne_iff_ne, and_comm]
  let dqR : Fin C.n → Fin C.n → ℝ := fun w u =>
    if w ∈ barS_no_x ∧ u ∈ barS then (dqOct S w u : ℝ) / (2 : ℝ) ^ P else ‖q0 w - q0 u‖
  intro z hanc hne
  unfold computeRbBoundFast at hrbEq
  dsimp only at hrbEq
  split_ifs at hrbEq with hcond hm_nn
  · have hm_eq := Option.some.inj hrbEq
    simp only [decide_eq_true_eq] at hcond hm_nn
    obtain ⟨hΩ_lo, hΩ_pi, hhalfΩ_pi, hΘ_lo, hΘ_half⟩ := hcond
    let intList := (List.finRange C.n).filter fun v => decide (C.nRim ≤ v.val)
    let intFin : Finset (Fin C.n) := Finset.univ.filter fun v : Fin C.n => C.nRim ≤ v.val
    have hintList_nd : intList.Nodup := (List.nodup_finRange C.n).filter _
    have hintList_fin : intList.toFinset = intFin := by
      apply Finset.ext; intro v; simp [intList, intFin]
    let inLocEdge (k : C.EdgeIdx) : Bool :=
      let e := C.intEdges[k]
      (barS.contains e.1 || barS.contains e.2) &&
      !((e.1 == S.x && e.2 == S.p) || (e.1 == S.p && e.2 == S.x))
    let Ω_loc_I := sumIval (intList.map fun w =>
      Ival.scaleNat ((S.f0Paths w).filter inLocEdge).length (G.K_I w))
    let Θ_S_I := sumIval (barS_no_x.map fun w => G.K_I w)
    have hΩ_m : Mem P (intList.map fun w =>
        (((S.f0Paths w).filter inLocEdge).length : ℝ) * vertexDefect FD.cwFan pts w).sum Ω_loc_I := by
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_int : C.nRim ≤ intList[i].val := by
        have := (List.mem_filter.mp (List.getElem_mem hi)).2; simpa using this
      simpa using (hG.hK_mem intList[i] hw_int).scaleNat _
    have hΩ_ge : ∑ w ∈ intFin,
        ((Finset.univ.filter (fun k : C.EdgeIdx =>
          (C.intEdges[k].1 ∈ barS.toFinset ∨ C.intEdges[k].2 ∈ barS.toFinset) ∧
          ¬ (C.intEdges[k] = (S.x, S.p) ∨ C.intEdges[k] = (S.p, S.x)) ∧
          isCutEdgeOnPath C par0 w k)).card : ℝ) * vertexDefect FD.cwFan pts w ≤
        (Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P := by
      refine le_trans ?_ hΩ_m.2
      rw [← List.sum_toFinset _ hintList_nd, hintList_fin]
      apply Finset.sum_le_sum; intro w hw
      have hw_int : C.nRim ≤ w.val := (Finset.mem_filter.mp hw).2
      apply mul_le_mul_of_nonneg_right _ (hG.hK_nn w hw_int)
      exact_mod_cast le_trans (Finset.card_le_card (s := Finset.univ.filter _)
        (t := ((S.f0Paths w).filter inLocEdge).toFinset) (fun k hk => by
          rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2, h3⟩
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf0_spec w hw_int k h3, ?_⟩)
          dsimp only [inLocEdge]
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true',
            Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨by simpa using h1, ?_, ?_⟩
          · by_cases ha : C.intEdges[k].1 = S.x
            · right; intro hb; exact h2 (Or.inl (Prod.ext ha hb))
            · left; exact ha
          · by_cases ha : C.intEdges[k].1 = S.p
            · right; intro hb; exact h2 (Or.inr (Prod.ext ha hb))
            · left; exact ha))
        (List.toFinset_card_le _)
    have hΩ_pi_R : (Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi :=
      le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hΩ_pi) (scale_pos P).le) hG.hpi.1
    have hΘ_m : Mem P (∑ w ∈ barS.toFinset.erase S.x, vertexDefect FD.cwFan pts w) Θ_S_I := by
      rw [← hbar_no_x_fin, List.sum_toFinset _ hbar_no_x_nd]
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_int : C.nRim ≤ barS_no_x[i].val := hbar_int _ (List.mem_filter.mp (List.getElem_mem hi)).1
      simpa using hG.hK_mem barS_no_x[i] hw_int
    have hΘ_nn_R : 0 ≤ (Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P :=
      div_nonneg (by exact_mod_cast le_trans hΘ_lo hΘ_m.lo_le_hi) (scale_pos P).le
    have hΘ_half_R : 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P) < 1 := by
      have h1 : (2 * Θ_S_I.hi : ℝ) < (pow2 P : ℝ) := by exact_mod_cast hΘ_half
      rw [pow2_eq] at h1
      have h2 := div_lt_div_of_pos_right h1 (scale_pos P)
      rw [div_self (scale_pos P).ne'] at h2
      linarith [show (2 * (Θ_S_I.hi : ℝ)) / (2 : ℝ) ^ P = 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P) by ring]
    have hΩ_hi_m : Mem P ((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) Ω_loc_I :=
      ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hΩ_m.lo_le_hi) (scale_pos P).le, le_rfl⟩
    have hΩ_hi_nn : 0 ≤ (Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P :=
      div_nonneg (by exact_mod_cast le_trans hΩ_lo hΩ_m.lo_le_hi) (scale_pos P).le
    have hFDspec := checkCapFanData_spec hFD
    let bEdge (w : Fin C.n) : ℤ :=
      foldMaxInt 0 (((FD.cwFan w).filter fun q => barS.contains q).map fun q => (Ω_loc_I.mul (G.dist3I w q)).hi)
    let dJump (w : Fin C.n) : ℤ :=
      foldMaxInt 0 (barS.map fun u => dqOct S w u + S.δ0_hi w + S.δ0_hi u)
    let e_edge : ℤ := (barS_no_x.map bEdge).sum
    let e_d0 : ℤ := (barS.map fun u => 2 * S.δ0_hi u).sum
    let e_jump_I := sumIval (barS_no_x.map fun w => (G.K_I w).mul (Ival.pt P (dJump w)))
    have hb_nn : ∀ w ∈ barS.toFinset.erase S.x, 0 ≤ (bEdge w : ℝ) / (2 : ℝ) ^ P := fun w _ =>
      div_nonneg (by exact_mod_cast le_foldMaxInt_acc 0 _) (scale_pos P).le
    have hb_edge : ∀ w ∈ barS.toFinset.erase S.x, ∀ q ∈ barS.toFinset, primalAdj C.intEdges w q →
        2 * Real.sin (((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) * dist (pts w) (pts q) ≤
        (bEdge w : ℝ) / (2 : ℝ) ^ P := by
      intro w hw q hq hadj
      have hw_int : C.nRim ≤ w.val := hbar_int w (List.mem_toFinset.mp (Finset.mem_of_mem_erase hw))
      have hsin_le : 2 * Real.sin (((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) ≤ (Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P := by
        have := Real.sin_le (by linarith : (0 : ℝ) ≤ ((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2)
        linarith
      have h1 : 2 * Real.sin (((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) / 2) * dist (pts w) (pts q) ≤
          ((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) * dist (pts w) (pts q) :=
        mul_le_mul_of_nonneg_right hsin_le dist_nonneg
      have hprod_m := hΩ_hi_m.mul (hG.hdist_adj_mem w q hadj).1
      refine le_trans (le_trans h1 hprod_m.2) (div_le_div_of_nonneg_right (Int.cast_le.mpr ?_) (scale_pos P).le)
      apply le_foldMaxInt_mem
      refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨((hFDspec.1 w hw_int).2.2.1 q).mpr hadj,
        List.contains_iff_mem.mpr (List.mem_toFinset.mp hq)⟩, rfl⟩
    have he_edge_ge : ∑ w ∈ barS.toFinset.erase S.x, (bEdge w : ℝ) / (2 : ℝ) ^ P ≤ (e_edge : ℝ) / (2 : ℝ) ^ P := by
      rw [← hbar_no_x_fin, List.sum_toFinset _ hbar_no_x_nd]
      have hsum_cast : ∀ L : List (Fin C.n),
          (L.map fun w => (bEdge w : ℝ) / (2 : ℝ) ^ P).sum = (((L.map bEdge).sum : ℤ) : ℝ) / (2 : ℝ) ^ P := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihL => simp [ihL, add_div]
      rw [hsum_cast]
    let δ0R : Fin C.n → ℝ := fun v => if C.nRim ≤ v.val then (S.δ0_hi v : ℝ) / (2 : ℝ) ^ P else 0
    have he_d0_ge : ∑ u ∈ barS.toFinset, 2 * δ0R u ≤ (e_d0 : ℝ) / (2 : ℝ) ^ P := by
      rw [List.sum_toFinset _ hbar_nd]
      have hsum_eq : (barS.map fun u => 2 * δ0R u).sum = (barS.map fun u => 2 * ((S.δ0_hi u : ℝ) / (2 : ℝ) ^ P)).sum := by
        congr 1; apply List.map_congr_left; intro u hu; simp [δ0R, hbar_int u hu]
      rw [hsum_eq]
      have hsum_cast : ∀ L : List (Fin C.n),
          (L.map fun u => 2 * ((S.δ0_hi u : ℝ) / (2 : ℝ) ^ P)).sum =
            (((L.map fun u => 2 * S.δ0_hi u).sum : ℤ) : ℝ) / (2 : ℝ) ^ P := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihL => simp [ihL]; ring
      rw [hsum_cast]
    have hd_nn : ∀ w ∈ barS.toFinset.erase S.x, 0 ≤ (dJump w : ℝ) / (2 : ℝ) ^ P := fun w _ =>
      div_nonneg (by exact_mod_cast le_foldMaxInt_acc 0 _) (scale_pos P).le
    have hd_jump : ∀ w ∈ barS.toFinset.erase S.x, ∀ u ∈ barS.toFinset,
        dqR w u + δ0R w + δ0R u ≤ (dJump w : ℝ) / (2 : ℝ) ^ P := by
      intro w hw u hu
      have hwL : w ∈ barS_no_x := List.mem_toFinset.mp (hbar_no_x_fin.symm ▸ hw)
      have huL : u ∈ barS := List.mem_toFinset.mp hu
      have hw_int : C.nRim ≤ w.val := hbar_int w (List.mem_filter.mp hwL).1
      have hu_int : C.nRim ≤ u.val := hbar_int u huL
      have hle : dqOct S w u + S.δ0_hi w + S.δ0_hi u ≤ dJump w :=
        le_foldMaxInt_mem _ 0 _ (List.mem_map.mpr ⟨u, huL, rfl⟩)
      have hcast := div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (scale_pos P).le
      push_cast at hcast
      simp only [dqR, δ0R, hwL, huL, hw_int, hu_int, and_self, ↓reduceIte]
      linarith [add_div ((dqOct S w u : ℝ) + (S.δ0_hi w : ℝ)) (S.δ0_hi u : ℝ) ((2 : ℝ) ^ P),
        add_div (dqOct S w u : ℝ) (S.δ0_hi w : ℝ) ((2 : ℝ) ^ P)]
    have he_jump_ge : ∑ w ∈ barS.toFinset.erase S.x, vertexDefect FD.cwFan pts w * ((dJump w : ℝ) / (2 : ℝ) ^ P) ≤
        (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P := by
      rw [← hbar_no_x_fin, List.sum_toFinset _ hbar_no_x_nd]
      exact (mem_sumIval (by simp) fun i hi => by
        simp only [List.length_map] at hi
        have hw_int : C.nRim ≤ barS_no_x[i].val := hbar_int _ (List.mem_filter.mp (List.getElem_mem hi)).1
        simpa using (hG.hK_mem barS_no_x[i] hw_int).mul (mem_pt P _)).2
    have hdq_rb : ∀ w u : Fin C.n, ‖q0 w - q0 u‖ ≤ dqR w u := by
      intro w u; dsimp only [dqR]; split_ifs with hwu
      · exact hdq_valid w hwu.1 u hwu.2
      · exact le_rfl
    have hrb := right_bank_vertex_drift_le C FD hFD pts hG.hpts_inj hG.hface_inj hG.hdist_pos
      hG.hheight_face hG.hheight_fan hG.hK_nn φ' hdev' hno' hpos_all' par Tstar hrim hTconn hhinged' hcompl hdual
      par0 hrim0 U0 hU0_ref S.x S.p hx_int hpar_x S.fR hfR_def hanchor'
      barS.toFinset (fun w hw => hbar_int w (List.mem_toFinset.mp hw))
      (fun w hw => List.mem_toFinset.mpr (hbarS_sub w hw))
      q0 δ0R dqR
      (fun v hv fi hfi => by simpa [δ0R, hv] using hδ0_le v hv fi hfi)
      (fun v => by dsimp only [δ0R]; split_ifs with hv; exact div_nonneg (by exact_mod_cast hδ0_nn v hv) (scale_pos P).le; exact le_rfl)
      hdq_rb
      ((Ω_loc_I.hi : ℝ) / (2 : ℝ) ^ P) ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)
      ((e_edge : ℝ) / (2 : ℝ) ^ P) ((e_d0 : ℝ) / (2 : ℝ) ^ P) ((e_jump_I.hi : ℝ) / (2 : ℝ) ^ P)
      (fun w => (bEdge w : ℝ) / (2 : ℝ) ^ P) (fun w => (dJump w : ℝ) / (2 : ℝ) ^ P)
      hΩ_ge hΩ_pi_R hΘ_m.2 hΘ_nn_R hΘ_half_R hb_nn hb_edge he_edge_ge he_d0_ge hd_nn hd_jump he_jump_ge
      z hanc hne
    have hdiv_m : Mem P (((e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P) /
        (1 - 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)))
        ((Ival.pt P (e_edge + e_d0 + e_jump_I.hi)).div ((Ival.one P).sub (Ival.scaleNat 2 Θ_S_I))) := by
      have hnum : Mem P ((e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P)
          (Ival.pt P (e_edge + e_d0 + e_jump_I.hi)) := by
        have heq : ((e_edge + e_d0 + e_jump_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P =
            (e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P := by
          push_cast; ring
        rw [← heq]; exact mem_pt P _
      have hden : Mem P (1 - 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)) ((Ival.one P).sub (Ival.scaleNat 2 Θ_S_I)) := by
        have hth_hi : Mem P ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P) Θ_S_I :=
          ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hΘ_m.lo_le_hi) (scale_pos P).le, le_rfl⟩
        simpa using (mem_one P).sub (hth_hi.scaleNat 2)
      have hden_pos : 0 < ((Ival.one P).sub (Ival.scaleNat 2 Θ_S_I)).lo := by
        show 0 < pow2 P - 2 * Θ_S_I.hi
        exact sub_pos.mpr hΘ_half
      exact hnum.div hden (Or.inl hden_pos)
    have hle_mrb : ((e_edge : ℝ) / (2 : ℝ) ^ P + (e_d0 : ℝ) / (2 : ℝ) ^ P + (e_jump_I.hi : ℝ) / (2 : ℝ) ^ P) /
        (1 - 2 * ((Θ_S_I.hi : ℝ) / (2 : ℝ) ^ P)) ≤ (m_rb : ℝ) / (2 : ℝ) ^ P := by
      rw [← hm_eq]; exact hdiv_m.2
    have hz_int : C.nRim ≤ z.val := hbar_int z (hbarS_sub z hanc)
    have hsum_cast : ((m_rb + S.δ0_hi z : ℤ) : ℝ) / (2 : ℝ) ^ P = (m_rb : ℝ) / (2 : ℝ) ^ P + δ0R z := by
      simp only [δ0R, hz_int, ↓reduceIte]; push_cast; ring
    rw [hsum_cast]; linarith

private lemma checkFanFpFast_sound' {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev' : IsDevelopment (C.faceFinsets pts) φ')
    (hno' : ¬ Overlaps (C.faceFinsets pts) φ')
    (hpos_all' : ∀ fi : C.FaceIdx, 0 < det2 (φ' (C.faceFinset pts fi) (pts C.faces[fi].1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.1))
      (φ' (C.faceFinset pts fi) (pts C.faces[fi].2.2)))
    (hrim : C.IsRimForest par)
    (hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hx_int : C.nRim ≤ S.x.val) (hpar_x : par S.x = S.p)
    (hfR_def : FD.dirEdgeFace S.p S.x = some S.fR)
    (hxR' : φ' (C.faceFinset pts S.fR) (pts S.x) = mkE2 0 0)
    (hpR' : φ' (C.faceFinset pts S.fR) (pts S.p) = mkE2 (dist (pts S.p) (pts S.x)) 0)
    {q0 : Fin C.n → E2}
    (hfan_q0 : ∀ pre rest z, rotateAfter (FD.cwFan S.x) S.p = pre ++ z :: rest → C.nRim ≤ z.val →
      q0 z = (fanWalkRay (pts S.x) (mkE2 0 0) (pts S.p) (mkE2 (dist (pts S.p) (pts S.x)) 0) (pre.map pts ++ [pts z])).2)
    {barS : List (Fin C.n)}
    (hbar_nd : barS.Nodup)
    (hbar_int : ∀ v ∈ barS, C.nRim ≤ v.val)
    (hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ∈ barS)
    (hdq_valid : ∀ w ∈ barS.filter (fun v => v != S.x), ∀ u ∈ barS,
      0 ≤ (dqOct S w u : ℝ) / (2 : ℝ) ^ P ∧ ‖q0 w - q0 u‖ ≤ (dqOct S w u : ℝ) / (2 : ℝ) ^ P)
    (M_init : Fin C.n → ℤ)
    (hinit_bound : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_init z : ℝ) / (2 : ℝ) ^ P)
    (ffp : FanFpCert P C)
    (hfanFpOk : checkFanFpFast C FD G S S.x S.p (barS.filter fun v => v != S.x) M_init ffp = true) :
    ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤
        ((if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z) : ℤ) : ℝ) / (2 : ℝ) ^ P := by
  let barS_no_x := barS.filter fun v => v != S.x
  let M_cand : Fin C.n → ℤ := fun z =>
    if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
  let th_o_hi_fn : Fin C.n → ℤ := fun z =>
    (sumIval ((barS_no_x.filter fun w => w != z).map fun w => G.K_I w)).hi
  have hbar_no_x_nd : barS_no_x.Nodup := hbar_nd.filter _
  have hbar_no_x_fin : barS_no_x.toFinset = barS.toFinset.erase S.x := by
    apply Finset.ext; intro v; simp [barS_no_x, bne_iff_ne, and_comm]
  let dqR : Fin C.n → Fin C.n → ℝ := fun w u =>
    if w ∈ barS_no_x ∧ u ∈ barS then (dqOct S w u : ℝ) / (2 : ℝ) ^ P else ‖q0 w - q0 u‖
  unfold checkFanFpFast at hfanFpOk
  dsimp only at hfanFpOk
  have ⟨hfan12, hT_ineq_b⟩ := Bool.and_eq_true_iff.mp hfanFpOk
  have ⟨_, hT_sub_rot_b⟩ := Bool.and_eq_true_iff.mp hfan12
  have hT_sub_rot : ∀ z ∈ ffp.T, z ∈ barS_no_x ∧ z ∈ rotateAfter (FD.cwFan S.x) S.p := by
    intro z hz
    have h := List.all_eq_true.mp hT_sub_rot_b z hz
    simpa only [Bool.and_eq_true, List.contains_iff_mem] using h
  have hT_ineq_ok := fun z hz => of_decide_eq_true (List.all_eq_true.mp hT_ineq_b z hz)
  have hM_pos : ∀ z ∈ barS.toFinset.erase S.x, 0 < (M_cand z : ℝ) / (2 : ℝ) ^ P := by
    intro z _
    apply div_pos _ (scale_pos P)
    exact_mod_cast (by
      dsimp only [M_cand]; split_ifs with hzT
      · exact (hT_ineq_ok z (List.contains_iff_mem.mp hzT)).2.1
      · omega : (0 : ℤ) < M_cand z)
  have hM_nonT : ∀ z ∈ barS.toFinset.erase S.x, z ∉ ffp.T.toFinset →
      FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
      ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_cand z : ℝ) / (2 : ℝ) ^ P := by
    intro z _ hzT hanc hne
    have hnot : ffp.T.contains z = false := by
      cases h : ffp.T.contains z
      · rfl
      · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) hzT
    dsimp only [M_cand]; simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    exact le_trans (hinit_bound z hanc hne) (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)
  have hT_sub : ffp.T.toFinset ⊆ barS.toFinset.erase S.x := by
    intro z hz; rw [← hbar_no_x_fin, List.mem_toFinset]
    exact (hT_sub_rot z (List.mem_toFinset.mp hz)).1
  have hent_eq : entryFaceOf C FD pts par S.x = C.faceFinset pts S.fR := by
    obtain ⟨fiR, hfiR_def, hfiR_ent, _⟩ := entryFaceIdx_spec C FD hFD pts φ' hpos_all' par hrim hx_int
    rw [hpar_x] at hfiR_def
    have hfiR_eq : fiR = S.fR := Option.some.inj (hfiR_def.symm.trans hfR_def)
    exact hfiR_ent.symm.trans (congrArg _ hfiR_eq)
  have hT_fan : ∀ z ∈ ffp.T.toFinset, ∃ pre rest,
      rotateAfter (FD.cwFan S.x) S.p = pre ++ z :: rest ∧
      q0 z = (fanWalkRay (pts S.x) (uPreOf C FD pts φ' par S.x) (pts S.p)
        (φ' (entryFaceOf C FD pts par S.x) (pts S.p)) (pre.map pts ++ [pts z])).2 := by
    intro z hz
    have hz_rot : z ∈ rotateAfter (FD.cwFan S.x) S.p := (hT_sub_rot z (List.mem_toFinset.mp hz)).2
    have hz_int : C.nRim ≤ z.val := hbar_int z (List.mem_filter.mp (hT_sub_rot z (List.mem_toFinset.mp hz)).1).1
    obtain ⟨pre, rest, hsp⟩ := List.append_of_mem hz_rot
    have hupre_x : uPreOf C FD pts φ' par S.x = mkE2 0 0 := by
      unfold uPreOf; rw [hent_eq, hxR']
    have hφp_x : φ' (entryFaceOf C FD pts par S.x) (pts S.p) = mkE2 (dist (pts S.p) (pts S.x)) 0 := by
      rw [hent_eq, hpR']
    refine ⟨pre, rest, hsp, ?_⟩
    rw [hupre_x, hφp_x]
    exact hfan_q0 pre rest z hsp hz_int
  have hth_o_spec : ∀ z ∈ ffp.T.toFinset,
      (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w ≤ (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) ∧
      0 ≤ (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P ∧
      (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) * vertexDefect FD.cwFan pts z * ((M_cand z : ℝ) / (2 : ℝ) ^ P) +
      (2 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) *
        (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w * (dqR w z + (M_cand w : ℝ) / (2 : ℝ) ^ P)) <
      (M_cand z : ℝ) / (2 : ℝ) ^ P := by
    intro z hz
    have hzL : z ∈ ffp.T := List.mem_toFinset.mp hz
    have hok := hT_ineq_ok z hzL
    have hz_bar : z ∈ barS_no_x := (hT_sub_rot z hzL).1
    have hz_barS : z ∈ barS := (List.mem_filter.mp hz_bar).1
    have hz_int : C.nRim ≤ z.val := hbar_int z hz_barS
    let others := barS_no_x.filter fun w => w != z
    have hoth_nd : others.Nodup := hbar_no_x_nd.filter _
    have hoth_fin : others.toFinset = (barS.toFinset.erase S.x).erase z := by
      apply Finset.ext; intro w; rw [← hbar_no_x_fin]; simp [others, bne_iff_ne, and_comm]
    have hth_m : Mem P (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w)
        (sumIval (others.map fun w => G.K_I w)) := by
      rw [← hoth_fin, List.sum_toFinset _ hoth_nd]
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_int : C.nRim ≤ others[i].val := hbar_int _ (List.mem_filter.mp (List.mem_filter.mp (List.getElem_mem hi)).1).1
      simpa using hG.hK_mem others[i] hw_int
    have hth_nn : 0 ≤ (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P :=
      div_nonneg (by exact_mod_cast le_trans hok.1 hth_m.lo_le_hi) (scale_pos P).le
    have hso_m : Mem P (∑ w ∈ (barS.toFinset.erase S.x).erase z, vertexDefect FD.cwFan pts w * (dqR w z + (M_cand w : ℝ) / (2 : ℝ) ^ P))
        (sumIval (others.map fun w => (G.K_I w).mul (Ival.pt P (dqOct S w z + M_cand w)))) := by
      rw [← hoth_fin, List.sum_toFinset _ hoth_nd]
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      have hw_bar : others[i] ∈ barS_no_x := (List.mem_filter.mp (List.getElem_mem hi)).1
      have hw_int : C.nRim ≤ others[i].val := hbar_int _ (List.mem_filter.mp hw_bar).1
      have heq : dqR others[i] z + (M_cand others[i] : ℝ) / (2 : ℝ) ^ P =
          ((dqOct S others[i] z + M_cand others[i] : ℤ) : ℝ) / (2 : ℝ) ^ P := by
        simp only [dqR, hw_bar, hz_barS, and_self, ↓reduceIte]; push_cast; ring
      simp only [List.getElem_map]
      rw [heq]; exact (hG.hK_mem others[i] hw_int).mul (mem_pt P _)
    have h1p : Mem P (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) (Ival.pt P (pow2 P + th_o_hi_fn z)) := by
      have heq : ((pow2 P + th_o_hi_fn z : ℤ) : ℝ) / (2 : ℝ) ^ P = 1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P := by
        push_cast; rw [pow2_eq, add_div, div_self (scale_pos P).ne']
      rw [← heq]; exact mem_pt P _
    have h2p : Mem P (2 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) (Ival.pt P (2 * pow2 P + th_o_hi_fn z)) := by
      have heq : ((2 * pow2 P + th_o_hi_fn z : ℤ) : ℝ) / (2 : ℝ) ^ P = 2 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P := by
        push_cast; rw [pow2_eq, add_div, mul_div_assoc, div_self (scale_pos P).ne', mul_one]
      rw [← heq]; exact mem_pt P _
    have hMz_eq : M_cand z = lookupInt ffp.M_try z := by
      simp only [M_cand, List.contains_iff_mem.mpr hzL, ↓reduceIte]
    have htot_m := (h1p.mul ((hG.hK_mem z hz_int).mul (mem_pt P (lookupInt ffp.M_try z)))).add (h2p.mul hso_m)
    refine ⟨hth_m.2, hth_nn, ?_⟩
    rw [hMz_eq]
    have hlt := htot_m.lt_of_hi_lt_lo (mem_pt P (lookupInt ffp.M_try z)) hok.2.2
    linarith [show (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) * vertexDefect FD.cwFan pts z *
        ((lookupInt ffp.M_try z : ℝ) / (2 : ℝ) ^ P) =
        (1 + (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P) *
        (vertexDefect FD.cwFan pts z * ((lookupInt ffp.M_try z : ℝ) / (2 : ℝ) ^ P)) by ring]
  have hdq_all : ∀ w u : Fin C.n, ‖q0 w - q0 u‖ ≤ dqR w u := by
    intro w u; dsimp only [dqR]; split_ifs with hwu
    · exact (hdq_valid w hwu.1 u hwu.2).2
    · exact le_rfl
  exact fan_fp_tighten_le C FD hFD pts hG.hface_inj hG.hdist_pos hG.hheight_fan hG.hK_nn
    φ' hdev' hno' hpos_all' par Tstar hrim hhinged' hcompl S.x S.p hx_int hpar_x
    (barS.toFinset.erase S.x)
    (fun w hw => hbar_int w (List.mem_toFinset.mp (Finset.mem_of_mem_erase hw)))
    (fun w hw1 hw2 => Finset.mem_erase.mpr ⟨hw2, List.mem_toFinset.mpr (hbarS_sub w hw1)⟩)
    q0 dqR hdq_all
    ffp.T.toFinset hT_sub hT_fan
    (fun z => (M_cand z : ℝ) / (2 : ℝ) ^ P) hM_pos hM_nonT
    (fun z => (th_o_hi_fn z : ℝ) / (2 : ℝ) ^ P)
    (fun z hz => (hth_o_spec z hz).1) (fun z hz => (hth_o_spec z hz).2.1) (fun z hz => (hth_o_spec z hz).2.2)

private lemma computeEtotFast_sound' {P : ℕ}
    (C : CapComplex) (FD : CapFanData C)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C)
    {φ' : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n}
    {q0 : Fin C.n → E2}
    (hq0Norm : ∀ v : Fin C.n, C.nRim ≤ v.val → ‖q0 v‖ ≤ (S.piNorm_hi v : ℝ) / (2 : ℝ) ^ P)
    {barS_no_x L_noRoot : List (Fin C.n)}
    (hbar_no_x_nd : barS_no_x.Nodup) (hL_nd : L_noRoot.Nodup)
    (hbar_no_x_int : ∀ v ∈ barS_no_x, C.nRim ≤ v.val)
    (hL_sub_bar : ∀ z ∈ L_noRoot, z ∈ barS_no_x)
    (M_final : Fin C.n → ℤ)
    (hfinal_nn : ∀ z ∈ barS_no_x, 0 ≤ M_final z)
    (hfinal_bound_L : ∀ z ∈ L_noRoot, ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_final z : ℝ) / (2 : ℝ) ^ P)
    (hthetaOk : (let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
      let halfΘ := Θ_no_x.divNat 2
      decide (0 ≤ Θ_no_x.lo ∧ Θ_no_x.hi ≤ G.piI.lo ∧ 2 * halfΘ.hi ≤ G.piI.lo)) = true) :
    ‖(prodRot (toRotList C FD pts φ' par L_noRoot)).apply (mkE2 0 0) -
      sumRotDisp (L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z))‖ ≤
      (computeEtotFast C G S barS_no_x M_final : ℝ) / (2 : ℝ) ^ P := by
  classical
  let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
  have hΘ_no_x_m : Mem P (barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum Θ_no_x := by
    refine mem_sumIval (by simp) fun i hi => ?_
    simp only [List.length_map] at hi
    simpa using hG.hK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))
  let Lq : List (E2 × ℝ) := L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z)
  unfold computeEtotFast
  by_cases hemp : barS_no_x.isEmpty = true
  · have hbar_nil : barS_no_x = [] := List.isEmpty_iff.mp hemp
    have hL_nil : L_noRoot = [] := by
      cases h : L_noRoot with
      | nil => rfl
      | cons a _ =>
        have := hL_sub_bar a (h ▸ List.mem_cons_self ..); rw [hbar_nil] at this; cases this
    simp only [hemp, ↓reduceIte, Int.cast_zero, zero_div]
    simp [hL_nil, toRotList, sumRotDisp, Rigid2D.apply, Rigid2D.id,
      show mkE2 0 0 = 0 by apply e2_ext <;> simp]
  · simp only [Bool.not_eq_true] at hemp
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    simp only [decide_eq_true_eq] at hthetaOk
    obtain ⟨hΘ_lo, hΘ_pi, hhalfΘ_pi⟩ := hthetaOk
    let epos_I := sumIval (barS_no_x.map fun z => (G.twoSinHalfK_I z).mul (Ival.pt P (M_final z)))
    let Rmax : ℤ := foldMaxInt 0 (barS_no_x.map fun z => S.piNorm_hi z + M_final z)
    let sumKsq_I := sumIval (barS_no_x.map fun z => (G.K_I z).sq)
    let erot1_I := ((Θ_no_x.sq.sub sumKsq_I).divNat 2).mul (Ival.pt P Rmax)
    let erot2Ok := barS_no_x.all fun z =>
      let rem := (Ival.pt P Θ_no_x.hi).sub (G.K_I z)
      let halfRem := rem.divNat 2
      decide (0 ≤ rem.lo ∧ 2 * halfRem.hi ≤ G.piI.lo)
    let erot2_I := sumIval (barS_no_x.map fun z =>
      let rem := (Ival.pt P Θ_no_x.hi).sub (G.K_I z)
      ((G.twoSinHalfK_I z).mul rem).mul (Ival.pt P (S.piNorm_hi z + M_final z)))
    let erot_hi : ℤ := if erot2Ok then min erot1_I.hi erot2_I.hi else erot1_I.hi
    let L4 : List (E2 × E2 × ℝ × ℝ) := L_noRoot.map fun z =>
      (uPreOf C FD pts φ' par z, q0 z, vertexDefect FD.cwFan pts z, (M_final z : ℝ) / (2 : ℝ) ^ P)
    have hL4_M : ∀ item ∈ L4, ‖item.1 - item.2.1‖ ≤ item.2.2.2 := by
      intro item hitem; rcases List.mem_map.mp hitem with ⟨z, hz, rfl⟩
      exact hfinal_bound_L z hz
    have hL4_k : ∀ item ∈ L4, 0 ≤ item.2.2.1 := by
      intro item hitem; rcases List.mem_map.mp hitem with ⟨z, hz, rfl⟩
      exact hG.hK_nn z (hbar_no_x_int z (hL_sub_bar z hz))
    have hL4_sum_le : (L4.map fun item => item.2.2.1).sum ≤ (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P := by
      have hm : (L4.map fun item => item.2.2.1) = L_noRoot.map fun z => vertexDefect FD.cwFan pts z := by
        simp [L4, List.map_map, Function.comp_def]
      rw [hm]
      exact le_trans (list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar fun z hz =>
        hG.hK_nn z (hbar_no_x_int z hz)) hΘ_no_x_m.2
    have hΘ_pi_R : (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P ≤ Real.pi :=
      le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hΘ_pi) (scale_pos P).le) hG.hpi.1
    have hL4_Rmax : ∀ item ∈ L4, ‖item.2.1‖ + item.2.2.2 ≤ (Rmax : ℝ) / (2 : ℝ) ^ P := by
      intro item hitem; rcases List.mem_map.mp hitem with ⟨z, hz, rfl⟩
      have hz_bar := hL_sub_bar z hz
      have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz_bar
      have hq := hq0Norm z hz_int
      have hle : S.piNorm_hi z + M_final z ≤ Rmax :=
        le_foldMaxInt_mem _ 0 _ (List.mem_map.mpr ⟨z, hz_bar, rfl⟩)
      have hcast := div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (scale_pos P).le
      push_cast at hcast; rw [add_div] at hcast; linarith
    have hthm3 := prodRot_apply_zero_linearization L4 ((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) ((Rmax : ℝ) / (2 : ℝ) ^ P)
      hL4_M hL4_k hL4_sum_le hΘ_pi_R hL4_Rmax
    have hLu_eq : (L4.map fun item => (item.1, item.2.2.1)) = toRotList C FD pts φ' par L_noRoot := by
      simp [L4, toRotList, List.map_map, Function.comp_def]
    have hLq_eq : (L4.map fun item => (item.2.1, item.2.2.1)) = Lq := by
      simp [L4, Lq, List.map_map, Function.comp_def]
    rw [hLu_eq, hLq_eq] at hthm3
    rw [show mkE2 0 0 = 0 by apply e2_ext <;> simp]
    have hepos_le : (L4.map fun item => 2 * Real.sin (item.2.2.1 / 2) * item.2.2.2).sum ≤
        ((max 0 epos_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      have hmap : (L4.map fun item => 2 * Real.sin (item.2.2.1 / 2) * item.2.2.2) =
          L_noRoot.map fun z => 2 * Real.sin (vertexDefect FD.cwFan pts z / 2) * ((M_final z : ℝ) / (2 : ℝ) ^ P) := by
        simp [L4, List.map_map, Function.comp_def]
      rw [hmap]
      have hle1 := list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar
        (f := fun z => 2 * Real.sin (vertexDefect FD.cwFan pts z / 2) * ((M_final z : ℝ) / (2 : ℝ) ^ P)) fun z hz => by
        have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz
        have hK_nn := hG.hK_nn z hz_int
        have hK_le : vertexDefect FD.cwFan pts z ≤ Real.pi := by
          have h1 := List.single_le_sum (fun r hr => by
            rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩; exact hG.hK_nn w (hbar_no_x_int w hw))
            _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
          exact le_trans (le_trans h1 hΘ_no_x_m.2) hΘ_pi_R
        have hsin : 0 ≤ Real.sin (vertexDefect FD.cwFan pts z / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hM_nn : 0 ≤ (M_final z : ℝ) / (2 : ℝ) ^ P :=
          div_nonneg (by exact_mod_cast hfinal_nn z hz) (scale_pos P).le
        positivity
      have hm_epos : Mem P (barS_no_x.map fun z => 2 * Real.sin (vertexDefect FD.cwFan pts z / 2) * ((M_final z : ℝ) / (2 : ℝ) ^ P)).sum epos_I := by
        refine mem_sumIval (by simp) fun i hi => ?_
        simp only [List.length_map] at hi
        simpa using (hG.h2sinHalfK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))).mul (mem_pt P _)
      exact le_trans (le_trans hle1 hm_epos.2)
        (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)
    have herot1_le : (1 / 2 : ℝ) * (((L4.map fun item => item.2.2.1).sum) ^ 2 -
        (L4.map fun item => item.2.2.1 ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P) ≤
        (erot1_I.hi : ℝ) / (2 : ℝ) ^ P := by
      have h1 : (L4.map fun item => item.2.2.1).sum = (L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum := by
        simp [L4, List.map_map, Function.comp_def]
      have h2 : (L4.map fun item => item.2.2.1 ^ 2).sum = (L_noRoot.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum := by
        simp [L4, List.map_map, Function.comp_def]
      rw [h1, h2]
      have hR_nn : 0 ≤ (Rmax : ℝ) / (2 : ℝ) ^ P :=
        div_nonneg (by exact_mod_cast le_foldMaxInt_acc 0 _) (scale_pos P).le
      have hmono : ((L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
          (L_noRoot.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum ≤
          ((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
          (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum := by
        rw [← List.sum_toFinset _ hL_nd, ← List.sum_toFinset _ hL_nd,
          ← List.sum_toFinset _ hbar_no_x_nd, ← List.sum_toFinset _ hbar_no_x_nd]
        exact sum_sq_sub_sum_sq_mono
          (fun z hz => List.mem_toFinset.mpr (hL_sub_bar z (List.mem_toFinset.mp hz)))
          (fun z hz => hG.hK_nn z (hbar_no_x_int z (List.mem_toFinset.mp hz)))
      have hsumKsq_m : Mem P (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum sumKsq_I := by
        refine mem_sumIval (by simp) fun i hi => ?_
        simp only [List.length_map] at hi
        simpa using (hG.hK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))).sq
      have her1_m : Mem P ((1 / 2 : ℝ) * (((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
          (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P)) erot1_I := by
        have hdiv := (hΘ_no_x_m.sq.sub hsumKsq_m).divNat (by norm_num : 0 < 2)
        have heq : (((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
            (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum) / (2 : ℕ) =
            (1 / 2 : ℝ) * (((barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) ^ 2 -
            (barS_no_x.map fun z => (vertexDefect FD.cwFan pts z) ^ 2).sum) := by push_cast; ring
        rw [heq] at hdiv
        exact hdiv.mul (mem_pt P _)
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity)) hR_nn) her1_m.2
    have herot_le : min ((1 / 2 : ℝ) * (((L4.map fun item => item.2.2.1).sum) ^ 2 -
          (L4.map fun item => item.2.2.1 ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P))
        (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
          (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
          (‖item.2.1‖ + item.2.2.2)).sum ≤ ((max 0 erot_hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      dsimp only [erot_hi]
      by_cases he2 : erot2Ok = true
      · simp only [he2, ↓reduceIte]
        have herot2_le : (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
            (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
            (‖item.2.1‖ + item.2.2.2)).sum ≤ (erot2_I.hi : ℝ) / (2 : ℝ) ^ P := by
          have hmap : (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
              (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
              (‖item.2.1‖ + item.2.2.2)) =
              L_noRoot.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P) := by
            simp [L4, List.map_map, Function.comp_def]
          rw [hmap]
          have hterm_le : ∀ z ∈ L_noRoot,
              (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P) ≤
              (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                ((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
            intro z hz
            have hz_bar := hL_sub_bar z hz
            have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz_bar
            have hz_ok := List.all_eq_true.mp he2 z hz_bar
            simp only [decide_eq_true_eq] at hz_ok
            have hKz_nn := hG.hK_nn z hz_int
            have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem z hz_int)
            have hrem_nn : 0 ≤ (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P - vertexDefect FD.cwFan pts z :=
              hrem_m.nonneg_of_lo_nonneg hz_ok.1
            have hKz_le_pi : vertexDefect FD.cwFan pts z ≤ Real.pi := by linarith
            have hrem_le_pi : (Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P - vertexDefect FD.cwFan pts z ≤ Real.pi := by linarith
            have hs1 : 0 ≤ Real.sin (vertexDefect FD.cwFan pts z / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hs2 : 0 ≤ Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hq_le : ‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P ≤ ((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
              have := hq0Norm z hz_int; push_cast; rw [add_div]; linarith
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hq_le (by positivity)
          have hsum1 : (L_noRoot.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P)).sum ≤
              (L_noRoot.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum := by
            have haux : ∀ M : List (Fin C.n), (∀ z ∈ M, z ∈ L_noRoot) →
                (M.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                  (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                  (‖q0 z‖ + (M_final z : ℝ) / (2 : ℝ) ^ P)).sum ≤
                (M.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                  (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                  (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum := by
              intro M; induction M with
              | nil => intro _; simp
              | cons a tl ihM =>
                intro hM; simp only [List.map_cons, List.sum_cons]
                have ha := hterm_le a (hM a (List.mem_cons_self ..))
                rw [mul_div_assoc] at ha
                exact add_le_add ha (ihM fun z hz => hM z (List.mem_cons_of_mem a hz))
            exact haux L_noRoot fun _ h => h
          refine le_trans hsum1 ?_
          have hsum2 := list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar
            (f := fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
              (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
              (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)) fun z hz => by
            have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz
            have hz_ok := List.all_eq_true.mp he2 z hz
            simp only [decide_eq_true_eq] at hz_ok
            have hKz_nn := hG.hK_nn z hz_int
            have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem z hz_int)
            have hrem_nn := hrem_m.nonneg_of_lo_nonneg hz_ok.1
            have hs1 : 0 ≤ Real.sin (vertexDefect FD.cwFan pts z / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hs2 : 0 ≤ Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            have hqn : 0 ≤ ((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P := by
              have h1 : 0 ≤ (S.piNorm_hi z : ℝ) / (2 : ℝ) ^ P := le_trans (norm_nonneg _) (hq0Norm z hz_int)
              have h2 : 0 ≤ (M_final z : ℝ) / (2 : ℝ) ^ P := div_nonneg (by exact_mod_cast hfinal_nn z hz) (scale_pos P).le
              push_cast; rw [add_div]; linarith
            positivity
          refine le_trans hsum2 ?_
          have hsum3 : (barS_no_x.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum ≤
              (barS_no_x.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                (((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) *
                (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum := by
            have haux : ∀ M : List (Fin C.n), (∀ z ∈ M, z ∈ barS_no_x) →
                (M.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                  (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) / 2)) *
                  (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum ≤
                (M.map fun z => (2 * Real.sin (vertexDefect FD.cwFan pts z / 2)) *
                  (((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts z) *
                  (((S.piNorm_hi z + M_final z : ℤ) : ℝ) / (2 : ℝ) ^ P)).sum := by
              intro M; induction M with
              | nil => intro _; simp
              | cons a tl ihM =>
                intro hM; simp only [List.map_cons, List.sum_cons]
                have ha_bar := hM a (List.mem_cons_self ..)
                have ha_int := hbar_no_x_int a ha_bar
                have ha_ok := List.all_eq_true.mp he2 a ha_bar
                simp only [decide_eq_true_eq] at ha_ok
                have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem a ha_int)
                have hrem_nn := hrem_m.nonneg_of_lo_nonneg ha_ok.1
                have hKz_nn := hG.hK_nn a ha_int
                have hs1 : 0 ≤ 2 * Real.sin (vertexDefect FD.cwFan pts a / 2) := by
                  have : 0 ≤ Real.sin (vertexDefect FD.cwFan pts a / 2) :=
                    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
                  linarith
                have hsin_le : 2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts a) / 2) ≤
                    ((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts a := by
                  have := Real.sin_le (by linarith : (0 : ℝ) ≤ (((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts a) / 2)
                  linarith
                have hqn : 0 ≤ ((S.piNorm_hi a + M_final a : ℤ) : ℝ) / (2 : ℝ) ^ P := by
                  have h1 : 0 ≤ (S.piNorm_hi a : ℝ) / (2 : ℝ) ^ P := le_trans (norm_nonneg _) (hq0Norm a ha_int)
                  have h2 : 0 ≤ (M_final a : ℝ) / (2 : ℝ) ^ P := div_nonneg (by exact_mod_cast hfinal_nn a ha_bar) (scale_pos P).le
                  push_cast; rw [add_div]; linarith
                have hstep : (2 * Real.sin (vertexDefect FD.cwFan pts a / 2)) *
                    (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts a) / 2)) *
                    (((S.piNorm_hi a + M_final a : ℤ) : ℝ) / (2 : ℝ) ^ P) ≤
                    (2 * Real.sin (vertexDefect FD.cwFan pts a / 2)) *
                    (((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - vertexDefect FD.cwFan pts a) *
                    (((S.piNorm_hi a + M_final a : ℤ) : ℝ) / (2 : ℝ) ^ P) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_le hs1) hqn
                exact add_le_add hstep (ihM fun z hz => hM z (List.mem_cons_of_mem a hz))
            exact haux barS_no_x fun _ h => h
          refine le_trans hsum3 ?_
          exact (mem_sumIval (by simp) fun i hi => by
            simp only [List.length_map] at hi
            set z := barS_no_x[i]
            have hz_bar : z ∈ barS_no_x := List.getElem_mem hi
            have hz_int : C.nRim ≤ z.val := hbar_no_x_int z hz_bar
            have hrem_m := (mem_pt P Θ_no_x.hi).sub (hG.hK_mem z hz_int)
            simp only [List.getElem_map]
            exact ((hG.h2sinHalfK_mem z hz_int).mul hrem_m).mul (mem_pt P (S.piNorm_hi z + M_final z))).2
        have hmin_le : min ((1 / 2 : ℝ) * (((L4.map fun item => item.2.2.1).sum) ^ 2 -
              (L4.map fun item => item.2.2.1 ^ 2).sum) * ((Rmax : ℝ) / (2 : ℝ) ^ P))
            (L4.map fun item => (2 * Real.sin (item.2.2.1 / 2)) *
              (2 * Real.sin ((((Θ_no_x.hi : ℝ) / (2 : ℝ) ^ P) - item.2.2.1) / 2)) *
              (‖item.2.1‖ + item.2.2.2)).sum ≤
            ((min erot1_I.hi erot2_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
          rcases le_total erot1_I.hi erot2_I.hi with h | h
          · rw [min_eq_left h]; exact le_trans (min_le_left _ _) herot1_le
          · rw [min_eq_right h]; exact le_trans (min_le_right _ _) herot2_le
        exact le_trans hmin_le (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le)
      · simp only [he2, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (min_le_left _ _) (le_trans herot1_le
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) (scale_pos P).le))
    have hcast : ((max 0 erot_hi + max 0 epos_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P =
        ((max 0 erot_hi : ℤ) : ℝ) / (2 : ℝ) ^ P + ((max 0 epos_I.hi : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      push_cast; rw [add_div]
    rw [hcast]; linarith

/-! ## 4. Main Soundness Theorem for `checkExtEdgeClauseCertFast` -/

set_option maxHeartbeats 800000 in
/-- **Main Soundness Theorem for `checkExtEdgeClauseCertFast`**:
If `checkExtEdgeClauseCertFast C FD G S cert = true`, then for ANY non-overlapping development `φ`
with rim forest `par` and dual spanning tree `Tstar`, it is IMPOSSIBLE for `par cert.x = cert.p`,
`cert.ins ⊆ S_x \ {x}`, `cert.outs ∩ (S_x \ {x}) = ∅`, and all `cert.activeEdges` uncut in `Tstar`
to hold simultaneously! -/
theorem extEdgeClauseCertFast_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C) (hS : EdgeRefSound C FD pts G S)
    (cert : ExtEdgeClauseCertFast P C)
    (hc : checkExtEdgeClauseCertFast C FD G S cert = true)
    {φ : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2)))
    (hpar_x : par cert.x = cert.p)
    (hins : ∀ z ∈ cert.ins, FinGraph.IsAncestor C.rimVerts par cert.x z ∧ z ≠ cert.x)
    (houts : ∀ u ∈ cert.outs, ¬ (FinGraph.IsAncestor C.rimVerts par cert.x u ∧ u ≠ cert.x))
    (hactive_uncut : ∀ e ∈ cert.activeEdges, ∃ k : C.EdgeIdx,
      (C.intEdges[k] = (e.u, e.v) ∨ C.intEdges[k] = (e.v, e.u)) ∧ k ∈ Tstar) :
    False := by
  classical
  have hFDspec := checkCapFanData_spec hFD
  unfold checkExtEdgeClauseCertFast at hc
  dsimp only at hc
  have hbasic : ((cert.x == S.x) && (cert.p == S.p) &&
      listNodup cert.ins && listNodup cert.barS && cert.barS.contains S.x &&
      cert.barS.all (fun v => decide (C.nRim ≤ v.val)) &&
      cert.barS.all (fun v => (FD.cwFan v).all fun u =>
        decide (u.val < C.nRim ∨ u == S.p ∨ u == S.x ∨ cert.outs.contains u ∨ cert.barS.contains u))) = true := by
    by_contra h
    have hf : ((cert.x == S.x) && (cert.p == S.p) &&
        listNodup cert.ins && listNodup cert.barS && cert.barS.contains S.x &&
        cert.barS.all (fun v => decide (C.nRim ≤ v.val)) &&
        cert.barS.all (fun v => (FD.cwFan v).all fun u =>
          decide (u.val < C.nRim ∨ u == S.p ∨ u == S.x ∨ cert.outs.contains u ∨ cert.barS.contains u))) = false :=
      Bool.eq_false_iff.mpr h
    rw [hf] at hc; simp only [Bool.not_false, ↓reduceIte] at hc; exact Bool.false_ne_true hc
  rw [hbasic] at hc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  have hbasic' := hbasic
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hbasic'
  obtain ⟨⟨⟨⟨⟨⟨hx_eq, hp_eq⟩, hins_nd_b⟩, hbar_nd_b⟩, hx_bar⟩, hbar_int⟩, hbar_closed⟩ := hbasic'
  have hins_nd : cert.ins.Nodup := nodup_of_listNodup hins_nd_b
  have hbar_nd : cert.barS.Nodup := nodup_of_listNodup hbar_nd_b
  rw [hx_eq] at hpar_x hins houts
  rw [hp_eq] at hpar_x
  have hx_int : C.nRim ≤ S.x.val := hbar_int S.x hx_bar
  have hbarS_sub : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ∈ cert.barS :=
    isAncestor_mem_barS hFD hrim hx_int hpar_x hx_bar houts fun v hv u hu => by
      simpa only [beq_iff_eq, List.contains_iff_mem] using hbar_closed v hv u hu
  cases hvac : cert.vacuous with
  | true =>
    rw [hvac] at hc
    simp only [↓reduceIte, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.contains_iff_mem] at hc
    obtain ⟨z, hz_ins, hz_bad⟩ := hc
    obtain ⟨hanc, hne⟩ := hins z hz_ins
    rcases hz_bad with (rfl | hout) | hnotbar
    · exact hne rfl
    · exact houts z hout ⟨hanc, hne⟩
    · have hm := List.contains_iff_mem.mpr (hbarS_sub z hanc)
      rw [hnotbar] at hm; exact Bool.false_ne_true hm
  | false =>
    rw [hvac] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    have ⟨hc7, hovOk⟩ := Bool.and_eq_true_iff.mp hc
    have ⟨hc6, hthetaOk⟩ := Bool.and_eq_true_iff.mp hc7
    have ⟨hc5, hfanFpOk⟩ := Bool.and_eq_true_iff.mp hc6
    have ⟨hc4, hinitNonneg⟩ := Bool.and_eq_true_iff.mp hc5
    have ⟨hc3, hhasBound⟩ := Bool.and_eq_true_iff.mp hc4
    have ⟨hc2, hglobValid⟩ := Bool.and_eq_true_iff.mp hc3
    have ⟨_, hrbValid⟩ := Bool.and_eq_true_iff.mp hc2
    have hfR_def := hS.hfR
    have hfL_def := hS.hfL
    have hcycR := hS.hcycR
    have hcycL := hS.hcycL
    obtain ⟨par0, hrim0, U0, q0, hU0_ref, hU0_x, hU0_p, hU0_wR, hq0_m, hδ0_nn, hδ0_le, hq0Norm, hdpdx_m, hfan_q0, hf0_spec, hglob_spec⟩ := hS.hexists
    have hfR_mem_F : C.faceFinset pts S.fR ∈ C.faceFinsets pts := cap_faceFinset_mem C pts S.fR
    have hfR_eq : C.faceFinset pts S.fR = {pts S.p, pts S.x, pts S.wR} :=
      face3_eq_of_isCyclicTriple pts hcycR
    have hfL_eq : C.faceFinset pts S.fL = {pts S.x, pts S.p, pts S.wL} :=
      face3_eq_of_isCyclicTriple pts hcycL
    have hL_pos : 0 < dist (pts S.p) (pts S.x) := by
      have hadj := hpar_x ▸ hrim.2.1 S.x hx_int
      rw [dist_comm]
      exact (hG.hdist_adj_mem S.x S.p hadj).1.pos_of_lo_pos (hG.hdist_adj_mem S.x S.p hadj).2
    have hhR_pos : 0 < triHeight3D (pts S.p) (pts S.x) (pts S.wR) :=
      triHeight3D_pos_of_isCyclicTriple hG hcycR
    have hhL_pos : 0 < triHeight3D (pts S.x) (pts S.p) (pts S.wL) :=
      triHeight3D_pos_of_isCyclicTriple hG hcycL
    obtain ⟨φ', hdev', hhinged_iff, hov_iff, hxR', hpR', hwR', hdetR'⟩ :=
      exists_normalized_development hdev hfR_mem_F hfR_eq hL_pos hhR_pos
    have hno' : ¬ Overlaps (C.faceFinsets pts) φ' := fun h => hno (hov_iff.mpr h)
    have hhinged' : ∀ k ∈ Tstar, Hinged φ' (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)) :=
      fun k hk => (hhinged_iff _ _).mp (hhinged k hk)
    have hanchor' : ∀ v : Fin C.n, memFace v C.faces[S.fR] → φ' (C.faceFinset pts S.fR) (pts v) = U0 S.fR v := by
      intro v hv
      have hmem : v = S.p ∨ v = S.x ∨ v = S.wR := by
        unfold isCyclicTriple at hcycR; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
        unfold memFace at hv
        rcases hcycR with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
        · rw [h1, h2, h3] at hv; exact hv
        · rw [h1, h2, h3] at hv; rcases hv with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
        · rw [h1, h2, h3] at hv; rcases hv with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
      rcases hmem with rfl | rfl | rfl
      · rw [hpR', hU0_p]
      · rw [hxR', hU0_x]
      · rw [hwR', hU0_wR]
    have hpos_fR' : 0 < det2 (φ' (C.faceFinset pts S.fR) (pts C.faces[S.fR].1))
        (φ' (C.faceFinset pts S.fR) (pts C.faces[S.fR].2.1))
        (φ' (C.faceFinset pts S.fR) (pts C.faces[S.fR].2.2)) := by
      unfold isCyclicTriple at hcycR; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcycR
      rcases hcycR with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
      · rw [h1, h2, h3]; exact hdetR'
      · rw [h1, h2, h3, det2_cyclic, det2_cyclic]; exact hdetR'
      · rw [h1, h2, h3, det2_cyclic]; exact hdetR'
    have hpos_all' := all_faces_pos_det2 C FD hFD pts hG.hface_inj hG.hdist_face
      (fun fi => (hG.hheight_face fi).1) φ' hdev' hno' Tstar hTconn hhinged' S.fR hpos_fR'
    let barS := cert.barS
    let barS_no_x := barS.filter fun v => v != S.x
    have hbar_no_x_nd : barS_no_x.Nodup := hbar_nd.filter _
    have hbar_no_x_int : ∀ v ∈ barS_no_x, C.nRim ≤ v.val := fun v hv => hbar_int v (List.mem_filter.mp hv).1
    have hdq_valid : ∀ w ∈ barS_no_x, ∀ u ∈ barS,
          0 ≤ (dqOct S w u : ℝ) / (2 : ℝ) ^ P ∧
          ‖q0 w - q0 u‖ ≤ (dqOct S w u : ℝ) / (2 : ℝ) ^ P := by
      intro w hw u hu
      unfold dqOct
      by_cases hwu : w = u
      · subst hwu; simp
      · have hne : (w == u) = false := beq_eq_false_iff_ne.mpr hwu
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hmw := hq0_m w (hbar_no_x_int w hw)
        have hmu := hq0_m u (hbar_int u hu)
        have hoct := checkDist2Le_dist2OctHi ⟨hmw.1.lo_le_hi, hmw.2.lo_le_hi⟩ ⟨hmu.1.lo_le_hi, hmu.2.lo_le_hi⟩
        exact ⟨div_nonneg (by exact_mod_cast hoct.1) (scale_pos P).le,
          norm_sub_le_of_checkDist2Le hmw hmu hoct.2⟩
    let rbOpt : Option ℤ := if cert.useRb then computeRbBoundFast C FD G S barS barS_no_x else none
    let M_init : Fin C.n → ℤ := fun z =>
      match rbOpt, (if cert.useGlob then S.M_glob_hi? else none) with
      | some m_rb, some m_g => min (m_rb + S.δ0_hi z) (m_g z)
      | some m_rb, none => m_rb + S.δ0_hi z
      | none, some m_g => m_g z
      | none, none => 0
    have hinit_bound : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
        ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_init z : ℝ) / (2 : ℝ) ^ P := by
      intro z hanc hne
      have hz_bar : z ∈ barS_no_x := List.mem_filter.mpr ⟨hbarS_sub z hanc, bne_iff_ne.mpr hne⟩
      have hz_int : C.nRim ≤ z.val := hbar_int z (hbarS_sub z hanc)
      dsimp only [M_init, rbOpt]
      by_cases huseR : cert.useRb = true
      · simp only [huseR, ↓reduceIte] at hrbValid ⊢
        cases hrb : computeRbBoundFast C FD G S barS barS_no_x with
        | none =>
          have hrbV : (computeRbBoundFast C FD G S barS barS_no_x).isSome = true := hrbValid
          rw [hrb] at hrbV; simp at hrbV
        | some m_rb =>
          have h1 := computeRbBoundFast_sound' C FD hFD pts G hG S hdev' hno' hpos_all' hrim hTconn hhinged' hcompl hdual
            hrim0 hU0_ref hx_int hpar_x hfR_def hanchor' hδ0_nn hδ0_le hf0_spec hbar_nd hx_bar hbar_int hbarS_sub
            (fun w hw u hu => (hdq_valid w hw u hu).2) hrb z hanc hne
          by_cases huseG : cert.useGlob = true
          · simp only [huseG, ↓reduceIte] at hglobValid ⊢
            cases hmg : S.M_glob_hi? with
            | none => rw [hmg] at hglobValid; simp at hglobValid
            | some m_g =>
              have h2 := hglob_spec m_g hmg φ' par Tstar hdev' hno' hpos_all' hrim hTconn hhinged' hcompl hanchor' z hz_int
              rcases le_total (m_rb + S.δ0_hi z) (m_g z) with hm | hm
              · dsimp only; rw [min_eq_left hm]; exact h1
              · dsimp only; rw [min_eq_right hm]; exact h2
          · simp only [huseG, Bool.false_eq_true, ↓reduceIte]; exact h1
      · simp only [huseR, Bool.false_eq_true, ↓reduceIte]
        have huseG : cert.useGlob = true := by
          have hne_bar : barS_no_x.isEmpty = false := by
            cases h : barS_no_x with
            | nil => rw [h] at hz_bar; cases hz_bar
            | cons _ _ => rfl
          have hb : (barS_no_x.isEmpty || cert.useRb || cert.useGlob) = true := hhasBound
          rw [hne_bar, Bool.eq_false_iff.mpr huseR] at hb; simpa using hb
        simp only [huseG, ↓reduceIte] at hglobValid ⊢
        cases hmg : S.M_glob_hi? with
        | none => rw [hmg] at hglobValid; simp at hglobValid
        | some m_g =>
          exact hglob_spec m_g hmg φ' par Tstar hdev' hno' hpos_all' hrim hTconn hhinged' hcompl hanchor' z hz_int
    let M_final : Fin C.n → ℤ := fun z =>
      match cert.fanFp? with
      | none => M_init z
      | some ffp => if ffp.T.contains z then lookupInt ffp.M_try z else max 1 (M_init z)
    have hfinal_nn : ∀ z ∈ barS_no_x, 0 ≤ M_final z := by
      intro z hz
      have h0 : 0 ≤ M_init z := by
        have := List.all_eq_true.mp hinitNonneg z hz; simpa using this
      dsimp only [M_final]
      cases hffp : cert.fanFp? with
      | none => exact h0
      | some ffp =>
        rw [hffp] at hfanFpOk
        unfold checkFanFpFast at hfanFpOk; dsimp only at hfanFpOk
        simp only [Bool.and_eq_true, List.all_eq_true] at hfanFpOk
        dsimp only
        split_ifs with hzT
        · have h := hfanFpOk.2 z (List.contains_iff_mem.mp hzT)
          simp only [decide_eq_true_eq] at h; omega
        · omega
    have hfinal_bound : ∀ z : Fin C.n, FinGraph.IsAncestor C.rimVerts par S.x z → z ≠ S.x →
        ‖uPreOf C FD pts φ' par z - q0 z‖ ≤ (M_final z : ℝ) / (2 : ℝ) ^ P := by
      cases hffp : cert.fanFp? with
      | none =>
        intro z hanc hne; dsimp only [M_final]; rw [hffp]; exact hinit_bound z hanc hne
      | some ffp =>
        rw [hffp] at hfanFpOk
        intro z hanc hne
        dsimp only [M_final]; rw [hffp]
        exact checkFanFpFast_sound' C FD hFD pts G hG S hdev' hno' hpos_all' hrim hhinged' hcompl
          hx_int hpar_x hfR_def hxR' hpR' hfan_q0 hbar_nd hbar_int hbarS_sub
          hdq_valid M_init hinit_bound ffp hfanFpOk z hanc hne
    obtain ⟨fiR, hfiR_def, hfiR_ent, _, _, hpos_x'⟩ :=
      entryFaceIdx_spec C FD hFD pts φ' hpos_all' par hrim hx_int
    have hent_eq : entryFaceOf C FD pts par S.x = C.faceFinset pts S.fR := by
      rw [hpar_x] at hfiR_def
      exact hfiR_ent.symm.trans (congrArg _ (Option.some.inj (hfiR_def.symm.trans hfR_def)))
    have hupre_x : uPreOf C FD pts φ' par S.x = mkE2 0 0 := by
      unfold uPreOf; rw [hent_eq, hxR']
    have hthm1 := (cap_cut_rotation_product_and_prefixes C FD hFD pts hG.hface_inj hG.hdist_pos hG.hheight_fan
      φ' hdev' hno' par Tstar hrim hhinged' hcompl C.n S.x hx_int (by omega) hpos_x').1
    let L_noRoot := cutVertsNoRootFuel C FD par (C.n + 1) S.x S.p
    have hL_spec := cutVertsNoRootFuel_spec C FD hFD par hrim (C.n + 1) S.x hx_int (by omega)
    rw [hpar_x] at hL_spec
    have hL_nd : L_noRoot.Nodup := hL_spec.1
    have hL_sub_bar : ∀ z ∈ L_noRoot, z ∈ barS_no_x := by
      intro z hz
      obtain ⟨hanc, hne⟩ := (hL_spec.2 z).mp hz
      exact List.mem_filter.mpr ⟨hbarS_sub z hanc, bne_iff_ne.mpr hne⟩
    have hins_sub_L : ∀ z ∈ cert.ins, z ∈ L_noRoot := fun z hz => (hL_spec.2 z).mpr (hins z hz)
    have hins_sub_bar : ∀ z ∈ cert.ins, z ∈ barS_no_x := fun z hz => hL_sub_bar z (hins_sub_L z hz)
    have hlast_eq : (rotateAfter (FD.cwFan S.x) S.p).getLast? = some S.wL := by
      have hx_spec := hFDspec.1 S.x hx_int
      have hp_mem : S.p ∈ FD.cwFan S.x := (hx_spec.2.2.1 S.p).mpr (hpar_x ▸ hrim.2.1 S.x hx_int)
      obtain ⟨pre_r, post_r, hfan_eq, hrot_eq⟩ := rotateAfter_spec hp_mem
      have hlen : (rotateAfter (FD.cwFan S.x) S.p).length + 1 = (FD.cwFan S.x).length := by
        rw [hrot_eq, hfan_eq, List.length_append, List.length_append, List.length_cons]; omega
      have hne_rot : rotateAfter (FD.cwFan S.x) S.p ≠ [] := by
        intro heq; rw [heq, List.length_nil] at hlen; have := hx_spec.1; omega
      have hgl_some : ∃ last, (rotateAfter (FD.cwFan S.x) S.p).getLast? = some last :=
        ⟨(rotateAfter (FD.cwFan S.x) S.p).getLast hne_rot, List.getLast?_eq_some_getLast hne_rot⟩
      obtain ⟨last, hlast⟩ := hgl_some
      have hpair : (last, S.p) ∈ cyclicPairs (FD.cwFan S.x) := by
        apply (cyclicPairs_rotateAfter_perm hp_mem).subset
        cases hrot : rotateAfter (FD.cwFan S.x) S.p with
        | nil => exact absurd hrot hne_rot
        | cons a tl =>
          rw [hrot] at hlast
          have hmem_gl : ∀ (l : List (Fin C.n)) (prev : Fin C.n) (b : Fin C.n),
              (prev :: l).getLast? = some b → (b, S.p) ∈ cyclicPairsGo S.p prev l := by
            intro l; induction l with
            | nil => intro prev b hb; simp at hb; subst hb; simp [cyclicPairsGo]
            | cons c t ihl =>
              intro prev b hb
              have : (c :: t).getLast? = some b := by simpa using hb
              exact List.mem_cons_of_mem _ (ihl c b this)
          exact List.mem_cons_of_mem _ (hmem_gl tl a last hlast)
      obtain ⟨fi, _, hfi_cyc⟩ := hx_spec.2.2.2.1 (last, S.p) hpair
      have hfi_eq : fi = S.fL := by
        have hadj := hpar_x ▸ hrim.2.1 S.x hx_int
        have hmem_fi : edgeInFace (S.x, S.p) C.faces[fi] :=
          ⟨memFace_of_isCyclicTriple hfi_cyc (Or.inr (Or.inl rfl)), memFace_of_isCyclicTriple hfi_cyc (Or.inr (Or.inr rfl))⟩
        have hfi_ne_fR : fi ≠ S.fR := by
          intro heq; subst heq
          have hd := hG.hdist_face S.fR; have hh := hG.hheight_face S.fR
          have hne_v := ne_of_triHeight3D_pos hd.1 hh.1
          have h12 : C.faces[S.fR].1 ≠ C.faces[S.fR].2.1 := fun h => hne_v.1 (congrArg pts h)
          have h23 : C.faces[S.fR].2.1 ≠ C.faces[S.fR].2.2 := fun h => hne_v.2.2 (congrArg pts h.symm)
          have h31 : C.faces[S.fR].2.2 ≠ C.faces[S.fR].1 := fun h => hne_v.2.1 (congrArg pts h)
          exact isCyclicTriple_opposite_false_ext h12 h23 h31 hcycR hfi_cyc
        have hk_ex : ∃ k : C.EdgeIdx, C.intEdges[k] = (S.x, S.p) ∨ C.intEdges[k] = (S.p, S.x) := by
          rcases hadj with h | h <;> obtain ⟨k, hk⟩ := List.getElem_of_mem h
          · exact ⟨⟨k, hk.1⟩, Or.inl hk.2⟩
          · exact ⟨⟨k, hk.1⟩, Or.inr hk.2⟩
        obtain ⟨k, hk⟩ := hk_ex
        obtain ⟨f1, f2, h1, h2, hpair_k⟩ := hFDspec.2 k
        have hfRL_pair : (S.fR = C.face1 k ∧ S.fL = C.face2 k) ∨ (S.fR = C.face2 k ∧ S.fL = C.face1 k) := by
          rcases hk with hk | hk
          · rw [hk] at h1 h2
            have e1 := Option.some.inj (hfL_def.symm.trans h1)
            have e2 := Option.some.inj (hfR_def.symm.trans h2)
            rcases hpair_k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨e2, e1⟩
            · exact Or.inl ⟨e2, e1⟩
          · rw [hk] at h1 h2
            have e1 := Option.some.inj (hfR_def.symm.trans h1)
            have e2 := Option.some.inj (hfL_def.symm.trans h2)
            rcases hpair_k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨e1, e2⟩
            · exact Or.inr ⟨e1, e2⟩
        have hfi_in : edgeInFace C.intEdges[k] C.faces[fi] := by
          rcases hk with hk | hk
          · rw [hk]; exact hmem_fi
          · rw [hk]; exact ⟨hmem_fi.2, hmem_fi.1⟩
        have hfi_either := (C.edgeInFace_iff_eq_face1_or_face2 k fi).mp hfi_in
        rcases hfRL_pair with ⟨hR1, hL2⟩ | ⟨hR2, hL1⟩ <;> rcases hfi_either with h | h
        · exact absurd (h.trans hR1.symm) hfi_ne_fR
        · exact h.trans hL2.symm
        · exact h.trans hL1.symm
        · exact absurd (h.trans hR2.symm) hfi_ne_fR
      subst hfi_eq
      have hlast_eq_wL : last = S.wL := by
        have hd := hG.hdist_face S.fL; have hh := hG.hheight_face S.fL
        have hne_v := ne_of_triHeight3D_pos hd.1 hh.1
        have h12 : C.faces[S.fL].1 ≠ C.faces[S.fL].2.1 := fun h => hne_v.1 (congrArg pts h)
        have h23 : C.faces[S.fL].2.1 ≠ C.faces[S.fL].2.2 := fun h => hne_v.2.2 (congrArg pts h.symm)
        have h31 : C.faces[S.fL].2.2 ≠ C.faces[S.fL].1 := fun h => hne_v.2.1 (congrArg pts h)
        exact isCyclicTriple_third_unique_ext h12 h23 h31 hcycL hfi_cyc
      rwa [hlast_eq_wL] at hlast
    have hfaceL_eq : CutTree.face3 pts S.wL S.x S.p = C.faceFinset pts S.fL := by
      rw [hfL_eq]; unfold CutTree.face3; ext y; simp; tauto
    let Φ_no := prodRot (toRotList C FD pts φ' par L_noRoot)
    let Φ_full := Φ_no.comp (Rigid2D.rotAbout (mkE2 0 0) (vertexDefect FD.cwFan pts S.x))
    rw [hpar_x, hlast_eq, Option.getD_some, hfaceL_eq, hent_eq, hupre_x, hpR'] at hthm1
    have hxL' : φ' (C.faceFinset pts S.fL) (pts S.x) = Φ_full.apply (mkE2 0 0) := hthm1.2.1
    have hpL' : φ' (C.faceFinset pts S.fL) (pts S.p) = Φ_full.apply (mkE2 (dist (pts S.p) (pts S.x)) 0) := hthm1.2.2.1
    have hwL' : φ' (C.faceFinset pts S.fL) (pts S.wL) =
        Φ_full.apply (placeThird2D (pts S.x) (pts S.p) (pts S.wL) (mkE2 0 0) (mkE2 (dist (pts S.p) (pts S.x)) 0)) := hthm1.2.2.2
    let pWR := placeThird2D (pts S.p) (pts S.x) (pts S.wR) (mkE2 (dist (pts S.p) (pts S.x)) 0) (mkE2 0 0)
    let pWL := placeThird2D (pts S.x) (pts S.p) (pts S.wL) (mkE2 0 0) (mkE2 (dist (pts S.p) (pts S.x)) 0)
    have hθ_eq : Φ_full.θ = vertexDefect FD.cwFan pts S.x + (L_noRoot.map fun z => vertexDefect FD.cwFan pts z).sum := by
      change Φ_no.θ + vertexDefect FD.cwFan pts S.x = _
      dsimp only [Φ_no]
      rw [prodRot_theta]
      simp [toRotList, List.map_map, Function.comp_def, add_comm]
    have hΦt_eq : Φ_full.t = Φ_no.apply (mkE2 0 0) := by
      have h1 : Φ_full.apply (mkE2 0 0) = Φ_full.t := by
        unfold Rigid2D.apply; simp [show mkE2 0 0 = 0 by apply e2_ext <;> simp]
      rw [← h1]; dsimp only [Φ_full]
      rw [Rigid2D.apply_comp, Rigid2D.apply_rotAbout_center]
    let Θ_no_x := sumIval (barS_no_x.map fun z => G.K_I z)
    let th_lo_I := (G.K_I S.x).add (sumIval (cert.ins.map fun z => G.K_I z))
    let th_hi_I := (G.K_I S.x).add Θ_no_x
    let th_I : Ival P := ⟨th_lo_I.lo, th_hi_I.hi⟩
    have hΘ_no_x_m : Mem P (barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum Θ_no_x := by
      refine mem_sumIval (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      simpa using hG.hK_mem barS_no_x[i] (hbar_no_x_int _ (List.getElem_mem hi))
    have hth_m : Mem P Φ_full.θ th_I := by
      have hlo_m : Mem P (vertexDefect FD.cwFan pts S.x + (cert.ins.map fun z => vertexDefect FD.cwFan pts z).sum) th_lo_I :=
        (hG.hK_mem S.x hx_int).add (mem_sumIval (by simp) fun i hi => by
          simp only [List.length_map] at hi
          simpa using hG.hK_mem cert.ins[i] (hbar_no_x_int _ (hins_sub_bar _ (List.getElem_mem hi))))
      have hhi_m : Mem P (vertexDefect FD.cwFan pts S.x + (barS_no_x.map fun z => vertexDefect FD.cwFan pts z).sum) th_hi_I :=
        (hG.hK_mem S.x hx_int).add hΘ_no_x_m
      have hle1 := list_sum_le_of_sub cert.ins L_noRoot hins_nd hL_nd hins_sub_L
        (f := fun z => vertexDefect FD.cwFan pts z) fun z hz => hG.hK_nn z (hbar_no_x_int z (hL_sub_bar z hz))
      have hle2 := list_sum_le_of_sub L_noRoot barS_no_x hL_nd hbar_no_x_nd hL_sub_bar
        (f := fun z => vertexDefect FD.cwFan pts z) fun z hz => hG.hK_nn z (hbar_no_x_int z hz)
      rw [hθ_eq]
      exact ⟨le_trans hlo_m.1 (by linarith), le_trans (by linarith) hhi_m.2⟩
    let e_tot_hi := computeEtotFast C G S barS_no_x M_final
    let Lq : List (E2 × ℝ) := L_noRoot.map fun z => (q0 z, vertexDefect FD.cwFan pts z)
    have hlin_err : ‖Φ_full.t - sumRotDisp Lq‖ ≤ (e_tot_hi : ℝ) / (2 : ℝ) ^ P := by
      rw [hΦt_eq]
      exact computeEtotFast_sound' C FD pts G hG S hq0Norm hbar_no_x_nd hL_nd hbar_no_x_int hL_sub_bar
        M_final hfinal_nn (fun z hz => by
          obtain ⟨hanc, hne⟩ := (hL_spec.2 z).mp hz
          exact hfinal_bound z hanc hne) hthetaOk
    have hcoord0 : |Φ_full.t 0 - (sumRotDisp Lq) 0| ≤ (e_tot_hi : ℝ) / (2 : ℝ) ^ P := by
      have hle : |(Φ_full.t - sumRotDisp Lq) 0| ≤ ‖Φ_full.t - sumRotDisp Lq‖ := by
        have hsq : ((Φ_full.t - sumRotDisp Lq) 0) ^ 2 ≤ ‖Φ_full.t - sumRotDisp Lq‖ ^ 2 := by
          rw [e2_norm_sq]; nlinarith [sq_nonneg ((Φ_full.t - sumRotDisp Lq) 1)]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
      exact le_trans (by simpa using hle) hlin_err
    have hcoord1 : |-(Φ_full.t 1) - (-(sumRotDisp Lq) 1)| ≤ (e_tot_hi : ℝ) / (2 : ℝ) ^ P := by
      have hle : |(Φ_full.t - sumRotDisp Lq) 1| ≤ ‖Φ_full.t - sumRotDisp Lq‖ := by
        have hsq : ((Φ_full.t - sumRotDisp Lq) 1) ^ 2 ≤ ‖Φ_full.t - sumRotDisp Lq‖ ^ 2 := by
          rw [e2_norm_sq]; nlinarith [sq_nonneg ((Φ_full.t - sumRotDisp Lq) 0)]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
      have hrew : |-(Φ_full.t 1) - (-(sumRotDisp Lq) 1)| = |(Φ_full.t - sumRotDisp Lq) 1| := by
        rw [PiLp.sub_apply, ← abs_neg]; congr 1; ring
      rw [hrew]; exact le_trans hle hlin_err
    have hdx_ex_eq : (sumRotDisp Lq) 0 =
        (L_noRoot.map fun z => (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 0) +
          Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 1)).sum := by
      rw [(sumRotDisp_coords Lq).1]; simp [Lq, List.map_map, Function.comp_def]
    have hdp_ex_eq : -(sumRotDisp Lq) 1 =
        (L_noRoot.map fun z => Real.sin (vertexDefect FD.cwFan pts z) * (q0 z 0) -
          (1 - Real.cos (vertexDefect FD.cwFan pts z)) * (q0 z 1)).sum := by
      rw [(sumRotDisp_coords Lq).2]; simp [Lq, List.map_map, Function.comp_def]
    let dx_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dxEx_I z else hullZero (S.dxEx_I z))
    let dp_sum_I := sumIval (barS_no_x.map fun z =>
      if cert.ins.contains z then S.dpEx_I z else hullZero (S.dpEx_I z))
    have hdx_sum_m : Mem P ((sumRotDisp Lq) 0) dx_sum_I := by
      rw [hdx_ex_eq]
      exact mem_subset_sumIval L_noRoot cert.ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
        (hdpdx_m z (hbar_no_x_int z hz)).2
    have hdp_sum_m : Mem P (-(sumRotDisp Lq) 1) dp_sum_I := by
      rw [hdp_ex_eq]
      exact mem_subset_sumIval L_noRoot cert.ins barS_no_x hL_nd hbar_no_x_nd hins_sub_L hL_sub_bar _ _ fun z hz =>
        (hdpdx_m z (hbar_no_x_int z hz)).1
    have hdx_m : Mem P (Φ_full.t 0) (dx_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩) := by
      have hδ : Mem P (Φ_full.t 0 - (sumRotDisp Lq) 0) ⟨-e_tot_hi, e_tot_hi⟩ := by
        rw [abs_le] at hcoord0
        refine ⟨?_, hcoord0.2⟩
        push_cast; rw [neg_div]; exact hcoord0.1
      simpa using hdx_sum_m.add hδ
    have hdp_m : Mem P (-(Φ_full.t 1)) (dp_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩) := by
      have hδ : Mem P (-(Φ_full.t 1) - (-(sumRotDisp Lq) 1)) ⟨-e_tot_hi, e_tot_hi⟩ := by
        rw [abs_le] at hcoord1
        refine ⟨?_, hcoord1.2⟩
        push_cast; rw [neg_div]; exact hcoord1.1
      simpa using hdp_sum_m.add hδ
    have hty_m : Mem P (Φ_full.t 1) (dp_sum_I.add ⟨-e_tot_hi, e_tot_hi⟩).neg := by
      simpa using hdp_m.neg
    -- Unpack `hovOk`
    by_cases hsame : (cert.fT == cert.fLp) = true
    · rw [hsame] at hovOk; simp at hovOk
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hovOk
      have hfT_ne_fLp : cert.fT ≠ cert.fLp := fun h => hsame (beq_iff_eq.mpr h)
      let stR0I : ExtHingeStateI P C :=
        ⟨S.fR, S.p, S.x, S.wR, (S.L_I, Ival.zero P), (Ival.zero P, Ival.zero P), (S.aR_I, S.hR_I.neg)⟩
      let stL0I : ExtHingeStateI P C :=
        ⟨S.fL, S.x, S.p, S.wL, (Ival.zero P, Ival.zero P), (S.L_I, Ival.zero P), (S.aL_I, S.hL_I)⟩
      cases hrunR : runExtHingeI C G cert.activeEdges stR0I cert.rSteps with
      | none => rw [hrunR] at hovOk; simp at hovOk
      | some stTI =>
        rw [hrunR] at hovOk
        cases hrunL : runExtHingeI C G cert.activeEdges stL0I cert.lSteps with
        | none => rw [hrunL] at hovOk; simp at hovOk
        | some stLI =>
          rw [hrunL] at hovOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hovOk
          obtain ⟨⟨hfiT_eq, hfiL_eq⟩, hgen_chk⟩ := hovOk
          -- Propagate R-chain from `fR` under `Rigid2D.id`
          let stR0 : HingeState := ⟨pts S.p, pts S.x, pts S.wR, mkE2 (dist (pts S.p) (pts S.x)) 0, mkE2 0 0, pWR⟩
          have hdet_stR0 : 0 < det2 stR0.pa stR0.pb stR0.pc := by
            have h1 := hdetR'
            rw [hpR', hxR', hwR'] at h1
            exact h1
          have hmem_pWR : Mem2 P pWR (S.aR_I, S.hR_I.neg) := ⟨hS.haR_m, by simpa using hS.hhR_m.neg⟩
          obtain ⟨stT, hcycT, hTa, hTb, hTc, hTpa, hTpb, hTpc, _, hφTa, hφTb, hφTc⟩ :=
            runExtHingeI_sound C FD pts G hG hdev' hno' hhinged' cert.activeEdges hactive_uncut Rigid2D.id
              cert.rSteps stR0I stR0 stTI hcycR rfl rfl rfl
              ⟨by simpa [stR0, stR0I] using hS.hL_m, by simpa [stR0, stR0I] using mem_zero P⟩
              ⟨by simpa [stR0, stR0I] using mem_zero P, by simpa [stR0, stR0I] using mem_zero P⟩
              hmem_pWR hdet_stR0
              (by simpa [stR0, Rigid2D.apply_id] using hpR')
              (by simpa [stR0, Rigid2D.apply_id] using hxR')
              (by simpa [stR0, Rigid2D.apply_id] using hwR')
              hrunR
          -- Propagate L-chain from `fL` under `Φ_full`
          let stL0 : HingeState := ⟨pts S.x, pts S.p, pts S.wL, mkE2 0 0, mkE2 (dist (pts S.p) (pts S.x)) 0, pWL⟩
          have hdet_stL0 : 0 < det2 stL0.pa stL0.pb stL0.pc := by
            have hd_eq : dist (pts S.x) (pts S.p) = dist (pts S.p) (pts S.x) := dist_comm _ _
            have hpWL1 : pWL 1 = triHeight3D (pts S.x) (pts S.p) (pts S.wL) := by
              unfold pWL placeThird2D
              simp only [mkE2_apply_zero, mkE2_apply_one, sub_zero, zero_div, mul_zero, add_zero, zero_add]
              rw [hd_eq, div_self hL_pos.ne', mul_one]
              unfold triHeight3D; rw [hd_eq]
            have hdet_eq : det2 stL0.pa stL0.pb stL0.pc = dist (pts S.p) (pts S.x) * pWL 1 := by
              unfold det2; dsimp only [stL0]; simp only [mkE2_apply_zero, mkE2_apply_one]; ring
            rw [hdet_eq, hpWL1]
            exact mul_pos hL_pos hhL_pos
          obtain ⟨stL, hcycL', hLa, hLb, hLc, hLpa, hLpb, hLpc, _, hφLa, hφLb, hφLc⟩ :=
            runExtHingeI_sound C FD pts G hG hdev' hno' hhinged' cert.activeEdges hactive_uncut Φ_full
              cert.lSteps stL0I stL0 stLI hcycL rfl rfl rfl
              ⟨by simpa [stL0, stL0I] using mem_zero P, by simpa [stL0, stL0I] using mem_zero P⟩
              ⟨by simpa [stL0, stL0I] using hS.hL_m, by simpa [stL0, stL0I] using mem_zero P⟩
              ⟨hS.haL_m, hS.hhL_m⟩ hdet_stL0
              hxL' hpL' hwL' hrunL
          -- Apply `overlaps_of_ival_general_tri_witness`
          have hfT_eq : C.faceFinset pts cert.fT = {pts stTI.a, pts stTI.b, pts stTI.c} := by
            rw [← hfiT_eq]; exact face3_eq_of_isCyclicTriple pts hcycT
          have hfLp_eq : C.faceFinset pts cert.fLp = {pts stLI.a, pts stLI.b, pts stLI.c} := by
            rw [← hfiL_eq]; exact face3_eq_of_isCyclicTriple pts hcycL'
          have hne_fin : C.faceFinset pts cert.fT ≠ C.faceFinset pts cert.fLp :=
            fun h => hfT_ne_fLp (hG.hface_inj h)
          exact hno' (overlaps_of_ival_general_tri_witness (min G.m 10)
            (cap_faceFinset_mem C pts cert.fT) (cap_faceFinset_mem C pts cert.fLp) hne_fin
            hfT_eq hfLp_eq Φ_full
            (by rw [← hfiT_eq]; simpa [Rigid2D.apply_id] using hφTa)
            (by rw [← hfiT_eq]; simpa [Rigid2D.apply_id] using hφTb)
            (by rw [← hfiT_eq]; simpa [Rigid2D.apply_id] using hφTc)
            (by rw [← hfiL_eq]; exact hφLa)
            (by rw [← hfiL_eq]; exact hφLb)
            (by rw [← hfiL_eq]; exact hφLc)
            hG.hpi
            hTpa.1 hTpa.2 hTpb.1 hTpb.2 hTpc.1 hTpc.2
            hLpa.1 hLpa.2 hLpb.1 hLpb.2 hLpc.1 hLpc.2
            hth_m hdx_m hty_m
            (mem_pt P cert.α) (mem_pt P cert.β)
            hgen_chk)

/-! ## 5. Literal Encoding & Chunked Pure-Kernel Checker for `ExtEdgeClauseCertFast` -/

/-- Exact positive `P(u, v)` / `P(v, u)` literals for an active uncut edge `(u, v)`. -/
@[expose] def activeEdgeLits {C : CapComplex} (FD : CapFanData C) (maxDeg : ℕ)
    (e : ExtActiveEdge C) : Option (List ℕ) :=
  if decide (C.nRim ≤ e.u.val ∨ C.nRim ≤ e.v.val) then
    let lU : Option (List ℕ) :=
      if C.nRim ≤ e.u.val then
        match e.ku? with
        | some ku =>
          if decide (ku < maxDeg) && ((FD.cwFan e.u)[ku]? == some e.v) then
            some [litPos (varP C maxDeg e.u ku)]
          else none
        | none => none
      else some []
    let lV : Option (List ℕ) :=
      if C.nRim ≤ e.v.val then
        match e.kv? with
        | some kv =>
          if decide (kv < maxDeg) && ((FD.cwFan e.v)[kv]? == some e.u) then
            some [litPos (varP C maxDeg e.v kv)]
          else none
        | none => none
      else some []
    match lU, lV with
    | some a, some b => some (a ++ b)
    | _, _ => none
  else none

/-- Concatenate active-edge literal lists across all `activeEdges`. -/
@[expose] def activeEdgesLits {C : CapComplex} (FD : CapFanData C) (maxDeg : ℕ) :
    List (ExtActiveEdge C) → Option (List ℕ)
  | [] => some []
  | e :: rest =>
    match activeEdgeLits FD maxDeg e, activeEdgesLits FD maxDeg rest with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- Exact literal list of an `ExtEdgeClauseCertFast`. -/
@[expose] def extEdgeClauseLitsFast {P : ℕ} (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (kp : ℕ) (cert : ExtEdgeClauseCertFast P C) : Option (List ℕ) :=
  if decide (C.nRim ≤ cert.x.val ∧ kp < maxDeg) &&
     ((FD.cwFan cert.x)[kp]? == some cert.p) &&
     cert.ins.all (fun z => decide (C.nRim ≤ z.val)) &&
     cert.outs.all (fun u => decide (C.nRim ≤ u.val)) then
    match activeEdgesLits FD maxDeg cert.activeEdges with
    | some peLits =>
      some (litNeg (varP C maxDeg cert.x kp) ::
        (cert.ins.map fun z => litNeg (varD C maxDeg cert.x z)) ++
        (cert.outs.map fun u => litPos (varD C maxDeg cert.x u)) ++
        peLits)
    | none => none
  else none

private lemma activeEdgeLits_uncut {C : CapComplex} {FD : CapFanData C}
    (hFD : checkCapFanData C FD = true) {maxDeg : ℕ} {par : Fin C.n → Fin C.n}
    {Tstar : Finset C.EdgeIdx} (hrim : C.IsRimForest par)
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (e : ExtActiveEdge C) (lits : List ℕ)
    (hlits : activeEdgeLits FD maxDeg e = some lits)
    (hfalse : ∀ l ∈ lits, ¬ LitTrue (valOfForest C FD maxDeg par) l) :
    ∃ k : C.EdgeIdx, (C.intEdges[k] = (e.u, e.v) ∨ C.intEdges[k] = (e.v, e.u)) ∧ k ∈ Tstar := by
  have hFDspec := checkCapFanData_spec hFD
  unfold activeEdgeLits at hlits
  dsimp only at hlits
  by_cases hUV : C.nRim ≤ e.u.val ∨ C.nRim ≤ e.v.val
  · simp only [decide_eq_true hUV, ↓reduceIte] at hlits
    -- Split on lU and lV
    cases hlU : (if C.nRim ≤ e.u.val then
        match e.ku? with
        | some ku =>
          if decide (ku < maxDeg) && ((FD.cwFan e.u)[ku]? == some e.v) then
            some [litPos (varP C maxDeg e.u ku)]
          else none
        | none => none
      else some []) with
    | none => rw [hlU] at hlits; simp at hlits
    | some a =>
      rw [hlU] at hlits
      cases hlV : (if C.nRim ≤ e.v.val then
          match e.kv? with
          | some kv =>
            if decide (kv < maxDeg) && ((FD.cwFan e.v)[kv]? == some e.u) then
              some [litPos (varP C maxDeg e.v kv)]
            else none
          | none => none
        else some []) with
      | none => rw [hlV] at hlits; simp at hlits
      | some b =>
        rw [hlV] at hlits
        have hlits_eq : a ++ b = lits := Option.some.inj hlits
        have hfalseA : ∀ l ∈ a, ¬ LitTrue (valOfForest C FD maxDeg par) l :=
          fun l hl => hfalse l (hlits_eq ▸ List.mem_append_left b hl)
        have hfalseB : ∀ l ∈ b, ¬ LitTrue (valOfForest C FD maxDeg par) l :=
          fun l hl => hfalse l (hlits_eq ▸ List.mem_append_right a hl)
        have hu_info : (C.nRim ≤ e.u.val → primalAdj C.intEdges e.u e.v ∧ par e.u ≠ e.v) := by
          intro hu_int
          simp only [hu_int, ↓reduceIte] at hlU
          cases hku : e.ku? with
          | none => rw [hku] at hlU; simp at hlU
          | some ku =>
            rw [hku] at hlU; dsimp only at hlU
            split_ifs at hlU with hcU
            · have ha_eq := Option.some.inj hlU
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcU
              have hv_mem : e.v ∈ FD.cwFan e.u := List.mem_of_getElem? hcU.2
              have hadj := ((hFDspec.1 e.u hu_int).2.2.1 e.v).mp hv_mem
              have hne : par e.u ≠ e.v := by
                have hf := hfalseA _ (ha_eq ▸ List.mem_cons_self ..)
                rw [litTrue_litPos, valOfForest_varP hu_int hcU.1 hcU.2] at hf
                simpa using hf
              exact ⟨hadj, hne⟩
        have hv_info : (C.nRim ≤ e.v.val → primalAdj C.intEdges e.v e.u ∧ par e.v ≠ e.u) := by
          intro hv_int
          simp only [hv_int, ↓reduceIte] at hlV
          cases hkv : e.kv? with
          | none => rw [hkv] at hlV; simp at hlV
          | some kv =>
            rw [hkv] at hlV; dsimp only at hlV
            split_ifs at hlV with hcV
            · have hb_eq := Option.some.inj hlV
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcV
              have hu_mem : e.u ∈ FD.cwFan e.v := List.mem_of_getElem? hcV.2
              have hadj := ((hFDspec.1 e.v hv_int).2.2.1 e.u).mp hu_mem
              have hne : par e.v ≠ e.u := by
                have hf := hfalseB _ (hb_eq ▸ List.mem_cons_self ..)
                rw [litTrue_litPos, valOfForest_varP hv_int hcV.1 hcV.2] at hf
                simpa using hf
              exact ⟨hadj, hne⟩
        have hadj_uv : primalAdj C.intEdges e.u e.v := by
          rcases hUV with hu | hv
          · exact (hu_info hu).1
          · rcases (hv_info hv).1 with h | h; exact Or.inr h; exact Or.inl h
        have hk_ex : ∃ k : C.EdgeIdx, C.intEdges[k] = (e.u, e.v) ∨ C.intEdges[k] = (e.v, e.u) := by
          rcases hadj_uv with h | h <;> obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
          · exact ⟨⟨k, hk⟩, Or.inl hget⟩
          · exact ⟨⟨k, hk⟩, Or.inr hget⟩
        obtain ⟨k, hk_eq⟩ := hk_ex
        have huv_ne : e.u ≠ e.v := by
          have hlt := C.intEdges_lt C.intEdges[k] (List.getElem_mem k.isLt)
          rcases hk_eq with h | h <;> rw [h] at hlt
          · exact Fin.ne_of_lt hlt
          · exact (Fin.ne_of_lt hlt).symm
        have hpar_u : par e.u ≠ e.v := by
          by_cases hu : C.nRim ≤ e.u.val
          · exact (hu_info hu).2
          · rw [hrim.1 e.u (by omega)]; exact huv_ne
        have hpar_v : par e.v ≠ e.u := by
          by_cases hv : C.nRim ≤ e.v.val
          · exact (hv_info hv).2
          · rw [hrim.1 e.v (by omega)]; exact huv_ne.symm
        have hk_T : k ∈ Tstar := by
          by_contra hnot
          have hcut := (hcompl k).mp hnot
          rcases hk_eq with h | h <;> rw [h] at hcut
          · rcases hcut with h1 | h2; exact hpar_u h1; exact hpar_v h2
          · rcases hcut with h1 | h2; exact hpar_v h1; exact hpar_u h2
        exact ⟨k, hk_eq, hk_T⟩
  · simp only [decide_eq_false hUV, Bool.false_eq_true, ↓reduceIte] at hlits; cases hlits

private lemma activeEdgesLits_uncut {C : CapComplex} {FD : CapFanData C}
    (hFD : checkCapFanData C FD = true) {maxDeg : ℕ} {par : Fin C.n → Fin C.n}
    {Tstar : Finset C.EdgeIdx} (hrim : C.IsRimForest par)
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) :
    ∀ (es : List (ExtActiveEdge C)) (lits : List ℕ),
      activeEdgesLits FD maxDeg es = some lits →
      (∀ l ∈ lits, ¬ LitTrue (valOfForest C FD maxDeg par) l) →
      ∀ e ∈ es, ∃ k : C.EdgeIdx, (C.intEdges[k] = (e.u, e.v) ∨ C.intEdges[k] = (e.v, e.u)) ∧ k ∈ Tstar
  | [], _, _, _, _, he => by cases he
  | e :: rest, lits, hlits, hfalse, e', he' => by
    unfold activeEdgesLits at hlits
    cases h1 : activeEdgeLits FD maxDeg e with
    | none => rw [h1] at hlits; simp at hlits
    | some a =>
      rw [h1] at hlits
      cases h2 : activeEdgesLits FD maxDeg rest with
      | none => rw [h2] at hlits; simp at hlits
      | some b =>
        rw [h2] at hlits
        have hlits_eq : a ++ b = lits := Option.some.inj hlits
        rcases List.mem_cons.mp he' with rfl | hrest
        · exact activeEdgeLits_uncut hFD hrim hcompl e' a h1
            (fun l hl => hfalse l (hlits_eq ▸ List.mem_append_left b hl))
        · exact activeEdgesLits_uncut hFD hrim hcompl rest b h2
            (fun l hl => hfalse l (hlits_eq ▸ List.mem_append_right a hl)) e' hrest

theorem extEdgeClauseLitsFast_sound {P : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (S : EdgeRefSummary P C) (hS : EdgeRefSound C FD pts G S)
    (maxDeg kp : ℕ) (cert : ExtEdgeClauseCertFast P C) (lits : List ℕ)
    (hlits : extEdgeClauseLitsFast C FD maxDeg kp cert = some lits)
    (hcert : checkExtEdgeClauseCertFast C FD G S cert = true)
    {φ : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2))) :
    ClauseTrue (valOfForest C FD maxDeg par) lits := by
  unfold extEdgeClauseLitsFast at hlits
  split_ifs at hlits with hcond
  · cases hpe : activeEdgesLits FD maxDeg cert.activeEdges with
    | none => rw [hpe] at hlits; simp at hlits
    | some peLits =>
      rw [hpe] at hlits
      have hEq := Option.some.inj hlits; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcond
      obtain ⟨⟨⟨⟨hx_int, hkp⟩, hfan⟩, hins_int⟩, houts_int⟩ := hcond
      by_contra hfalse
      have hnot_lit : ∀ l ∈ litNeg (varP C maxDeg cert.x kp) ::
          (cert.ins.map fun z => litNeg (varD C maxDeg cert.x z)) ++
          (cert.outs.map fun u => litPos (varD C maxDeg cert.x u)) ++ peLits,
          ¬ LitTrue (valOfForest C FD maxDeg par) l := fun l hl ht => hfalse ⟨l, hl, ht⟩
      have hpar_x : par cert.x = cert.p := by
        have h := hnot_lit _ (List.mem_cons_self ..)
        rw [litTrue_litNeg, valOfForest_varP hx_int hkp hfan] at h
        simpa using h
      have hins : ∀ z ∈ cert.ins, FinGraph.IsAncestor C.rimVerts par cert.x z ∧ z ≠ cert.x := by
        intro z hz
        have h := hnot_lit _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩))))
        rw [litTrue_litNeg, valOfForest_varD hx_int (hins_int z hz)] at h
        simpa using h
      have houts : ∀ u ∈ cert.outs, ¬ (FinGraph.IsAncestor C.rimVerts par cert.x u ∧ u ≠ cert.x) := by
        intro u hu
        have h := hnot_lit _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩))))
        rw [litTrue_litPos, valOfForest_varD hx_int (houts_int u hu)] at h
        simpa using h
      have hactive_uncut := activeEdgesLits_uncut hFD hrim hcompl cert.activeEdges peLits hpe
        (fun l hl => hnot_lit l (List.mem_cons_of_mem _ (List.mem_append_right _ hl)))
      exact extEdgeClauseCertFast_sound C FD hFD pts G hG S hS cert hcert hdev hno hrim hTconn
        hhinged hcompl hdual hpar_x hins houts hactive_uncut

/-- Fast chunked pure-kernel `ext_edge` clause checker. -/
@[expose] noncomputable def checkExtEdgeClauseChunkFast {P nEdges : ℕ}
    (C : CapComplex) (FD : CapFanData C) (maxDeg : ℕ)
    (G : CapGeomData P C) (refs : Fin nEdges → EdgeRefSummary P C) (clauseDB : ℕ → ℕ) :
    ℕ → List (Fin nEdges × ℕ × ExtEdgeClauseCertFast P C) → Bool
  | _, [] => true
  | i, (eIdx, kp, cert) :: rest =>
    let ok :=
      match extEdgeClauseLitsFast C FD maxDeg kp cert with
      | none => false
      | some lits =>
        decide (lits.length ≤ 256) &&
        lits.all (fun l => decide (0 < l ∧ l < 65536)) &&
        Nat.beq (packClause lits) (clauseDB i) &&
        checkExtEdgeClauseCertFast C FD G (refs eIdx) cert
    ok && checkExtEdgeClauseChunkFast C FD maxDeg G refs clauseDB (i + 1) rest

theorem checkExtEdgeClauseChunkFast_sound {P nEdges : ℕ}
    (C : CapComplex) (FD : CapFanData C) (hFD : checkCapFanData C FD = true)
    (pts : Fin C.n → E3) (G : CapGeomData P C) (hG : CapGeomSound C FD pts G)
    (refs : Fin nEdges → EdgeRefSummary P C) (hrefs : ∀ e, EdgeRefSound C FD pts G (refs e))
    (maxDeg : ℕ) (clauseDB : ℕ → ℕ)
    {φ : Finset E3 → E3 → E2} {par : Fin C.n → Fin C.n} {Tstar : Finset C.EdgeIdx}
    (hdev : IsDevelopment (C.faceFinsets pts) φ)
    (hno : ¬ Overlaps (C.faceFinsets pts) φ)
    (hrim : C.IsRimForest par)
    (hTconn : C.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)))
    (hcompl : ∀ k : C.EdgeIdx, k ∉ Tstar ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hdual : ∀ (u : Fin C.n), C.nRim ≤ u.val → ∀ (k₀ : C.EdgeIdx),
      (C.intEdges[k₀] = (u, par u) ∨ C.intEdges[k₀] = (par u, u)) →
      ∀ (P : List C.EdgeIdx), C.dualGraph.IsTrail Tstar (C.face1 k₀) (C.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor C.rimVerts par u C.intEdges[k].2))) :
    ∀ (start : ℕ) (ecs : List (Fin nEdges × ℕ × ExtEdgeClauseCertFast P C)),
      checkExtEdgeClauseChunkFast C FD maxDeg G refs clauseDB start ecs = true →
      ∀ j, start ≤ j → j < start + ecs.length →
        ClauseTrue (valOfForest C FD maxDeg par) (clauseOf clauseDB j)
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | i, (eIdx, kp, cert) :: rest, hc, j, h1, h2 => by
    unfold checkExtEdgeClauseChunkFast at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨hok, hrest⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · cases hl : extEdgeClauseLitsFast C FD maxDeg kp cert with
      | none => rw [hl] at hok; exact absurd hok Bool.false_ne_true
      | some lits =>
        rw [hl] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at hok
        have hcl : clauseOf clauseDB i = lits := by
          unfold clauseOf; rw [← hok.1.2]; exact unpack_packClause 256 lits hok.1.1.1 hok.1.1.2
        rw [hcl]
        exact extEdgeClauseLitsFast_sound C FD hFD pts G hG (refs eIdx) (hrefs eIdx) maxDeg kp
          cert lits hl hok.2 hdev hno hrim hTconn hhinged hcompl hdual
    · exact checkExtEdgeClauseChunkFast_sound C FD hFD pts G hG refs hrefs maxDeg clauseDB
        hdev hno hrim hTconn hhinged hcompl hdual (i + 1) rest hrest j (by omega) (by simp at h2; omega)

end Durer.Finite3DCapBridge

end
