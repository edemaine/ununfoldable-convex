module

public import Durer.AsymptoticCapBridge
public import Durer.AsymptoticCapBridge.LensBridge.TwoPiece

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

public section

/-!
# 2-Cap Lens Asymptotic Bridge (`Durer.AsymptoticCapBridge.LensBridge`)

Reusable bridge connecting:
1. `exists_overlap_of_chunked_lrat`: 1-piece sub-cap forest overlap witness extraction from chunked
   pure-RUP LRAT.
2. `checkSubCapEmbed` + `subcap_must_be_entered_1p` + `bot_hasNoNet_1p_of_two_disjoint_subcaps` +
   `subcap_must_be_entered_2p`: pure-kernel sub-cap embedding proving that any 1-piece or 2-piece
   non-overlapping forest of `C_-` MUST enter each UNSAT sub-cap `K_j` across its boundary (giving
   both zero-hint `C-_1p` refutation and the DAG separator lemma clauses `L_K1`, `L_K2` for
   `C-_AB`, `C-_BC`, `C-_CA`!).
3. `AsymVar2` + `checkOrigClauseAuto2` + `checkOrigRange2_sound` + `twoPiece_no_nonoverlapping_of_chunked_lrat`:
   pure-kernel 2-piece SAT clause verification (structural + `R1` + `ovl_edge2` + `ovl_fan2` +
   sub-cap entry lemma clauses) and chunked LRAT replay.
4. `checkTriRimCap` / `mkTriRimCap` + `checkTwoCapLensPartition` + `lens_squeezed_no_isNet` +
   `lens_squeezed_hasNoNet` + `lens_rational_counterexample_of_squeezed` +
   `not_strongFlatDurer_of_lens`: full 5-case assembly via `Durer.lens_five_case_reduction`.
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Cert Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: 1-Piece Sub-Cap Forest Witness Extraction -/

/-- Extract the forest overlap witness predicate from a chunked pure-RUP LRAT refutation
(used for sub-caps `K1`, `K2` of a 2-cap lens). -/
theorem exists_overlap_of_chunked_lrat (ac : AsymptoticCap)
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (clauseDB : Nat → Nat) (nOrig nTotal : Nat) (hnTotal : 0 < nTotal)
    (hOrig : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (¬ ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) →
      (¬ ∃ spec : ac.VertexFanSpec, spec.HasOverlapCone par) →
      ∀ j < nOrig, ClauseTrue (val par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : Nat → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) ∨
      (∃ spec : ac.VertexFanSpec, spec.HasOverlapCone par) := by
  intro par hrim
  by_contra hnone
  push Not at hnone
  have h0 := hOrig par hrim
    (fun ⟨x, hx, hs⟩ => not_le.mpr hs (hnone.1 x hx))
    (fun ⟨spec, hc⟩ => hnone.2 spec hc)
  have hlast := hReplay (val par) h0 (nTotal - 1) (by omega)
  rw [hEmpty] at hlast
  exact clauseTrue_nil hlast

/-! ## Section 2: Sub-Cap Embedding & Boundary-Entry Lemmas (`1p` & `2p`) -/

/-- Pure-kernel undirected adjacency test on a list of interior edges. -/
@[expose] def primalAdjB {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Pure-kernel vertex-in-face test. -/
@[expose] def memFaceB {n : ℕ} (v : Fin n) (f : Fin n × Fin n × Fin n) : Bool :=
  (v == f.1) || (v == f.2.1) || (v == f.2.2)

/-- Check whether `f` maps triangle `sf` to a cyclic permutation of `bf`. -/
@[expose] def faceCyclicMatch {n1 n2 : ℕ} (f : Fin n1 → Fin n2)
    (sf : Fin n1 × Fin n1 × Fin n1) (bf : Fin n2 × Fin n2 × Fin n2) : Bool :=
  (f sf.1 == bf.1 && f sf.2.1 == bf.2.1 && f sf.2.2 == bf.2.2) ||
  (f sf.1 == bf.2.1 && f sf.2.1 == bf.2.2 && f sf.2.2 == bf.1) ||
  (f sf.1 == bf.2.2 && f sf.2.1 == bf.1 && f sf.2.2 == bf.2.1)

/-- Pure-kernel checker certifying that a 3-rim sub-cap `subC` embeds isometrically and
combinatorially (vertices, interior edges, oriented faces, and kappas) into `botC` via `(f, fFace)`. -/
@[expose] def checkSubCapEmbed (subC botC : CapComplex)
    (subPR : Fin subC.n → RawRat × RawRat) (subZR subKapR : Fin subC.n → RawRat)
    (botPR : Fin botC.n → RawRat × RawRat) (botZR botKapR : Fin botC.n → RawRat)
    (f : Fin subC.n → Fin botC.n) (fFace : Fin subC.faces.length → Fin botC.faces.length) : Bool :=
  (subC.nRim == 3) && (botC.nRim == 3) &&
  -- `f` injective
  (List.finRange subC.n).all (fun u =>
    (List.finRange subC.n).all fun v => !(f u == f v) || (u == v)) &&
  -- `fFace` injective
  (List.finRange subC.faces.length).all (fun i =>
    (List.finRange subC.faces.length).all fun j => !(fFace i == fFace j) || (i == j)) &&
  -- Interior of `subC` maps into interior of `botC`
  (List.finRange subC.n).all (fun v => if v.val < 3 then true else decide (3 ≤ (f v).val)) &&
  -- 2D coords and Z heights match
  (List.finRange subC.n).all (fun v =>
    RawRat.eqB (subPR v).1 (botPR (f v)).1 &&
    RawRat.eqB (subPR v).2 (botPR (f v)).2 &&
    RawRat.eqB (subZR v) (botZR (f v))) &&
  -- Interior kappas match
  (List.finRange subC.n).all (fun v =>
    if v.val < 3 then true else RawRat.eqB (subKapR v) (botKapR (f v))) &&
  -- Forward edges: every `subC.intEdges` maps to an edge of `botC.intEdges`
  subC.intEdges.all (fun e => primalAdjB botC.intEdges (f e.1) (f e.2)) &&
  -- Backward edges: every `botC.intEdges` touching `f '' subInts` comes from `subC.intEdges`
  botC.intEdges.all (fun e =>
    if (List.finRange subC.n).any (fun v => decide (3 ≤ v.val) && (f v == e.1 || f v == e.2)) then
      (List.finRange subC.n).any fun u =>
        (List.finRange subC.n).any fun w =>
          f u == e.1 && f w == e.2 && primalAdjB subC.intEdges u w
    else true) &&
  -- Faces match up to cyclic orientation
  (List.finRange subC.faces.length).all (fun i =>
    faceCyclicMatch f subC.faces[i] botC.faces[fFace i])

private lemma primalAdjB_iff {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) :
    primalAdjB edges u v = true ↔ primalAdj edges u v := by
  unfold primalAdjB primalAdj
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private lemma faceCyclicMatch_hasDirEdge {n1 n2 : ℕ} {f : Fin n1 → Fin n2}
    {sf : Fin n1 × Fin n1 × Fin n1} {bf : Fin n2 × Fin n2 × Fin n2}
    (hm : faceCyclicMatch f sf bf = true) {u v : Fin n1} (hd : Asymptotic.hasDirEdge sf u v) :
    Asymptotic.hasDirEdge bf (f u) (f v) := by
  unfold faceCyclicMatch at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  unfold Asymptotic.hasDirEdge at hd ⊢
  rcases hm with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;>
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [h1, h2, h3] <;> tauto

private lemma faceCyclicMatch_memFace {n1 n2 : ℕ} {f : Fin n1 → Fin n2}
    {sf : Fin n1 × Fin n1 × Fin n1} {bf : Fin n2 × Fin n2 × Fin n2}
    (hm : faceCyclicMatch f sf bf = true) {u : Fin n1} (hu : memFace u sf) :
    memFace (f u) bf := by
  unfold faceCyclicMatch at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  unfold memFace at hu ⊢
  rcases hm with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;>
    rcases hu with rfl | rfl | rfl <;>
    simp only [h1, h2, h3] <;> tauto

private lemma faceCyclicMatch_succInFace {n1 n2 : ℕ} {f : Fin n1 → Fin n2} (hf : Function.Injective f)
    {sf : Fin n1 × Fin n1 × Fin n1} {bf : Fin n2 × Fin n2 × Fin n2}
    (h12 : sf.1 ≠ sf.2.1) (h13 : sf.1 ≠ sf.2.2) (h23 : sf.2.1 ≠ sf.2.2)
    (hm : faceCyclicMatch f sf bf = true) {u : Fin n1} (hu : memFace u sf) :
    succInFace bf (f u) = f (succInFace sf u) := by
  unfold faceCyclicMatch at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  have h12' : f sf.1 ≠ f sf.2.1 := fun h => h12 (hf h)
  have h13' : f sf.1 ≠ f sf.2.2 := fun h => h13 (hf h)
  have h23' : f sf.2.1 ≠ f sf.2.2 := fun h => h23 (hf h)
  unfold succInFace
  rcases hm with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;>
    rcases hu with rfl | rfl | rfl <;>
    (rw [← h1, ← h2, ← h3]; simp [h12, h12.symm, h13, h13.symm, h23, h23.symm, h12', h12'.symm, h13', h13'.symm, h23', h23'.symm])

private lemma faceCyclicMatch_predInFace {n1 n2 : ℕ} {f : Fin n1 → Fin n2} (hf : Function.Injective f)
    {sf : Fin n1 × Fin n1 × Fin n1} {bf : Fin n2 × Fin n2 × Fin n2}
    (h12 : sf.1 ≠ sf.2.1) (h13 : sf.1 ≠ sf.2.2) (h23 : sf.2.1 ≠ sf.2.2)
    (hm : faceCyclicMatch f sf bf = true) {u : Fin n1} (hu : memFace u sf) :
    predInFace bf (f u) = f (predInFace sf u) := by
  unfold faceCyclicMatch at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  have h12' : f sf.1 ≠ f sf.2.1 := fun h => h12 (hf h)
  have h13' : f sf.1 ≠ f sf.2.2 := fun h => h13 (hf h)
  have h23' : f sf.2.1 ≠ f sf.2.2 := fun h => h23 (hf h)
  unfold predInFace
  rcases hm with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;>
    rcases hu with rfl | rfl | rfl <;>
    (rw [← h1, ← h2, ← h3]; simp [h12, h12.symm, h13, h13.symm, h23, h23.symm, h12', h12'.symm, h13', h13'.symm, h23', h23'.symm])

/-- Unpacked properties of a verified sub-cap embedding `(f, fFace)` between two `ofAnisoRatCap 1 1`
caps `subAC` and `botAC`. -/
structure SubCapEmbedSpec (subAC botAC : AsymptoticCap)
    (f : Fin subAC.C.n → Fin botAC.C.n)
    (fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length) : Prop where
  sub_nRim : subAC.C.nRim = 3
  bot_nRim : botAC.C.nRim = 3
  f_inj : Function.Injective f
  fFace_inj : Function.Injective fFace
  int_maps : ∀ v : Fin subAC.C.n, 3 ≤ v.val → 3 ≤ (f v).val
  P_eq : ∀ v : Fin subAC.C.n, subAC.P v = botAC.P (f v)
  kappa_eq : ∀ v : Fin subAC.C.n, 3 ≤ v.val → subAC.kappa v = botAC.kappa (f v)
  edge_fwd : ∀ u v : Fin subAC.C.n, primalAdj subAC.C.intEdges u v →
    primalAdj botAC.C.intEdges (f u) (f v)
  edge_bwd : ∀ (v : Fin subAC.C.n) (w : Fin botAC.C.n), 3 ≤ v.val →
    primalAdj botAC.C.intEdges (f v) w →
    ∃ u : Fin subAC.C.n, f u = w ∧ primalAdj subAC.C.intEdges v u
  face_match : ∀ i : subAC.C.FaceIdx, faceCyclicMatch f subAC.C.faces[i] botAC.C.faces[fFace i] = true

theorem checkSubCapEmbed_sound
    {subC botC : CapComplex}
    {subPR : Fin subC.n → RawRat × RawRat} {subZR : Fin subC.n → RawRat}
    {hsubDen hsubDist hsubPos hsubFDist hsubShared hsubOpp}
    {subGradR : Fin subC.faces.length → RawRat × RawRat}
    {subNbrs : Fin subC.n → List (Fin subC.n)}
    {subLeftF : Fin subC.n → Fin subC.n → Fin subC.faces.length}
    {subKapR : Fin subC.n → RawRat} {subKapDen : Fin subC.n → ℕ}
    (hsubGrad : checkGradsRaw subC subPR subZR subGradR = true)
    (hsubNbrs : checkNbrs subC subNbrs = true)
    (hsubLeftF : checkLeftF subC subNbrs subLeftF = true)
    (hsubKap : checkKappasRaw subC subGradR subNbrs subLeftF subKapR subKapDen = true)
    {botPR : Fin botC.n → RawRat × RawRat} {botZR : Fin botC.n → RawRat}
    {hbotDen hbotDist hbotPos hbotFDist hbotShared hbotOpp}
    {botGradR : Fin botC.faces.length → RawRat × RawRat}
    {botNbrs : Fin botC.n → List (Fin botC.n)}
    {botLeftF : Fin botC.n → Fin botC.n → Fin botC.faces.length}
    {botKapR : Fin botC.n → RawRat} {botKapDen : Fin botC.n → ℕ}
    (hbotGrad : checkGradsRaw botC botPR botZR botGradR = true)
    (hbotNbrs : checkNbrs botC botNbrs = true)
    (hbotLeftF : checkLeftF botC botNbrs botLeftF = true)
    (hbotKap : checkKappasRaw botC botGradR botNbrs botLeftF botKapR botKapDen = true)
    (f : Fin subC.n → Fin botC.n) (fFace : Fin subC.faces.length → Fin botC.faces.length)
    (hchk : checkSubCapEmbed subC botC subPR subZR subKapR botPR botZR botKapR f fFace = true) :
    SubCapEmbedSpec
      (ofAnisoRatCap 1 1 (by decide) (by decide) subC subPR subZR
        hsubDen hsubDist hsubPos hsubFDist hsubShared hsubOpp)
      (ofAnisoRatCap 1 1 (by decide) (by decide) botC botPR botZR
        hbotDen hbotDist hbotPos hbotFDist hbotShared hbotOpp)
      f fFace := by
  unfold checkSubCapEmbed at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub3, hbot3⟩, hfinj⟩, hffinj⟩, hint⟩, hcoords⟩, hkaps⟩, hfwd⟩, hbwd⟩, hfaces⟩ := hchk
  have hf_inj : Function.Injective f := by
    intro u v huv
    have h := hfinj u (List.mem_finRange u) v (List.mem_finRange v)
    rcases h with hne | heq
    · exact absurd huv hne
    · exact heq
  have hff_inj : Function.Injective fFace := by
    intro i j hij
    have h := hffinj i (List.mem_finRange i) j (List.mem_finRange j)
    rcases h with hne | heq
    · exact absurd hij hne
    · exact heq
  have hint' : ∀ v : Fin subC.n, 3 ≤ v.val → 3 ≤ (f v).val := by
    intro v hv
    have h := hint v (List.mem_finRange v)
    simp only [Nat.not_lt.mpr hv, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  refine ⟨hsub3, hbot3, hf_inj, hff_inj, hint', ?_, ?_, ?_, ?_, fun i => hfaces i (List.mem_finRange i)⟩
  · intro v
    have hc := hcoords v (List.mem_finRange v)
    have hx := RawRat.eqB_sound hc.1.1
    have hy := RawRat.eqB_sound hc.1.2
    apply e2_ext <;> simp [ofAnisoRatCap, anisoRawToE2, mkE2_apply_zero, mkE2_apply_one, hx, hy]
  · intro v hv
    have hkv := hkaps v (List.mem_finRange v)
    simp only [Nat.not_lt.mpr hv, ↓reduceIte] at hkv
    have hsub_k := kappa_ofAnisoRatCap (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (hden := hsubDen) (hdist := hsubDist) (hpos := hsubPos) (hfdist := hsubFDist)
      (hshared := hsubShared) (hopp := hsubOpp)
      subGradR subNbrs subLeftF subKapR subKapDen hsubGrad hsubNbrs hsubLeftF hsubKap (by omega : subC.nRim ≤ v.val)
    have hbot_k := kappa_ofAnisoRatCap (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (hden := hbotDen) (hdist := hbotDist) (hpos := hbotPos) (hfdist := hbotFDist)
      (hshared := hbotShared) (hopp := hbotOpp)
      botGradR botNbrs botLeftF botKapR botKapDen hbotGrad hbotNbrs hbotLeftF hbotKap (by have := hint' v hv; omega : botC.nRim ≤ (f v).val)
    rw [hsub_k, hbot_k, RawRat.eqB_sound hkv]
  · intro u v huv
    rcases huv with h | h
    · exact (primalAdjB_iff botC.intEdges (f u) (f v)).mp (hfwd (u, v) h)
    · have h1 := (primalAdjB_iff botC.intEdges (f v) (f u)).mp (hfwd (v, u) h)
      exact h1.symm
  · intro v w hv hvw
    have hb : ∀ e ∈ botC.intEdges,
        (e = (f v, w) ∨ e = (w, f v)) →
        ∃ u : Fin subC.n, f u = w ∧ primalAdj subC.intEdges v u := by
      intro e he hpair
      have hcond : (List.finRange subC.n).any (fun x => decide (3 ≤ x.val) && (f x == e.1 || f x == e.2)) = true := by
        rw [List.any_eq_true]
        refine ⟨v, List.mem_finRange v, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
        refine ⟨hv, ?_⟩
        rcases hpair with rfl | rfl <;> simp
      have hbe := hbwd e he
      simp only [hcond, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
      obtain ⟨u1, _, u2, _, ⟨hu1, hu2⟩, hadj⟩ := hbe
      have hadj' := (primalAdjB_iff subC.intEdges u1 u2).mp hadj
      rcases hpair with h1 | h1
      · rw [h1] at hu1 hu2
        have hv1 : u1 = v := hf_inj hu1
        subst hv1
        exact ⟨u2, hu2, hadj'⟩
      · rw [h1] at hu1 hu2
        have hv2 : u2 = v := hf_inj hu2
        subst hv2
        exact ⟨u1, hu1, hadj'.symm⟩
    rcases hvw with h | h
    · exact hb (f v, w) h (Or.inl rfl)
    · exact hb (w, f v) h (Or.inr rfl)

lemma SubCapEmbedSpec.leftFace_eq {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace)
    {u v : Fin subAC.C.n} (huv : primalAdj subAC.C.intEdges u v) :
    botAC.leftFace (f u) (f v) = fFace (subAC.leftFace u v) := by
  have hd_sub := subAC.leftFace_hasDirEdge huv
  have hd_bot := faceCyclicMatch_hasDirEdge (emb.face_match (subAC.leftFace u v)) hd_sub
  exact botAC.leftFace_eq_of_hasDirEdge (emb.edge_fwd u v huv) hd_bot

lemma SubCapEmbedSpec.rightFace_eq {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace)
    {u v : Fin subAC.C.n} (huv : primalAdj subAC.C.intEdges u v) :
    botAC.rightFace (f u) (f v) = fFace (subAC.rightFace u v) := by
  exact emb.leftFace_eq (subAC.primalAdj_symm huv)

/-- Lift any `VertexFanSpec subAC` along a verified sub-cap embedding `(f, fFace)` to a
`VertexFanSpec botAC`. -/
noncomputable def SubCapEmbedSpec.liftFanSpec {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace) (spec : subAC.VertexFanSpec) :
    botAC.VertexFanSpec where
  v := f spec.v
  hv := by have := emb.sub_nRim; have := emb.bot_nRim; have := spec.hv; have := emb.int_maps spec.v (by omega); omega
  fB := fFace spec.fB
  fA := fFace spec.fA
  hf_ne := fun h => spec.hf_ne (emb.fFace_inj h)
  hfB := faceCyclicMatch_memFace (emb.face_match spec.fB) spec.hfB
  hfA := faceCyclicMatch_memFace (emb.face_match spec.fA) spec.hfA
  arc := spec.arc.map f
  rest := spec.rest.map f
  harc_ne := by cases h : spec.arc with | nil => exact absurd h spec.harc_ne | cons _ _ => simp
  hall_nodup := by rw [← List.map_append]; exact spec.hall_nodup.map emb.f_inj
  hall_mem := by
    intro w
    rw [← List.map_append, List.mem_map, botAC.mem_nbrsFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact emb.edge_fwd spec.v u ((subAC.mem_nbrsFinset spec.v u).mp ((spec.hall_mem u).mp hu))
    · intro hvw
      have hv3 : 3 ≤ spec.v.val := by have := emb.sub_nRim; have := spec.hv; omega
      obtain ⟨u, rfl, huv⟩ := emb.edge_bwd spec.v w hv3 hvw
      exact ⟨u, (spec.hall_mem u).mpr ((subAC.mem_nbrsFinset spec.v u).mpr huv), rfl⟩
  harc_start := by
    match h : spec.arc, spec.harc_ne with
    | a :: tl, _ =>
      have ha_mem : a ∈ spec.arc := by rw [h]; exact List.mem_cons_self ..
      have hadj : primalAdj subAC.C.intEdges spec.v a :=
        (subAC.mem_nbrsFinset spec.v a).mp ((spec.hall_mem a).mp (List.mem_append_left _ ha_mem))
      have hstart := spec.harc_start
      simp only [h, List.map_cons, List.head_cons] at hstart ⊢
      rw [emb.rightFace_eq hadj, hstart]
  harc_end := by
    have hlast_mem : spec.arc.getLast spec.harc_ne ∈ spec.arc := List.getLast_mem spec.harc_ne
    have hadj : primalAdj subAC.C.intEdges spec.v (spec.arc.getLast spec.harc_ne) :=
      (subAC.mem_nbrsFinset spec.v _).mp ((spec.hall_mem _).mp (List.mem_append_left _ hlast_mem))
    have hgl : (spec.arc.map f).getLast (by simp [spec.harc_ne]) = f (spec.arc.getLast spec.harc_ne) :=
      List.getLast_map (by simp [spec.harc_ne])
    rw [hgl, emb.leftFace_eq hadj, spec.harc_end]
  harc_chain := by
    intro k hk
    rw [List.length_map] at hk
    have hk1 : k < spec.arc.length := by omega
    have ha1 : primalAdj subAC.C.intEdges spec.v spec.arc[k] :=
      (subAC.mem_nbrsFinset spec.v _).mp ((spec.hall_mem _).mp (List.mem_append_left _ (List.getElem_mem hk1)))
    have ha2 : primalAdj subAC.C.intEdges spec.v spec.arc[k + 1] :=
      (subAC.mem_nbrsFinset spec.v _).mp ((spec.hall_mem _).mp (List.mem_append_left _ (List.getElem_mem hk)))
    simp only [List.getElem_map]
    rw [emb.leftFace_eq ha1, emb.rightFace_eq ha2, spec.harc_chain k hk]

lemma SubCapEmbedSpec.liftFanSpec_coneRays {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace) (spec : subAC.VertexFanSpec) :
    (emb.liftFanSpec spec).coneRays = spec.coneRays := by
  obtain ⟨h12B, h13B, h23B⟩ := subAC.face_corners_ne spec.fB
  obtain ⟨h12A, h13A, h23A⟩ := subAC.face_corners_ne spec.fA
  have hu1 : (emb.liftFanSpec spec).u1 = spec.u1 := by
    unfold AsymptoticCap.VertexFanSpec.u1 SubCapEmbedSpec.liftFanSpec
    dsimp only
    rw [faceCyclicMatch_succInFace emb.f_inj h12B h13B h23B (emb.face_match spec.fB) spec.hfB,
      ← emb.P_eq, ← emb.P_eq]
  have hu2 : (emb.liftFanSpec spec).u2 = spec.u2 := by
    unfold AsymptoticCap.VertexFanSpec.u2 SubCapEmbedSpec.liftFanSpec
    dsimp only
    rw [faceCyclicMatch_predInFace emb.f_inj h12B h13B h23B (emb.face_match spec.fB) spec.hfB,
      ← emb.P_eq, ← emb.P_eq]
  have hv1 : (emb.liftFanSpec spec).v1 = spec.v1 := by
    unfold AsymptoticCap.VertexFanSpec.v1 SubCapEmbedSpec.liftFanSpec
    dsimp only
    rw [faceCyclicMatch_succInFace emb.f_inj h12A h13A h23A (emb.face_match spec.fA) spec.hfA,
      ← emb.P_eq, ← emb.P_eq]
  have hv2 : (emb.liftFanSpec spec).v2 = spec.v2 := by
    unfold AsymptoticCap.VertexFanSpec.v2 SubCapEmbedSpec.liftFanSpec
    dsimp only
    rw [faceCyclicMatch_predInFace emb.f_inj h12A h13A h23A (emb.face_match spec.fA) spec.hfA,
      ← emb.P_eq, ← emb.P_eq]
  unfold AsymptoticCap.VertexFanSpec.coneRays
  rw [hu1, hu2, hv1, hv2]

/-- **Core Sub-Cap Restriction Lemma** (shared by both 1-piece AND 2-piece forests!):
If `parBot` is a `botC.IsRimForest` (in 1-piece, `parBot`; in 2-piece, `parRim botC par2`) such that
NO boundary vertex `b < 3` of `subC` has `parBot (f b) = f u` with `3 ≤ u.val`, then:
- `parBot` restricts to a valid `subC.IsRimForest parSub` with `f (parSub x) = parBot (f x)` for `3 ≤ x.val`,
- For every interior `x` (`3 ≤ x.val`), `botAC.subtree parBot (f x) = (subAC.subtree parSub x).image f`,
- `subAC.edgeScoreLin parSub x = botAC.edgeScoreLin parBot (f x)`,
- For every `spec : subAC.VertexFanSpec`, `(emb.liftFanSpec spec).disp parBot = spec.disp parSub`! -/
theorem subcap_restrict_of_no_entry {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace)
    (parBot : Fin botAC.C.n → Fin botAC.C.n)
    (hrimBot : botAC.C.IsRimForest parBot)
    (hnoEntry : ∀ b u : Fin subAC.C.n, b.val < 3 → 3 ≤ u.val → parBot (f b) ≠ f u) :
    ∃ parSub : Fin subAC.C.n → Fin subAC.C.n,
      subAC.C.IsRimForest parSub ∧
      (∀ x : Fin subAC.C.n, 3 ≤ x.val → f (parSub x) = parBot (f x)) ∧
      (∀ x : Fin subAC.C.n, 3 ≤ x.val →
        subAC.edgeScoreLin parSub x = botAC.edgeScoreLin parBot (f x)) ∧
      (∀ spec : subAC.VertexFanSpec,
        (emb.liftFanSpec spec).disp parBot = spec.disp parSub) := by
  classical
  have hsub3 := emb.sub_nRim
  have hbot3 := emb.bot_nRim
  -- Define `parSub` on `subAC.C` using `emb.edge_bwd` on interior vertices.
  have hex_par : ∀ x : Fin subAC.C.n, 3 ≤ x.val →
      ∃ u : Fin subAC.C.n, f u = parBot (f x) ∧ primalAdj subAC.C.intEdges x u := fun x hx =>
    emb.edge_bwd x (parBot (f x)) hx (hrimBot.2.1 (f x) (by have := emb.int_maps x hx; omega))
  let parSub : Fin subAC.C.n → Fin subAC.C.n := fun x =>
    if hx : 3 ≤ x.val then (hex_par x hx).choose else x
  have hf_par : ∀ x : Fin subAC.C.n, 3 ≤ x.val → f (parSub x) = parBot (f x) := fun x hx => by
    simp only [parSub, hx, ↓reduceDIte]; exact (hex_par x hx).choose_spec.1
  have hadj_sub : ∀ x : Fin subAC.C.n, subAC.C.nRim ≤ x.val → primalAdj subAC.C.intEdges x (parSub x) := by
    intro x hx
    have hx3 : 3 ≤ x.val := by omega
    simp only [parSub, hx3, ↓reduceDIte]
    exact (hex_par x hx3).choose_spec.2
  have hrim_fix : ∀ x : Fin subAC.C.n, x.val < subAC.C.nRim → parSub x = x := by
    intro x hx
    have hnot : ¬ 3 ≤ x.val := by omega
    simp [parSub, hnot]
  -- Iterates of `parSub` stay in `subAC.C` and commute with `f` until hitting `< 3`!
  have hiter_sub : ∀ v : Fin subAC.C.n, ∃ m < subAC.C.n, (parSub^[m] v).val < subAC.C.nRim := by
    intro v
    -- First show `∃ k, (parSub^[k] v).val < 3`: otherwise `f (parSub^[k] v) = parBot^[k] (f v)` for all `k`,
    -- contradicting `hrimBot.2.2 (f v)` (which reaches `< 3`, impossible since `3 ≤ (f x).val` for `3 ≤ x.val`)!
    have hex_k : ∃ k : ℕ, (parSub^[k] v).val < 3 := by
      by_contra hall
      push Not at hall
      have hcomm : ∀ k : ℕ, f (parSub^[k] v) = parBot^[k] (f v) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          exact hf_par _ (hall k)
      obtain ⟨m, _, hm⟩ := hrimBot.2.2 (f v)
      have hge := emb.int_maps (parSub^[m] v) (hall m)
      rw [hcomm m] at hge
      omega
    -- Take the minimal `k`; by pigeonhole on `Fin subAC.C.n`, `k < subAC.C.n`!
    set k := Nat.find hex_k
    have hk_lt : (parSub^[k] v).val < 3 := Nat.find_spec hex_k
    have hk_ge : ∀ j < k, 3 ≤ (parSub^[j] v).val := fun j hj =>
      Nat.le_of_not_lt (Nat.find_min hex_k hj)
    have hcomm_le : ∀ j ≤ k, f (parSub^[j] v) = parBot^[j] (f v) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hjk
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
        exact hf_par _ (hk_ge j (by omega))
    -- Show `j ↦ parSub^[j] v` is injective on `Fin (k + 1)` via `forestDepth botC parBot hrimBot`!
    have hinj_j : ∀ j1 j2, j1 ≤ k → j2 ≤ k → parSub^[j1] v = parSub^[j2] v → j1 = j2 := by
      intro j1 j2 hj1 hj2 heq
      -- `forestDepth` strictly decreases by 1 at each step `< k`!
      have hdep : ∀ j ≤ k, forestDepth botAC.C parBot hrimBot (f (parSub^[j] v)) + j =
          forestDepth botAC.C parBot hrimBot (f v) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hjk
          have hj_int : botAC.C.nRim ≤ (f (parSub^[j] v)).val := by
            have := emb.int_maps _ (hk_ge j (by omega)); omega
          have hstep := forestDepth_par hrimBot hj_int
          rw [← hf_par _ (hk_ge j (by omega))] at hstep
          have hih := ih (by omega)
          rw [Function.iterate_succ_apply']
          omega
      have hd1 := hdep j1 hj1
      have hd2 := hdep j2 hj2
      rw [heq] at hd1
      omega
    have hk_bound : k < subAC.C.n := by
      by_contra hge
      have hcard : subAC.C.n < (Finset.range (k + 1)).card := by rw [Finset.card_range]; omega
      have hinj_on : Set.InjOn (fun j => parSub^[j] v) (Finset.range (k + 1) : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        exact hinj_j j1 j2 (by simp at hj1; omega) (by simp at hj2; omega) heq
      have hle := Finset.card_le_card_of_injOn (fun j => parSub^[j] v)
        (fun _ _ => Finset.mem_univ _) hinj_on
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    exact ⟨k, hk_bound, by omega⟩
  have hrimSub : subAC.C.IsRimForest parSub := ⟨hrim_fix, hadj_sub, hiter_sub⟩
  -- Key closure property: `parBot w ∈ f '' subInts → w ∈ f '' subInts`!
  have hclosed : ∀ (w : Fin botAC.C.n) (u : Fin subAC.C.n),
      3 ≤ u.val → parBot w = f u → ∃ v : Fin subAC.C.n, 3 ≤ v.val ∧ f v = w ∧ parSub v = u := by
    intro w u hu hpw
    have hw_int : botAC.C.nRim ≤ w.val := by
      by_contra hlt
      have hfix := hrimBot.1 w (Nat.lt_of_not_le hlt)
      rw [hfix] at hpw
      have := emb.int_maps u hu; omega
    have hadj_bot : primalAdj botAC.C.intEdges (f u) w := by
      rw [← hpw]; exact botAC.primalAdj_symm (hrimBot.2.1 w hw_int)
    obtain ⟨v, hfv, _⟩ := emb.edge_bwd u w hu hadj_bot
    by_cases hv3 : v.val < 3
    · exact absurd (hfv.symm ▸ hpw) (hnoEntry v u hv3 hu)
    · have hv_ge : 3 ≤ v.val := Nat.le_of_not_lt hv3
      have hps : parSub v = u := emb.f_inj ((hf_par v hv_ge).trans (hfv.symm ▸ hpw))
      exact ⟨v, hv_ge, hfv, hps⟩
  -- Subtree equality: `botAC.subtree parBot (f x) = (subAC.subtree parSub x).image f`!
  have hsubtree : ∀ x : Fin subAC.C.n, 3 ≤ x.val →
      botAC.subtree parBot (f x) = (subAC.subtree parSub x).image f := by
    intro x hx
    ext w
    rw [Finset.mem_image, botAC.mem_subtree_iff]
    constructor
    · intro hanc
      induction hanc using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨x, subAC.self_mem_subtree parSub x, rfl⟩
      | @head a b hstep hrest ih =>
        obtain ⟨u, hu_sub, hfu⟩ := ih
        have hu_int : 3 ≤ u.val := by
          have := subAC.mem_subtree_interior (by omega : subAC.C.nRim ≤ x.val) hu_sub; omega
        have hpa : parBot a = f u := hstep.2.symm.trans hfu.symm
        obtain ⟨v, hv3, hfv, hpv⟩ := hclosed a u hu_int hpa
        refine ⟨v, ?_, hfv⟩
        rw [subAC.mem_subtree_iff] at hu_sub ⊢
        have hv_not : v ∉ subAC.C.rimVerts := by rw [subAC.C.mem_rimVerts]; omega
        exact Relation.ReflTransGen.head ⟨hv_not, hpv.symm⟩ hu_sub
    · rintro ⟨z, hz_sub, rfl⟩
      rw [subAC.mem_subtree_iff] at hz_sub
      induction hz_sub using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hstep _ ih =>
        have ha3 : 3 ≤ a.val := by have := hstep.1; rw [subAC.C.mem_rimVerts] at this; omega
        have hfa_not : f a ∉ botAC.C.rimVerts := by
          rw [botAC.C.mem_rimVerts]; have := emb.int_maps a ha3; omega
        have hfb : f b = parBot (f a) := (congrArg f hstep.2).trans (hf_par a ha3)
        exact Relation.ReflTransGen.head ⟨hfa_not, hfb⟩ ih
  refine ⟨parSub, hrimSub, hf_par, ?_, ?_⟩
  · -- Mode A `edgeScoreLin` equality
    intro x hx
    unfold AsymptoticCap.edgeScoreLin
    rw [hsubtree x hx, Finset.sum_image (fun a _ b _ h => emb.f_inj h), ← hf_par x hx]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz3 : 3 ≤ z.val := by
      have := subAC.mem_subtree_interior (by omega : subAC.C.nRim ≤ x.val) hz; omega
    rw [emb.kappa_eq z hz3, emb.P_eq z, emb.P_eq x, emb.P_eq (parSub x)]
  · -- Mode B `disp` equality
    intro spec
    have hv3 : 3 ≤ spec.v.val := by have := spec.hv; omega
    have hspoke_eq : ∀ u : Fin subAC.C.n,
        botAC.spokeMoment parBot (f spec.v) (f u) = subAC.spokeMoment parSub spec.v u := by
      intro u
      unfold AsymptoticCap.spokeMoment
      split_ifs with h1 h2 h2
      · have hu3 : 3 ≤ u.val := by omega
        congr 1
        rw [hsubtree u hu3, Finset.sum_image (fun a _ b _ h => emb.f_inj h)]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hz3 : 3 ≤ z.val := by
          have := subAC.mem_subtree_interior (by omega : subAC.C.nRim ≤ u.val) hz; omega
        rw [emb.kappa_eq z hz3, emb.P_eq z, emb.P_eq spec.v]
      · exfalso
        obtain ⟨u', hu'3, hfu', hpu'⟩ := hclosed (f u) spec.v hv3 h1.1
        have hu_eq : u' = u := emb.f_inj hfu'
        subst hu_eq
        exact h2 ⟨hpu', by omega⟩
      · exfalso
        have hu3 : 3 ≤ u.val := by omega
        exact h1 ⟨(hf_par u hu3).symm.trans (congrArg f h2.1), by have := emb.int_maps u hu3; omega⟩
      · rfl
    unfold AsymptoticCap.VertexFanSpec.disp
    change (if parBot (f spec.v) ∈ spec.arc.map f then _ else _) = _
    have hmem_iff : parBot (f spec.v) ∈ spec.arc.map f ↔ parSub spec.v ∈ spec.arc := by
      rw [← hf_par spec.v hv3]; exact List.mem_map_of_injective emb.f_inj
    by_cases hpa : parSub spec.v ∈ spec.arc
    · have hpa' : parBot (f spec.v) ∈ spec.arc.map f := hmem_iff.mpr hpa
      dsimp only [SubCapEmbedSpec.liftFanSpec]
      simp only [hpa, hpa', ↓reduceIte, List.map_map]
      have hlm : List.map (botAC.spokeMoment parBot (f spec.v) ∘ f) spec.rest =
          List.map (subAC.spokeMoment parSub spec.v) spec.rest :=
        List.map_congr_left fun u _ => hspoke_eq u
      rw [hlm]
    · have hpa' : parBot (f spec.v) ∉ spec.arc.map f := fun h => hpa (hmem_iff.mp h)
      dsimp only [SubCapEmbedSpec.liftFanSpec]
      simp only [hpa, hpa', ↓reduceIte, List.map_map]
      have hlm : List.map (botAC.spokeMoment parBot (f spec.v) ∘ f) spec.arc =
          List.map (subAC.spokeMoment parSub spec.v) spec.arc :=
        List.map_congr_left fun u _ => hspoke_eq u
      rw [hlm]

/-- **1-Piece Sub-Cap Entry Lemma:** If `subAC` is 1-piece UNSAT (`hSubWit`), then every 1-piece
rim forest `parBot` of `botAC` with NO Mode A/B overlap MUST enter `subAC` from some rim vertex
`b < 3` of `subAC` (`parBot (f b) = f u` for some `3 ≤ u.val`)! -/
theorem subcap_must_be_entered_1p {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace)
    (hSubWit : ∀ par : Fin subAC.C.n → Fin subAC.C.n, subAC.C.IsRimForest par →
      (∃ x : Fin subAC.C.n, subAC.C.nRim ≤ x.val ∧ 0 < subAC.edgeScoreLin par x) ∨
      (∃ spec : subAC.VertexFanSpec, spec.HasOverlapCone par))
    {parBot : Fin botAC.C.n → Fin botAC.C.n} (hrimBot : botAC.C.IsRimForest parBot)
    (hnoA : ¬ ∃ x : Fin botAC.C.n, botAC.C.nRim ≤ x.val ∧ 0 < botAC.edgeScoreLin parBot x)
    (hnoB : ¬ ∃ spec : botAC.VertexFanSpec, spec.HasOverlapCone parBot) :
    ∃ (b u : Fin subAC.C.n), b.val < 3 ∧ 3 ≤ u.val ∧ parBot (f b) = f u := by
  by_contra hno
  push Not at hno
  obtain ⟨parSub, hrimSub, _, hedgeEq, hdispEq⟩ := subcap_restrict_of_no_entry emb parBot hrimBot hno
  rcases hSubWit parSub hrimSub with ⟨x, hx, hsc⟩ | ⟨spec, r1, hr1, r2, hr2, hd12, hd1D, hdD2⟩
  · have hx3 : 3 ≤ x.val := by have := emb.sub_nRim; omega
    have hfx_int : botAC.C.nRim ≤ (f x).val := by have := emb.bot_nRim; have := emb.int_maps x hx3; omega
    rw [hedgeEq x hx3] at hsc
    exact hnoA ⟨f x, hfx_int, hsc⟩
  · refine hnoB ⟨emb.liftFanSpec spec, r1, ?_, r2, ?_, hd12, ?_, ?_⟩
    · rw [emb.liftFanSpec_coneRays spec]; exact hr1
    · rw [emb.liftFanSpec_coneRays spec]; exact hr2
    · rw [hdispEq spec]; exact hd1D
    · rw [hdispEq spec]; exact hdD2

/-- **Zero-Hint 1-Piece Refutation of `C_-` (`bot_hasNoNet_1p_of_two_disjoint_subcaps`):**
If `botAC` contains TWO embedded 1-piece UNSAT sub-caps `K1, K2` whose rim vertices map into
`{0, 1, 2, hub}` and whose interiors are disjoint, then `botAC` has NO non-overlapping 1-piece net
(ZERO LRAT hints needed for `C-_1p`!)! -/
theorem bot_hasNoNet_1p_of_two_disjoint_subcaps
    {k1AC k2AC botAC : AsymptoticCap} (F : CapFrame)
    {f1 : Fin k1AC.C.n → Fin botAC.C.n} {f1Face : Fin k1AC.C.faces.length → Fin botAC.C.faces.length}
    {f2 : Fin k2AC.C.n → Fin botAC.C.n} {f2Face : Fin k2AC.C.faces.length → Fin botAC.C.faces.length}
    (emb1 : SubCapEmbedSpec k1AC botAC f1 f1Face)
    (emb2 : SubCapEmbedSpec k2AC botAC f2 f2Face)
    (hWit1 : ∀ par : Fin k1AC.C.n → Fin k1AC.C.n, k1AC.C.IsRimForest par →
      (∃ x : Fin k1AC.C.n, k1AC.C.nRim ≤ x.val ∧ 0 < k1AC.edgeScoreLin par x) ∨
      (∃ spec : k1AC.VertexFanSpec, spec.HasOverlapCone par))
    (hWit2 : ∀ par : Fin k2AC.C.n → Fin k2AC.C.n, k2AC.C.IsRimForest par →
      (∃ x : Fin k2AC.C.n, k2AC.C.nRim ≤ x.val ∧ 0 < k2AC.edgeScoreLin par x) ∨
      (∃ spec : k2AC.VertexFanSpec, spec.HasOverlapCone par))
    (hub : Fin botAC.C.n)
    (hrim1 : ∀ b : Fin k1AC.C.n, b.val < 3 → (f1 b).val < 3 ∨ f1 b = hub)
    (hrim2 : ∀ b : Fin k2AC.C.n, b.val < 3 → (f2 b).val < 3 ∨ f2 b = hub)
    (hdisj : ∀ (u : Fin k1AC.C.n) (v : Fin k2AC.C.n), 3 ≤ u.val → 3 ≤ v.val → f1 u ≠ f2 v) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (botAC.capFaceFinsets F s) := by
  apply botAC.asymptotic_cap_hasNoNet_of_forest_witness F
  intro par hrim
  by_contra hnone
  push Not at hnone
  have hnoA : ¬ ∃ x : Fin botAC.C.n, botAC.C.nRim ≤ x.val ∧ 0 < botAC.edgeScoreLin par x :=
    fun ⟨x, hx, hs⟩ => not_le.mpr hs (hnone.1 x hx)
  have hnoB : ¬ ∃ spec : botAC.VertexFanSpec, spec.HasOverlapCone par :=
    fun ⟨spec, hc⟩ => hnone.2 spec hc
  obtain ⟨b1, u1, hb1, hu1, hp1⟩ := subcap_must_be_entered_1p emb1 hWit1 hrim hnoA hnoB
  obtain ⟨b2, u2, hb2, hu2, hp2⟩ := subcap_must_be_entered_1p emb2 hWit2 hrim hnoA hnoB
  have hfb1 : f1 b1 = hub := by
    rcases hrim1 b1 hb1 with hlt | heq
    · have hfix := hrim.1 (f1 b1) (by have := emb1.bot_nRim; omega)
      rw [hfix] at hp1
      have hge := emb1.int_maps u1 hu1
      rw [← hp1] at hge; omega
    · exact heq
  have hfb2 : f2 b2 = hub := by
    rcases hrim2 b2 hb2 with hlt | heq
    · have hfix := hrim.1 (f2 b2) (by have := emb2.bot_nRim; omega)
      rw [hfix] at hp2
      have hge := emb2.int_maps u2 hu2
      rw [← hp2] at hge; omega
    · exact heq
  rw [hfb1] at hp1; rw [hfb2] at hp2
  exact hdisj u1 u2 hu1 hu2 (hp1.symm.trans hp2)

/-- **2-Piece Sub-Cap Entry Lemma:** For ANY 2-piece forest `par` of `botAC` with NO off-bridge
Mode A/B overlap, every embedded 1-piece UNSAT sub-cap `subAC` MUST be entered by some non-root
boundary vertex `b < 3` (`f b ≠ r1 ∧ f b ≠ r3 ∧ par (f b) = f u` for some `3 ≤ u.val` with
`primalAdj subAC.C.intEdges b u`)! -/
theorem subcap_must_be_entered_2p {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace)
    (hSubWit : ∀ par : Fin subAC.C.n → Fin subAC.C.n, subAC.C.IsRimForest par →
      (∃ x : Fin subAC.C.n, subAC.C.nRim ≤ x.val ∧ 0 < subAC.edgeScoreLin par x) ∨
      (∃ spec : subAC.VertexFanSpec, spec.HasOverlapCone par))
    {r1 r2 r3 : Fin botAC.C.n} (ht : IsRimTriple botAC.C r1 r2 r3)
    {par : Fin botAC.C.n → Fin botAC.C.n} (h2p : IsTwoPieceForest botAC.C r1 r2 r3 par)
    (hnoA : ¬ ∃ x : Fin botAC.C.n, 3 ≤ x.val ∧
      ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par x r2 ∧
      0 < botAC.edgeScoreLin (parRim botAC.C par) x)
    (hnoB : ¬ ∃ spec : botAC.VertexFanSpec,
      ((par spec.v ∉ spec.arc ∧
        ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par u r2) ∨
       (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par spec.v r2 ∧
        ¬ ∃ u : Fin botAC.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par u r2)) ∧
      spec.HasOverlapCone (parRim botAC.C par)) :
    ∃ (b u : Fin subAC.C.n), b.val < 3 ∧ 3 ≤ u.val ∧
      f b ≠ r1 ∧ f b ≠ r3 ∧ primalAdj subAC.C.intEdges b u ∧ par (f b) = f u := by
  by_contra hno
  push Not at hno
  -- Show `par` (and therefore `parRim botAC.C par`) never enters `f '' subInts` from outside `f '' subInts`!
  have hno_par : ∀ b u : Fin subAC.C.n, b.val < 3 → 3 ≤ u.val → par (f b) ≠ f u := by
    intro b u hb hu hpb
    by_cases hbr1 : f b = r1
    · rw [hbr1, h2p.1] at hpb
      have h1 := ht.2.1; have h2 := emb.int_maps u hu; rw [← hpb] at h2; omega
    · by_cases hbr3 : f b = r3
      · rw [hbr3, h2p.2.1] at hpb
        have h1 := ht.2.2.2.1; have h2 := emb.int_maps u hu; rw [← hpb] at h2; omega
      · have hadj_bot : primalAdj botAC.C.intEdges (f u) (f b) := by
          rw [← hpb]; exact botAC.primalAdj_symm (h2p.2.2.1 (f b) hbr1 hbr3)
        obtain ⟨b', hfb', hub'⟩ := emb.edge_bwd u (f b) hu hadj_bot
        have hb'_eq : b' = b := emb.f_inj hfb'
        rw [hb'_eq] at hub'
        exact hno b u hb hu hbr1 hbr3 hub'.symm hpb
  have hno_rim : ∀ b u : Fin subAC.C.n, b.val < 3 → 3 ≤ u.val → parRim botAC.C par (f b) ≠ f u := by
    intro b u hb hu hp
    by_cases hfb3 : (f b).val < botAC.C.nRim
    · rw [parRim_rim par hfb3] at hp
      have := emb.bot_nRim; have := emb.int_maps u hu; rw [← hp] at this; omega
    · rw [parRim_int par (Nat.le_of_not_lt hfb3)] at hp
      exact hno_par b u hb hu hp
  -- Show `f '' subInts` is closed upwards under `par`: if `par w = f u` (`3 ≤ u.val`), then `w ∈ f '' subInts`!
  have hclosed_par : ∀ (w : Fin botAC.C.n) (u : Fin subAC.C.n),
      3 ≤ u.val → par w = f u → ∃ v : Fin subAC.C.n, 3 ≤ v.val ∧ f v = w := by
    intro w u hu hpw
    have hw1 : w ≠ r1 := fun e => by subst e; rw [h2p.1] at hpw; have := ht.2.1; have := emb.int_maps u hu; rw [← hpw] at this; omega
    have hw3 : w ≠ r3 := fun e => by subst e; rw [h2p.2.1] at hpw; have := ht.2.2.2.1; have := emb.int_maps u hu; rw [← hpw] at this; omega
    have hadj : primalAdj botAC.C.intEdges (f u) w := by
      rw [← hpw]; exact botAC.primalAdj_symm (h2p.2.2.1 w hw1 hw3)
    obtain ⟨v, hfv, _⟩ := emb.edge_bwd u w hu hadj
    by_cases hv3 : v.val < 3
    · exact absurd (hfv.symm ▸ hpw) (hno_par v u hv3 hu)
    · exact ⟨v, Nat.le_of_not_lt hv3, hfv⟩
  -- Therefore NO vertex `f x` (`3 ≤ x.val`) can be an ancestor of `r2` under `par`!
  have hoff_sub : ∀ x : Fin subAC.C.n, 3 ≤ x.val →
      ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par (f x) r2 := by
    intro x hx hanc
    -- Induct on `hanc`: every vertex on the chain from `r2` to `f x` lies in `f '' subInts`!
    have hmem : ∀ w : Fin botAC.C.n,
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par (f x) w →
        ∃ v : Fin subAC.C.n, 3 ≤ v.val ∧ f v = w := by
      intro w hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨x, hx, rfl⟩
      | @head a b hstep _ ih =>
        obtain ⟨u, hu3, hfu⟩ := ih
        exact hclosed_par a u hu3 (hstep.2.symm.trans hfu.symm)
    obtain ⟨v, hv3, hfv⟩ := hmem r2 hanc
    have := ht.2.2.1; have := emb.int_maps v hv3; rw [hfv] at this; omega
  have hrimBot := isRimForest_parRim ht h2p
  obtain ⟨parSub, hrimSub, _, hedgeEq, hdispEq⟩ :=
    subcap_restrict_of_no_entry emb (parRim botAC.C par) hrimBot hno_rim
  rcases hSubWit parSub hrimSub with ⟨x, hx, hsc⟩ | ⟨spec, r₁, hr₁, r₂, hr₂, hd12, hd1D, hdD2⟩
  · have hx3 : 3 ≤ x.val := by have := emb.sub_nRim; omega
    rw [hedgeEq x hx3] at hsc
    exact hnoA ⟨f x, emb.int_maps x hx3, hoff_sub x hx3, hsc⟩
  · have hv3 : 3 ≤ spec.v.val := by have := emb.sub_nRim; have := spec.hv; omega
    refine hnoB ⟨emb.liftFanSpec spec, Or.inr ⟨hoff_sub spec.v hv3, ?_⟩, r₁, ?_, r₂, ?_, hd12, ?_, ?_⟩
    · rintro ⟨u, _, _, hpu, hanc⟩
      obtain ⟨v', hv'3, hfv'⟩ := hclosed_par u spec.v hv3 hpu
      rw [← hfv'] at hanc
      exact hoff_sub v' hv'3 hanc
    · rw [emb.liftFanSpec_coneRays spec]; exact hr₁
    · rw [emb.liftFanSpec_coneRays spec]; exact hr₂
    · rw [hdispEq spec]; exact hd1D
    · rw [hdispEq spec]; exact hdD2

/-- Exact list of boundary-entry directed edges `(f b, f u)` for an embedded sub-cap `subC` inside
`botC` relative to 2-piece roots `{r1, r3}`. -/
@[expose] def subCapEntryEdges (subC botC : CapComplex) (f : Fin subC.n → Fin botC.n)
    (r1 r3 : Fin botC.n) : List (Fin botC.n × Fin botC.n) :=
  ((List.finRange subC.n).filter fun b => decide (b.val < 3) && f b != r1 && f b != r3).flatMap fun b =>
    ((List.finRange subC.n).filter fun u => decide (3 ≤ u.val) && primalAdjB subC.intEdges b u).map fun u =>
      (f b, f u)

theorem exists_mem_subCapEntryEdges_of_2p {subAC botAC : AsymptoticCap}
    {f : Fin subAC.C.n → Fin botAC.C.n}
    {fFace : Fin subAC.C.faces.length → Fin botAC.C.faces.length}
    (emb : SubCapEmbedSpec subAC botAC f fFace)
    (hSubWit : ∀ par : Fin subAC.C.n → Fin subAC.C.n, subAC.C.IsRimForest par →
      (∃ x : Fin subAC.C.n, subAC.C.nRim ≤ x.val ∧ 0 < subAC.edgeScoreLin par x) ∨
      (∃ spec : subAC.VertexFanSpec, spec.HasOverlapCone par))
    {r1 r2 r3 : Fin botAC.C.n} (ht : IsRimTriple botAC.C r1 r2 r3)
    {par : Fin botAC.C.n → Fin botAC.C.n} (h2p : IsTwoPieceForest botAC.C r1 r2 r3 par)
    (hnoA : ¬ ∃ x : Fin botAC.C.n, 3 ≤ x.val ∧
      ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par x r2 ∧
      0 < botAC.edgeScoreLin (parRim botAC.C par) x)
    (hnoB : ¬ ∃ spec : botAC.VertexFanSpec,
      ((par spec.v ∉ spec.arc ∧
        ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par u r2) ∨
       (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par spec.v r2 ∧
        ¬ ∃ u : Fin botAC.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin botAC.C.n)) par u r2)) ∧
      spec.HasOverlapCone (parRim botAC.C par)) :
    ∃ e ∈ subCapEntryEdges subAC.C botAC.C f r1 r3, par e.1 = e.2 := by
  obtain ⟨b, u, hb, hu, hbr1, hbr3, hadj, hpb⟩ :=
    subcap_must_be_entered_2p emb hSubWit ht h2p hnoA hnoB
  refine ⟨(f b, f u), ?_, hpb⟩
  unfold subCapEntryEdges
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, ?_⟩, List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, ?_⟩, rfl⟩⟩
  · simp [hb, hbr1, hbr3]
  · simp [hu, (primalAdjB_iff subAC.C.intEdges b u).mpr hadj]

/-! ## Section 3: 2-Piece SAT Variable Semantics, Pure-Kernel Clause Verification & Soundness -/

/-- Meaning of a 2-piece SAT variable for a `CapComplex C` with `nFans` Mode B fans. -/
inductive AsymVar2 (C : CapComplex) (nFans : ℕ) where
  | varP (z w : Fin C.n) : AsymVar2 C nFans
  | varD (z x : Fin C.n) : AsymVar2 C nFans
  | varPA (fi : Fin nFans) : AsymVar2 C nFans
  | varFA (fi : Fin nFans) (z : Fin C.n) : AsymVar2 C nFans
  | varR1 (z : Fin C.n) : AsymVar2 C nFans
  deriving DecidableEq

/-- Truth value of a 2-piece `AsymVar2` on a 2-piece forest `par` rooted at `{r1, r3}`. -/
@[expose] noncomputable def evalAsymVar2 (C : CapComplex) (r1 r3 : Fin C.n) {nFans : ℕ}
    (fanSpecs : Fin nFans → FanSpecData C) (par : Fin C.n → Fin C.n) :
    AsymVar2 C nFans → Bool
  | .varP z w => by classical exact decide (par z = w)
  | .varD z x => by classical exact decide (FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z)
  | .varPA fi => by classical exact decide (par (fanSpecs fi).v ∈ (fanSpecs fi).arc)
  | .varFA fi z => by
      classical
      exact decide (∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z)
  | .varR1 z => by classical exact decide (FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 z)

/-- Induced SAT valuation `ℕ → Bool` on 1-based DIMACS variable IDs for a 2-piece forest `par`. -/
@[expose] noncomputable def valOfAsymForest2 (C : CapComplex) (r1 r3 : Fin C.n) {nFans : ℕ}
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar2 C nFans)) (par : Fin C.n → Fin C.n) (v : ℕ) : Bool :=
  match varOf v with
  | some av => evalAsymVar2 C r1 r3 fanSpecs par av
  | none => false

/-- Parse a 2-piece Mode A tail of `±D(u, z)` literals into `(ins, outs)` where `ins` are `-D(u, z)`
and `outs` are `+D(u, z)`. -/
@[expose] def parseEdgeTail2 {C : CapComplex} {nFans : ℕ}
    (varOf : ℕ → Option (AsymVar2 C nFans)) (z : Fin C.n) :
    List ℕ → Option (List (Fin C.n) × List (Fin C.n))
  | [] => some ([], [])
  | l :: ls =>
    match varOf (l / 2), parseEdgeTail2 varOf z ls with
    | some (.varD u z'), some (ins, outs) =>
      if z' == z then
        if Nat.beq (l % 2) 0 then some (ins, u :: outs) else some (u :: ins, outs)
      else none
    | _, _ => none

/-- Parse a 2-piece Mode B tail of `±FA(fi, z)` literals into `(ins, outs)`. -/
@[expose] def parseFanTail2 {C : CapComplex} {nFans : ℕ}
    (varOf : ℕ → Option (AsymVar2 C nFans)) (fi : Fin nFans) :
    List ℕ → Option (List (Fin C.n) × List (Fin C.n))
  | [] => some ([], [])
  | l :: ls =>
    match varOf (l / 2), parseFanTail2 varOf fi ls with
    | some (.varFA fi' z), some (ins, outs) =>
      if fi' == fi then
        if Nat.beq (l % 2) 0 then some (ins, z :: outs) else some (z :: ins, outs)
      else none
    | _, _ => none

/-- Check 2-piece structural clauses beginning with `¬P(z, w)`. -/
@[expose] def checkStructRest2 (C : CapComplex) (r1 r3 : Fin C.n) {nFans : ℕ}
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar2 C nFans))
    (z w : Fin C.n) (rest : List ℕ) : Bool :=
  let dec (l : ℕ) : Bool × Option (AsymVar2 C nFans) := (Nat.beq (l % 2) 0, varOf (l / 2))
  let zAct : Bool := z != r1 && z != r3
  let wRoot : Bool := w == r1 || w == r3
  match rest with
  | [l1] =>
    match dec l1 with
    | (false, some (.varP z' w')) => z == z' && w != w'
    | (true, some (.varD z' w')) => zAct && z == z' && w == w'
    | (false, some (.varD z' x)) => wRoot && z == z' && x != z && x != r1 && x != r3
    | (true, some (.varPA fi)) => z == (fanSpecs fi).v && (fanSpecs fi).arc.contains w
    | (false, some (.varPA fi)) => z == (fanSpecs fi).v && !((fanSpecs fi).arc.contains w)
    | (true, some (.varFA fi u)) =>
        zAct && u == z && w == (fanSpecs fi).v && (fanSpecs fi).arc.contains z
    | (false, some (.varFA fi z')) =>
        zAct && z' == z &&
        ((w == (fanSpecs fi).v && !((fanSpecs fi).arc.contains z)) || wRoot)
    | (true, some (.varR1 z')) => zAct && z' == z && w == r1
    | (false, some (.varR1 z')) => zAct && z' == z && w == r3
    | _ => false
  | [l1, l2] =>
    match dec l1, dec l2 with
    -- `struct_D_dn` / `struct_D_up` in either literal order
    | (false, some (.varD a1 x1)), (true, some (.varD a2 x2)) =>
        zAct && x1 == x2 && ((a1 == w && a2 == z) || (a1 == z && a2 == w && z != x1))
    | (true, some (.varD a1 x1)), (false, some (.varD a2 x2)) =>
        zAct && x1 == x2 && ((a1 == z && a2 == w) || (a1 == w && a2 == z && z != x1))
    -- `struct_FA_dn` / `struct_FA_up` in either literal order
    | (true, some (.varFA fi1 a1)), (false, some (.varFA fi2 a2)) =>
        zAct && fi1 == fi2 && w != (fanSpecs fi1).v && ((a1 == z && a2 == w) || (a1 == w && a2 == z))
    | (false, some (.varFA fi1 a1)), (true, some (.varFA fi2 a2)) =>
        zAct && fi1 == fi2 && w != (fanSpecs fi1).v && ((a1 == w && a2 == z) || (a1 == z && a2 == w))
    -- `struct_R1_dn` / `struct_R1_up` in either literal order
    | (false, some (.varR1 a1)), (true, some (.varR1 a2)) =>
        zAct && ((a1 == w && a2 == z) || (a1 == z && a2 == w))
    | (true, some (.varR1 a1)), (false, some (.varR1 a2)) =>
        zAct && ((a1 == z && a2 == w) || (a1 == w && a2 == z))
    | _, _ => false
  | _ => false

/-- Automatic pure-kernel checker for ANY single 2-piece original clause `lits` (recognizes all
2-piece structural rules, `R1` rules, `struct_D_asym2`, `ovl_edge2`, `ovl_fan2`, and sub-cap
boundary-entry lemma clauses `subCaps`!). -/
@[expose] def checkOrigClauseAuto2 (C : CapComplex) (r1 r2 r3 : Fin C.n) {nFans : ℕ}
    (nbrs : Fin C.n → List (Fin C.n))
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar2 C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (subCaps : List (List (Fin C.n × Fin C.n)))
    (lits : List ℕ) : Bool :=
  let dec (l : ℕ) : Bool × Option (AsymVar2 C nFans) := (Nat.beq (l % 2) 0, varOf (l / 2))
  match lits with
  | [] => false
  | l0 :: rest =>
    match dec l0 with
    | (true, some (.varR1 z)) =>
      -- `struct_R1_bridge`: `[+R1(r2)]`
      rest.isEmpty && z == r2
    | (false, some (.varD a b)) =>
      -- `struct_D_asym2`: `[¬D(a, b), ¬D(b, a)]` (`a ≠ b`)
      match rest with
      | [l1] =>
        match dec l1 with
        | (false, some (.varD b' a')) => a != b && a == a' && b == b'
        | _ => false
      | _ => false
    | (true, some (.varP z _)) =>
      -- Either `struct_P_alo` (active vertex `z ≠ r1, z ≠ r3`), OR one of the `subCaps` lemma clauses!
      let isAlo :=
        (z != r1 && z != r3) &&
        (nbrs z).all fun w => lits.any fun l =>
          Nat.beq (l % 2) 0 &&
            match varOf (l / 2) with
            | some (.varP z' w') => z == z' && w == w'
            | _ => false
      let isSubCap :=
        subCaps.any fun edges =>
          edges.all fun e => lits.any fun l =>
            Nat.beq (l % 2) 0 &&
              match varOf (l / 2) with
              | some (.varP z' w') => e.1 == z' && e.2 == w'
              | _ => false
      isAlo || isSubCap
    | (true, some (.varPA fi)) =>
      -- `ovl_fan2`: `+PA(fi) ∨ +FA(fi, r2) ∨ tail`
      match rest with
      | l1 :: tail =>
        match dec l1, parseFanTail2 varOf fi tail with
        | (true, some (.varFA fi' z')), some (ins, outs) =>
          if fi' == fi && z' == r2 then
            let fs := fanSpecs fi
            let disjoint := !(ins.any fun z => outs.contains z)
            !disjoint ||
            (decide (0 < minSetScoreInt C.n 3 fs.v fs.c1Lo ins outs) &&
             decide (0 < minSetScoreInt C.n 3 fs.v fs.c2Lo ins outs))
          else false
        | _, _ => false
      | [] => false
    | (false, some (.varP z w)) =>
      if checkStructRest2 C r1 r3 fanSpecs varOf z w rest then true
      else
        -- `ovl_edge2`: `¬P(z, w) ∨ +D(r2, z) ∨ tail` (`3 ≤ z.val`)
        if decide (3 ≤ z.val) then
          match rest with
          | l1 :: tail =>
            match dec l1, edgeWLo z w, parseEdgeTail2 varOf z tail with
            | (true, some (.varD r2' z')), some ws, some (ins, outs) =>
              if r2' == r2 && z' == z then
                let disjoint := !(ins.any fun u => outs.contains u)
                !disjoint || decide (0 < minSetScoreInt C.n 3 z ws ins outs)
              else false
            | _, _, _ => false
          | [] => false
        else false
    | _ => false

/-- Check all packed 2-piece clauses `start, ..., start + count - 1` in `clauseDB`. -/
@[expose] noncomputable def checkOrigRange2 (C : CapComplex) (r1 r2 r3 : Fin C.n) {nFans : ℕ}
    (nbrs : Fin C.n → List (Fin C.n))
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar2 C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (subCaps : List (List (Fin C.n × Fin C.n)))
    (clauseDB : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 =>
    checkOrigClauseAuto2 C r1 r2 r3 nbrs fanSpecs varOf edgeWLo subCaps (clauseOf clauseDB start) &&
      checkOrigRange2 C r1 r2 r3 nbrs fanSpecs varOf edgeWLo subCaps clauseDB (start + 1) count

/-! ### 2-Piece Clause Soundness Proofs -/

private lemma litTrue_of_pos2 {C : CapComplex} {r1 r3 : Fin C.n} {nFans : ℕ}
    {fanSpecs : Fin nFans → FanSpecData C} {varOf : ℕ → Option (AsymVar2 C nFans)}
    {par : Fin C.n → Fin C.n} {l : ℕ} {av : AsymVar2 C nFans}
    (hp : Nat.beq (l % 2) 0 = true) (hv : varOf (l / 2) = some av)
    (he : evalAsymVar2 C r1 r3 fanSpecs par av = true) :
    LitTrue (valOfAsymForest2 C r1 r3 fanSpecs varOf par) l := by
  have hm : l % 2 = 0 := Nat.eq_of_beq_eq_true hp
  unfold LitTrue valOfAsymForest2
  simp [hm, hv, he]

private lemma litTrue_of_neg2 {C : CapComplex} {r1 r3 : Fin C.n} {nFans : ℕ}
    {fanSpecs : Fin nFans → FanSpecData C} {varOf : ℕ → Option (AsymVar2 C nFans)}
    {par : Fin C.n → Fin C.n} {l : ℕ} {av : AsymVar2 C nFans}
    (hp : Nat.beq (l % 2) 0 = false) (hv : varOf (l / 2) = some av)
    (he : evalAsymVar2 C r1 r3 fanSpecs par av = false) :
    LitTrue (valOfAsymForest2 C r1 r3 fanSpecs varOf par) l := by
  have hm : l % 2 ≠ 0 := fun h => by simp [h] at hp
  unfold LitTrue valOfAsymForest2
  simp [hm, hv, he]

private lemma parseEdgeTail2_false {C : CapComplex} {r1 r3 : Fin C.n} {nFans : ℕ}
    {fanSpecs : Fin nFans → FanSpecData C} {varOf : ℕ → Option (AsymVar2 C nFans)}
    {par : Fin C.n → Fin C.n} {z : Fin C.n} :
    ∀ {ls : List ℕ} {ins outs : List (Fin C.n)},
      parseEdgeTail2 varOf z ls = some (ins, outs) →
      (∀ l ∈ ls, ¬ LitTrue (valOfAsymForest2 C r1 r3 fanSpecs varOf par) l) →
      (∀ u ∈ ins, FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par z u) ∧
      (∀ u ∈ outs, ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par z u) := by
  intro ls
  induction ls with
  | nil =>
    intro ins outs hp _
    simp only [parseEdgeTail2, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; simp
  | cons l ls ih =>
    intro ins outs hp hfalse
    unfold parseEdgeTail2 at hp
    cases hv : varOf (l / 2) with
    | none => simp [hv] at hp
    | some av =>
      cases av with
      | varD u z' =>
        cases hr : parseEdgeTail2 varOf z ls with
        | none => simp [hv, hr] at hp
        | some p =>
          obtain ⟨ins', outs'⟩ := p
          simp only [hv, hr] at hp
          split_ifs at hp with hz hpos
          · have hzeq : z' = z := beq_iff_eq.mp hz
            subst hzeq
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            have hih := ih hr (fun x hx => hfalse x (List.mem_cons_of_mem _ hx))
            refine ⟨hih.1, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · intro hanc
              apply hfalse l (List.mem_cons_self ..)
              exact litTrue_of_pos2 hpos hv (by classical simp [evalAsymVar2, hanc])
            · exact hih.2 w hw'
          · have hzeq : z' = z := beq_iff_eq.mp hz
            subst hzeq
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            have hih := ih hr (fun x hx => hfalse x (List.mem_cons_of_mem _ hx))
            refine ⟨?_, hih.2⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · by_contra hnot
              apply hfalse l (List.mem_cons_self ..)
              exact litTrue_of_neg2 (Bool.eq_false_iff.mpr hpos) hv (by classical simp [evalAsymVar2, hnot])
            · exact hih.1 w hw'
      | _ => simp [hv] at hp

private lemma parseFanTail2_false {C : CapComplex} {r1 r3 : Fin C.n} {nFans : ℕ}
    {fanSpecs : Fin nFans → FanSpecData C} {varOf : ℕ → Option (AsymVar2 C nFans)}
    {par : Fin C.n → Fin C.n} {fi : Fin nFans} :
    ∀ {ls : List ℕ} {ins outs : List (Fin C.n)},
      parseFanTail2 varOf fi ls = some (ins, outs) →
      (∀ l ∈ ls, ¬ LitTrue (valOfAsymForest2 C r1 r3 fanSpecs varOf par) l) →
      (∀ z ∈ ins, ∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z) ∧
      (∀ z ∈ outs, ¬ ∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z) := by
  intro ls
  induction ls with
  | nil =>
    intro ins outs hp _
    simp only [parseFanTail2, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; simp
  | cons l ls ih =>
    intro ins outs hp hfalse
    unfold parseFanTail2 at hp
    cases hv : varOf (l / 2) with
    | none => simp [hv] at hp
    | some av =>
      cases av with
      | varFA fi' z =>
        cases hr : parseFanTail2 varOf fi ls with
        | none => simp [hv, hr] at hp
        | some p =>
          obtain ⟨ins', outs'⟩ := p
          simp only [hv, hr] at hp
          split_ifs at hp with hfi hpos
          · have hfieq : fi' = fi := beq_iff_eq.mp hfi
            subst hfieq
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            have hih := ih hr (fun x hx => hfalse x (List.mem_cons_of_mem _ hx))
            refine ⟨hih.1, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · intro hex
              apply hfalse l (List.mem_cons_self ..)
              exact litTrue_of_pos2 hpos hv (by classical simp [evalAsymVar2, hex])
            · exact hih.2 w hw'
          · have hfieq : fi' = fi := beq_iff_eq.mp hfi
            subst hfieq
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            have hih := ih hr (fun x hx => hfalse x (List.mem_cons_of_mem _ hx))
            refine ⟨?_, hih.2⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · by_contra hnot
              apply hfalse l (List.mem_cons_self ..)
              exact litTrue_of_neg2 (Bool.eq_false_iff.mpr hpos) hv (by classical simp [evalAsymVar2, hnot])
            · exact hih.1 w hw'
      | _ => simp [hv] at hp

private lemma minSetScoreInt_le_sum2 {n nRim : ℕ} (pivot : Fin n)
    (S : Finset (Fin n)) (ws : List ℤ) (ins outs : List (Fin n))
    (S_int : ∀ z ∈ S, nRim ≤ z.val ∧ z ≠ pivot)
    (hins : ∀ z ∈ ins, nRim ≤ z.val → z ≠ pivot → z ∈ S)
    (houts : ∀ u ∈ outs, nRim ≤ u.val → u ≠ pivot → u ∉ S)
    (f : Fin n → ℝ) (scale : ℕ) (hscale : 0 < scale)
    (hlo : ∀ z : Fin n, nRim ≤ z.val → z ≠ pivot → ((ws.getD z.val 0 : ℝ) / (scale : ℝ)) ≤ f z) :
    ((minSetScoreInt n nRim pivot ws ins outs : ℝ) / (scale : ℝ)) ≤ ∑ z ∈ S, f z := by
  have hsc : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  unfold minSetScoreInt
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext z; simp
  rw [hfin]
  let gZ : Fin n → ℤ := fun z =>
    if z.val < nRim || z == pivot then 0
    else if ins.contains z then ws.getD z.val 0
    else if outs.contains z then 0
    else min 0 (ws.getD z.val 0)
  change ((∑ z : Fin n, gZ z : ℤ) : ℝ) / (scale : ℝ) ≤ ∑ z ∈ S, f z
  rw [Int.cast_sum, Finset.sum_div]
  have hS_eq : ∑ z ∈ S, f z = ∑ z : Fin n, if z ∈ S then f z else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hS_eq]
  refine Finset.sum_le_sum fun z _ => ?_
  dsimp only [gZ]
  by_cases hskip : z.val < nRim ∨ z = pivot
  · have hcond : (z.val < nRim || z == pivot) = true := by
      rcases hskip with h | rfl
      · simp [h]
      · simp
    have hznot : z ∉ S := fun hzS => by
      have ⟨h1, h2⟩ := S_int z hzS; rcases hskip with h | h <;> omega
    simp [hcond, hznot]
  · push Not at hskip
    have hge : nRim ≤ z.val := hskip.1
    have hcond : (z.val < nRim || z == pivot) = false := by
      simp [Nat.not_lt.mpr hge, hskip.2]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hzi : ins.contains z = true
    · have hzS : z ∈ S := hins z (List.contains_iff_mem.mp hzi) hge hskip.2
      simp only [hzi, ↓reduceIte, hzS]; exact hlo z hge hskip.2
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte]
      by_cases hzo : outs.contains z = true
      · have hznot : z ∉ S := houts z (List.contains_iff_mem.mp hzo) hge hskip.2
        simp only [hzo, ↓reduceIte, hznot, Int.cast_zero, zero_div, le_refl]
      · simp only [hzo, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hzS
        · have hle : ((min 0 (ws.getD z.val 0) : ℤ) : ℝ) / (scale : ℝ) ≤ (ws.getD z.val 0 : ℝ) / (scale : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) hsc.le
          exact le_trans hle (hlo z hge hskip.2)
        · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left _ _) hsc.le

/-- Build a `VertexFanSpec ac` from a verified `FanSpecData C` (public copy for 2-piece bridge). -/
noncomputable def buildVertexFanSpec2 {A B : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    {kapR : Fin C.n → RawRat}
    {nbrs : Fin C.n → List (Fin C.n)} {leftF : Fin C.n → Fin C.n → Fin C.faces.length}
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (fs : FanSpecData C)
    (hfs : checkFanSpecData A B C PR kapR nbrs leftF fs = true) :
    (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec := by
  let ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  unfold checkFanSpecData at hfs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hfs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hne, _⟩, hmemB⟩, hmemA⟩, hnd_all⟩, hall_eq⟩, hend⟩, hch⟩, _⟩, _⟩, _⟩, _⟩ := hfs
  have harc_ne : fs.arc ≠ [] := by
    intro hemp; rw [hemp] at hend; cases hend
  have hmem_face : ∀ {f : Fin C.n × Fin C.n × Fin C.n} {w : Fin C.n},
      (w == f.1 || w == f.2.1 || w == f.2.2) = true → memFace w f := by
    intro f w h; simp only [Bool.or_eq_true, beq_iff_eq] at h; unfold memFace; tauto
  have hall_mem : ∀ w : Fin C.n, w ∈ fs.arc ++ fs.rest ↔ w ∈ ac.nbrsFinset fs.v := by
    intro w
    have heq := hall_eq w (List.mem_finRange w)
    rw [← List.contains_iff_mem, heq, List.contains_iff_mem]
    exact (nbrs_mem_iff (ac := ac) hnbrs fs.v).2 w
  have harc_adj : ∀ u ∈ fs.arc, primalAdj C.intEdges fs.v u := fun u hu =>
    (ac.mem_nbrsFinset fs.v u).mp ((hall_mem u).mp (List.mem_append_left _ hu))
  have hstart : ac.leftFace (fs.arc.head harc_ne) fs.v = fs.fB := by
    match ha : fs.arc, harc_ne with
    | hd :: tl, _ =>
      rw [ha] at hend
      simp only [Bool.and_eq_true, beq_iff_eq] at hend
      have hadj : primalAdj C.intEdges hd fs.v :=
        ac.primalAdj_symm (harc_adj hd (ha ▸ List.mem_cons_self ..))
      show ac.leftFace hd fs.v = fs.fB
      rw [← leftF_eq (ac := ac) hnbrs hleftF hadj]
      exact hend.1
  have hend_pf : ac.leftFace fs.v (fs.arc.getLast harc_ne) = fs.fA := by
    match ha : fs.arc, harc_ne with
    | hd :: tl, _ =>
      rw [ha] at hend
      simp only [Bool.and_eq_true, beq_iff_eq] at hend
      have hlast_mem : (hd :: tl).getLast (List.cons_ne_nil hd tl) ∈ fs.arc := by
        rw [ha]; exact List.getLast_mem _
      have hadj : primalAdj C.intEdges fs.v ((hd :: tl).getLast (List.cons_ne_nil hd tl)) :=
        harc_adj _ hlast_mem
      show ac.leftFace fs.v ((hd :: tl).getLast (List.cons_ne_nil hd tl)) = fs.fA
      rw [← leftF_eq (ac := ac) hnbrs hleftF hadj]
      exact hend.2
  have hchain_pf : ∀ (k : ℕ) (hk : k + 1 < fs.arc.length),
      ac.leftFace fs.v fs.arc[k] = ac.leftFace fs.arc[k + 1] fs.v := by
    intro k hk
    have hck := hch k (List.mem_range.mpr (by omega))
    simp only [hk, ↓reduceDIte, beq_iff_eq] at hck
    have hk_eq : fs.arc.getD k fs.v = fs.arc[k]'(by omega) := list_getD_eq_getElem _ _ (by omega)
    have hk1_eq : fs.arc.getD (k + 1) fs.v = fs.arc[k + 1]'hk := list_getD_eq_getElem _ _ hk
    rw [hk_eq, hk1_eq] at hck
    have hadj1 : primalAdj C.intEdges fs.v (fs.arc[k]'(by omega)) := harc_adj _ (List.getElem_mem _)
    have hadj2 : primalAdj C.intEdges (fs.arc[k + 1]'hk) fs.v := ac.primalAdj_symm (harc_adj _ (List.getElem_mem _))
    rw [← leftF_eq (ac := ac) hnbrs hleftF hadj1, ← leftF_eq (ac := ac) hnbrs hleftF hadj2]
    exact hck
  have hnd_pf : (fs.arc ++ fs.rest).Nodup := nodup_of_listNodup hnd_all
  exact
    { v := fs.v
      hv := hv
      fB := fs.fB
      fA := fs.fA
      hf_ne := hne
      hfB := hmem_face hmemB
      hfA := hmem_face hmemA
      arc := fs.arc
      rest := fs.rest
      harc_ne := harc_ne
      hall_nodup := hnd_pf
      hall_mem := hall_mem
      harc_start := hstart
      harc_end := hend_pf
      harc_chain := hchain_pf }

private lemma isAncestor2_of_ne_par {C : CapComplex} {r1 r3 : Fin C.n} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hanc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z) (hne : z ≠ x) :
    FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x (par z) := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest _ => rwa [hstep.2] at hrest

private lemma isAncestor2_step {C : CapComplex} {r1 r3 : Fin C.n} {par : Fin C.n → Fin C.n}
    {x z : Fin C.n} (hz1 : z ≠ r1) (hz3 : z ≠ r3)
    (hanc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x (par z)) :
    FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z :=
  Relation.ReflTransGen.head ⟨by simp [hz1, hz3], rfl⟩ hanc

private lemma isAncestor2_root_eq {C : CapComplex} {r1 r3 : Fin C.n} {par : Fin C.n → Fin C.n}
    {x r : Fin C.n} (hr : r = r1 ∨ r = r3)
    (hanc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x r) : x = r := by
  cases hanc using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    exfalso; apply hstep.1
    rcases hr with rfl | rfl <;> simp

set_option maxHeartbeats 1200000 in
/-- Soundness of `checkOrigClauseAuto2`: every original clause verified by `checkOrigClauseAuto2`
is satisfied by `valOfAsymForest2 C r1 r3 fanSpecs varOf par` whenever `par` is a 2-piece forest
with `r1` ancestor of `r2`, no off-bridge Mode A/B overlap, and all sub-cap entry lemmas hold! -/
theorem checkOrigClauseAuto2_sound {A B edgeScale nFans : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (r1 r2 r3 : Fin C.n) (ht : IsRimTriple C r1 r2 r3)
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar2 C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (subCaps : List (List (Fin C.n × Fin C.n)))
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hscale_pos : 0 < edgeScale)
    (hedgeW : ∀ (x y : Fin C.n) (ws : List ℤ), edgeWLo x y = some ws →
      ws.length = C.n ∧ ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true)
    (hfanSpecs : ∀ fi : Fin nFans, checkFanSpecData A B C PR kapR nbrs leftF (fanSpecs fi) = true)
    {par : Fin C.n → Fin C.n}
    (h2p : IsTwoPieceForest C r1 r2 r3 par)
    (hr1_r2 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 r2)
    (hSubEntry : ∀ edges ∈ subCaps, ∃ e ∈ edges, par e.1 = e.2)
    (hnoA : ¬ ∃ x : Fin C.n, 3 ≤ x.val ∧
      ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x r2 ∧
      0 < (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).edgeScoreLin (parRim C par) x)
    (hnoB : ¬ ∃ spec : (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec,
      par spec.v ∉ spec.arc ∧
      (¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u r2) ∧
      spec.HasOverlapCone (parRim C par)) :
    ∀ lits : List ℕ,
      checkOrigClauseAuto2 C r1 r2 r3 nbrs fanSpecs varOf edgeWLo subCaps lits = true →
      ClauseTrue (valOfAsymForest2 C r1 r3 fanSpecs varOf par) lits := by
  classical
  let ac := ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp
  let ν := valOfAsymForest2 C r1 r3 fanSpecs varOf par
  have hC3 : C.nRim = 3 := ht.1
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := by
    have hd := hden
    simp only [checkRawDenPos, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    intro v
    exact hd v (List.mem_finRange v)
  intro lits hchk
  cases lits with
  | nil => simp [checkOrigClauseAuto2] at hchk
  | cons l0 rest =>
    unfold checkOrigClauseAuto2 at hchk
    dsimp only at hchk
    generalize hp0 : Nat.beq (l0 % 2) 0 = b0
    cases hv0 : varOf (l0 / 2) with
    | none => cases b0 <;> simp [hp0, hv0] at hchk
    | some av0 =>
      simp only [hp0, hv0] at hchk
      cases av0 with
      | varR1 z =>
        cases b0
        · simp at hchk
        · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨_, rfl⟩ := hchk
          exact ⟨l0, List.mem_cons_self .., litTrue_of_pos2 hp0 hv0 (by simp [evalAsymVar2, hr1_r2])⟩
      | varD a b =>
        cases b0
        · cases rest with
          | nil => simp at hchk
          | cons l1 rest' =>
            cases rest' with
            | cons _ _ => simp at hchk
            | nil =>
              generalize hp1 : Nat.beq (l1 % 2) 0 = b1
              cases hv1 : varOf (l1 / 2) with
              | none => cases b1 <;> simp [hp1, hv1] at hchk
              | some av1 =>
                simp only [hp1, hv1] at hchk
                cases av1 with
                | varD b' a' =>
                  cases b1
                  · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hchk
                    obtain ⟨⟨hab, rfl⟩, rfl⟩ := hchk
                    by_cases h1 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par b a
                    · have h2 : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par a b :=
                        fun h2 => hab (isAncestor2_not_symm h2p h2 h1)
                      exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                        litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, h2])⟩
                    · exact ⟨l0, List.mem_cons_self ..,
                        litTrue_of_neg2 hp0 hv0 (by simp [evalAsymVar2, h1])⟩
                  · simp at hchk
                | _ => cases b1 <;> simp at hchk
        · simp at hchk
      | varFA _ _ => cases b0 <;> simp at hchk
      | varP z w =>
        cases b0
        · -- `l0 = ¬P(z, w)`: either `checkStructRest2` or `ovl_edge2`!
          by_cases hpar_zw : par z = w
          · cases hst : checkStructRest2 C r1 r3 fanSpecs varOf z w rest with
            | true =>
              -- Structural rule (`checkStructRest2`)!
              unfold checkStructRest2 at hst
              dsimp only at hst
              cases rest with
              | nil => simp at hst
              | cons l1 rest' =>
                cases rest' with
                | nil =>
                  generalize hp1 : Nat.beq (l1 % 2) 0 = b1
                  cases hv1 : varOf (l1 / 2) with
                  | none => cases b1 <;> simp [hp1, hv1] at hst
                  | some av1 =>
                    simp only [hp1, hv1] at hst
                    cases av1 with
                    | varP z' w' =>
                      cases b1
                      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                        obtain ⟨rfl, hne⟩ := hst
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hpar_zw, hne])⟩
                      · simp at hst
                    | varD z' x =>
                      cases b1
                      · -- `struct_D_rim`
                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                        obtain ⟨⟨⟨⟨hwR, rfl⟩, hxz⟩, hx1⟩, hx3⟩ := hst
                        have hnot : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x z := by
                          intro hanc
                          have h1 := isAncestor2_of_ne_par hanc hxz.symm
                          rw [hpar_zw] at h1
                          have heq := isAncestor2_root_eq hwR h1
                          rcases hwR with rfl | rfl
                          · exact hx1 heq
                          · exact hx3 heq
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hnot])⟩
                      · -- `struct_D_child`
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                        obtain ⟨⟨⟨hz1, hz3⟩, rfl⟩, rfl⟩ := hst
                        have hanc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par w z :=
                          isAncestor2_step hz1 hz3 (hpar_zw ▸ Relation.ReflTransGen.refl)
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hanc])⟩
                    | varPA fi =>
                      cases b1
                      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hst
                        obtain ⟨rfl, hnot⟩ := hst
                        have hnot' : w ∉ (fanSpecs fi).arc := fun hm => by
                          rw [List.contains_iff_mem.mpr hm] at hnot; cases hnot
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hpar_zw, hnot'])⟩
                      · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hst
                        obtain ⟨rfl, hmem⟩ := hst
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hpar_zw, hmem])⟩
                    | varFA fi u =>
                      cases b1
                      · -- `struct_FA_out` or `struct_FA_rim`
                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
                          Bool.not_eq_true'] at hst
                        obtain ⟨⟨⟨hz1, hz3⟩, hu_eq⟩, hcase⟩ := hst
                        subst u
                        have hnot : ¬ ∃ u0 ∈ (fanSpecs fi).arc, u0 ≠ r1 ∧ u0 ≠ r3 ∧
                            par u0 = (fanSpecs fi).v ∧ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u0 z := by
                          rintro ⟨u0, hu0_arc, hu0_1, hu0_3, hpu0, hanc⟩
                          rcases hcase with ⟨hwv, hznot⟩ | hwR
                          · have hznot' : z ∉ (fanSpecs fi).arc := fun hm => by
                              rw [List.contains_iff_mem.mpr hm] at hznot; cases hznot
                            have hzu0 : z ≠ u0 := fun e => hznot' (e ▸ hu0_arc)
                            have h1 := isAncestor2_of_ne_par hanc hzu0
                            rw [hpar_zw, hwv] at h1
                            have hd1 := isAncestor2_depth_le h2p h1
                            have hd2 := twoPieceDepth_par h2p hu0_1 hu0_3
                            rw [hpu0] at hd2; omega
                          · have hfs := hfanSpecs fi
                            unfold checkFanSpecData at hfs
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
                            have hfv_int : 3 ≤ (fanSpecs fi).v.val := by have := hfs.1.1.1.1.1.1.1.1.1.1.1; omega
                            have hzu0 : z ≠ u0 := fun e => by
                              subst e; rw [hpar_zw] at hpu0
                              rcases hwR with hwr | hwr
                              · rw [hwr] at hpu0; have := ht.2.1; omega
                              · rw [hwr] at hpu0; have := ht.2.2.2.1; omega
                            have h1 := isAncestor2_of_ne_par hanc hzu0
                            rw [hpar_zw] at h1
                            have heq := isAncestor2_root_eq hwR h1
                            rcases hwR with hwr | hwr
                            · exact hu0_1 (heq.trans hwr)
                            · exact hu0_3 (heq.trans hwr)
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hnot])⟩
                      · -- `struct_FA_in`
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem] at hst
                        obtain ⟨⟨⟨⟨hz1, hz3⟩, hu_eq⟩, hwv⟩, hzarc⟩ := hst
                        subst u
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_pos2 hp1 hv1 (by
                            simp [evalAsymVar2]
                            exact ⟨z, hzarc, hz1, hz3, hpar_zw.trans hwv, Relation.ReflTransGen.refl⟩)⟩
                    | varR1 z' =>
                      cases b1
                      · -- `struct_R1_r3`
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                        obtain ⟨⟨⟨hz1, hz3⟩, hz_eq⟩, hwr3⟩ := hst
                        subst z'
                        have hnot : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 z := by
                          intro hanc
                          have h1 := isAncestor2_of_ne_par hanc hz1
                          rw [hpar_zw, hwr3] at h1
                          exact ht.2.2.2.2.2.1 (isAncestor2_root_eq (Or.inr rfl) h1)
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hnot])⟩
                      · -- `struct_R1_r1`
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
                        obtain ⟨⟨⟨hz1, hz3⟩, hz_eq⟩, hwr1⟩ := hst
                        subst z'
                        have hanc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 z :=
                          isAncestor2_step hz1 hz3 ((hpar_zw.trans hwr1) ▸ Relation.ReflTransGen.refl)
                        exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                          litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hanc])⟩
                | cons l2 rest'' =>
                  cases rest'' with
                  | cons _ _ => simp at hst
                  | nil =>
                    generalize hp1 : Nat.beq (l1 % 2) 0 = b1
                    cases hv1 : varOf (l1 / 2) with
                    | none => cases b1 <;> simp [hp1, hv1] at hst
                    | some av1 =>
                      generalize hp2 : Nat.beq (l2 % 2) 0 = b2
                      cases hv2 : varOf (l2 / 2) with
                      | none => cases b1 <;> cases b2 <;> simp [hp1, hv1, hp2, hv2] at hst
                      | some av2 =>
                        simp only [hp1, hv1, hp2, hv2] at hst
                        cases av1 <;> cases av2 <;> try (cases b1 <;> cases b2 <;> simp at hst; done)
                        · -- `(varD a1 x1, varD a2 x2)`
                          rename_i a1 x1 a2 x2
                          cases b1 <;> cases b2
                          · simp at hst
                          · -- `l1 = ¬D(a1, x1), l2 = +D(a2, x2)`
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                            obtain ⟨⟨⟨hz1, hz3⟩, hx_eq⟩, ⟨ha1, ha2⟩ | ⟨⟨ha1, ha2⟩, hzx⟩⟩ := hst
                            · subst x2; subst a1; subst a2
                              by_cases hw_anc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x1 w
                              · have hz_anc := isAncestor2_step hz1 hz3 (hpar_zw ▸ hw_anc)
                                exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_pos2 hp2 hv2 (by simp [evalAsymVar2, hz_anc])⟩
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hw_anc])⟩
                            · subst x2; subst a1; subst a2
                              by_cases hz_anc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x1 z
                              · have hw_anc := hpar_zw ▸ isAncestor2_of_ne_par hz_anc hzx
                                exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_pos2 hp2 hv2 (by simp [evalAsymVar2, hw_anc])⟩
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hz_anc])⟩
                          · -- `l1 = +D(a1, x1), l2 = ¬D(a2, x2)`
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                            obtain ⟨⟨⟨hz1, hz3⟩, hx_eq⟩, ⟨ha1, ha2⟩ | ⟨⟨ha1, ha2⟩, hzx⟩⟩ := hst
                            · subst x2; subst a1; subst a2
                              by_cases hw_anc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x1 w
                              · have hz_anc := isAncestor2_step hz1 hz3 (hpar_zw ▸ hw_anc)
                                exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hz_anc])⟩
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_neg2 hp2 hv2 (by simp [evalAsymVar2, hw_anc])⟩
                            · subst x2; subst a1; subst a2
                              by_cases hz_anc : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x1 z
                              · have hw_anc := hpar_zw ▸ isAncestor2_of_ne_par hz_anc hzx
                                exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hw_anc])⟩
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_neg2 hp2 hv2 (by simp [evalAsymVar2, hz_anc])⟩
                          · simp at hst
                        · -- `(varFA fi1 a1, varFA fi2 a2)`
                          rename_i fi1 a1 fi2 a2
                          have hfa_dn : ∀ (fi : Fin nFans), z ≠ r1 → z ≠ r3 →
                              (∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
                                FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u w) →
                              (∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
                                FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z) := by
                            intro fi hz1 hz3 ⟨u, hu1, hu2, hu3, hpu, hanc⟩
                            exact ⟨u, hu1, hu2, hu3, hpu, isAncestor2_step hz1 hz3 (hpar_zw ▸ hanc)⟩
                          have hfa_up : ∀ (fi : Fin nFans), w ≠ (fanSpecs fi).v →
                              (∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
                                FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z) →
                              (∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
                                FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u w) := by
                            intro fi hwv ⟨u, hu1, hu2, hu3, hpu, hanc⟩
                            have hzu : z ≠ u := fun e => hwv (hpar_zw.symm.trans (e ▸ hpu))
                            exact ⟨u, hu1, hu2, hu3, hpu, hpar_zw ▸ isAncestor2_of_ne_par hanc hzu⟩
                          cases b1 <;> cases b2
                          · simp at hst
                          · -- `l1 = ¬FA(fi1, a1), l2 = +FA(fi2, a2)`
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                            obtain ⟨⟨⟨⟨hz1, hz3⟩, hfi_eq⟩, hwv⟩, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩ := hst
                            · subst fi2; subst a1; subst a2
                              by_cases hfw : ∃ u ∈ (fanSpecs fi1).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi1).v ∧
                                  FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u w
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_pos2 hp2 hv2 (by simp [evalAsymVar2, hfa_dn fi1 hz1 hz3 hfw])⟩
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hfw])⟩
                            · subst fi2; subst a1; subst a2
                              by_cases hfz : ∃ u ∈ (fanSpecs fi1).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi1).v ∧
                                  FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_pos2 hp2 hv2 (by simp [evalAsymVar2, hfa_up fi1 hwv hfz])⟩
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hfz])⟩
                          · -- `l1 = +FA(fi1, a1), l2 = ¬FA(fi2, a2)`
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                            obtain ⟨⟨⟨⟨hz1, hz3⟩, hfi_eq⟩, hwv⟩, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩ := hst
                            · subst fi2; subst a1; subst a2
                              by_cases hfw : ∃ u ∈ (fanSpecs fi1).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi1).v ∧
                                  FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u w
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hfa_dn fi1 hz1 hz3 hfw])⟩
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_neg2 hp2 hv2 (by simp [evalAsymVar2, hfw])⟩
                            · subst fi2; subst a1; subst a2
                              by_cases hfz : ∃ u ∈ (fanSpecs fi1).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi1).v ∧
                                  FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hfa_up fi1 hwv hfz])⟩
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_neg2 hp2 hv2 (by simp [evalAsymVar2, hfz])⟩
                          · simp at hst
                        · -- `(varR1 a1, varR1 a2)`
                          rename_i a1 a2
                          cases b1 <;> cases b2
                          · simp at hst
                          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                            obtain ⟨⟨hz1, hz3⟩, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩ := hst
                            · subst a1; subst a2
                              by_cases hw1 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 w
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_pos2 hp2 hv2 (by simp [evalAsymVar2, isAncestor2_step hz1 hz3 (hpar_zw ▸ hw1)])⟩
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hw1])⟩
                            · subst a1; subst a2
                              by_cases hz1' : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 z
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_pos2 hp2 hv2 (by simp [evalAsymVar2, hpar_zw ▸ isAncestor2_of_ne_par hz1' hz1])⟩
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_neg2 hp1 hv1 (by simp [evalAsymVar2, hz1'])⟩
                          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hst
                            obtain ⟨⟨hz1, hz3⟩, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩ := hst
                            · subst a1; subst a2
                              by_cases hw1 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 w
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, isAncestor2_step hz1 hz3 (hpar_zw ▸ hw1)])⟩
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_neg2 hp2 hv2 (by simp [evalAsymVar2, hw1])⟩
                            · subst a1; subst a2
                              by_cases hz1' : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 z
                              · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                                  litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hpar_zw ▸ isAncestor2_of_ne_par hz1' hz1])⟩
                              · exact ⟨l2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                                  litTrue_of_neg2 hp2 hv2 (by simp [evalAsymVar2, hz1'])⟩
                          · simp at hst
            | false =>
              -- Mode A `ovl_edge2`!
              simp only [hst, Bool.false_eq_true, ↓reduceIte] at hchk
              split_ifs at hchk with hz3
              cases rest with
              | nil => simp at hchk
              | cons l1 tail =>
                generalize hp1 : Nat.beq (l1 % 2) 0 = b1
                cases hv1 : varOf (l1 / 2) with
                | none => cases b1 <;> simp [hp1, hv1] at hchk
                | some av1 =>
                  simp only [hp1, hv1] at hchk
                  cases av1 with
                  | varD r2' z' =>
                    cases b1
                    · simp at hchk
                    · cases hew : edgeWLo z w with
                      | none => simp [hew] at hchk
                      | some ws =>
                        cases hpt : parseEdgeTail2 varOf z tail with
                        | none => simp [hew, hpt] at hchk
                        | some p =>
                          obtain ⟨ins, outs⟩ := p
                          simp only [hew, hpt] at hchk
                          split_ifs at hchk with hrz
                          simp only [Bool.and_eq_true, beq_iff_eq] at hrz
                          obtain ⟨hr2_eq, hz_eq⟩ := hrz
                          subst r2'; subst z'
                          by_contra hcl_false
                          have hl1_false : ¬ LitTrue ν l1 := fun h =>
                            hcl_false ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
                          have hoff : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par z r2 := fun hanc =>
                            hl1_false (litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hanc]))
                          have htail_false : ∀ l ∈ tail, ¬ LitTrue ν l := fun l hl ht =>
                            hcl_false ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl), ht⟩
                          obtain ⟨hins_anc, houts_anc⟩ := parseEdgeTail2_false hpt htail_false
                          have hdisj : ¬ ∃ u ∈ ins, u ∈ outs := by
                            rintro ⟨u, hi, ho⟩; exact houts_anc u ho (hins_anc u hi)
                          have hdisj_b : (ins.any fun u => outs.contains u) = false := by
                            cases hc : ins.any (fun u => outs.contains u)
                            · rfl
                            · rw [List.any_eq_true] at hc
                              obtain ⟨u, hu, ho⟩ := hc
                              exact absurd ⟨u, hu, List.contains_iff_mem.mp ho⟩ hdisj
                          simp only [hdisj_b, Bool.not_false, Bool.not_true, Bool.false_or,
                            decide_eq_true_eq] at hchk
                          have hnr : C.nRim = 3 := ht.1
                          have hac_nr : ac.C.nRim = 3 := ht.1
                          have hz3' : 3 ≤ z.val := of_decide_eq_true hz3
                          apply hnoA
                          refine ⟨z, hz3', hoff, ?_⟩
                          set S := (ac.subtree (parRim C par) z).erase z
                          have hS_int : ∀ u ∈ S, 3 ≤ u.val ∧ u ≠ z := fun u hu => by
                            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
                            have hint := ac.mem_subtree_interior (by omega : ac.C.nRim ≤ z.val) hmem
                            exact ⟨by omega, hne⟩
                          have hsub_iff := fun u => mem_subtree_parRim_iff_offBridge ac ht hz3' hoff u
                          have hins_in : ∀ u ∈ ins, 3 ≤ u.val → u ≠ z → u ∈ S := fun u hu _ hne =>
                            Finset.mem_erase.mpr ⟨hne, (hsub_iff u).mpr (hins_anc u hu)⟩
                          have houts_out : ∀ u ∈ outs, 3 ≤ u.val → u ≠ z → u ∉ S := fun u hu _ _ hmem =>
                            houts_anc u hu ((hsub_iff u).mp (Finset.mem_erase.mp hmem).2)
                          have hpar_rim_z : parRim C par z = w :=
                            (parRim_int par (by omega : C.nRim ≤ z.val)).trans hpar_zw
                          have hsc_eq : ac.edgeScoreLin (parRim C par) z =
                              (∑ u ∈ S, (RawRat.mul (kapR u) (dot2AnisoRaw A B (sub2Raw (PR u) (PR z)) (sub2Raw (PR w) (PR z)))).toR) /
                                (Real.sqrt A * Real.sqrt B) := by
                            unfold AsymptoticCap.edgeScoreLin
                            rw [hpar_rim_z]
                            have hterm_self : ac.kappa z * inner ℝ (ac.P z - ac.P z) (ac.P w - ac.P z) = 0 := by simp
                            rw [← Finset.add_sum_erase _ _ (ac.self_mem_subtree (parRim C par) z),
                              hterm_self, zero_add, Finset.sum_div]
                            refine Finset.sum_congr rfl fun u hu => ?_
                            have hu_int : C.nRim ≤ u.val := by have := (hS_int u hu).1; omega
                            rw [kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap hu_int]
                            have hdot : inner ℝ (ac.P u - ac.P z) (ac.P w - ac.P z) =
                                (dot2AnisoRaw A B (sub2Raw (PR u) (PR z)) (sub2Raw (PR w) (PR z))).toR := by
                              rw [e2_inner, dot2AnisoRaw_toR A B
                                (Nat.mul_pos (hden' u).1 (hden' z).1) (Nat.mul_pos (hden' u).2.1 (hden' z).2.1)
                                (Nat.mul_pos (hden' w).1 (hden' z).1) (Nat.mul_pos (hden' w).2.1 (hden' z).2.1)]
                              simp only [sub2Raw,
                                RawRat.toR_sub (hden' u).1 (hden' z).1, RawRat.toR_sub (hden' u).2.1 (hden' z).2.1,
                                RawRat.toR_sub (hden' w).1 (hden' z).1, RawRat.toR_sub (hden' w).2.1 (hden' z).2.1,
                                ac, ofAnisoRatCap, anisoRawToE2,
                                PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one]
                              have hsqA : Real.sqrt A * Real.sqrt A = (A : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg A)
                              have hsqB : Real.sqrt B * Real.sqrt B = (B : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg B)
                              calc (Real.sqrt A * (PR u).1.toR - Real.sqrt A * (PR z).1.toR) *
                                    (Real.sqrt A * (PR w).1.toR - Real.sqrt A * (PR z).1.toR) +
                                   (Real.sqrt B * (PR u).2.toR - Real.sqrt B * (PR z).2.toR) *
                                    (Real.sqrt B * (PR w).2.toR - Real.sqrt B * (PR z).2.toR)
                                  = (Real.sqrt A * Real.sqrt A) * ((PR u).1.toR - (PR z).1.toR) * ((PR w).1.toR - (PR z).1.toR) +
                                    (Real.sqrt B * Real.sqrt B) * ((PR u).2.toR - (PR z).2.toR) * ((PR w).2.toR - (PR z).2.toR) := by ring
                                _ = (A : ℝ) * ((PR u).1.toR - (PR z).1.toR) * ((PR w).1.toR - (PR z).1.toR) +
                                    (B : ℝ) * ((PR u).2.toR - (PR z).2.toR) * ((PR w).2.toR - (PR z).2.toR) := by rw [hsqA, hsqB]
                            rw [hdot, RawRat.toR_mul, div_mul_eq_mul_div]
                          rw [hsc_eq]
                          have hsAB : 0 < Real.sqrt A * Real.sqrt B :=
                            mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB))
                          apply div_pos _ hsAB
                          have hge := minSetScoreInt_le_sum2 z S ws ins outs hS_int hins_in houts_out
                            (fun u => (RawRat.mul (kapR u) (dot2AnisoRaw A B (sub2Raw (PR u) (PR z)) (sub2Raw (PR w) (PR z)))).toR)
                            edgeScale hscale_pos (fun u hu3 hune =>
                              RawRat.leB_sound ((hedgeW z w ws hew).2 u (by omega) hune))
                          have hpos_sc : (0 : ℝ) < (minSetScoreInt C.n 3 z ws ins outs : ℝ) / (edgeScale : ℝ) :=
                            div_pos (by exact_mod_cast hchk) (Nat.cast_pos.mpr hscale_pos)
                          exact lt_of_lt_of_le hpos_sc hge
                  | _ => cases b1 <;> simp at hchk
          · exact ⟨l0, List.mem_cons_self .., litTrue_of_neg2 hp0 hv0 (by simp [evalAsymVar2, hpar_zw])⟩
        · -- `l0 = +P(z, w)`: either `struct_P_alo` OR one of `subCaps`!
          simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
            List.any_eq_true] at hchk
          rcases hchk with ⟨⟨hz1, hz3⟩, halo⟩ | ⟨edges, hedges, hsub_all⟩
          · have hadj := h2p.2.2.1 z hz1 hz3
            have hmem_nb : par z ∈ nbrs z :=
              ((nbrs_mem_iff (ac := ac) hnbrs z).2 (par z)).mpr ((ac.mem_nbrsFinset z (par z)).mpr hadj)
            obtain ⟨l, hl, hp, hm⟩ := halo (par z) hmem_nb
            cases hv : varOf (l / 2) with
            | none => simp [hv] at hm
            | some av =>
              cases av with
              | varP z' w' =>
                simp only [hv, Bool.and_eq_true, beq_iff_eq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                exact ⟨l, hl, litTrue_of_pos2 hp hv (by simp [evalAsymVar2])⟩
              | _ => simp [hv] at hm
          · obtain ⟨e, he, hpe⟩ := hSubEntry edges hedges
            obtain ⟨l, hl, hp, hm⟩ := hsub_all e he
            cases hv : varOf (l / 2) with
            | none => simp [hv] at hm
            | some av =>
              cases av with
              | varP z' w' =>
                simp only [hv, Bool.and_eq_true, beq_iff_eq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                exact ⟨l, hl, litTrue_of_pos2 hp hv (by simp [evalAsymVar2, hpe])⟩
              | _ => simp [hv] at hm
      | varPA fi =>
        cases b0
        · simp at hchk
        · -- `ovl_fan2`: `+PA(fi) ∨ +FA(fi, r2) ∨ tail`
          cases rest with
          | nil => simp at hchk
          | cons l1 tail =>
            generalize hp1 : Nat.beq (l1 % 2) 0 = b1
            cases hv1 : varOf (l1 / 2) with
            | none => cases b1 <;> simp [hp1, hv1] at hchk
            | some av1 =>
              simp only [hp1, hv1] at hchk
              cases av1 with
              | varFA fi' z' =>
                cases b1
                · simp at hchk
                · cases hpt : parseFanTail2 varOf fi tail with
                  | none => simp [hpt] at hchk
                  | some p =>
                    obtain ⟨ins, outs⟩ := p
                    simp only [hpt] at hchk
                    split_ifs at hchk with hfz
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hfz
                      obtain ⟨hfi_eq, hz_eq⟩ := hfz
                      subst fi'; subst z'
                      by_contra hcl_false
                      have hl0_false : ¬ LitTrue ν l0 := fun h => hcl_false ⟨l0, List.mem_cons_self .., h⟩
                      have hl1_false : ¬ LitTrue ν l1 := fun h =>
                        hcl_false ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
                      have hpa : par (fanSpecs fi).v ∉ (fanSpecs fi).arc := fun hmem =>
                        hl0_false (litTrue_of_pos2 hp0 hv0 (by simp [evalAsymVar2, hmem]))
                      have hfa_r2 : ¬ ∃ u ∈ (fanSpecs fi).arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = (fanSpecs fi).v ∧
                          FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u r2 := fun hex =>
                        hl1_false (litTrue_of_pos2 hp1 hv1 (by simp [evalAsymVar2, hex]))
                      have htail_false : ∀ l ∈ tail, ¬ LitTrue ν l := fun l hl hlt =>
                        hcl_false ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl), hlt⟩
                      obtain ⟨hins_fa, houts_fa⟩ := parseFanTail2_false hpt htail_false
                      let fs := fanSpecs fi
                      let S_A : Finset (Fin C.n) := Finset.univ.filter fun z =>
                        ∃ u ∈ fs.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = fs.v ∧
                          FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u z
                      have hdisj : ¬ ∃ z ∈ ins, z ∈ outs := by
                        rintro ⟨z, hi, ho⟩; exact houts_fa z ho (hins_fa z hi)
                      have hdisj_b : (ins.any fun z => outs.contains z) = false := by
                        cases hc : ins.any (fun z => outs.contains z)
                        · rfl
                        · rw [List.any_eq_true] at hc
                          obtain ⟨z, hz, ho⟩ := hc
                          exact absurd ⟨z, hz, List.contains_iff_mem.mp ho⟩ hdisj
                      simp only [hdisj_b, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                        decide_eq_true_eq] at hchk
                      let spec := buildVertexFanSpec2 (hA := hA) (hB := hB) (hden := hden) (hdist := hdist)
                        (hpos := hpos) (hfdist := hfdist) (hshared := hshared) (hopp := hopp)
                        hnbrs hleftF fs (hfanSpecs fi)
                      apply hnoB
                      refine ⟨spec, hpa, hfa_r2, ?_⟩
                      have hfs_chk := hfanSpecs fi
                      unfold checkFanSpecData at hfs_chk
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hfs_chk
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv_int, _, hfs_sc_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdet12_raw⟩, _⟩, _⟩, hc_lo⟩ := hfs_chk
                      let rayOf : Fin 4 → E2 := fun k => anisoRawToE2 A B (fs.coneRayRaw PR k)
                      have hray_mem : ∀ k : Fin 4, rayOf k ∈ spec.coneRays := by
                        intro k
                        have hsub_eq : ∀ a b : Fin C.n,
                            anisoRawToE2 A B (sub2Raw (PR a) (PR b)) = ac.P a - ac.P b := by
                          intro a b; apply e2_ext <;>
                            simp only [anisoRawToE2, sub2Raw,
                              RawRat.toR_sub (hden' a).1 (hden' b).1, RawRat.toR_sub (hden' a).2.1 (hden' b).2.1,
                              ac, ofAnisoRatCap, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one] <;> ring
                        simp only [AsymptoticCap.VertexFanSpec.coneRays, List.mem_cons, List.not_mem_nil, or_false]
                        have hneg : ∀ x y : E2, x - y = -(y - x) := fun x y => by abel
                        fin_cases k
                        · left; exact hsub_eq _ _
                        · right; left; exact hsub_eq _ _
                        · right; right; left; exact (hsub_eq _ _).trans (hneg _ _)
                        · right; right; right; exact (hsub_eq _ _).trans (hneg _ _)
                      have hray_den : ∀ k : Fin 4, 0 < (fs.coneRayRaw PR k).1.2 ∧ 0 < (fs.coneRayRaw PR k).2.2 := by
                        intro k; fin_cases k <;>
                          exact ⟨Nat.mul_pos (hden' _).1 (hden' _).1, Nat.mul_pos (hden' _).2.1 (hden' _).2.1⟩
                      -- Every `u ∈ fs.arc` with `u ≠ r1, u ≠ r3, par u = fs.v` has `3 ≤ u.val` and is off-bridge!
                      have hu_int_off : ∀ u ∈ fs.arc, u ≠ r1 → u ≠ r3 → par u = fs.v →
                          3 ≤ u.val ∧ ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u r2 := by
                        intro u hu hu1 hu3 hpu
                        have hoff_u : ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u r2 :=
                          fun hanc => hfa_r2 ⟨u, hu, hu1, hu3, hpu, hanc⟩
                        have hu3_ge : 3 ≤ u.val := by
                          by_contra hlt
                          rcases (isRimTriple_mem_iff ht u).mp (Nat.lt_of_not_le hlt) with rfl | rfl | rfl
                          · exact hu1 rfl
                          · exact hoff_u Relation.ReflTransGen.refl
                          · exact hu3 rfl
                        exact ⟨hu3_ge, hoff_u⟩
                      have hdisp_eq : spec.disp (parRim C par) = rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v)) := by
                        have hparv_eq : parRim C par fs.v = par fs.v := parRim_int par hv_int
                        have hdisp_arc : spec.disp (parRim C par) = (fs.arc.map (ac.spokeMoment (parRim C par) fs.v)).sum := by
                          unfold AsymptoticCap.VertexFanSpec.disp
                          have hpa' : par fs.v ∉ fs.arc := hpa
                          change (if parRim C par fs.v ∈ fs.arc then _ else
                            (fs.arc.map (ac.spokeMoment (parRim C par) fs.v)).sum) = _
                          rw [hparv_eq]; simp only [hpa', ↓reduceIte]
                        rw [hdisp_arc]
                        have hnd_arc : fs.arc.Nodup := (List.nodup_append.mp spec.hall_nodup).1
                        let U_A : Finset (Fin C.n) := fs.arc.toFinset.filter fun u => parRim C par u = fs.v ∧ C.nRim ≤ u.val
                        have hlist_sum : (fs.arc.map (ac.spokeMoment (parRim C par) fs.v)).sum =
                            ∑ u ∈ fs.arc.toFinset, ac.spokeMoment (parRim C par) fs.v u :=
                          (List.sum_toFinset (ac.spokeMoment (parRim C par) fs.v) hnd_arc).symm
                        have hsum_arc : (fs.arc.map (ac.spokeMoment (parRim C par) fs.v)).sum =
                            rot90 (∑ u ∈ U_A, ∑ z ∈ ac.subtree (parRim C par) u, ac.kappa z • (ac.P z - ac.P fs.v)) := by
                          rw [hlist_sum, rot90_sum, Finset.sum_filter]
                          refine Finset.sum_congr rfl fun u _ => ?_
                          unfold AsymptoticCap.spokeMoment
                          split_ifs with h1 h2 h2
                          · rfl
                          · exact absurd ⟨h1.1, h1.2⟩ h2
                          · exact absurd ⟨h2.1, h2.2⟩ h1
                          · rfl
                        rw [hsum_arc]; congr 1
                        have hdisj_sub : (U_A : Set (Fin C.n)).PairwiseDisjoint (fun u => (ac.subtree (parRim C par) u : Finset (Fin C.n))) := by
                          intro u1 hu1 u2 hu2 hne
                          dsimp only [Function.onFun]
                          rw [Finset.disjoint_left]
                          intro z hz1 hz2
                          obtain ⟨hu1_a, hpu1_r, hu1_i⟩ := Finset.mem_filter.mp hu1
                          obtain ⟨hu2_a, hpu2_r, hu2_i⟩ := Finset.mem_filter.mp hu2
                          have hpu1 : par u1 = fs.v := (parRim_int par hu1_i).symm.trans hpu1_r
                          have hpu2 : par u2 = fs.v := (parRim_int par hu2_i).symm.trans hpu2_r
                          have hu1_1 : u1 ≠ r1 := fun e => by subst e; have := ht.2.1; omega
                          have hu1_3 : u1 ≠ r3 := fun e => by subst e; have := ht.2.2.2.1; omega
                          have hu2_1 : u2 ≠ r1 := fun e => by subst e; have := ht.2.1; omega
                          have hu2_3 : u2 ≠ r3 := fun e => by subst e; have := ht.2.2.2.1; omega
                          have hoff1 := (hu_int_off u1 (List.mem_toFinset.mp hu1_a) hu1_1 hu1_3 hpu1).2
                          have hoff2 := (hu_int_off u2 (List.mem_toFinset.mp hu2_a) hu2_1 hu2_3 hpu2).2
                          exact hne (isAncestor2_unique_child h2p hu1_1 hu1_3 hu2_1 hu2_3 hpu1 hpu2
                            ((mem_subtree_parRim_iff_offBridge ac ht (by omega) hoff1 z).mp hz1)
                            ((mem_subtree_parRim_iff_offBridge ac ht (by omega) hoff2 z).mp hz2))
                        have hbi : U_A.biUnion (fun u => (ac.subtree (parRim C par) u : Finset (Fin C.n))) = S_A := by
                          let subF : Fin C.n → Finset (Fin C.n) := fun u => ac.subtree (parRim C par) u
                          change U_A.biUnion subF = S_A
                          apply Finset.ext; intro z
                          rw [Finset.mem_biUnion]
                          dsimp only [S_A]
                          rw [Finset.mem_filter]
                          constructor
                          · rintro ⟨u, huU, hsub⟩
                            obtain ⟨hu_a, hpu_r, hu_i⟩ := Finset.mem_filter.mp huU
                            rw [List.mem_toFinset] at hu_a
                            have hpu : par u = fs.v := (parRim_int par hu_i).symm.trans hpu_r
                            have hu1 : u ≠ r1 := fun e => by subst e; have := ht.2.1; omega
                            have hu3 : u ≠ r3 := fun e => by subst e; have := ht.2.2.2.1; omega
                            have hoff_u := (hu_int_off u hu_a hu1 hu3 hpu).2
                            exact ⟨Finset.mem_univ z, u, hu_a, hu1, hu3, hpu,
                              (mem_subtree_parRim_iff_offBridge ac ht (by omega) hoff_u z).mp hsub⟩
                          · rintro ⟨_, u, hu_a, hu1, hu3, hpu, hanc⟩
                            obtain ⟨hu3_ge, hoff_u⟩ := hu_int_off u hu_a hu1 hu3 hpu
                            exact ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_a,
                              (parRim_int par (by omega)).trans hpu, by omega⟩,
                              (mem_subtree_parRim_iff_offBridge ac ht hu3_ge hoff_u z).mpr hanc⟩
                        rw [← Finset.sum_biUnion hdisj_sub, hbi]; rfl
                      have hS_A_int : ∀ z ∈ S_A, 3 ≤ z.val ∧ z ≠ fs.v := by
                        intro z hz
                        have hnr : C.nRim = 3 := ht.1
                        have hac_nr : ac.C.nRim = 3 := ht.1
                        obtain ⟨u, hu_a, hu1, hu3, hpu, hanc⟩ := (Finset.mem_filter.mp hz).2
                        obtain ⟨hu3_ge, hoff_u⟩ := hu_int_off u hu_a hu1 hu3 hpu
                        have hz_sub := (mem_subtree_parRim_iff_offBridge ac ht hu3_ge hoff_u z).mpr hanc
                        have hz_i := ac.mem_subtree_interior (by omega : ac.C.nRim ≤ u.val) hz_sub
                        refine ⟨by omega, ?_⟩
                        intro hzv; subst hzv
                        have hd1 := isAncestor2_depth_le h2p hanc
                        have hd2 := twoPieceDepth_par h2p hu1 hu3
                        rw [hpu] at hd2; omega
                      have hins_in : ∀ z ∈ ins, 3 ≤ z.val → z ≠ fs.v → z ∈ S_A := fun z hz _ _ =>
                        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hins_fa z hz⟩
                      have houts_out : ∀ z ∈ outs, 3 ≤ z.val → z ≠ fs.v → z ∉ S_A := fun z hz _ _ hmem =>
                        houts_fa z hz (Finset.mem_filter.mp hmem).2
                      have hsAB : 0 < Real.sqrt A * Real.sqrt B :=
                        mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hA)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB))
                      have hinner_ray : ∀ (rk : Fin 4) (z : Fin C.n),
                          inner ℝ (rayOf rk) (ac.P z - ac.P fs.v) =
                            (dot2AnisoRaw A B (fs.coneRayRaw PR rk) (sub2Raw (PR z) (PR fs.v))).toR := by
                        intro rk z
                        rw [e2_inner, dot2AnisoRaw_toR A B (hray_den rk).1 (hray_den rk).2
                          (Nat.mul_pos (hden' z).1 (hden' fs.v).1) (Nat.mul_pos (hden' z).2.1 (hden' fs.v).2.1)]
                        simp only [rayOf, sub2Raw,
                          RawRat.toR_sub (hden' z).1 (hden' fs.v).1, RawRat.toR_sub (hden' z).2.1 (hden' fs.v).2.1,
                          ac, ofAnisoRatCap, anisoRawToE2,
                          PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one]
                        have hsqA : Real.sqrt A * Real.sqrt A = (A : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg A)
                        have hsqB : Real.sqrt B * Real.sqrt B = (B : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg B)
                        calc (Real.sqrt A * (fs.coneRayRaw PR rk).1.toR) *
                              (Real.sqrt A * (PR z).1.toR - Real.sqrt A * (PR fs.v).1.toR) +
                             (Real.sqrt B * (fs.coneRayRaw PR rk).2.toR) *
                              (Real.sqrt B * (PR z).2.toR - Real.sqrt B * (PR fs.v).2.toR)
                            = (Real.sqrt A * Real.sqrt A) * (fs.coneRayRaw PR rk).1.toR * ((PR z).1.toR - (PR fs.v).1.toR) +
                              (Real.sqrt B * Real.sqrt B) * (fs.coneRayRaw PR rk).2.toR * ((PR z).2.toR - (PR fs.v).2.toR) := by ring
                          _ = (A : ℝ) * (fs.coneRayRaw PR rk).1.toR * ((PR z).1.toR - (PR fs.v).1.toR) +
                              (B : ℝ) * (fs.coneRayRaw PR rk).2.toR * ((PR z).2.toR - (PR fs.v).2.toR) := by rw [hsqA, hsqB]
                      refine ⟨rayOf fs.r1Idx, hray_mem fs.r1Idx, rayOf fs.r2Idx, hray_mem fs.r2Idx, ?_, ?_, ?_⟩
                      · have hpos12 := RawRat.pos_sound hdet12_raw
                        rw [det2Raw0_toR (hray_den fs.r1Idx).1 (hray_den fs.r1Idx).2
                          (hray_den fs.r2Idx).1 (hray_den fs.r2Idx).2] at hpos12
                        rw [det2_zero_eq]
                        simp only [rayOf, anisoRawToE2, mkE2_apply_zero, mkE2_apply_one]
                        have hfac : (Real.sqrt A * (fs.coneRayRaw PR fs.r1Idx).1.toR) *
                            (Real.sqrt B * (fs.coneRayRaw PR fs.r2Idx).2.toR) -
                            (Real.sqrt B * (fs.coneRayRaw PR fs.r1Idx).2.toR) *
                            (Real.sqrt A * (fs.coneRayRaw PR fs.r2Idx).1.toR) =
                            (Real.sqrt A * Real.sqrt B) *
                            ((fs.coneRayRaw PR fs.r1Idx).1.toR * (fs.coneRayRaw PR fs.r2Idx).2.toR -
                             (fs.coneRayRaw PR fs.r1Idx).2.toR * (fs.coneRayRaw PR fs.r2Idx).1.toR) := by ring
                        rw [hfac]; exact mul_pos hsAB hpos12
                      · rw [hdisp_eq, det2_zero_rot90, inner_sum]
                        have hcongr : ∀ z ∈ S_A,
                            inner ℝ (rayOf fs.r1Idx) (ac.kappa z • (ac.P z - ac.P fs.v)) =
                              (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r1Idx) (sub2Raw (PR z) (PR fs.v)))).toR /
                                (Real.sqrt A * Real.sqrt B) := by
                          intro z hz
                          rw [real_inner_smul_right, hinner_ray fs.r1Idx z,
                            kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap (by have := (hS_A_int z hz).1; omega),
                            RawRat.toR_mul, div_mul_eq_mul_div]
                        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
                        apply div_pos _ hsAB
                        have hge := minSetScoreInt_le_sum2 fs.v S_A fs.c1Lo ins outs hS_A_int hins_in houts_out
                          (fun z => (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r1Idx) (sub2Raw (PR z) (PR fs.v)))).toR)
                          fs.fanScale hfs_sc_pos (fun z hz3 hzne => by
                            have hc := hc_lo z (List.mem_finRange z)
                            have hcond : (decide (z.val < C.nRim) || z == (fanSpecs fi).v) = false := by
                              simp [Nat.not_lt.mpr (by omega : C.nRim ≤ z.val), hzne, fs]
                            simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
                            exact RawRat.leB_sound hc.1)
                        have hpos_sc : (0 : ℝ) < (minSetScoreInt C.n 3 fs.v fs.c1Lo ins outs : ℝ) / (fs.fanScale : ℝ) :=
                          div_pos (by exact_mod_cast hchk.1) (Nat.cast_pos.mpr hfs_sc_pos)
                        exact lt_of_lt_of_le hpos_sc hge
                      · rw [hdisp_eq]
                        have hanti : det2 0 (rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v))) (rayOf fs.r2Idx) =
                            -det2 0 (rayOf fs.r2Idx) (rot90 (∑ z ∈ S_A, ac.kappa z • (ac.P z - ac.P fs.v))) := by
                          simp [det2_zero_eq]; ring
                        rw [hanti, det2_zero_rot90, inner_sum, ← Finset.sum_neg_distrib]
                        have hcongr : ∀ z ∈ S_A,
                            -(inner ℝ (rayOf fs.r2Idx) (ac.kappa z • (ac.P z - ac.P fs.v))) =
                              (RawRat.neg (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r2Idx) (sub2Raw (PR z) (PR fs.v))))).toR /
                                (Real.sqrt A * Real.sqrt B) := by
                          intro z hz
                          rw [real_inner_smul_right, hinner_ray fs.r2Idx z,
                            kappa_ofAnisoRatCap gradR nbrs leftF kapR kapDen hgrad hnbrs hleftF hkap (by have := (hS_A_int z hz).1; omega),
                            RawRat.toR_neg, RawRat.toR_mul, div_mul_eq_mul_div, neg_div]
                        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
                        apply div_pos _ hsAB
                        have hge := minSetScoreInt_le_sum2 fs.v S_A fs.c2Lo ins outs hS_A_int hins_in houts_out
                          (fun z => (RawRat.neg (RawRat.mul (kapR z) (dot2AnisoRaw A B (fs.coneRayRaw PR fs.r2Idx) (sub2Raw (PR z) (PR fs.v))))).toR)
                          fs.fanScale hfs_sc_pos (fun z hz3 hzne => by
                            have hc := hc_lo z (List.mem_finRange z)
                            have hcond : (decide (z.val < C.nRim) || z == (fanSpecs fi).v) = false := by
                              simp [Nat.not_lt.mpr (by omega : C.nRim ≤ z.val), hzne, fs]
                            simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
                            exact RawRat.leB_sound hc.2)
                        have hpos_sc : (0 : ℝ) < (minSetScoreInt C.n 3 fs.v fs.c2Lo ins outs : ℝ) / (fs.fanScale : ℝ) :=
                          div_pos (by exact_mod_cast hchk.2) (Nat.cast_pos.mpr hfs_sc_pos)
                        exact lt_of_lt_of_le hpos_sc hge
              | _ => cases b1 <;> simp at hchk

theorem checkOrigRange2_sound {A B edgeScale nFans : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (r1 r2 r3 : Fin C.n) (ht : IsRimTriple C r1 r2 r3)
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar2 C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (subCaps : List (List (Fin C.n × Fin C.n)))
    (clauseDB : ℕ → ℕ)
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hscale_pos : 0 < edgeScale)
    (hedgeW : ∀ (x y : Fin C.n) (ws : List ℤ), edgeWLo x y = some ws →
      ws.length = C.n ∧ ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true)
    (hfanSpecs : ∀ fi : Fin nFans, checkFanSpecData A B C PR kapR nbrs leftF (fanSpecs fi) = true)
    {par : Fin C.n → Fin C.n}
    (h2p : IsTwoPieceForest C r1 r2 r3 par)
    (hr1_r2 : FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par r1 r2)
    (hSubEntry : ∀ edges ∈ subCaps, ∃ e ∈ edges, par e.1 = e.2)
    (hnoA : ¬ ∃ x : Fin C.n, 3 ≤ x.val ∧
      ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par x r2 ∧
      0 < (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).edgeScoreLin (parRim C par) x)
    (hnoB : ¬ ∃ spec : (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec,
      par spec.v ∉ spec.arc ∧
      (¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin C.n)) par u r2) ∧
      spec.HasOverlapCone (parRim C par)) :
    ∀ (count start : ℕ),
      checkOrigRange2 C r1 r2 r3 nbrs fanSpecs varOf edgeWLo subCaps clauseDB start count = true →
      ∀ j, start ≤ j → j < start + count →
        ClauseTrue (valOfAsymForest2 C r1 r3 fanSpecs varOf par) (clauseOf clauseDB j) := by
  intro count
  induction count with
  | zero => intro start _ j h1 h2; omega
  | succ count ih =>
    intro start hc j h1 h2
    change (checkOrigClauseAuto2 C r1 r2 r3 nbrs fanSpecs varOf edgeWLo subCaps (clauseOf clauseDB start) &&
      checkOrigRange2 C r1 r2 r3 nbrs fanSpecs varOf edgeWLo subCaps clauseDB (start + 1) count) = true at hc
    rw [Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact checkOrigClauseAuto2_sound r1 r2 r3 ht gradR nbrs leftF kapR kapDen fanSpecs varOf edgeWLo
        subCaps hgrad hnbrs hleftF hkap hscale_pos hedgeW hfanSpecs h2p hr1_r2 hSubEntry hnoA hnoB _ hc.1
    · exact ih (start + 1) hc.2 j (by omega) (by omega)

/-- **Master 2-Piece Chunked LRAT Refutation Theorem:**
Connects `checkOrigRange2_sound` + sub-cap entry lemmas + chunked `checkR` replay + `hEmpty`
directly to `twoPiece_no_nonoverlapping_of_witness`! Note: adds `hr1_r2` directly into the
conclusion (since `exists_twoPiece_parent_of_bridge` ALWAYS yields `IsAncestor {r1, r3} par r1 r2`). -/
theorem twoPiece_no_nonoverlapping_of_chunked_lrat (ac : AsymptoticCap)
    (F : CapFrame) (r1 r2 r3 : Fin ac.C.n) (ht : IsRimTriple ac.C r1 r2 r3)
    (val : (Fin ac.C.n → Fin ac.C.n) → Nat → Bool)
    (clauseDB : Nat → Nat) (nOrig nTotal : Nat) (hnTotal : 0 < nTotal)
    (hOrig : ∀ par : Fin ac.C.n → Fin ac.C.n,
      IsTwoPieceForest ac.C r1 r2 r3 par →
      FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par r1 r2 →
      (¬ ∃ x : Fin ac.C.n, 3 ≤ x.val ∧
        ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2 ∧
        0 < ac.edgeScoreLin (parRim ac.C par) x) →
      (¬ ∃ spec : ac.VertexFanSpec,
        ((par spec.v ∉ spec.arc ∧
          ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
            FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2) ∨
         (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par spec.v r2 ∧
          ¬ ∃ u : Fin ac.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
            FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2)) ∧
        spec.HasOverlapCone (parRim ac.C par)) →
      ∀ j < nOrig, ClauseTrue (val par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : Nat → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (φ : Finset E3 → E3 → E2),
        IsDevelopment (ac.capFaceFinsets F s) φ →
        ¬ Overlaps (ac.capFaceFinsets F s) φ →
        ∀ (Fstar : Finset ac.C.EdgeIdx) (P_bridge : List ac.C.EdgeIdx) (par : Fin ac.C.n → Fin ac.C.n),
          IsTwoPieceForest ac.C r1 r2 r3 par →
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par r1 r2 →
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
  -- Wait: `twoPiece_no_nonoverlapping_of_witness` takes `∀ par, IsTwoPieceForest → ...`, whereas
  -- `hOrig` needs `IsAncestor {r1, r3} par r1 r2`. We handle `¬ IsAncestor {r1, r3} par r1 r2` trivially
  -- by passing the threshold per `par` only when `IsAncestor {r1, r3} par r1 r2`!
  -- Actually, if we prove the `per-par` step directly via `twoPiece_no_nonoverlapping_of_witness`?
  -- No, even cleaner: `hOrig` holds for all `par` with `hr1_r2`, and when `¬ hr1_r2` we have a trivial
  -- threshold `1`! Better yet, let's check if we even need `hr1_r2`: we just pass `1` when `¬ hr1_r2`!
  have hper : ∀ par : Fin ac.C.n → Fin ac.C.n, ∃ s_p : ℝ, 0 < s_p ∧
      (IsTwoPieceForest ac.C r1 r2 r3 par →
        FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par r1 r2 →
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
    by_cases hcond : IsTwoPieceForest ac.C r1 r2 r3 par ∧ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par r1 r2
    · -- Derive overlap witness from LRAT!
      have hwit : (∃ x : Fin ac.C.n, 3 ≤ x.val ∧
          ¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par x r2 ∧
          0 < ac.edgeScoreLin (parRim ac.C par) x) ∨
        (∃ spec : ac.VertexFanSpec,
          ((par spec.v ∉ spec.arc ∧
            ¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2) ∨
           (¬ FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par spec.v r2 ∧
            ¬ ∃ u : Fin ac.C.n, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin ac.C.n)) par u r2)) ∧
          spec.HasOverlapCone (parRim ac.C par)) := by
        by_contra hnone
        have hnot := not_or.mp hnone
        have h0 := hOrig par hcond.1 hcond.2 hnot.1 hnot.2
        have hlast := hReplay (val par) h0 (nTotal - 1) (by omega)
        rw [hEmpty] at hlast
        exact clauseTrue_nil hlast
      -- Feed this single-`par` witness via `twoPiece_no_nonoverlapping_of_witness`? Wait: apply per-par directly
      -- by calling `twoPiece_no_nonoverlapping_of_witness` on the indicator-or-trivial witness? No, `twoPiece_no_nonoverlapping_of_witness`
      -- requires `hwit` for ALL `par'`, so just prove `twoPiece_no_nonoverlapping_of_witness` directly for ONE `par`?
      -- Even better: `twoPiece_no_nonoverlapping_of_witness` only takes `hwit`, wait — if `¬ hr1_r2`, `par` CAN'T be
      -- satisfied by `hP_anc`? Actually we ALREADY have `modeA_frames_overlap_offBridge` and `modeB_frames_overlap_offBridge`
      -- in `TwoPiece.lean`, OR we can just pass `par' = par`? No, let's build the 20-line threshold right here!
      rcases hwit with ⟨x, hx, hoff, hscore⟩ | ⟨spec, hoffB, r₁, hr₁, r₂, hr₂, hd12, hd1D, hdD2⟩
      · refine ⟨ac.modeAThreshold (ac.edgeScoreLin (parRim ac.C par) x), ac.modeAThreshold_pos hscore, ?_⟩
        intro h2p _ s hs0 hs φ hdev hno Fstar P_bridge hFcard hFhinged hcompl hoff_reach hP_anc
        obtain ⟨fr, φ_comp, hno_comp, hsame_comp, hmatch⟩ :=
          exists_frames_of_two_piece ac F hs0 φ hdev hno Fstar par hFcard hFhinged hcompl
        have ht_le : s ^ 2 ≤ (ac.modeAThreshold (ac.edgeScoreLin (parRim ac.C par) x)) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hinter := modeA_frames_overlap_offBridge ac fr (sq_pos_of_pos hs0) ht h2p hx hoff hscore le_rfl ht_le
        have hx1 : x ≠ r1 := fun e => by subst e; have := ht.2.1; omega
        have hx3 : x ≠ r3 := fun e => by subst e; have := ht.2.2.2.1; omega
        have hxy : primalAdj ac.C.intEdges x (par x) := h2p.2.2.1 x hx1 hx3
        obtain ⟨k₀, hk₀⟩ := ac.exists_edgeIdx_of_primalAdj hxy
        have hk₀_notP : k₀ ∉ P_bridge := by
          intro hk₀P
          obtain ⟨x', hx'1, hx'3, hkx', hanc'⟩ := hP_anc k₀ hk₀P
          have hpair : (x = x' ∧ par x = par x') ∨ (x = par x' ∧ par x = x') := by
            rcases hk₀ with h1 | h1 <;> rcases hkx' with h2 | h2
            · left; exact Prod.mk.inj (h1.symm.trans h2)
            · right; exact Prod.mk.inj (h1.symm.trans h2)
            · right; have := h1.symm.trans h2; exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
            · left; have := h1.symm.trans h2; exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
          rcases hpair with ⟨rfl, _⟩ | ⟨heq1, heq2⟩
          · exact hoff hanc'
          · have h1 := twoPieceDepth_par h2p hx1 hx3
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
            hmatch R _ (Or.inl rfl), hmatch R _ (Or.inr (Or.inl rfl)), hmatch R _ (Or.inr (Or.inr rfl))]
        have htL : tile (φ_comp R) (ac.C.faceFinset (ac.pts F s) L) =
            convexHull ℝ ({fr.X L (ac.P ac.C.faces[L].1), fr.X L (ac.P ac.C.faces[L].2.1),
                           fr.X L (ac.P ac.C.faces[L].2.2)} : Set E2) := by
          rw [hcomp_RL, tile_triple (φ_comp L) (ac.C.faceFinset (ac.pts F s) L) _ _ _ rfl,
            hmatch L _ (Or.inl rfl), hmatch L _ (Or.inr (Or.inl rfl)), hmatch L _ (Or.inr (Or.inr rfl))]
        rw [htR, htL]; exact hinter
      · set m := min (det2 0 r₁ (spec.disp (parRim ac.C par))) (det2 0 (spec.disp (parRim ac.C par)) r₂)
        have hm : 0 < m := lt_min hd1D hdD2
        refine ⟨ac.modeBThreshold (det2 0 r₁ r₂) m, ac.modeBThreshold_pos hd12 hm, ?_⟩
        intro h2p _ s hs0 hs φ hdev hno Fstar P_bridge hFcard hFhinged hcompl hoff_reach hP_anc
        obtain ⟨fr, φ_comp, hno_comp, hsame_comp, hmatch⟩ :=
          exists_frames_of_two_piece ac F hs0 φ hdev hno Fstar par hFcard hFhinged hcompl
        have ht_le : s ^ 2 ≤ (ac.modeBThreshold (det2 0 r₁ r₂) m) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hcone : spec.HasOverlapConeMargin (parRim ac.C par) (det2 0 r₁ r₂) m :=
          ⟨r₁, hr₁, r₂, hr₂, le_rfl, min_le_left _ _, min_le_right _ _⟩
        have hinter := modeB_frames_overlap_offBridge ac fr (sq_pos_of_pos hs0) ht h2p spec hoffB hd12 hm hcone ht_le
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
            hmatch spec.fB _ (Or.inl rfl), hmatch spec.fB _ (Or.inr (Or.inl rfl)),
            hmatch spec.fB _ (Or.inr (Or.inr rfl))]
        have htA : tile (φ_comp spec.fB) (ac.C.faceFinset (ac.pts F s) spec.fA) =
            convexHull ℝ ({fr.X spec.fA (ac.P ac.C.faces[spec.fA].1),
                           fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.1),
                           fr.X spec.fA (ac.P ac.C.faces[spec.fA].2.2)} : Set E2) := by
          rw [hcomp_BA, tile_triple (φ_comp spec.fA) (ac.C.faceFinset (ac.pts F s) spec.fA) _ _ _ rfl,
            hmatch spec.fA _ (Or.inl rfl), hmatch spec.fA _ (Or.inr (Or.inl rfl)),
            hmatch spec.fA _ (Or.inr (Or.inr rfl))]
        rw [htB, htA]; exact hinter
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  let thresh : (Fin ac.C.n → Fin ac.C.n) → ℝ := fun par => (hper par).choose
  have hne : (Finset.univ : Finset (Fin ac.C.n → Fin ac.C.n)).Nonempty := ⟨id, Finset.mem_univ _⟩
  let s₀ : ℝ := Finset.univ.inf' hne thresh
  have hs₀ : 0 < s₀ := (Finset.lt_inf'_iff hne).mpr fun par _ => (hper par).choose_spec.1
  refine ⟨s₀, hs₀, fun s hs0 hs φ hdev hno Fstar P_bridge par h2p hr1 hFcard hFhinged hcompl hoff_reach hP_anc => ?_⟩
  exact (hper par).choose_spec.2 h2p hr1 hs0 (le_trans hs (Finset.inf'_le thresh (Finset.mem_univ par)))
    hdev hno Fstar P_bridge hFcard hFhinged hcompl hoff_reach hP_anc

/-! ## Section 4: `TriRimCap` Checker, 2-Cap Lens Partition, & Top-Level Assembly -/

/-- Pure-kernel check that a `CapComplex C` together with `rimFace : Fin 3 → Fin C.faces.length`
satisfies all axioms of `TriRimCap`. -/
@[expose] def checkTriRimCap (C : CapComplex) (rimFace : Fin 3 → Fin C.faces.length) : Bool :=
  (C.nRim == 3) &&
  if h3 : 3 ≤ C.n then
    (List.finRange 3).all (fun t =>
      let re := triRimEdge C.n h3 t
      !(C.intEdges.contains re) &&
      (List.finRange C.faces.length).all fun i =>
        (memFaceB re.1 C.faces[i] && memFaceB re.2 C.faces[i]) == (i == rimFace t)) &&
    (List.finRange C.faces.length).all (fun i =>
      let f := C.faces[i]
      (f.1 != f.2.1) && (f.1 != f.2.2) && (f.2.1 != f.2.2) &&
      (List.finRange C.n).all fun u =>
        (List.finRange C.n).all fun v =>
          if decide (u < v) && memFaceB u f && memFaceB v f then
            C.intEdges.contains (u, v) ||
            (List.finRange 3).any fun t => (u, v) == triRimEdge C.n h3 t
          else true)
  else false

/-- Construct a `TriRimCap` from `checkTriRimCap C rimFace = true` (definitionally preserves `toCapComplex = C`). -/
@[expose] def mkTriRimCap (C : CapComplex) (rimFace : Fin 3 → Fin C.faces.length)
    (h : checkTriRimCap C rimFace = true) : TriRimCap :=
  { toCapComplex := C
    nRim_eq := by
      unfold checkTriRimCap at h
      exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1
    rimFace := rimFace
    rimEdge_unique_face := fun t i => by
      have hnr : C.nRim = 3 := by
        unfold checkTriRimCap at h; exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1
      have h3 : 3 ≤ C.n := by have := C.nRim_ge; have := C.nRim_le; omega
      unfold checkTriRimCap at h
      simp only [h3, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true', bne_iff_ne] at h
      have hmemFace_iff : ∀ (v : Fin C.n) (f : Fin C.n × Fin C.n × Fin C.n),
          memFaceB v f = true ↔ memFace v f := by
        intro v f; unfold memFaceB memFace; simp only [Bool.or_eq_true, beq_iff_eq]; tauto
      have ht := (h.2.1 t (List.mem_finRange t)).2 i (List.mem_finRange i)
      constructor
      · intro he
        have hb : (memFaceB (triRimEdge C.n h3 t).1 C.faces[i] && memFaceB (triRimEdge C.n h3 t).2 C.faces[i]) = true := by
          rw [Bool.and_eq_true, hmemFace_iff, hmemFace_iff]; exact he
        rw [hb] at ht; exact beq_iff_eq.mp ht.symm
      · intro heq
        have hb : (i == rimFace t) = true := beq_iff_eq.mpr heq
        rw [hb] at ht
        have := (Bool.and_eq_true _ _).mp ht
        exact ⟨(hmemFace_iff _ _).mp this.1, (hmemFace_iff _ _).mp this.2⟩
    rimEdge_not_int := fun t hmem => by
      have hnr : C.nRim = 3 := by
        unfold checkTriRimCap at h; exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1
      have h3 : 3 ≤ C.n := by have := C.nRim_ge; have := C.nRim_le; omega
      unfold checkTriRimCap at h
      simp only [h3, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true', bne_iff_ne] at h
      have hfalse := (h.2.1 t (List.mem_finRange t)).1
      rw [List.contains_iff_mem.mpr hmem] at hfalse; cases hfalse
    face_nodup := fun i => by
      have hnr : C.nRim = 3 := by
        unfold checkTriRimCap at h; exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1
      have h3 : 3 ≤ C.n := by have := C.nRim_ge; have := C.nRim_le; omega
      unfold checkTriRimCap at h
      simp only [h3, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true', bne_iff_ne] at h
      have hf := (h.2.2 i (List.mem_finRange i)).1
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    face_edges_mem := fun i u v huv he => by
      have hnr : C.nRim = 3 := by
        unfold checkTriRimCap at h; exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1
      have h3 : 3 ≤ C.n := by have := C.nRim_ge; have := C.nRim_le; omega
      unfold checkTriRimCap at h
      simp only [h3, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true', bne_iff_ne] at h
      have hmemFace_iff : ∀ (v : Fin C.n) (f : Fin C.n × Fin C.n × Fin C.n),
          memFaceB v f = true ↔ memFace v f := by
        intro v f; unfold memFaceB memFace; simp only [Bool.or_eq_true, beq_iff_eq]; tauto
      have hf := (h.2.2 i (List.mem_finRange i)).2 u (List.mem_finRange u) v (List.mem_finRange v)
      have h1 : decide (u < v) = true := decide_eq_true huv
      have h2 : memFaceB u C.faces[i] = true := (hmemFace_iff u _).mpr he.1
      have h3' : memFaceB v C.faces[i] = true := (hmemFace_iff v _).mpr he.2
      simp only [h1, h2, h3', and_self, ↓reduceIte, Bool.or_eq_true, List.contains_iff_mem,
        List.any_eq_true, beq_iff_eq] at hf
      rcases hf with hmem | ⟨t, _, heq⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨t, heq⟩ }

/-- Count how many distinct vertices a mapped triangle `t1` shares with `t2`. -/
@[expose] def sharedVertCount (t1 t2 : ℕ × ℕ × ℕ) : ℕ :=
  let inT2 (x : ℕ) : Bool := (x == t2.1) || (x == t2.2.1) || (x == t2.2.2)
  (if inT2 t1.1 then 1 else 0) + (if inT2 t1.2.1 then 1 else 0) + (if inT2 t1.2.2 then 1 else 0)

/-- Pure-kernel check that `M.tris` is the disjoint union of `Ctop` and `Cbot` (via `vmapTop`,
`vmapBot`), AND that any pair `(i, j)` of faces from `Ctop` and `Cbot` sharing `≥ 2` vertices
must be one of the 3 rim face pairs `(Ctop.rimFace t, Cbot.rimFace t)`! -/
@[expose] def checkTwoCapLensPartition (M : IntMesh) (Ctop Cbot : TriRimCap)
    (vmapTop vmapBot : List ℕ) : Bool :=
  (vmapTop.length == Ctop.n) && (vmapBot.length == Cbot.n) &&
  (List.finRange Ctop.n).all (fun v => decide (vmapTop.getD v.val 0 < M.verts.length)) &&
  (List.finRange Cbot.n).all (fun v => decide (vmapBot.getD v.val 0 < M.verts.length)) &&
  checkTrisSameSet M.tris (Ctop.faces.map (mapCapFace vmapTop) ++ Cbot.faces.map (mapCapFace vmapBot)) &&
  (List.finRange Ctop.faces.length).all (fun i =>
    let t1 := mapCapFace vmapTop Ctop.faces[i]
    (List.finRange Cbot.faces.length).all fun j =>
      let t2 := mapCapFace vmapBot Cbot.faces[j]
      (sortTri t1 != sortTri t2) &&
      if decide (2 ≤ sharedVertCount t1 t2) then
        (List.finRange 3).any fun t => i == Ctop.rimFace t && j == Cbot.rimFace t
      else true)

private lemma isRimTriple_fin3 (C : CapComplex) (h3 : C.nRim = 3) (hn : 3 ≤ C.n)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsRimTriple C ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ :=
  ⟨h3, a.isLt, b.isLt, c.isLt,
   fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)),
   fun h => hac (Fin.ext (by simpa using congrArg Fin.val h)),
   fun h => hbc (Fin.ext (by simpa using congrArg Fin.val h))⟩

private lemma sep_roots_of_twoPiece_par (C : CapComplex) (Ecut : Finset C.EdgeIdx)
    (r1 r2 r3 : Fin C.n) (par : Fin C.n → Fin C.n)
    (h1 : par r2 = r2) (h2 : par r3 = r3) (h23 : r2 ≠ r3)
    (hiter : ∀ v : Fin C.n, ∃ m < C.n, par^[m] v = r2 ∨ par^[m] v = r3)
    (hedge : ∀ k ∈ Ecut, par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1)
    (hreach12 : C.primalGraph.Reachable Ecut r1 r2) :
    ¬ C.primalGraph.Reachable Ecut r1 r3 := by
  -- Every edge in `Ecut` preserves which of `{r2, r3}` `par^[m]` reaches!
  have hcomp : ∀ v : Fin C.n, ¬ (∃ m1, par^[m1] v = r2) ∨ ¬ (∃ m2, par^[m2] v = r3) := by
    intro v
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := hboth
    have hfix2 : ∀ k, par^[k] r2 = r2 := fun k => by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, h1]
    have hfix3 : ∀ k, par^[k] r3 = r3 := fun k => by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, h2]
    have hsum : par^[m1 + m2] v = r2 := by rw [add_comm, Function.iterate_add_apply, hm1, hfix2]
    have hsum' : par^[m1 + m2] v = r3 := by rw [Function.iterate_add_apply, hm2, hfix3]
    exact h23 (hsum.symm.trans hsum')
  have hpres : ∀ u v : Fin C.n, C.primalGraph.Reachable Ecut u v →
      ((∃ m, par^[m] u = r2) ↔ (∃ m, par^[m] v = r2)) := by
    intro u v h
    induction h with
    | refl => exact Iff.rfl
    | @tail a b _ hab ih =>
      rcases hab with ⟨k, hkE, hend⟩
      have hpar_k := hedge k hkE
      have hstep : par a = b ∨ par b = a := by
        rcases hend with he | he
        · have h1' := (Prod.mk.inj he).1; have h2' := (Prod.mk.inj he).2
          rw [← h1', ← h2']; exact hpar_k
        · have h1' := (Prod.mk.inj he).1; have h2' := (Prod.mk.inj he).2
          rw [← h1', ← h2']; exact hpar_k.symm
      have heq_ab : (∃ m, par^[m] a = r2) ↔ (∃ m, par^[m] b = r2) := by
        have himp : ∀ x y, par x = y → ((∃ m, par^[m] x = r2) ↔ (∃ m, par^[m] y = r2)) := by
          intro x y hxy
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero =>
              simp only [Function.iterate_zero_apply] at hm
              subst hm; exact ⟨0, by rw [← hxy, h1]; rfl⟩
            | succ m =>
              rw [Function.iterate_succ_apply, hxy] at hm
              exact ⟨m, hm⟩
          · rintro ⟨m, hm⟩
            exact ⟨m + 1, by rw [Function.iterate_succ_apply, hxy]; exact hm⟩
        rcases hstep with hp | hp
        · exact himp a b hp
        · exact (himp b a hp).symm
      exact ih.trans heq_ab
  intro hreach13
  have hr23 : C.primalGraph.Reachable Ecut r2 r3 :=
    C.primalGraph.reachable_trans Ecut (C.primalGraph.reachable_symm Ecut hreach12) hreach13
  have hr3_to_r2 : ∃ m, par^[m] r3 = r2 := (hpres r2 r3 hr23).mp ⟨0, rfl⟩
  rcases hcomp r3 with hno2 | hno3
  · exact hno2 hr3_to_r2
  · exact hno3 ⟨0, rfl⟩

private lemma sharedVertCount_ge_two_of_triFinset (M : IntMesh) (s : ℝ)
    (hpt_inj : ∀ {u v}, u < M.verts.length → v < M.verts.length →
      squeeze e₃ s (M.pt u) = squeeze e₃ s (M.pt v) → u = v)
    (t1 t2 : ℕ × ℕ × ℕ)
    (hlt1 : t1.1 < M.verts.length ∧ t1.2.1 < M.verts.length ∧ t1.2.2 < M.verts.length)
    (hlt2 : t2.1 < M.verts.length ∧ t2.2.1 < M.verts.length ∧ t2.2.2 < M.verts.length)
    {p q : E3} (hpq : p ≠ q)
    (hp1 : p ∈ (M.triFinset t1).image (squeeze e₃ s))
    (hq1 : q ∈ (M.triFinset t1).image (squeeze e₃ s))
    (hp2 : p ∈ (M.triFinset t2).image (squeeze e₃ s))
    (hq2 : q ∈ (M.triFinset t2).image (squeeze e₃ s)) :
    2 ≤ sharedVertCount t1 t2 := by
  have hmem_t1 : ∀ x ∈ (M.triFinset t1).image (squeeze e₃ s),
      ∃ u, (u = t1.1 ∨ u = t1.2.1 ∨ u = t1.2.2) ∧ u < M.verts.length ∧ squeeze e₃ s (M.pt u) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨t1.1, Or.inl rfl, hlt1.1, rfl⟩
    · exact ⟨t1.2.1, Or.inr (Or.inl rfl), hlt1.2.1, rfl⟩
    · exact ⟨t1.2.2, Or.inr (Or.inr rfl), hlt1.2.2, rfl⟩
  have hmem_t2 : ∀ x ∈ (M.triFinset t2).image (squeeze e₃ s),
      ∃ u, (u = t2.1 ∨ u = t2.2.1 ∨ u = t2.2.2) ∧ u < M.verts.length ∧ squeeze e₃ s (M.pt u) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨t2.1, Or.inl rfl, hlt2.1, rfl⟩
    · exact ⟨t2.2.1, Or.inr (Or.inl rfl), hlt2.2.1, rfl⟩
    · exact ⟨t2.2.2, Or.inr (Or.inr rfl), hlt2.2.2, rfl⟩
  obtain ⟨u, hu1, hlu, hpu⟩ := hmem_t1 p hp1
  obtain ⟨u2, hu2, hlu2, hpu2⟩ := hmem_t2 p hp2
  have hu_eq : u = u2 := hpt_inj hlu hlu2 (hpu.trans hpu2.symm)
  subst hu_eq
  obtain ⟨v, hv1, hlv, hqv⟩ := hmem_t1 q hq1
  obtain ⟨v2, hv2, hlv2, hqv2⟩ := hmem_t2 q hq2
  have hv_eq : v = v2 := hpt_inj hlv hlv2 (hqv.trans hqv2.symm)
  subst hv_eq
  have huv : u ≠ v := fun h => hpq (by rw [← hpu, ← hqv, h])
  unfold sharedVertCount
  have hiu : ((u == t2.1) || (u == t2.2.1) || (u == t2.2.2)) = true := by
    rcases hu2 with rfl | rfl | rfl <;> simp
  have hiv : ((v == t2.1) || (v == t2.2.1) || (v == t2.2.2)) = true := by
    rcases hv2 with rfl | rfl | rfl <;> simp
  rcases hu1 with h1 | h1 | h1 <;> rcases hv1 with h2 | h2 | h2 <;>
    try (exfalso; exact huv (h1.trans h2.symm))
  all_goals (rw [← h1, ← h2] at *; simp only [hiu, hiv, ↓reduceIte]; omega)

set_option maxHeartbeats 1200000 in
/-- **Master 2-Cap Lens `¬ IsNet` Assembly Theorem (`lens_squeezed_no_isNet`):**
Combines `lens_five_case_reduction` with:
- 1-piece `HasNoNet` on `Ctop` (`CapFrame.vertical`)
- 1-piece `HasNoNet` on `Cbot` (`verticalNeg`)
- 2-piece refutations on `Cbot` (`verticalNeg`) for `(0, 1, 2)` (`AB`), `(1, 2, 0)` (`BC`), `(2, 0, 1)` (`CA`)
to prove `∃ s₀ > 0, ∀ s ∈ (0, s₀], ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ`! -/
theorem lens_squeezed_no_isNet
    (M : IntMesh)
    (acTop acBot : AsymptoticCap)
    (rimFaceTop : Fin 3 → Fin acTop.C.faces.length)
    (rimFaceBot : Fin 3 → Fin acBot.C.faces.length)
    (hTriTop : checkTriRimCap acTop.C rimFaceTop = true)
    (hTriBot : checkTriRimCap acBot.C rimFaceBot = true)
    (vmapTop vmapBot : List ℕ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hpart2 : checkTwoCapLensPartition M (mkTriRimCap acTop.C rimFaceTop hTriTop)
      (mkTriRimCap acBot.C rimFaceBot hTriBot) vmapTop vmapBot = true)
    (hmatchTop : ∀ (s : ℝ) (v : Fin acTop.C.n),
      squeeze e₃ s (M.pt (vmapTop.getD v.val 0)) = acTop.pts CapFrame.vertical s v)
    (hmatchBot : ∀ (s : ℝ) (v : Fin acBot.C.n),
      squeeze e₃ s (M.pt (vmapBot.getD v.val 0)) = acBot.pts verticalNeg s v)
    (hNoTop1p : ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s ≤ s₁ → HasNoNet (acTop.capFaceFinsets CapFrame.vertical s))
    (hNoBot1p : ∃ s₂ : ℝ, 0 < s₂ ∧ ∀ s : ℝ, 0 < s → s ≤ s₂ → HasNoNet (acBot.capFaceFinsets verticalNeg s))
    (hNoAB : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (φ : Finset E3 → E3 → E2), IsDevelopment (acBot.capFaceFinsets verticalNeg s) φ →
        ¬ Overlaps (acBot.capFaceFinsets verticalNeg s) φ →
        ∀ (Fstar : Finset acBot.C.EdgeIdx) (P_bridge : List acBot.C.EdgeIdx) (par : Fin acBot.C.n → Fin acBot.C.n),
          let r1 : Fin acBot.C.n := ⟨0, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          let r2 : Fin acBot.C.n := ⟨1, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          let r3 : Fin acBot.C.n := ⟨2, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          IsTwoPieceForest acBot.C r1 r2 r3 par →
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin acBot.C.n)) par r1 r2 →
          Fstar.card ≤ acBot.C.faces.length →
          (∀ k ∈ Fstar, Hinged φ (acBot.C.faceFinset (acBot.pts verticalNeg s) (acBot.C.face1 k))
                                 (acBot.C.faceFinset (acBot.pts verticalNeg s) (acBot.C.face2 k))) →
          (∀ k : acBot.C.EdgeIdx,
            k ∉ Fstar ↔ par acBot.C.intEdges[k].1 = acBot.C.intEdges[k].2 ∨ par acBot.C.intEdges[k].2 = acBot.C.intEdges[k].1) →
          (∀ k : acBot.C.EdgeIdx, k ∉ P_bridge → acBot.C.dualGraph.Reachable Fstar (acBot.C.face1 k) (acBot.C.face2 k)) →
          (∀ k ∈ P_bridge,
            ∃ x : Fin acBot.C.n, x ≠ r1 ∧ x ≠ r3 ∧
              (acBot.C.intEdges[k] = (x, par x) ∨ acBot.C.intEdges[k] = (par x, x)) ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin acBot.C.n)) par x r2) → False)
    (hNoBC : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (φ : Finset E3 → E3 → E2), IsDevelopment (acBot.capFaceFinsets verticalNeg s) φ →
        ¬ Overlaps (acBot.capFaceFinsets verticalNeg s) φ →
        ∀ (Fstar : Finset acBot.C.EdgeIdx) (P_bridge : List acBot.C.EdgeIdx) (par : Fin acBot.C.n → Fin acBot.C.n),
          let r1 : Fin acBot.C.n := ⟨1, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          let r2 : Fin acBot.C.n := ⟨2, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          let r3 : Fin acBot.C.n := ⟨0, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          IsTwoPieceForest acBot.C r1 r2 r3 par →
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin acBot.C.n)) par r1 r2 →
          Fstar.card ≤ acBot.C.faces.length →
          (∀ k ∈ Fstar, Hinged φ (acBot.C.faceFinset (acBot.pts verticalNeg s) (acBot.C.face1 k))
                                 (acBot.C.faceFinset (acBot.pts verticalNeg s) (acBot.C.face2 k))) →
          (∀ k : acBot.C.EdgeIdx,
            k ∉ Fstar ↔ par acBot.C.intEdges[k].1 = acBot.C.intEdges[k].2 ∨ par acBot.C.intEdges[k].2 = acBot.C.intEdges[k].1) →
          (∀ k : acBot.C.EdgeIdx, k ∉ P_bridge → acBot.C.dualGraph.Reachable Fstar (acBot.C.face1 k) (acBot.C.face2 k)) →
          (∀ k ∈ P_bridge,
            ∃ x : Fin acBot.C.n, x ≠ r1 ∧ x ≠ r3 ∧
              (acBot.C.intEdges[k] = (x, par x) ∨ acBot.C.intEdges[k] = (par x, x)) ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin acBot.C.n)) par x r2) → False)
    (hNoCA : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (φ : Finset E3 → E3 → E2), IsDevelopment (acBot.capFaceFinsets verticalNeg s) φ →
        ¬ Overlaps (acBot.capFaceFinsets verticalNeg s) φ →
        ∀ (Fstar : Finset acBot.C.EdgeIdx) (P_bridge : List acBot.C.EdgeIdx) (par : Fin acBot.C.n → Fin acBot.C.n),
          let r1 : Fin acBot.C.n := ⟨2, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          let r2 : Fin acBot.C.n := ⟨0, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          let r3 : Fin acBot.C.n := ⟨1, by have := acBot.C.nRim_ge; have := acBot.C.nRim_le; omega⟩
          IsTwoPieceForest acBot.C r1 r2 r3 par →
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin acBot.C.n)) par r1 r2 →
          Fstar.card ≤ acBot.C.faces.length →
          (∀ k ∈ Fstar, Hinged φ (acBot.C.faceFinset (acBot.pts verticalNeg s) (acBot.C.face1 k))
                                 (acBot.C.faceFinset (acBot.pts verticalNeg s) (acBot.C.face2 k))) →
          (∀ k : acBot.C.EdgeIdx,
            k ∉ Fstar ↔ par acBot.C.intEdges[k].1 = acBot.C.intEdges[k].2 ∨ par acBot.C.intEdges[k].2 = acBot.C.intEdges[k].1) →
          (∀ k : acBot.C.EdgeIdx, k ∉ P_bridge → acBot.C.dualGraph.Reachable Fstar (acBot.C.face1 k) (acBot.C.face2 k)) →
          (∀ k ∈ P_bridge,
            ∃ x : Fin acBot.C.n, x ≠ r1 ∧ x ≠ r3 ∧
              (acBot.C.intEdges[k] = (x, par x) ∨ acBot.C.intEdges[k] = (par x, x)) ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin acBot.C.n)) par x r2) → False) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ := by
  classical
  let Ctop : TriRimCap := mkTriRimCap acTop.C rimFaceTop hTriTop
  let Cbot : TriRimCap := mkTriRimCap acBot.C rimFaceBot hTriBot
  obtain ⟨s1, hs1, hNo1⟩ := hNoTop1p
  obtain ⟨s2, hs2, hNo2⟩ := hNoBot1p
  obtain ⟨sAB, hsAB, hAB⟩ := hNoAB
  obtain ⟨sBC, hsBC, hBC⟩ := hNoBC
  obtain ⟨sCA, hsCA, hCA⟩ := hNoCA
  set s₀ := min s1 (min s2 (min sAB (min sBC sCA)))
  have hs₀ : 0 < s₀ := lt_min hs1 (lt_min hs2 (lt_min hsAB (lt_min hsBC hsCA)))
  refine ⟨s₀, hs₀, fun s hs0 hs φ hnet => ?_⟩
  have hs1' : s ≤ s1 := le_trans hs (min_le_left _ _)
  have hs2' : s ≤ s2 := le_trans hs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hsAB' : s ≤ sAB := le_trans hs (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hsBC' : s ≤ sBC := le_trans hs (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hsCA' : s ≤ sCA := le_trans hs (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  -- Unpack `hpart2` and `hstruct`!
  unfold checkTwoCapLensPartition at hpart2
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpart2
  obtain ⟨⟨⟨⟨⟨_, _⟩, hvTop_lt⟩, hvBot_lt⟩, hsameSet⟩, hpairChk⟩ := hpart2
  have hndM : M.verts.Nodup := by
    have h := hstruct
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at h
    exact M.verts_nodup_of_check h.1.1.1.1.1.2
  have hsq_inj : Function.Injective (squeeze e₃ s) := squeeze_injective he3 hs0.ne'
  have hpt_inj : ∀ {u v}, u < M.verts.length → v < M.verts.length →
      squeeze e₃ s (M.pt u) = squeeze e₃ s (M.pt v) → u = v := fun hu hv h =>
    M.pt_inj_of_nodup hndM hu hv (hsq_inj h)
  -- Identify `faces (squeezed M.vertSet e₃ s) = Ftop ∪ Fbot`!
  let ptsTop : Fin Ctop.n → E3 := acTop.pts CapFrame.vertical s
  let ptsBot : Fin Cbot.n → E3 := acBot.pts verticalNeg s
  let Ftop := Ctop.faceFinsets ptsTop
  let Fbot := Cbot.faceFinsets ptsBot
  have htf_sort : ∀ t : ℕ × ℕ × ℕ, M.triFinset (sortTri t) = M.triFinset t := by
    intro t; unfold sortTri IntMesh.triFinset
    split_ifs <;> ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have himg_top : ∀ i : Ctop.FaceIdx,
      (M.triFinset (mapCapFace vmapTop Ctop.faces[i])).image (squeeze e₃ s) = Ctop.faceFinset ptsTop i := by
    intro i
    change (M.triFinset (mapCapFace vmapTop acTop.C.faces[i])).image (squeeze e₃ s) =
      acTop.C.faceFinset (acTop.pts CapFrame.vertical s) i
    simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
      Finset.image_singleton, hmatchTop]; rfl
  have himg_bot : ∀ j : Cbot.FaceIdx,
      (M.triFinset (mapCapFace vmapBot Cbot.faces[j])).image (squeeze e₃ s) = Cbot.faceFinset ptsBot j := by
    intro j
    change (M.triFinset (mapCapFace vmapBot acBot.C.faces[j])).image (squeeze e₃ s) =
      acBot.C.faceFinset (acBot.pts verticalNeg s) j
    simp only [CapComplex.faceFinset, mapCapFace, IntMesh.triFinset, Finset.image_insert,
      Finset.image_singleton, hmatchBot]; rfl
  have hfaces_eq : faces (squeezed M.vertSet e₃ s) = Ftop ∪ Fbot := by
    rw [faces_squeezed he3 hs0.ne', M.faces_eq_faceFinsets_of_checks hstruct hconv]
    have hperm : (M.tris.map sortTri).Perm
        ((Ctop.faces.map (mapCapFace vmapTop) ++ Cbot.faces.map (mapCapFace vmapBot)).map sortTri) := by
      have heq : msort leTriNat (M.tris.map sortTri) =
          msort leTriNat ((Ctop.faces.map (mapCapFace vmapTop) ++ Cbot.faces.map (mapCapFace vmapBot)).map sortTri) :=
        beq_iff_eq.mp hsameSet
      exact (msort_perm leTriNat _).symm.trans (heq ▸ msort_perm leTriNat _)
    ext T
    simp only [IntMesh.faceFinsets, Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_union,
      Ftop, Fbot, CapComplex.faceFinsets, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨t', ht', heq⟩ := List.mem_map.mp (hperm.subset (List.mem_map_of_mem ht))
      rw [List.mem_append, List.mem_map, List.mem_map] at ht'
      rcases ht' with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
        left; refine ⟨⟨i, hi⟩, ?_⟩
        rw [← himg_top ⟨i, hi⟩, ← htf_sort t, ← heq, htf_sort]; rfl
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
        right; refine ⟨⟨j, hj⟩, ?_⟩
        rw [← himg_bot ⟨j, hj⟩, ← htf_sort t, ← heq, htf_sort]; rfl
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · have hm : mapCapFace vmapTop Ctop.faces[i] ∈ Ctop.faces.map (mapCapFace vmapTop) ++ Cbot.faces.map (mapCapFace vmapBot) :=
          List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem i.isLt))
        obtain ⟨t, ht, heq⟩ := List.mem_map.mp (hperm.symm.subset (List.mem_map_of_mem hm))
        refine ⟨M.triFinset t, ⟨t, ht, rfl⟩, ?_⟩
        rw [← himg_top i, ← htf_sort t, ← htf_sort (mapCapFace vmapTop Ctop.faces[i]), heq]
      · have hm : mapCapFace vmapBot Cbot.faces[j] ∈ Ctop.faces.map (mapCapFace vmapTop) ++ Cbot.faces.map (mapCapFace vmapBot) :=
          List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem j.isLt))
        obtain ⟨t, ht, heq⟩ := List.mem_map.mp (hperm.symm.subset (List.mem_map_of_mem hm))
        refine ⟨M.triFinset t, ⟨t, ht, rfl⟩, ?_⟩
        rw [← himg_bot j, ← htf_sort t, ← htf_sort (mapCapFace vmapBot Cbot.faces[j]), heq]
  -- Disjointness `Disjoint Ftop Fbot`!
  have hdisj : Disjoint Ftop Fbot := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hT2
    have hchk_ij := (hpairChk i (List.mem_finRange i) j (List.mem_finRange j)).1
    have hne_sort : sortTri (mapCapFace vmapTop Ctop.faces[i]) ≠ sortTri (mapCapFace vmapBot Cbot.faces[j]) := by
      simpa using hchk_ij
    -- Two equal 3-element `faceFinset`s have equal sorted vertex index triples!
    have hmem_iff : ∀ u, u ∈ ({(mapCapFace vmapTop Ctop.faces[i]).1, (mapCapFace vmapTop Ctop.faces[i]).2.1, (mapCapFace vmapTop Ctop.faces[i]).2.2} : Finset ℕ) ↔
        u ∈ ({(mapCapFace vmapBot Cbot.faces[j]).1, (mapCapFace vmapBot Cbot.faces[j]).2.1, (mapCapFace vmapBot Cbot.faces[j]).2.2} : Finset ℕ) := by
      have hset_eq : (M.triFinset (mapCapFace vmapTop Ctop.faces[i])).image (squeeze e₃ s) =
          (M.triFinset (mapCapFace vmapBot Cbot.faces[j])).image (squeeze e₃ s) := by
        rw [himg_top i, himg_bot j]; exact heq.symm
      intro u
      have hu_in_top : ∀ w ∈ ({(mapCapFace vmapTop Ctop.faces[i]).1, (mapCapFace vmapTop Ctop.faces[i]).2.1, (mapCapFace vmapTop Ctop.faces[i]).2.2} : Finset ℕ),
          w < M.verts.length := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton, mapCapFace] at hw
        rcases hw with rfl | rfl | rfl <;> exact hvTop_lt _ (List.mem_finRange _)
      have hu_in_bot : ∀ w ∈ ({(mapCapFace vmapBot Cbot.faces[j]).1, (mapCapFace vmapBot Cbot.faces[j]).2.1, (mapCapFace vmapBot Cbot.faces[j]).2.2} : Finset ℕ),
          w < M.verts.length := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton, mapCapFace] at hw
        rcases hw with rfl | rfl | rfl <;> exact hvBot_lt _ (List.mem_finRange _)
      constructor
      · intro hu
        have hlt := hu_in_top u hu
        have hp : squeeze e₃ s (M.pt u) ∈ (M.triFinset (mapCapFace vmapTop Ctop.faces[i])).image (squeeze e₃ s) := by
          apply Finset.mem_image_of_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hu with rfl | rfl | rfl <;> tauto
        rw [hset_eq] at hp
        obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hp
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hq with rfl | rfl | rfl
        · left; exact (hpt_inj hlt (hvBot_lt _ (List.mem_finRange _)) hqe.symm)
        · right; left; exact (hpt_inj hlt (hvBot_lt _ (List.mem_finRange _)) hqe.symm)
        · right; right; exact (hpt_inj hlt (hvBot_lt _ (List.mem_finRange _)) hqe.symm)
      · intro hu
        have hlt := hu_in_bot u hu
        have hp : squeeze e₃ s (M.pt u) ∈ (M.triFinset (mapCapFace vmapBot Cbot.faces[j])).image (squeeze e₃ s) := by
          apply Finset.mem_image_of_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hu with rfl | rfl | rfl <;> tauto
        rw [← hset_eq] at hp
        obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hp
        simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hq with rfl | rfl | rfl
        · left; exact (hpt_inj hlt (hvTop_lt _ (List.mem_finRange _)) hqe.symm)
        · right; left; exact (hpt_inj hlt (hvTop_lt _ (List.mem_finRange _)) hqe.symm)
        · right; right; exact (hpt_inj hlt (hvTop_lt _ (List.mem_finRange _)) hqe.symm)
    -- Both triples have 3 distinct elements (since `Ctop`/`Cbot` have `face_nodup` and `vmap` matches `pts` which is injective)!
    have ht1_nd : (mapCapFace vmapTop Ctop.faces[i]).1 ≠ (mapCapFace vmapTop Ctop.faces[i]).2.1 ∧
        (mapCapFace vmapTop Ctop.faces[i]).1 ≠ (mapCapFace vmapTop Ctop.faces[i]).2.2 ∧
        (mapCapFace vmapTop Ctop.faces[i]).2.1 ≠ (mapCapFace vmapTop Ctop.faces[i]).2.2 := by
      have hf := Ctop.face_nodup i
      have hinj := acTop.pts_inj CapFrame.vertical s
      have hmt := fun (v : Fin acTop.C.n) => hmatchTop s v
      dsimp only [Ctop, mkTriRimCap, mapCapFace] at hf ⊢
      refine ⟨fun h => hf.1 (hinj (by rw [← hmt, ← hmt]; exact congrArg (squeeze e₃ s ∘ M.pt) h)),
              fun h => hf.2.1 (hinj (by rw [← hmt, ← hmt]; exact congrArg (squeeze e₃ s ∘ M.pt) h)),
              fun h => hf.2.2 (hinj (by rw [← hmt, ← hmt]; exact congrArg (squeeze e₃ s ∘ M.pt) h))⟩
    have ht2_nd : (mapCapFace vmapBot Cbot.faces[j]).1 ≠ (mapCapFace vmapBot Cbot.faces[j]).2.1 ∧
        (mapCapFace vmapBot Cbot.faces[j]).1 ≠ (mapCapFace vmapBot Cbot.faces[j]).2.2 ∧
        (mapCapFace vmapBot Cbot.faces[j]).2.1 ≠ (mapCapFace vmapBot Cbot.faces[j]).2.2 := by
      have hf := Cbot.face_nodup j
      have hinj := acBot.pts_inj verticalNeg s
      have hmb := fun (v : Fin acBot.C.n) => hmatchBot s v
      dsimp only [Cbot, mkTriRimCap, mapCapFace] at hf ⊢
      refine ⟨fun h => hf.1 (hinj (by rw [← hmb, ← hmb]; exact congrArg (squeeze e₃ s ∘ M.pt) h)),
              fun h => hf.2.1 (hinj (by rw [← hmb, ← hmb]; exact congrArg (squeeze e₃ s ∘ M.pt) h)),
              fun h => hf.2.2 (hinj (by rw [← hmb, ← hmb]; exact congrArg (squeeze e₃ s ∘ M.pt) h))⟩
    have hsort_eq : ∀ {a1 b1 c1 a2 b2 c2 : ℕ},
        a1 ≠ b1 → a1 ≠ c1 → b1 ≠ c1 → a2 ≠ b2 → a2 ≠ c2 → b2 ≠ c2 →
        (∀ u, u ∈ ({a1, b1, c1} : Finset ℕ) ↔ u ∈ ({a2, b2, c2} : Finset ℕ)) →
        sortTri (a1, b1, c1) = sortTri (a2, b2, c2) := by
      intro a1 b1 c1 a2 b2 c2 h1 h2 h3 h4 h5 h6 hiff
      have h1a : a1 = a2 ∨ a1 = b2 ∨ a1 = c2 := by simpa using (hiff a1).mp (by simp)
      have h1b : b1 = a2 ∨ b1 = b2 ∨ b1 = c2 := by simpa using (hiff b1).mp (by simp)
      have h1c : c1 = a2 ∨ c1 = b2 ∨ c1 = c2 := by simpa using (hiff c1).mp (by simp)
      dsimp only [sortTri]
      rcases h1a with rfl | rfl | rfl <;> rcases h1b with rfl | rfl | rfl <;> rcases h1c with rfl | rfl | rfl <;>
        first
        | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
        | (split_ifs <;> first | rfl | omega)
    exact hne_sort (hsort_eq ht1_nd.1 ht1_nd.2.1 ht1_nd.2.2 ht2_nd.1 ht2_nd.2.1 ht2_nd.2.2 hmem_iff)
  -- Rim-bridge uniqueness `hbridges`!
  have hbridges : ∀ A ∈ Ftop, ∀ B ∈ Fbot, Hinged φ A B →
      ∃ t : Fin 3, A = Ctop.faceFinset ptsTop (Ctop.rimFace t) ∧ B = Cbot.faceFinset ptsBot (Cbot.rimFace t) := by
    intro A hA B hB hhing
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨p, q, hpq, hpA, hqA, hpB, hqB, _, _⟩ := hhing
    rw [← himg_top i] at hpA hqA
    rw [← himg_bot j] at hpB hqB
    have hlt1 : (mapCapFace vmapTop Ctop.faces[i]).1 < M.verts.length ∧
        (mapCapFace vmapTop Ctop.faces[i]).2.1 < M.verts.length ∧
        (mapCapFace vmapTop Ctop.faces[i]).2.2 < M.verts.length :=
      ⟨hvTop_lt _ (List.mem_finRange _), hvTop_lt _ (List.mem_finRange _), hvTop_lt _ (List.mem_finRange _)⟩
    have hlt2 : (mapCapFace vmapBot Cbot.faces[j]).1 < M.verts.length ∧
        (mapCapFace vmapBot Cbot.faces[j]).2.1 < M.verts.length ∧
        (mapCapFace vmapBot Cbot.faces[j]).2.2 < M.verts.length :=
      ⟨hvBot_lt _ (List.mem_finRange _), hvBot_lt _ (List.mem_finRange _), hvBot_lt _ (List.mem_finRange _)⟩
    have hcnt2 : 2 ≤ sharedVertCount (mapCapFace vmapTop Ctop.faces[i]) (mapCapFace vmapBot Cbot.faces[j]) :=
      sharedVertCount_ge_two_of_triFinset M s hpt_inj _ _ hlt1 hlt2 hpq hpA hqA hpB hqB
    have hpair := (hpairChk i (List.mem_finRange i) j (List.mem_finRange j)).2
    have hcnt2' : 2 ≤ sharedVertCount (mapCapFace vmapTop (mkTriRimCap acTop.C rimFaceTop hTriTop).faces[i])
        (mapCapFace vmapBot (mkTriRimCap acBot.C rimFaceBot hTriBot).faces[j]) := hcnt2
    simp only [hcnt2', ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    obtain ⟨t, _, rfl, rfl⟩ := hpair
    exact ⟨t, rfl, rfl⟩
  -- Restrict `IsDevelopment` and `¬ Overlaps` to `Ftop` and `Fbot`, then invoke `lens_five_case_reduction`!
  rw [hfaces_eq] at hnet
  have hdevTop : IsDevelopment Ftop φ := fun T hT => hnet.1 T (Finset.mem_union_left _ hT)
  have hdevBot : IsDevelopment Fbot φ := fun T hT => hnet.1 T (Finset.mem_union_right _ hT)
  have hnoTop : ¬ Overlaps Ftop φ := fun ⟨T1, h1, T2, h2, hne, hi⟩ =>
    hnet.2.2 ⟨T1, Finset.mem_union_left _ h1, T2, Finset.mem_union_left _ h2, hne, hi⟩
  have hnoBot : ¬ Overlaps Fbot φ := fun ⟨T1, h1, T2, h2, hne, hi⟩ =>
    hnet.2.2 ⟨T1, Finset.mem_union_right _ h1, T2, Finset.mem_union_right _ h2, hne, hi⟩
  rcases lens_five_case_reduction Ctop Cbot ptsTop ptsBot
      (acBot.pts_inj verticalNeg s) (acBot.faceFinset_inj verticalNeg s) acBot.shared_is_intEdge
      hdisj φ hbridges hnet.2.1 with
    hTop | hBot | ⟨_, t₀, Fstar, P_bridge, par₀, _, hFcard, hFhinged, hEacyc, hPbridge, hoff_reach,
      hpar_rb, hpar_rc, _, hpar_iter, hcompl₀⟩
  · exact (hNo1 s hs0 hs1').2 φ ⟨hdevTop, hTop, hnoTop⟩
  · exact (hNo2 s hs0 hs2').2 φ ⟨hdevBot, hBot, hnoBot⟩
  · -- Case 3: `t₀ : Fin 3` → dispatch to `AB` (`t₀=0`), `BC` (`t₀=1`), or `CA` (`t₀=2`)!
    have hEhedge : ∀ k ∈ Finset.univ \ Fstar,
        par₀ Cbot.intEdges[k].1 = Cbot.intEdges[k].2 ∨ par₀ Cbot.intEdges[k].2 = Cbot.intEdges[k].1 :=
      fun k hk => (hcompl₀ k).mp (Finset.mem_sdiff.mp hk).2
    have hreach_rb : Cbot.primalGraph.Reachable (Finset.univ \ Fstar) (Cbot.rEdge t₀).1 (Cbot.rEdge t₀).2 :=
      (Cbot.primalGraph.reachable_iff_exists_walk _ _ _).mpr ⟨P_bridge, hPbridge.1⟩
    have hFcard_le : Fstar.card ≤ Cbot.faces.length := by omega
    fin_cases t₀
    · -- `t₀ = 0`: `rEdge 0 = (0, 1)`, `rOpp 0 = 2` → `(r1, r2, r3) = (0, 1, 2)` (`AB`)
      let r1 : Fin Cbot.n := ⟨0, by have := Cbot.three_le_n; omega⟩
      let r2 : Fin Cbot.n := ⟨1, by have := Cbot.three_le_n; omega⟩
      let r3 : Fin Cbot.n := ⟨2, by have := Cbot.three_le_n; omega⟩
      have ht := isRimTriple_fin3 Cbot.toCapComplex Cbot.nRim_eq Cbot.three_le_n 0 1 2 (by decide) (by decide) (by decide)
      have hsep : ¬ Cbot.primalGraph.Reachable (Finset.univ \ Fstar) r1 r3 :=
        sep_roots_of_twoPiece_par Cbot.toCapComplex (Finset.univ \ Fstar) r1 r2 r3 par₀
          hpar_rb hpar_rc (fun h => by have := congrArg Fin.val h; dsimp [r2, r3] at this; omega)
          hpar_iter hEhedge hreach_rb
      obtain ⟨par, h2p, hcompl, hP_anc⟩ :=
        exists_twoPiece_parent_of_bridge Cbot Fstar P_bridge r1 r2 r3 ht hFcard hEacyc (Or.inl hPbridge) hsep
      exact hAB s hs0 hsAB' φ hdevBot hnoBot Fstar P_bridge par h2p h2p.2.2.2.2 hFcard_le hFhinged hcompl hoff_reach hP_anc
    · -- `t₀ = 1`: `rEdge 1 = (1, 2)`, `rOpp 1 = 0` → `(r1, r2, r3) = (1, 2, 0)` (`BC`)
      let r1 : Fin Cbot.n := ⟨1, by have := Cbot.three_le_n; omega⟩
      let r2 : Fin Cbot.n := ⟨2, by have := Cbot.three_le_n; omega⟩
      let r3 : Fin Cbot.n := ⟨0, by have := Cbot.three_le_n; omega⟩
      have ht := isRimTriple_fin3 Cbot.toCapComplex Cbot.nRim_eq Cbot.three_le_n 1 2 0 (by decide) (by decide) (by decide)
      have hsep : ¬ Cbot.primalGraph.Reachable (Finset.univ \ Fstar) r1 r3 :=
        sep_roots_of_twoPiece_par Cbot.toCapComplex (Finset.univ \ Fstar) r1 r2 r3 par₀
          hpar_rb hpar_rc (fun h => by have := congrArg Fin.val h; dsimp [r2, r3] at this; omega)
          hpar_iter hEhedge hreach_rb
      obtain ⟨par, h2p, hcompl, hP_anc⟩ :=
        exists_twoPiece_parent_of_bridge Cbot Fstar P_bridge r1 r2 r3 ht hFcard hEacyc (Or.inl hPbridge) hsep
      exact hBC s hs0 hsBC' φ hdevBot hnoBot Fstar P_bridge par h2p h2p.2.2.2.2 hFcard_le hFhinged hcompl hoff_reach hP_anc
    · -- `t₀ = 2`: `rEdge 2 = (0, 2)`, `rOpp 2 = 1` → `(r1, r2, r3) = (2, 0, 1)` (`CA`)
      let r1 : Fin Cbot.n := ⟨2, by have := Cbot.three_le_n; omega⟩
      let r2 : Fin Cbot.n := ⟨0, by have := Cbot.three_le_n; omega⟩
      let r3 : Fin Cbot.n := ⟨1, by have := Cbot.three_le_n; omega⟩
      have ht := isRimTriple_fin3 Cbot.toCapComplex Cbot.nRim_eq Cbot.three_le_n 2 0 1 (by decide) (by decide) (by decide)
      have hsep : ¬ Cbot.primalGraph.Reachable (Finset.univ \ Fstar) r1 r3 := by
        have hsep23 := sep_roots_of_twoPiece_par Cbot.toCapComplex (Finset.univ \ Fstar) r2 r1 r3 par₀
          hpar_rb hpar_rc (fun h => by have := congrArg Fin.val h; dsimp [r1, r3] at this; omega)
          hpar_iter hEhedge hreach_rb
        intro h13
        exact hsep23 (Cbot.primalGraph.reachable_trans _ hreach_rb h13)
      obtain ⟨par, h2p, hcompl, hP_anc⟩ :=
        exists_twoPiece_parent_of_bridge Cbot Fstar P_bridge r1 r2 r3 ht hFcard hEacyc (Or.inr hPbridge) hsep
      exact hCA s hs0 hsCA' φ hdevBot hnoBot Fstar P_bridge par h2p h2p.2.2.2.2 hFcard_le hFhinged hcompl hoff_reach hP_anc

/-- **Existence of a Connected Development on `squeezed M.vertSet e₃ s` (`s ≠ 0`):**
Pulls `IsDualConnected` and `card = 3` across `squeeze e₃ s` from `checkDualTree M.tris tree = true`. -/
theorem exists_connected_development_squeezed (M : IntMesh) (tree : List (ℕ × ℕ))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hdual : checkDualTree M.tris tree = true)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ φ, IsDevelopment (faces (squeezed M.vertSet e₃ s)) φ ∧
         IsConnected (faces (squeezed M.vertSet e₃ s)) φ := by
  classical
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hinj := squeeze_injective he3 hs
  rw [faces_squeezed he3 hs, M.faces_eq_faceFinsets_of_checks hstruct hconv]
  simp only [IntMesh.checkStructure, Bool.and_eq_true, decide_eq_true_eq] at hstruct
  obtain ⟨⟨⟨⟨⟨⟨_, hdist⟩, hval⟩, _⟩, _⟩, _⟩, _⟩ := hstruct
  have hnd := M.verts_nodup_of_check hdist
  have hval' : ∀ t ∈ M.tris, t.1 < M.verts.length ∧ t.2.1 < M.verts.length ∧ t.2.2 < M.verts.length ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := fun ⟨a, b, c⟩ ht => M.trisValid_spec hval ht
  apply exists_connected_development_of_dual_connected
  · intro T' hT'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    rw [Finset.card_image_of_injective _ hinj]
    unfold IntMesh.faceFinsets at hT
    rw [List.mem_toFinset, List.mem_map] at hT
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := hT
    obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := hval' (a, b, c) ht
    have hne : ∀ {i j}, i < M.verts.length → j < M.verts.length → i ≠ j → M.pt i ≠ M.pt j :=
      fun hi hj hij heq => hij (M.pt_inj_of_nodup hnd hi hj heq)
    unfold IntMesh.triFinset
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne hb hc hbc]
    · simp [hne ha hb hab, hne ha hc hca.symm]
  · have hdc := M.isDualConnected_of_checkDualTree M.tris tree hnd hval' hdual
    intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    have hpath := hdc A hA B hB
    clear hA' hB' hA hB
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail X Y _ hXY ih =>
      refine Relation.ReflTransGen.tail ih ?_
      refine ⟨Finset.mem_image_of_mem _ hXY.1, Finset.mem_image_of_mem _ hXY.2.1, ?_⟩
      obtain ⟨p, q, hpq, hpX, hqX, hpY, hqY⟩ := hXY.2.2
      exact ⟨squeeze e₃ s p, squeeze e₃ s q, fun h => hpq (hinj h),
        Finset.mem_image_of_mem _ hpX, Finset.mem_image_of_mem _ hqX,
        Finset.mem_image_of_mem _ hpY, Finset.mem_image_of_mem _ hqY⟩

/-- **Rational Closed 3D Counterexample from Squeezed `IntMesh`:**
Given `∃ s₀ > 0, ∀ s ∈ (0, s₀], ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ`, picks an explicit
rational `s = 1 / (⌈1 / s₀⌉ + 1) ∈ (0, s₀]` to produce a single rational strictly convex triangulated
polyhedron `S` with exact vertex count `M.verts.length`, face count `M.tris.length`, minimum vertex
degree `≥ d`, and `HasNoNet (faces S)`! -/
theorem lens_rational_counterexample_of_squeezed (M : IntMesh) (tree : List (ℕ × ℕ)) (d : ℕ)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hdeg : checkMinDegree M.verts.length M.tris d = true)
    (hdual : checkDualTree M.tris tree = true)
    (hNoNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ) :
    ∃ S : Finset E3, S.card = M.verts.length ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = M.tris.length ∧
      MinVertexDegreeGE S d ∧ HasNoNet (faces S) := by
  classical
  obtain ⟨s₀, hs₀, hno⟩ := hNoNet
  let k : ℕ := Nat.ceil (1 / s₀) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  let qs : ℚ := 1 / (k : ℚ)
  have hqs_pos : (0 : ℝ) < (qs : ℝ) := by
    change (0 : ℝ) < ((1 / (k : ℚ) : ℚ) : ℝ)
    push_cast; positivity
  have hqs_le : (qs : ℝ) ≤ s₀ := by
    change ((1 / (k : ℚ) : ℚ) : ℝ) ≤ s₀
    push_cast
    have hk_ge : 1 / s₀ ≤ (k : ℝ) := by
      have h1 : 1 / s₀ ≤ (Nat.ceil (1 / s₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / s₀) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [div_le_iff₀ hkR]
    have hmul := mul_le_mul_of_nonneg_left hk_ge hs₀.le
    rw [mul_one_div_cancel hs₀.ne'] at hmul
    linarith
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hsq_inj := squeeze_injective he3 hqs_pos.ne'
  have himg_inj : Function.Injective (Finset.image (squeeze e₃ (qs : ℝ))) := by
    intro A B hAB; ext x
    have h := Finset.ext_iff.mp hAB (squeeze e₃ (qs : ℝ) x)
    simp only [Finset.mem_image, hsq_inj.eq_iff, exists_eq_right] at h; exact h
  have hpoly := M.isTriangulatedPolytope_of_checks hstruct hconv
  have hrat : IsRationalPolytope M.vertSet := by
    intro p hp i
    unfold IntMesh.vertSet at hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, _, rfl⟩ := hp
    unfold IntMesh.toE3
    fin_cases i
    · exact ⟨(v.1 : ℚ) / (M.scale : ℚ), by simp [PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, inv_mul_eq_div]⟩
    · exact ⟨(v.2.1 : ℚ) / (M.scale : ℚ), by simp [PiLp.smul_apply, smul_eq_mul, toE3Raw_one, inv_mul_eq_div]⟩
    · exact ⟨(v.2.2 : ℚ) / (M.scale : ℚ), by simp [PiLp.smul_apply, smul_eq_mul, toE3Raw_two, inv_mul_eq_div]⟩
  have hcardV : M.vertSet.card = M.verts.length := by
    have hnd : M.verts.Nodup := by
      have h := hstruct
      simp only [IntMesh.checkStructure, Bool.and_eq_true] at h
      exact M.verts_nodup_of_check h.1.1.1.1.1.2
    unfold IntMesh.vertSet
    rw [List.toFinset_card_of_nodup (hnd.map M.toE3_injective), List.length_map]
  have hcardF : (faces M.vertSet).card = M.tris.length := by
    rw [M.faces_eq_faceFinsets_of_checks hstruct hconv]
    have h := hstruct
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at h
    have hnd := M.verts_nodup_of_check h.1.1.1.1.1.2
    have hndF := M.map_triFinset_nodup hnd h.1.1.1.1.2 h.1.1.1.2 h.1.1.2
    unfold IntMesh.faceFinsets
    rw [List.toFinset_card_of_nodup hndF, List.length_map]
  refine ⟨squeezed M.vertSet e₃ (qs : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold squeezed; rw [Finset.card_image_of_injective _ hsq_inj, hcardV]
  · exact isRationalPolytope_squeezed_e3 hrat ⟨qs, rfl⟩
  · exact isTriangulatedPolytope_squeezed he3 hqs_pos.ne' hpoly
  · rw [faces_squeezed he3 hqs_pos.ne', Finset.card_image_of_injective _ himg_inj, hcardF]
  · exact minVertexDegreeGE_squeezed he3 hqs_pos.ne' (M.minVertexDegreeGE_of_check d hstruct hconv hdeg)
  · exact ⟨exists_connected_development_squeezed M tree hstruct hconv hdual hqs_pos.ne',
           hno (qs : ℝ) hqs_pos hqs_le⟩

/-- **Refutation of `StrongFlatDurer`** from a squeezed 2-cap lens `IntMesh`. -/
theorem not_strongFlatDurer_of_lens (M : IntMesh)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hNoNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ φ, ¬ IsNet (faces (squeezed M.vertSet e₃ s)) φ) :
    ¬ StrongFlatDurer :=
  not_strongFlatDurer_of_no_isNet (M.isTriangulatedPolytope_of_checks hstruct hconv) (by simp [e₃]) hNoNet

end Durer.AsymptoticCapBridge

end
