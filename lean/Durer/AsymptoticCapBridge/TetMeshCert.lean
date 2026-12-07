module

public import Durer.AsymptoticCapBridge.FastCap
public import Durer.AsymptoticCapBridge.LargeTetBridge

import Mathlib.Tactic.Linarith

public section

/-!
# Zero-Compute 4-Cap Regular Tetrahedron Mesh Certificates (`Durer.AsymptoticCapBridge.TetMeshCert`)

Proves all five 4-cap regular tetrahedron combinatorics hypotheses (`htrisValid`, `hclosed`,
`hminDeg`, `hdualTree`, `hpart4`) required by `regTet_asymptotic_counterexample_with_angle`
**purely propositionally from single-cap checks**, eliminating ALL `O(F_tet log F_tet)`
kernel sorting and `BitTree.ofList` evaluation on `4,228` triangles / `12,684` edges!
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Helper Properties of `canonTetVmap` -/

private lemma canonTetVmap_length (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) :
    (canonTetVmap n k).length = n := by
  unfold canonTetVmap
  rw [List.length_append, List.length_map, List.length_range]
  fin_cases k <;> simp [canonTetRim] <;> omega

private lemma canonTetVmap_getD_rim (n : ℕ) (k : Fin 4) (i : ℕ) (hi : i < 3) :
    (canonTetVmap n k).getD i 0 = (canonTetRim k).getD i 0 := by
  have hrlen : (canonTetRim k).length = 3 := by fin_cases k <;> rfl
  unfold canonTetVmap
  rw [list_getD_eq_getElem _ _ (by simp [hrlen]; omega),
      list_getD_eq_getElem _ _ (by omega),
      List.getElem_append_left (by omega)]

private lemma canonTetVmap_getD_int (n : ℕ) (k : Fin 4) (v : Fin n) (hv : 3 ≤ v.val) :
    (canonTetVmap n k).getD v.val 0 = 4 + k.val * (n - 3) + (v.val - 3) := by
  have hrlen : (canonTetRim k).length = 3 := by fin_cases k <;> rfl
  have hlen : (canonTetVmap n k).length = n := canonTetVmap_length n (by have := v.isLt; omega) k
  rw [list_getD_eq_getElem _ _ (by omega)]
  unfold canonTetVmap
  rw [List.getElem_append_right (by omega)]
  simp only [hrlen, List.getElem_map, List.getElem_range]

private lemma canonTetVmap_getD_ge4 (n : ℕ) (k : Fin 4) (v : Fin n) (hv : 3 ≤ v.val) :
    4 ≤ (canonTetVmap n k).getD v.val 0 := by
  rw [canonTetVmap_getD_int n k v hv]; omega

private lemma canonTetVmap_getD_lt4 (n : ℕ) (k : Fin 4) (v : Fin n) (hv : v.val < 3) :
    (canonTetVmap n k).getD v.val 0 < 4 := by
  rw [canonTetVmap_getD_rim n k v.val hv]
  fin_cases k <;> interval_cases v.val <;> decide

private lemma canonTetVmap_getD_lt (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) (v : Fin n) :
    (canonTetVmap n k).getD v.val 0 < 4 + 4 * (n - 3) := by
  by_cases hv : v.val < 3
  · have := canonTetVmap_getD_lt4 n k v hv; omega
  · rw [canonTetVmap_getD_int n k v (by omega)]
    have hk : k.val ≤ 3 := by omega
    have hmul : k.val * (n - 3) ≤ 3 * (n - 3) := Nat.mul_le_mul_right _ hk
    have hvn := v.isLt
    omega

private lemma canonTetVmap_inj (n : ℕ) (k : Fin 4) :
    Function.Injective (fun v : Fin n => (canonTetVmap n k).getD v.val 0) := by
  intro u v huv
  dsimp only at huv
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
  · rw [canonTetVmap_getD_rim n k u.val hu, canonTetVmap_getD_rim n k v.val hv] at huv
    ext
    fin_cases k <;> interval_cases hu' : u.val <;> interval_cases hv' : v.val <;>
      simp [canonTetRim, hu', hv'] at huv ⊢
  · exfalso; have := canonTetVmap_getD_lt4 n k u hu; have := canonTetVmap_getD_ge4 n k v (by omega); omega
  · exfalso; have := canonTetVmap_getD_ge4 n k u (by omega); have := canonTetVmap_getD_lt4 n k v hv; omega
  · rw [canonTetVmap_getD_int n k u (by omega), canonTetVmap_getD_int n k v (by omega)] at huv
    ext; omega

private lemma canonTetVmap_int_disj (n : ℕ) {k1 k2 : Fin 4} (hk : k1 ≠ k2)
    (u v : Fin n) (hu : 3 ≤ u.val) (hv : 3 ≤ v.val) :
    (canonTetVmap n k1).getD u.val 0 ≠ (canonTetVmap n k2).getD v.val 0 := by
  rw [canonTetVmap_getD_int n k1 u hu, canonTetVmap_getD_int n k2 v hv]
  intro heq
  have hu' : u.val - 3 < n - 3 := by have := u.isLt; omega
  have hv' : v.val - 3 < n - 3 := by have := v.isLt; omega
  have h1 : k1.val * (n - 3) + (u.val - 3) = k2.val * (n - 3) + (v.val - 3) := by omega
  have hk_ne : k1.val ≠ k2.val := fun h => hk (Fin.ext h)
  rcases lt_or_gt_of_ne hk_ne with hlt | hlt
  · have : (k1.val + 1) * (n - 3) ≤ k2.val * (n - 3) := Nat.mul_le_mul_right _ hlt
    nlinarith
  · have : (k2.val + 1) * (n - 3) ≤ k1.val * (n - 3) := Nat.mul_le_mul_right _ hlt
    nlinarith

private lemma canonTetVmap_mem_iff (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) (x : ℕ) :
    x ∈ canonTetVmap n k ↔ ∃ v : Fin n, (canonTetVmap n k).getD v.val 0 = x := by
  have hlen := canonTetVmap_length n hn k
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [list_getD_eq_getElem _ _ hi]
  · rintro ⟨v, rfl⟩
    rw [list_getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

/-! ## 1. Zero-Compute `htrisValid` -/

theorem canonTetTris_valid_of_cap (C0 : CapComplex)
    (hdist : C0.faces.all (fun (a, b, c) => a != b && b != c && c != a) = true) :
    (canonTetTris C0).all (fun (a, b, c) =>
      let nV := 4 + 4 * (C0.n - 3)
      decide (a < nV) && decide (b < nV) && decide (c < nV) &&
      decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true := by
  have hn3 : 3 ≤ C0.n := le_trans C0.nRim_ge C0.nRim_le
  rw [List.all_eq_true]
  intro t ht
  unfold canonTetTris at ht
  simp only [List.mem_append, List.mem_map] at ht
  have hcap : ∀ (k : Fin 4) (f : Fin C0.n × Fin C0.n × Fin C0.n), f ∈ C0.faces →
      let (a, b, c) := mapCapFace (canonTetVmap C0.n k) f
      let nV := 4 + 4 * (C0.n - 3)
      (decide (a < nV) && decide (b < nV) && decide (c < nV) &&
       decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true := by
    intro k f hf
    have hd := List.all_eq_true.mp hdist f hf
    simp only [Bool.and_eq_true, bne_iff_ne] at hd
    dsimp only [mapCapFace]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨canonTetVmap_getD_lt C0.n hn3 k f.1,
                canonTetVmap_getD_lt C0.n hn3 k f.2.1⟩,
               canonTetVmap_getD_lt C0.n hn3 k f.2.2⟩,
              fun h => hd.1.1 (canonTetVmap_inj C0.n k h)⟩,
             fun h => hd.1.2 (canonTetVmap_inj C0.n k h)⟩,
            fun h => hd.2 (canonTetVmap_inj C0.n k h)⟩
  rcases ht with (((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact hcap 0 f hf
  · exact hcap 1 f hf
  · exact hcap 2 f hf
  · exact hcap 3 f hf

/-! ## 2. Zero-Compute `hclosed` -/

private lemma canonTetRim_dirEdges_disj (k1 k2 : Fin 4) (hk : k1 ≠ k2) :
    ∀ p ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)),
    ∀ q ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)),
      ((canonTetRim k1).getD p.1 0, (canonTetRim k1).getD p.2 0) ≠
      ((canonTetRim k2).getD q.1 0, (canonTetRim k2).getD q.2 0) := by
  fin_cases k1 <;> fin_cases k2
  all_goals first
    | exact absurd rfl hk
    | decide

private lemma canonTetRim_dirEdges_swap (k : Fin 4) :
    ∀ p ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)),
      ∃ (k' : Fin 4) (q : ℕ × ℕ), q ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)) ∧
        ((canonTetRim k).getD p.2 0, (canonTetRim k).getD p.1 0) =
        ((canonTetRim k').getD q.1 0, (canonTetRim k').getD q.2 0) := by
  fin_cases k <;> decide

theorem canonTetTris_closed_of_mesh (C0 : CapComplex)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (hmesh : checkCapTriangulationMesh C0 nbrs = true)
    (hdist : C0.faces.all (fun (a, b, c) => a != b && b != c && c != a) = true) :
    (let sf := msort lePairNat (fwdEdges (canonTetTris C0))
     let sr := msort lePairNat (revEdges (canonTetTris C0))
     isStrictlySorted ltPairNat sf && (sf == sr)) = true := by
  unfold checkCapTriangulationMesh at hmesh
  simp only [Bool.and_eq_true, beq_iff_eq] at hmesh
  obtain ⟨⟨⟨⟨_, hss⟩, hms_eq⟩, _⟩, _⟩ := hmesh
  have hnd_cap : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Nodup :=
    (msort_perm lePairNat _).nodup_iff.mp
      (nodup_of_isStrictlySorted ltPairNat ltPairNat_irrefl ltPairNat_trans _ hss)
  have hperm_cap : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Perm
      (capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)]) :=
    (msort_perm lePairNat _).symm.trans (hms_eq ▸ msort_perm lePairNat _)
  have hnd_fwd_cap : (capFwdEdgesNat C0).Nodup := (List.nodup_append.mp hnd_cap).1
  have hdisj_rev_rim : ∀ x ∈ capFwdEdgesNat C0,
      x ≠ (1, 0) ∧ x ≠ (2, 1) ∧ x ≠ (0, 2) := by
    intro x hx
    have hd := (List.nodup_append.mp hnd_cap).2.2 x hx
    exact ⟨hd (1, 0) (by simp), hd (2, 1) (by simp), hd (0, 2) (by simp)⟩
  have hcap_bound_ne : ∀ p ∈ capFwdEdgesNat C0, p.1 < C0.n ∧ p.2 < C0.n ∧ p.1 ≠ p.2 := by
    intro p hp; unfold capFwdEdgesNat at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨f, hf, hpf⟩ := hp
    have hd := List.all_eq_true.mp hdist f hf
    simp only [Bool.and_eq_true, bne_iff_ne] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpf
    rcases hpf with rfl | rfl | rfl
    · exact ⟨f.1.isLt, f.2.1.isLt, fun h => hd.1.1 (Fin.ext h)⟩
    · exact ⟨f.2.1.isLt, f.2.2.isLt, fun h => hd.1.2 (Fin.ext h)⟩
    · exact ⟨f.2.2.isLt, f.1.isLt, fun h => hd.2 (Fin.ext h)⟩
  have hcap_rim_only : ∀ p ∈ capFwdEdgesNat C0, p.1 < 3 → p.2 < 3 →
      p ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)) := by
    intro p hp h1 h2
    obtain ⟨_, _, hne⟩ := hcap_bound_ne p hp
    obtain ⟨hr1, hr2, hr3⟩ := hdisj_rev_rim p hp
    rcases p with ⟨a, b⟩
    dsimp only at h1 h2 hne
    interval_cases a <;> interval_cases b <;> simp_all
  have hrev_cap_eq : capRevEdgesNat C0 = (capFwdEdgesNat C0).map Prod.swap := by
    unfold capRevEdgesNat capFwdEdgesNat; rw [List.map_flatMap]; rfl
  have hrim_in_cap : ∀ p ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)), p ∈ capFwdEdgesNat C0 := by
    intro p hp
    have hps : p.swap ∈ ([(1, 0), (2, 1), (0, 2)] : List (ℕ × ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl <;> simp [Prod.swap]
    have hm1 : p.swap ∈ capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)] :=
      List.mem_append_right _ hps
    have hm2 := hperm_cap.mem_iff.mp hm1
    rcases List.mem_append.mp hm2 with hrev | hrim'
    · rw [hrev_cap_eq, List.mem_map] at hrev
      obtain ⟨q, hq, hqs⟩ := hrev
      have hqp : q = p := by cases p; cases q; simp [Prod.swap] at hqs; exact Prod.ext hqs.2 hqs.1
      exact hqp ▸ hq
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hrim'
      rcases hp with rfl | rfl | rfl <;> simp [Prod.swap] at hrim'
  let mapEdge (k : Fin 4) (p : ℕ × ℕ) : ℕ × ℕ :=
    ((canonTetVmap C0.n k).getD p.1 0, (canonTetVmap C0.n k).getD p.2 0)
  have hfwd_cap_eq : ∀ k : Fin 4,
      fwdEdges (C0.faces.map (mapCapFace (canonTetVmap C0.n k))) =
        (capFwdEdgesNat C0).map (mapEdge k) := by
    intro k; unfold fwdEdges capFwdEdgesNat; rw [List.flatMap_map, List.map_flatMap]; congr 1
  have hfwd_all : fwdEdges (canonTetTris C0) =
      (capFwdEdgesNat C0).map (mapEdge 0) ++
      (capFwdEdgesNat C0).map (mapEdge 1) ++
      (capFwdEdgesNat C0).map (mapEdge 2) ++
      (capFwdEdgesNat C0).map (mapEdge 3) := by
    unfold canonTetTris fwdEdges
    simp only [List.flatMap_append]
    rw [← hfwd_cap_eq 0, ← hfwd_cap_eq 1, ← hfwd_cap_eq 2, ← hfwd_cap_eq 3]; rfl
  have hrev_eq_swap : revEdges (canonTetTris C0) = (fwdEdges (canonTetTris C0)).map Prod.swap := by
    unfold revEdges fwdEdges; rw [List.map_flatMap]; rfl
  have hnd_k : ∀ k : Fin 4, ((capFwdEdgesNat C0).map (mapEdge k)).Nodup := by
    intro k
    rw [List.nodup_map_iff_inj_on hnd_fwd_cap]
    intro p hp q hq hpq
    obtain ⟨hp1, hp2, _⟩ := hcap_bound_ne p hp
    obtain ⟨hq1, hq2, _⟩ := hcap_bound_ne q hq
    have h1 := canonTetVmap_inj C0.n k (show (canonTetVmap C0.n k).getD (⟨p.1, hp1⟩ : Fin C0.n).val 0 =
      (canonTetVmap C0.n k).getD (⟨q.1, hq1⟩ : Fin C0.n).val 0 from (Prod.mk.inj hpq).1)
    have h2 := canonTetVmap_inj C0.n k (show (canonTetVmap C0.n k).getD (⟨p.2, hp2⟩ : Fin C0.n).val 0 =
      (canonTetVmap C0.n k).getD (⟨q.2, hq2⟩ : Fin C0.n).val 0 from (Prod.mk.inj hpq).2)
    exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
  have hdisj_k : ∀ (k1 k2 : Fin 4), k1 ≠ k2 →
      List.Disjoint ((capFwdEdgesNat C0).map (mapEdge k1)) ((capFwdEdgesNat C0).map (mapEdge k2)) := by
    intro k1 k2 hk x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hx2
    obtain ⟨hp1, hp2, _⟩ := hcap_bound_ne p hp
    obtain ⟨hq1, hq2, _⟩ := hcap_bound_ne q hq
    have he1 := (Prod.mk.inj hEq).1
    have he2 := (Prod.mk.inj hEq).2
    by_cases hp1_lt : p.1 < 3
    · by_cases hp2_lt : p.2 < 3
      · by_cases hq1_lt : q.1 < 3
        · by_cases hq2_lt : q.2 < 3
          · have hpr := hcap_rim_only p hp hp1_lt hp2_lt
            have hqr := hcap_rim_only q hq hq1_lt hq2_lt
            have h1' : (canonTetRim k1).getD p.1 0 = (canonTetRim k2).getD q.1 0 := by
              rw [← canonTetVmap_getD_rim C0.n k1 p.1 hp1_lt, ← canonTetVmap_getD_rim C0.n k2 q.1 hq1_lt]; exact he1.symm
            have h2' : (canonTetRim k1).getD p.2 0 = (canonTetRim k2).getD q.2 0 := by
              rw [← canonTetVmap_getD_rim C0.n k1 p.2 hp2_lt, ← canonTetVmap_getD_rim C0.n k2 q.2 hq2_lt]; exact he2.symm
            exact canonTetRim_dirEdges_disj k1 k2 hk p hpr q hqr (Prod.ext h1' h2')
          · have hlt := canonTetVmap_getD_lt4 C0.n k1 ⟨p.2, hp2⟩ hp2_lt
            have hge := canonTetVmap_getD_ge4 C0.n k2 ⟨q.2, hq2⟩ (by dsimp; omega)
            dsimp only at hlt hge; omega
        · have hlt := canonTetVmap_getD_lt4 C0.n k1 ⟨p.1, hp1⟩ hp1_lt
          have hge := canonTetVmap_getD_ge4 C0.n k2 ⟨q.1, hq1⟩ (by dsimp; omega)
          dsimp only at hlt hge; omega
      · by_cases hq2_lt : q.2 < 3
        · have hge := canonTetVmap_getD_ge4 C0.n k1 ⟨p.2, hp2⟩ (by dsimp; omega)
          have hlt := canonTetVmap_getD_lt4 C0.n k2 ⟨q.2, hq2⟩ hq2_lt
          dsimp only at hlt hge; omega
        · exact canonTetVmap_int_disj C0.n hk ⟨p.2, hp2⟩ ⟨q.2, hq2⟩ (by dsimp; omega) (by dsimp; omega) he2.symm
    · by_cases hq1_lt : q.1 < 3
      · have hge := canonTetVmap_getD_ge4 C0.n k1 ⟨p.1, hp1⟩ (by dsimp; omega)
        have hlt := canonTetVmap_getD_lt4 C0.n k2 ⟨q.1, hq1⟩ hq1_lt
        dsimp only at hlt hge; omega
      · exact canonTetVmap_int_disj C0.n hk ⟨p.1, hp1⟩ ⟨q.1, hq1⟩ (by dsimp; omega) (by dsimp; omega) he1.symm
  have hfwd_nd : (fwdEdges (canonTetTris C0)).Nodup := by
    rw [hfwd_all]
    have hd01 := hdisj_k 0 1 (by decide)
    have hd02 := hdisj_k 0 2 (by decide)
    have hd03 := hdisj_k 0 3 (by decide)
    have hd12 := hdisj_k 1 2 (by decide)
    have hd13 := hdisj_k 1 3 (by decide)
    have hd23 := hdisj_k 2 3 (by decide)
    rw [List.nodup_append]; refine ⟨?_, hnd_k 3, ?_⟩
    · rw [List.nodup_append]; refine ⟨?_, hnd_k 2, ?_⟩
      · rw [List.nodup_append]; exact ⟨hnd_k 0, hnd_k 1, fun x hx y hy hxy => hd01 hx (hxy ▸ hy)⟩
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with h0 | h1
        · exact hd02 h0 hy
        · exact hd12 h1 hy
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · exact hd03 h0 hy
        · exact hd13 h1 hy
      · exact hd23 h2 hy
  have hmem_all_iff : ∀ x, x ∈ fwdEdges (canonTetTris C0) ↔
      ∃ (k : Fin 4) (p : ℕ × ℕ), p ∈ capFwdEdgesNat C0 ∧ mapEdge k p = x := by
    intro x; rw [hfwd_all]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨0, p, hp, rfl⟩
      · exact ⟨1, p, hp, rfl⟩
      · exact ⟨2, p, hp, rfl⟩
      · exact ⟨3, p, hp, rfl⟩
    · rintro ⟨k, p, hp, rfl⟩
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))
      · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · exact Or.inr ⟨p, hp, rfl⟩
  have hswap_closed : ∀ x ∈ fwdEdges (canonTetTris C0), x.swap ∈ fwdEdges (canonTetTris C0) := by
    intro x hx
    obtain ⟨k, p, hp, rfl⟩ := (hmem_all_iff x).mp hx
    by_cases hpr : p ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ))
    · obtain ⟨k', q, hqr, hqeq⟩ := canonTetRim_dirEdges_swap k p hpr
      have hp1 : p.1 < 3 := by simp at hpr; rcases hpr with rfl | rfl | rfl <;> omega
      have hp2 : p.2 < 3 := by simp at hpr; rcases hpr with rfl | rfl | rfl <;> omega
      have hq1 : q.1 < 3 := by simp at hqr; rcases hqr with rfl | rfl | rfl <;> omega
      have hq2 : q.2 < 3 := by simp at hqr; rcases hqr with rfl | rfl | rfl <;> omega
      rw [hmem_all_iff]
      refine ⟨k', q, hrim_in_cap q hqr, ?_⟩
      dsimp only [mapEdge, Prod.swap]
      rw [canonTetVmap_getD_rim C0.n k' q.1 hq1, canonTetVmap_getD_rim C0.n k' q.2 hq2,
          canonTetVmap_getD_rim C0.n k p.2 hp2, canonTetVmap_getD_rim C0.n k p.1 hp1]
      exact hqeq.symm
    · have hm : p ∈ capRevEdgesNat C0 ++ [(0, 1), (1, 2), (2, 0)] :=
        hperm_cap.mem_iff.mp (List.mem_append_left _ hp)
      have hrev_p : p ∈ capRevEdgesNat C0 := (List.mem_append.mp hm).resolve_right hpr
      rw [hrev_cap_eq, List.mem_map] at hrev_p
      obtain ⟨q, hq, hqs⟩ := hrev_p
      have hq_eq : q = p.swap := by cases p; cases q; simp [Prod.swap] at hqs; exact Prod.ext hqs.2 hqs.1
      rw [hmem_all_iff]
      exact ⟨k, p.swap, hq_eq ▸ hq, rfl⟩
  have hrev_nd : (revEdges (canonTetTris C0)).Nodup := by
    rw [hrev_eq_swap]
    exact hfwd_nd.map (fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by simp [Prod.swap] at h; exact Prod.ext h.2 h.1)
  have hperm_all : (fwdEdges (canonTetTris C0)).Perm (revEdges (canonTetTris C0)) := by
    rw [List.perm_ext_iff_of_nodup hfwd_nd hrev_nd]
    intro x; rw [hrev_eq_swap, List.mem_map]
    constructor
    · intro hx; exact ⟨x.swap, hswap_closed x hx, by cases x; rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hswap_closed y hy
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨isStrictlySorted_msort_lePairNat_of_nodup _ hfwd_nd,
         msort_lePairNat_eq_of_perm hperm_all⟩

/-! ## 3. Zero-Compute `hminDeg4` -/

private lemma count_vertIncidences_ge_nbrs (C0 : CapComplex)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length)
    (hnbrs : checkNbrs C0 nbrs = true)
    (hleftF : checkLeftF C0 nbrs leftF = true)
    (hdist : C0.faces.all (fun (a, b, c) => a != b && b != c && c != a) = true)
    (k : Fin 4) (u : Fin C0.n) :
    (nbrs u).length ≤
      (vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n k)))).count
        ((canonTetVmap C0.n k).getD u.val 0) := by
  have hu_nd : (nbrs u).Nodup := by
    unfold checkNbrs at hnbrs
    have h := List.all_eq_true.mp hnbrs u (List.mem_finRange u)
    simp only [Bool.and_eq_true] at h
    exact nodup_of_listNodup h.1.1
  have hlf_inj : Set.InjOn (fun w : Fin C0.n => leftF u w) {w | w ∈ nbrs u} := by
    intro w1 hw1 w2 hw2 heq
    dsimp only at heq
    have h1 := (hasDirEdgeB_iff _ _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hleftF u (List.mem_finRange u)) w1 hw1)
    have h2 := (hasDirEdgeB_iff _ _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hleftF u (List.mem_finRange u)) w2 hw2)
    have hEqF : C0.faces[leftF u w1] = C0.faces[leftF u w2] :=
      congrArg (fun idx : Fin C0.faces.length => C0.faces[idx]) heq
    rw [hEqF] at h1
    have hd := List.all_eq_true.mp hdist C0.faces[leftF u w2] (List.getElem_mem _)
    simp only [Bool.and_eq_true, bne_iff_ne] at hd
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
      rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact hb1.symm.trans hb2
    · exact absurd (ha1.trans ha2.symm) hd.1.1
    · exact absurd (ha2.trans ha1.symm) hd.2
    · exact absurd (ha2.trans ha1.symm) hd.1.1
    · exact hb1.symm.trans hb2
    · exact absurd (ha1.trans ha2.symm) hd.1.2
    · exact absurd (ha1.trans ha2.symm) hd.2
    · exact absurd (ha2.trans ha1.symm) hd.1.2
    · exact hb1.symm.trans hb2
  -- Map `w ∈ nbrs u` injectively into face indices `fi ∈ List.finRange C0.faces.length`
  let faceIdxs : List C0.FaceIdx := (nbrs u).map (fun w => leftF u w)
  have hfi_nd : faceIdxs.Nodup := List.nodup_map_iff_inj_on hu_nd |>.mpr hlf_inj
  let target := (canonTetVmap C0.n k).getD u.val 0
  let faceVerts (fi : C0.FaceIdx) : List ℕ :=
    let t := mapCapFace (canonTetVmap C0.n k) C0.faces[fi]
    [t.1, t.2.1, t.2.2]
  have hface_hit : ∀ fi ∈ faceIdxs, target ∈ faceVerts fi := by
    intro fi hfi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfi
    have hd := (hasDirEdgeB_iff _ _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hleftF u (List.mem_finRange u)) w hw)
    dsimp only [faceVerts, mapCapFace, target]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [h1]
    · right; left; rw [h1]
    · right; right; rw [h1]
  have hcount_flat : ∀ (l : List C0.FaceIdx), l.Nodup →
      (∀ fi ∈ l, target ∈ faceVerts fi) →
      ∀ (all : List C0.FaceIdx), (∀ fi ∈ l, fi ∈ all) → all.Nodup →
      l.length ≤ (all.flatMap faceVerts).count target := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons a tl ih =>
      intro hnd hhit all hsub hall_nd
      rw [List.nodup_cons] at hnd
      have ha_in : a ∈ all := hsub a (by simp)
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha_in
      have hperm_all : (l1 ++ a :: l2).Perm (a :: (l1 ++ l2)) := List.perm_middle
      have hperm_fm : ((l1 ++ a :: l2).flatMap faceVerts).Perm
          ((a :: (l1 ++ l2)).flatMap faceVerts) :=
        hperm_all.flatMap (fun _ _ => List.Perm.refl _)
      rw [hperm_fm.count_eq, List.flatMap_cons, List.count_append]
      have ha_pos : 1 ≤ (faceVerts a).count target :=
        List.count_pos_iff.mpr (hhit a (by simp))
      have hall_nd' : (l1 ++ l2).Nodup := (List.nodup_cons.mp (hperm_all.nodup_iff.mp hall_nd)).2
      have hsub' : ∀ fi ∈ tl, fi ∈ l1 ++ l2 := by
        intro fi hfi
        have hm := hperm_all.mem_iff.mp (hsub fi (by simp [hfi]))
        rcases List.mem_cons.mp hm with rfl | h'
        · exact absurd hfi hnd.1
        · exact h'
      have hrec := ih hnd.2 (fun fi hfi => hhit fi (by simp [hfi])) (l1 ++ l2) hsub' hall_nd'
      simp only [List.length_cons]; omega
  have hstep := hcount_flat faceIdxs hfi_nd hface_hit (List.finRange C0.faces.length)
    (fun fi _ => List.mem_finRange fi) (List.nodup_finRange _)
  have hvi_eq : vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n k))) =
      (List.finRange C0.faces.length).flatMap faceVerts := by
    unfold vertIncidences
    have hfl : C0.faces = (List.finRange C0.faces.length).map (fun fi => C0.faces[fi]) := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hfl, List.map_map, List.flatMap_map]
    rfl
  rw [hvi_eq]
  have hfl_len : faceIdxs.length = (nbrs u).length := List.length_map _
  simpa only [hfl_len] using hstep

theorem canonTetTris_minDeg4_of_cap (C0 : CapComplex)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (leftF : Fin C0.n → Fin C0.n → Fin C0.faces.length)
    (hnbrs : checkNbrs C0 nbrs = true)
    (hleftF : checkLeftF C0 nbrs leftF = true)
    (hdist : C0.faces.all (fun (a, b, c) => a != b && b != c && c != a) = true)
    (hdeg : (List.finRange C0.n).all (fun u => decide ((if u.val < 3 then 2 else 4) ≤ (nbrs u).length)) = true) :
    checkMinDegree (4 + 4 * (C0.n - 3)) (canonTetTris C0) 4 = true := by
  have hn3 : 3 ≤ C0.n := le_trans C0.nRim_ge C0.nRim_le
  apply checkMinDegree_of_count
  intro v hv
  have hvi_split : (vertIncidences (canonTetTris C0)).count v =
      (vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n 0)))).count v +
      (vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n 1)))).count v +
      (vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n 2)))).count v +
      (vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n 3)))).count v := by
    unfold canonTetTris vertIncidences
    simp only [List.flatMap_append, List.count_append]
  rw [hvi_split]
  have hdeg_u : ∀ u : Fin C0.n, (if u.val < 3 then 2 else 4) ≤ (nbrs u).length := fun u =>
    of_decide_eq_true (List.all_eq_true.mp hdeg u (List.mem_finRange u))
  by_cases hv4 : v < 4
  · -- Corner vertices 0, 1, 2, 3 each appear in 3 caps with ≥ 2 neighbors each -> ≥ 6 ≥ 4!
    have hge2 : ∀ (k : Fin 4) (r : Fin C0.n), r.val < 3 → (canonTetRim k).getD r.val 0 = v →
        2 ≤ (vertIncidences (C0.faces.map (mapCapFace (canonTetVmap C0.n k)))).count v := by
      intro k r hr hrv
      have h1 := count_vertIncidences_ge_nbrs C0 nbrs leftF hnbrs hleftF hdist k r
      have h2 := hdeg_u r; simp only [hr, ↓reduceIte] at h2
      rw [canonTetVmap_getD_rim C0.n k r.val hr, hrv] at h1
      omega
    interval_cases v
    · have c0 := hge2 0 ⟨0, by omega⟩ (by dsimp; omega) rfl
      have c1 := hge2 1 ⟨1, by omega⟩ (by dsimp; omega) rfl
      omega
    · have c0 := hge2 0 ⟨1, by omega⟩ (by dsimp; omega) rfl
      have c1 := hge2 1 ⟨0, by omega⟩ (by dsimp; omega) rfl
      omega
    · have c0 := hge2 0 ⟨2, by omega⟩ (by dsimp; omega) rfl
      have c2 := hge2 2 ⟨0, by omega⟩ (by dsimp; omega) rfl
      omega
    · have c1 := hge2 1 ⟨2, by omega⟩ (by dsimp; omega) rfl
      have c2 := hge2 2 ⟨1, by omega⟩ (by dsimp; omega) rfl
      omega
  · -- Interior vertex `v = 4 + k * (C0.n - 3) + r`
    have hm_pos : 0 < C0.n - 3 := by omega
    set k_val := (v - 4) / (C0.n - 3)
    set r := (v - 4) % (C0.n - 3)
    have hk_lt : k_val < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hr_lt : r < C0.n - 3 := Nat.mod_lt _ hm_pos
    let k : Fin 4 := ⟨k_val, hk_lt⟩
    let u : Fin C0.n := ⟨3 + r, by omega⟩
    have hu_eq : (canonTetVmap C0.n k).getD u.val 0 = v := by
      rw [canonTetVmap_getD_int C0.n k u (by dsimp [u]; omega)]
      dsimp only [k, u, k_val, r]
      have hdm := Nat.div_add_mod (v - 4) (C0.n - 3)
      have : (v - 4) / (C0.n - 3) * (C0.n - 3) + (v - 4) % (C0.n - 3) = v - 4 := by
        simpa [Nat.mul_comm] using hdm
      omega
    have h1 := count_vertIncidences_ge_nbrs C0 nbrs leftF hnbrs hleftF hdist k u
    have h2 := hdeg_u u
    have hu_ge : ¬ (u.val < 3) := by dsimp [u]; omega
    simp only [hu_ge, ↓reduceIte] at h2
    rw [hu_eq] at h1
    have hkv : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by
      have : k.val < 4 := k.isLt; omega
    rcases hkv with h | h | h | h
    · have hk0 : k = 0 := Fin.ext h; rw [hk0] at h1; omega
    · have hk1 : k = 1 := Fin.ext h; rw [hk1] at h1; omega
    · have hk2 : k = 2 := Fin.ext h; rw [hk2] at h1; omega
    · have hk3 : k = 3 := Fin.ext h; rw [hk3] at h1; omega

/-! ## 4. Zero-Compute `hdualTree` -/

@[expose] def checkCapDualTreeRoot (C0 : CapComplex)
    (faceGet : Fin C0.faces.length → Fin C0.n × Fin C0.n × Fin C0.n)
    (root : Fin C0.faces.length)
    (par : Fin C0.faces.length → Fin C0.faces.length)
    (dep : Fin C0.faces.length → ℕ) : Bool :=
  (dep root == 0) &&
  (List.finRange C0.faces.length).all fun fi =>
    if fi == root then true
    else
      let p := par fi
      let f1 := faceGet fi
      let f2 := faceGet p
      decide (dep p < dep fi) &&
      sharesEdgeIdx (f1.1.val, f1.2.1.val, f1.2.2.val) (f2.1.val, f2.2.1.val, f2.2.2.val)

@[expose] def canonTetDualTree (C0 : CapComplex)
    (par0 par1 par2 par3 : Fin C0.faces.length → Fin C0.faces.length)
    (dep0 dep1 dep2 dep3 : Fin C0.faces.length → ℕ)
    (rim01 rim20 rim12 : Fin C0.faces.length) : List (ℕ × ℕ) :=
  let F := C0.faces.length
  let d1 := dep0 rim01 + 1
  let d2 := dep0 rim20 + 1
  let d3 := dep0 rim12 + 1
  ((List.finRange F).map fun fi => ((par0 fi).val, dep0 fi)) ++
  ((List.finRange F).map fun fi =>
    if fi == rim01 then (rim01.val, d1) else (F + (par1 fi).val, d1 + dep1 fi)) ++
  ((List.finRange F).map fun fi =>
    if fi == rim20 then (rim20.val, d2) else (2 * F + (par2 fi).val, d2 + dep2 fi)) ++
  ((List.finRange F).map fun fi =>
    if fi == rim12 then (rim12.val, d3) else (3 * F + (par3 fi).val, d3 + dep3 fi))

private lemma sharesEdgeIdx_mapCapFace {n : ℕ} (k : Fin 4) (f1 f2 : Fin n × Fin n × Fin n)
    (h : sharesEdgeIdx (f1.1.val, f1.2.1.val, f1.2.2.val) (f2.1.val, f2.2.1.val, f2.2.2.val) = true) :
    sharesEdgeIdx (mapCapFace (canonTetVmap n k) f1) (mapCapFace (canonTetVmap n k) f2) = true := by
  unfold mapCapFace
  unfold sharesEdgeIdx at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have himp : ∀ (u : Fin n),
      ((u.val == f2.1.val || u.val == f2.2.1.val || u.val == f2.2.2.val) = true) →
      (((canonTetVmap n k).getD u.val 0 == (canonTetVmap n k).getD f2.1.val 0 ||
        (canonTetVmap n k).getD u.val 0 == (canonTetVmap n k).getD f2.2.1.val 0 ||
        (canonTetVmap n k).getD u.val 0 == (canonTetVmap n k).getD f2.2.2.val 0) = true) := by
    intro u hu
    simp only [Bool.or_eq_true, beq_iff_eq] at hu ⊢
    rcases hu with (h1 | h1) | h1
    · exact Or.inl (Or.inl (by rw [h1]))
    · exact Or.inl (Or.inr (by rw [h1]))
    · exact Or.inr (by rw [h1])
  have hite : ∀ (u : Fin n),
      (if (u.val == f2.1.val || u.val == f2.2.1.val || u.val == f2.2.2.val) = true then 1 else 0) ≤
      (if ((canonTetVmap n k).getD u.val 0 == (canonTetVmap n k).getD f2.1.val 0 ||
           (canonTetVmap n k).getD u.val 0 == (canonTetVmap n k).getD f2.2.1.val 0 ||
           (canonTetVmap n k).getD u.val 0 == (canonTetVmap n k).getD f2.2.2.val 0) = true then 1 else 0) := by
    intro u
    by_cases hu : (u.val == f2.1.val || u.val == f2.2.1.val || u.val == f2.2.2.val) = true
    · rw [if_pos hu, if_pos (himp u hu)]
    · rw [if_neg hu]; exact Nat.zero_le _
  have h1 := hite f1.1; have h2 := hite f1.2.1; have h3 := hite f1.2.2
  omega

private lemma checkDualTreeGo_of_forall (m : ℕ) (tTree : BitTree (ℕ × ℕ × ℕ)) (pTree : BitTree (ℕ × ℕ)) :
    ∀ (i : ℕ) (rest : List (ℕ × ℕ)),
      (∀ (j : ℕ) (hj : j < rest.length),
        let (par, dep) := rest[j]'hj
        if i + j = 0 then dep = 0
        else par < m ∧ (pTree.getD par (0, 0)).2 < dep ∧
          sharesEdgeIdx (tTree.getD (i + j) (0, 0, 0)) (tTree.getD par (0, 0, 0)) = true) →
      checkDualTreeGo m tTree pTree i rest = true
  | _, [], _ => rfl
  | i, (par, dep) :: rest, h => by
    unfold checkDualTreeGo
    rw [Bool.and_eq_true]
    refine ⟨?_, checkDualTreeGo_of_forall m tTree pTree (i + 1) rest fun j hj => ?_⟩
    · have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      by_cases hi : i = 0
      · subst hi; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]; exact h0
      · have hbi : (i == 0) = false := beq_false_of_ne hi
        simp only [hbi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        simp only [hi, ↓reduceIte] at h0
        exact ⟨⟨h0.1, h0.2.1⟩, h0.2.2⟩
    · have hj' := h (j + 1) (by simp; omega)
      have heq : i + (j + 1) = i + 1 + j := by omega
      simpa only [heq, List.getElem_cons_succ] using hj'

private lemma getD_append4_0 {α : Type*} (l0 l1 l2 l3 : List α) (n i : ℕ) (d : α)
    (h0 : l0.length = n) (hi : i < n) :
    (l0 ++ l1 ++ l2 ++ l3).getD i d = l0[i]'(by omega) := by
  rw [list_getD_eq_getElem _ _ (by simp [h0]; omega),
      List.getElem_append_left (by simp [h0]; omega),
      List.getElem_append_left (by simp [h0]; omega),
      List.getElem_append_left (by omega)]

private lemma getD_append4_1 {α : Type*} (l0 l1 l2 l3 : List α) (n i : ℕ) (d : α)
    (h0 : l0.length = n) (h1 : l1.length = n) (hi : i < n) :
    (l0 ++ l1 ++ l2 ++ l3).getD (n + i) d = l1[i]'(by omega) := by
  rw [list_getD_eq_getElem _ _ (by simp [h0, h1]; omega),
      List.getElem_append_left (by simp [h0, h1]; omega),
      List.getElem_append_left (by simp [h0, h1]; omega),
      List.getElem_append_right (by omega)]
  congr 1; omega

private lemma getD_append4_2 {α : Type*} (l0 l1 l2 l3 : List α) (n i : ℕ) (d : α)
    (h0 : l0.length = n) (h1 : l1.length = n) (h2 : l2.length = n) (hi : i < n) :
    (l0 ++ l1 ++ l2 ++ l3).getD (2 * n + i) d = l2[i]'(by omega) := by
  rw [list_getD_eq_getElem _ _ (by simp [h0, h1, h2]; omega),
      List.getElem_append_left (by simp [h0, h1, h2]; omega),
      List.getElem_append_right (by simp [h0, h1]; omega)]
  congr 1; simp [h0, h1]; omega

private lemma getD_append4_3 {α : Type*} (l0 l1 l2 l3 : List α) (n i : ℕ) (d : α)
    (h0 : l0.length = n) (h1 : l1.length = n) (h2 : l2.length = n) (h3 : l3.length = n) (hi : i < n) :
    (l0 ++ l1 ++ l2 ++ l3).getD (3 * n + i) d = l3[i]'(by omega) := by
  rw [list_getD_eq_getElem _ _ (by simp [h0, h1, h2, h3]; omega),
      List.getElem_append_right (by simp [h0, h1, h2]; omega)]
  congr 1; simp [h0, h1, h2]; omega

theorem canonTetTris_dualTree_of_caps (C0 : CapComplex)
    (faceGet : Fin C0.faces.length → Fin C0.n × Fin C0.n × Fin C0.n)
    (hfg : checkIdxTreeMatch C0.faces faceGet = true)
    (par0 par1 par2 par3 : Fin C0.faces.length → Fin C0.faces.length)
    (dep0 dep1 dep2 dep3 : Fin C0.faces.length → ℕ)
    (rim01 rim20 rim12 : Fin C0.faces.length)
    (h0 : checkCapDualTreeRoot C0 faceGet ⟨0, C0.faces_nonempty⟩ par0 dep0 = true)
    (h1 : checkCapDualTreeRoot C0 faceGet rim01 par1 dep1 = true)
    (h2 : checkCapDualTreeRoot C0 faceGet rim20 par2 dep2 = true)
    (h3 : checkCapDualTreeRoot C0 faceGet rim12 par3 dep3 = true)
    (hrim01 : (let f := faceGet rim01; hasDirEdgeB f ⟨0, by have := C0.nRim_ge; have := C0.nRim_le; omega⟩
                                                  ⟨1, by have := C0.nRim_ge; have := C0.nRim_le; omega⟩) = true)
    (hrim20 : (let f := faceGet rim20; hasDirEdgeB f ⟨2, by have := C0.nRim_ge; have := C0.nRim_le; omega⟩
                                                  ⟨0, by have := C0.nRim_ge; have := C0.nRim_le; omega⟩) = true)
    (hrim12 : (let f := faceGet rim12; hasDirEdgeB f ⟨1, by have := C0.nRim_ge; have := C0.nRim_le; omega⟩
                                                  ⟨2, by have := C0.nRim_ge; have := C0.nRim_le; omega⟩) = true) :
    checkDualTree (canonTetTris C0)
      (canonTetDualTree C0 par0 par1 par2 par3 dep0 dep1 dep2 dep3 rim01 rim20 rim12) = true := by
  have heq_f : ∀ i, faceGet i = C0.faces[i] := idxTreeMatch_eq C0.faces faceGet hfg
  let F := C0.faces.length
  have hF_pos : 0 < F := C0.faces_nonempty
  let ts := canonTetTris C0
  let tree := canonTetDualTree C0 par0 par1 par2 par3 dep0 dep1 dep2 dep3 rim01 rim20 rim12
  have hts_len : ts.length = 4 * F := by
    simp only [ts, canonTetTris, List.length_append, List.length_map, F]; omega
  have htree_len : tree.length = 4 * F := by
    simp only [tree, canonTetDualTree, List.length_append, List.length_map, List.length_finRange, F]; omega
  have hts_get0 : ∀ (fi : Fin F), ts.getD fi.val (0, 0, 0) = mapCapFace (canonTetVmap C0.n 0) C0.faces[fi] := by
    intro fi
    dsimp only [ts, canonTetTris]
    rw [getD_append4_0 _ _ _ _ F fi.val (0, 0, 0) (by simp [F]) fi.isLt, List.getElem_map]; rfl
  have hts_get1 : ∀ (fi : Fin F), ts.getD (F + fi.val) (0, 0, 0) = mapCapFace (canonTetVmap C0.n 1) C0.faces[fi] := by
    intro fi
    dsimp only [ts, canonTetTris]
    rw [getD_append4_1 _ _ _ _ F fi.val (0, 0, 0) (by simp [F]) (by simp [F]) fi.isLt, List.getElem_map]; rfl
  have hts_get2 : ∀ (fi : Fin F), ts.getD (2 * F + fi.val) (0, 0, 0) = mapCapFace (canonTetVmap C0.n 2) C0.faces[fi] := by
    intro fi
    dsimp only [ts, canonTetTris]
    rw [getD_append4_2 _ _ _ _ F fi.val (0, 0, 0) (by simp [F]) (by simp [F]) (by simp [F]) fi.isLt, List.getElem_map]; rfl
  have hts_get3 : ∀ (fi : Fin F), ts.getD (3 * F + fi.val) (0, 0, 0) = mapCapFace (canonTetVmap C0.n 3) C0.faces[fi] := by
    intro fi
    dsimp only [ts, canonTetTris]
    rw [getD_append4_3 _ _ _ _ F fi.val (0, 0, 0) (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) fi.isLt, List.getElem_map]; rfl
  have htree_get0 : ∀ (fi : Fin F), tree.getD fi.val (0, 0) = ((par0 fi).val, dep0 fi) := by
    intro fi
    dsimp only [tree, canonTetDualTree]
    rw [getD_append4_0 _ _ _ _ F fi.val (0, 0) (by simp [F]) fi.isLt, List.getElem_map]
    simp
  have htree_get1 : ∀ (fi : Fin F), tree.getD (F + fi.val) (0, 0) =
      if fi == rim01 then (rim01.val, dep0 rim01 + 1) else (F + (par1 fi).val, dep0 rim01 + 1 + dep1 fi) := by
    intro fi
    dsimp only [tree, canonTetDualTree]
    rw [getD_append4_1 _ _ _ _ F fi.val (0, 0) (by simp [F]) (by simp [F]) fi.isLt, List.getElem_map]
    simp [F]
  have htree_get2 : ∀ (fi : Fin F), tree.getD (2 * F + fi.val) (0, 0) =
      if fi == rim20 then (rim20.val, dep0 rim20 + 1) else (2 * F + (par2 fi).val, dep0 rim20 + 1 + dep2 fi) := by
    intro fi
    dsimp only [tree, canonTetDualTree]
    rw [getD_append4_2 _ _ _ _ F fi.val (0, 0) (by simp [F]) (by simp [F]) (by simp [F]) fi.isLt, List.getElem_map]
    simp [F]
  have htree_get3 : ∀ (fi : Fin F), tree.getD (3 * F + fi.val) (0, 0) =
      if fi == rim12 then (rim12.val, dep0 rim12 + 1) else (3 * F + (par3 fi).val, dep0 rim12 + 1 + dep3 fi) := by
    intro fi
    dsimp only [tree, canonTetDualTree]
    rw [getD_append4_3 _ _ _ _ F fi.val (0, 0) (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) fi.isLt, List.getElem_map]
    simp [F]
  have hparse_cap : ∀ (root : Fin C0.faces.length) (par : Fin C0.faces.length → Fin C0.faces.length)
      (dep : Fin C0.faces.length → ℕ),
      checkCapDualTreeRoot C0 faceGet root par dep = true →
      dep root = 0 ∧ ∀ fi : Fin C0.faces.length, fi ≠ root →
        dep (par fi) < dep fi ∧
        sharesEdgeIdx (C0.faces[fi].1.val, C0.faces[fi].2.1.val, C0.faces[fi].2.2.val)
                      (C0.faces[par fi].1.val, C0.faces[par fi].2.1.val, C0.faces[par fi].2.2.val) = true := by
    intro root par dep hc
    unfold checkCapDualTreeRoot at hc
    rw [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1, fun fi hne => ?_⟩
    have hfi := List.all_eq_true.mp hc.2 fi (List.mem_finRange fi)
    have hbf : (fi == root) = false := beq_false_of_ne hne
    dsimp only at hfi
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfi
    rw [heq_f fi, heq_f (par fi)] at hfi
    exact hfi
  obtain ⟨hd0_root, hcap0⟩ := hparse_cap ⟨0, hF_pos⟩ par0 dep0 h0
  obtain ⟨hd1_root, hcap1⟩ := hparse_cap rim01 par1 dep1 h1
  obtain ⟨hd2_root, hcap2⟩ := hparse_cap rim20 par2 dep2 h2
  obtain ⟨hd3_root, hcap3⟩ := hparse_cap rim12 par3 dep3 h3
  have hsh_rim : ∀ (k : Fin 4) (f : Fin C0.n × Fin C0.n × Fin C0.n) (a b : Fin C0.n),
      Durer.Asymptotic.hasDirEdge f a b → a.val < 3 → b.val < 3 →
      (canonTetRim k).getD a.val 0 = (canonTetRim 0).getD b.val 0 →
      (canonTetRim k).getD b.val 0 = (canonTetRim 0).getD a.val 0 →
      a ≠ b →
      sharesEdgeIdx (mapCapFace (canonTetVmap C0.n k) f) (mapCapFace (canonTetVmap C0.n 0) f) = true := by
    intro k f a b hd ha hb hkab hkba hab
    have hva : (canonTetVmap C0.n k).getD a.val 0 = (canonTetVmap C0.n 0).getD b.val 0 := by
      rw [canonTetVmap_getD_rim C0.n k a.val ha, canonTetVmap_getD_rim C0.n 0 b.val hb, hkab]
    have hvb : (canonTetVmap C0.n k).getD b.val 0 = (canonTetVmap C0.n 0).getD a.val 0 := by
      rw [canonTetVmap_getD_rim C0.n k b.val hb, canonTetVmap_getD_rim C0.n 0 a.val ha, hkba]
    unfold sharesEdgeIdx mapCapFace
    simp only [decide_eq_true_eq]
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hva, hvb, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]; omega
    · simp only [hva, hvb, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]; omega
    · simp only [hva, hvb, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]; omega
  unfold checkDualTree
  dsimp only
  have hm_ne0 : (ts.length == 0) = false := beq_false_of_ne (by omega)
  have hlen_eq : (tree.length != ts.length) = false := by simp [hts_len, htree_len]
  change (if (ts.length == 0) = true then true
    else if (tree.length != ts.length) = true then false
    else checkDualTreeGo ts.length (BitTree.ofList ts) (BitTree.ofList tree) 0 tree) = true
  rw [hm_ne0, hlen_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply checkDualTreeGo_of_forall ts.length (BitTree.ofList ts) (BitTree.ofList tree) 0 tree
  intro j hj
  simp only [Nat.zero_add, BitTree.getD_ofList]
  rw [← list_getD_eq_getElem tree (0, 0) hj]
  rw [htree_len] at hj
  by_cases hj0 : j < F
  · let fi : Fin F := ⟨j, hj0⟩
    rw [htree_get0 fi]
    dsimp only
    by_cases hz : j = 0
    · subst hz; simp only [↓reduceIte]; exact hd0_root
    · simp only [hz, ↓reduceIte]
      have hne : fi ≠ ⟨0, hF_pos⟩ := fun e => hz (congrArg Fin.val e)
      obtain ⟨hdep, hsh⟩ := hcap0 fi hne
      rw [htree_get0 (par0 fi)]
      refine ⟨by rw [hts_len]; have := (par0 fi).isLt; omega, hdep, ?_⟩
      rw [hts_get0 fi, hts_get0 (par0 fi)]
      exact sharesEdgeIdx_mapCapFace 0 _ _ hsh
  · by_cases hj1 : j < 2 * F
    · have hjne : j ≠ 0 := by omega
      simp only [hjne, ↓reduceIte]
      let fi : Fin F := ⟨j - F, by omega⟩
      have hjeq : j = F + fi.val := by dsimp [fi]; omega
      rw [hjeq, htree_get1 fi]
      by_cases hr : fi = rim01
      · rw [hr]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [htree_get0 rim01]
        refine ⟨by rw [hts_len]; have := rim01.isLt; omega, by omega, ?_⟩
        rw [hts_get1 rim01, hts_get0 rim01]
        rw [heq_f, hasDirEdgeB_iff] at hrim01
        exact hsh_rim 1 _ _ _ hrim01 (by dsimp; omega) (by dsimp; omega) rfl rfl (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · have hbf : (fi == rim01) = false := beq_false_of_ne hr
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hdep, hsh⟩ := hcap1 fi hr
        rw [htree_get1 (par1 fi)]
        have hpd : (if (par1 fi == rim01) = true then (rim01.val, dep0 rim01 + 1)
                    else (F + (par1 (par1 fi)).val, dep0 rim01 + 1 + dep1 (par1 fi))).2 < dep0 rim01 + 1 + dep1 fi := by
          by_cases hp : par1 fi = rim01
          · rw [hp]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hp, hd1_root] at hdep; omega
          · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]; omega
        refine ⟨by rw [hts_len]; have := (par1 fi).isLt; omega, hpd, ?_⟩
        rw [hts_get1 fi, hts_get1 (par1 fi)]
        exact sharesEdgeIdx_mapCapFace 1 _ _ hsh
    · by_cases hj2 : j < 3 * F
      · have hjne : j ≠ 0 := by omega
        simp only [hjne, ↓reduceIte]
        let fi : Fin F := ⟨j - 2 * F, by omega⟩
        have hjeq : j = 2 * F + fi.val := by dsimp [fi]; omega
        rw [hjeq, htree_get2 fi]
        by_cases hr : fi = rim20
        · rw [hr]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [htree_get0 rim20]
          refine ⟨by rw [hts_len]; have := rim20.isLt; omega, by omega, ?_⟩
          rw [hts_get2 rim20, hts_get0 rim20]
          rw [heq_f, hasDirEdgeB_iff] at hrim20
          exact hsh_rim 2 _ _ _ hrim20 (by dsimp; omega) (by dsimp; omega) rfl rfl (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        · have hbf : (fi == rim20) = false := beq_false_of_ne hr
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hdep, hsh⟩ := hcap2 fi hr
          rw [htree_get2 (par2 fi)]
          have hpd : (if (par2 fi == rim20) = true then (rim20.val, dep0 rim20 + 1)
                      else (2 * F + (par2 (par2 fi)).val, dep0 rim20 + 1 + dep2 (par2 fi))).2 < dep0 rim20 + 1 + dep2 fi := by
            by_cases hp : par2 fi = rim20
            · rw [hp]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hp, hd2_root] at hdep; omega
            · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨by rw [hts_len]; have := (par2 fi).isLt; omega, hpd, ?_⟩
          rw [hts_get2 fi, hts_get2 (par2 fi)]
          exact sharesEdgeIdx_mapCapFace 2 _ _ hsh
      · have hjne : j ≠ 0 := by omega
        simp only [hjne, ↓reduceIte]
        let fi : Fin F := ⟨j - 3 * F, by omega⟩
        have hjeq : j = 3 * F + fi.val := by dsimp [fi]; omega
        rw [hjeq, htree_get3 fi]
        by_cases hr : fi = rim12
        · rw [hr]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [htree_get0 rim12]
          refine ⟨by rw [hts_len]; have := rim12.isLt; omega, by omega, ?_⟩
          rw [hts_get3 rim12, hts_get0 rim12]
          rw [heq_f, hasDirEdgeB_iff] at hrim12
          exact hsh_rim 3 _ _ _ hrim12 (by dsimp; omega) (by dsimp; omega) rfl rfl (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        · have hbf : (fi == rim12) = false := beq_false_of_ne hr
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hdep, hsh⟩ := hcap3 fi hr
          rw [htree_get3 (par3 fi)]
          have hpd : (if (par3 fi == rim12) = true then (rim12.val, dep0 rim12 + 1)
                      else (3 * F + (par3 (par3 fi)).val, dep0 rim12 + 1 + dep3 (par3 fi))).2 < dep0 rim12 + 1 + dep3 fi := by
            by_cases hp : par3 fi = rim12
            · rw [hp]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hp, hd3_root] at hdep; omega
            · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨by rw [hts_len]; have := (par3 fi).isLt; omega, hpd, ?_⟩
          rw [hts_get3 fi, hts_get3 (par3 fi)]
          exact sharesEdgeIdx_mapCapFace 3 _ _ hsh

/-! ## 5. Zero-Compute `hpart4` -/

private lemma sortTri_mem_iff (a b c x : ℕ) :
    (x = (sortTri (a, b, c)).1 ∨ x = (sortTri (a, b, c)).2.1 ∨ x = (sortTri (a, b, c)).2.2) ↔
    (x = a ∨ x = b ∨ x = c) := by
  unfold sortTri; split_ifs <;> tauto

private lemma countVertsIn_le_card_inter (shared : List ℕ) (t : ℕ × ℕ × ℕ)
    (hnd : shared.Nodup) (h12 : t.1 ≠ t.2.1) (h23 : t.2.1 ≠ t.2.2) (h31 : t.2.2 ≠ t.1) :
    2 ≤ countVertsIn shared t →
    (t.1 ∈ shared ∧ t.2.1 ∈ shared) ∨ (t.2.1 ∈ shared ∧ t.2.2 ∈ shared) ∨ (t.2.2 ∈ shared ∧ t.1 ∈ shared) := by
  unfold countVertsIn
  intro h
  have hmem : ∀ u : ℕ, shared.any (fun v => v == u) = true → u ∈ shared := by
    intro u hu; obtain ⟨v, hv, hvu⟩ := List.any_eq_true.mp hu; exact (beq_iff_eq.mp hvu) ▸ hv
  by_cases h1 : shared.any (fun v => v == t.1) = true
  · by_cases h2 : shared.any (fun v => v == t.2.1) = true
    · exact Or.inl ⟨hmem _ h1, hmem _ h2⟩
    · by_cases h3 : shared.any (fun v => v == t.2.2) = true
      · exact Or.inr (Or.inr ⟨hmem _ h3, hmem _ h1⟩)
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h; omega
  · by_cases h2 : shared.any (fun v => v == t.2.1) = true
    · by_cases h3 : shared.any (fun v => v == t.2.2) = true
      · exact Or.inr (Or.inl ⟨hmem _ h2, hmem _ h3⟩)
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h; omega
    · by_cases h3 : shared.any (fun v => v == t.2.2) = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h; omega
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h; omega

private lemma shared_canonTetVmap_eq (n : ℕ) (hn : 3 ≤ n) (i j : Fin 4) (hij : i ≠ j) :
    ((canonTetVmap n i).filter fun v => (canonTetVmap n j).any (fun w => w == v)) =
    ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)) := by
  unfold canonTetVmap
  rw [List.filter_append]
  have hright_nil : (((List.range (n - 3)).map fun r => 4 + i.val * (n - 3) + r).filter
      fun v => (canonTetRim j ++ (List.range (n - 3)).map fun r => 4 + j.val * (n - 3) + r).any (fun w => w == v)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hr
    rw [Bool.not_eq_true, Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨w, hw, hweq⟩ := hany
    have hwx : w = 4 + i.val * (n - 3) + r := beq_iff_eq.mp hweq
    subst hwx
    rcases List.mem_append.mp hw with hrim | hint
    · have : 4 + i.val * (n - 3) + r < 4 := by
        fin_cases j <;> simp [canonTetRim] at hrim <;> omega
      omega
    · obtain ⟨r2, hr2, heq2⟩ := List.mem_map.mp hint
      rw [List.mem_range] at hr2
      have hne := canonTetVmap_int_disj n hij ⟨3 + r, by omega⟩ ⟨3 + r2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [canonTetVmap_getD_int n i ⟨3 + r, by omega⟩ (by dsimp; omega),
          canonTetVmap_getD_int n j ⟨3 + r2, by omega⟩ (by dsimp; omega)] at hne
      exact hne (by simpa using heq2.symm)
  rw [hright_nil, List.append_nil]
  apply List.filter_congr
  intro x hx
  have hx4 : x < 4 := by fin_cases i <;> simp [canonTetRim] at hx <;> omega
  simp only [List.any_append]
  have h2 : (((List.range (n - 3)).map fun r => 4 + j.val * (n - 3) + r).any fun w => w == x) = false := by
    rw [Bool.eq_false_iff]; intro hany
    obtain ⟨w, hw, hweq⟩ := List.any_eq_true.mp hany
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    have := beq_iff_eq.mp hweq; omega
  rw [h2, Bool.or_false]

private lemma canonTetRim_shared_len2 (i j : Fin 4) (hij : i ≠ j) :
    ∃ a b : ℕ, a ≠ b ∧
      ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)) = [a, b] := by
  have hlen : ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)).length = 2 ∧
      ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)).Nodup := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | decide
  cases h : ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)) with
  | nil => rw [h] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil => rw [h] at hlen; simp at hlen
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rw [h] at hlen
        exact ⟨a, b, by simp at hlen; exact hlen, rfl⟩
      | cons c rest3 => rw [h] at hlen; simp at hlen

theorem canonTetTris_part4_of_mesh (C0 : CapComplex)
    (nbrs : Fin C0.n → List (Fin C0.n))
    (hmesh : checkCapTriangulationMesh C0 nbrs = true)
    (hdist : C0.faces.all (fun (a, b, c) => a != b && b != c && c != a) = true)
    (hfdist : checkCapFacesDistinct C0 = true) :
    checkFourCapPartitionTris (canonTetTris C0) (fun _ => C0) (canonTetVmap C0.n) = true := by
  have hn3 : 3 ≤ C0.n := le_trans C0.nRim_ge C0.nRim_le
  unfold checkCapTriangulationMesh at hmesh
  simp only [Bool.and_eq_true, beq_iff_eq] at hmesh
  obtain ⟨⟨⟨⟨_, hss⟩, _⟩, _⟩, _⟩ := hmesh
  have hnd_cap : (capFwdEdgesNat C0 ++ [(1, 0), (2, 1), (0, 2)]).Nodup :=
    (msort_perm lePairNat _).nodup_iff.mp
      (nodup_of_isStrictlySorted ltPairNat ltPairNat_irrefl ltPairNat_trans _ hss)
  have hnd_fwd : (capFwdEdgesNat C0).Nodup := (List.nodup_append.mp hnd_cap).1
  have hdir_uniq := dirEdge_unique_of_nodup C0.faces hnd_fwd
  have hno_rev_rim : ∀ (fi : C0.FaceIdx) (u v : Fin C0.n),
      Durer.Asymptotic.hasDirEdge C0.faces[fi] u v →
      ¬ ((u.val = 1 ∧ v.val = 0) ∨ (u.val = 2 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2)) := by
    intro fi u v hd hrim
    have hdisj := (List.nodup_append.mp hnd_cap).2.2
    have hmem : (u.val, v.val) ∈ capFwdEdgesNat C0 := by
      unfold capFwdEdgesNat; rw [List.mem_flatMap]
      refine ⟨C0.faces[fi], List.getElem_mem fi.isLt, ?_⟩
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rcases hrim with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hdisj (u.val, v.val) hmem (u.val, v.val) (by simp [h1, h2]) rfl
  -- 1. `disjOk`: `(allFour.map sortTri).Nodup`
  let capTris : Fin 4 → List (ℕ × ℕ × ℕ) := fun k => C0.faces.map (mapCapFace (canonTetVmap C0.n k))
  have hcap_nd : ∀ k : Fin 4, ((capTris k).map sortTri).Nodup := by
    intro k
    have hmap_eq : (capTris k).map sortTri =
        (List.finRange C0.faces.length).map (fun fi => sortTri (mapCapFace (canonTetVmap C0.n k) C0.faces[fi])) := by
      dsimp only [capTris]
      have hfl : C0.faces = (List.finRange C0.faces.length).map (fun fi => C0.faces[fi]) := by
        apply List.ext_getElem <;> simp
      conv_lhs => rw [hfl, List.map_map, List.map_map]
      rfl
    rw [hmap_eq, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro fi _ fj _ heq
    by_contra hne
    have hsame_v : ∀ x : Fin C0.n,
        (x = C0.faces[fi].1 ∨ x = C0.faces[fi].2.1 ∨ x = C0.faces[fi].2.2) ↔
        (x = C0.faces[fj].1 ∨ x = C0.faces[fj].2.1 ∨ x = C0.faces[fj].2.2) := by
      intro x
      have h1 := sortTri_mem_iff
        ((canonTetVmap C0.n k).getD C0.faces[fi].1.val 0)
        ((canonTetVmap C0.n k).getD C0.faces[fi].2.1.val 0)
        ((canonTetVmap C0.n k).getD C0.faces[fi].2.2.val 0)
        ((canonTetVmap C0.n k).getD x.val 0)
      have h2 := sortTri_mem_iff
        ((canonTetVmap C0.n k).getD C0.faces[fj].1.val 0)
        ((canonTetVmap C0.n k).getD C0.faces[fj].2.1.val 0)
        ((canonTetVmap C0.n k).getD C0.faces[fj].2.2.val 0)
        ((canonTetVmap C0.n k).getD x.val 0)
      dsimp only [mapCapFace] at heq
      rw [heq] at h1
      have hiff := h1.symm.trans h2
      constructor
      · intro hx
        have hfx : (canonTetVmap C0.n k).getD x.val 0 = (canonTetVmap C0.n k).getD C0.faces[fi].1.val 0 ∨
            (canonTetVmap C0.n k).getD x.val 0 = (canonTetVmap C0.n k).getD C0.faces[fi].2.1.val 0 ∨
            (canonTetVmap C0.n k).getD x.val 0 = (canonTetVmap C0.n k).getD C0.faces[fi].2.2.val 0 := by
          rcases hx with rfl | rfl | rfl <;> simp
        rcases hiff.mp hfx with h | h | h
        · exact Or.inl (canonTetVmap_inj C0.n k h)
        · exact Or.inr (Or.inl (canonTetVmap_inj C0.n k h))
        · exact Or.inr (Or.inr (canonTetVmap_inj C0.n k h))
      · intro hx
        have hfx : (canonTetVmap C0.n k).getD x.val 0 = (canonTetVmap C0.n k).getD C0.faces[fj].1.val 0 ∨
            (canonTetVmap C0.n k).getD x.val 0 = (canonTetVmap C0.n k).getD C0.faces[fj].2.1.val 0 ∨
            (canonTetVmap C0.n k).getD x.val 0 = (canonTetVmap C0.n k).getD C0.faces[fj].2.2.val 0 := by
          rcases hx with rfl | rfl | rfl <;> simp
        rcases hiff.mpr hfx with h | h | h
        · exact Or.inl (canonTetVmap_inj C0.n k h)
        · exact Or.inr (Or.inl (canonTetVmap_inj C0.n k h))
        · exact Or.inr (Or.inr (canonTetVmap_inj C0.n k h))
    have hlt_ord : ∀ a b : C0.FaceIdx, a.val < b.val →
        (∀ x : Fin C0.n, (x = C0.faces[a].1 ∨ x = C0.faces[a].2.1 ∨ x = C0.faces[a].2.2) ↔
                         (x = C0.faces[b].1 ∨ x = C0.faces[b].2.1 ∨ x = C0.faces[b].2.2)) → False := by
      intro a b hab hiff
      unfold checkCapFacesDistinct at hfdist
      have h := List.all_eq_true.mp (List.all_eq_true.mp hfdist a (List.mem_finRange a)) b (List.mem_finRange b)
      simp only [hab, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at h
      have hm : ∀ (u : Fin C0.n), (u = C0.faces[b].1 ∨ u = C0.faces[b].2.1 ∨ u = C0.faces[b].2.2) →
          ¬ (u ≠ C0.faces[b].1 ∧ u ≠ C0.faces[b].2.1 ∧ u ≠ C0.faces[b].2.2) := by
        intro u hu ⟨h1, h2, h3⟩; rcases hu with rfl | rfl | rfl <;> contradiction
      have hm' : ∀ (u : Fin C0.n), (u = C0.faces[a].1 ∨ u = C0.faces[a].2.1 ∨ u = C0.faces[a].2.2) →
          ¬ (u ≠ C0.faces[a].1 ∧ u ≠ C0.faces[a].2.1 ∧ u ≠ C0.faces[a].2.2) := by
        intro u hu ⟨h1, h2, h3⟩; rcases hu with rfl | rfl | rfl <;> contradiction
      rcases h with (((((h | h) | h) | h) | h) | h)
      · exact hm C0.faces[a].1 ((hiff _).mp (Or.inl rfl)) ⟨h.1.1, h.1.2, h.2⟩
      · exact hm C0.faces[a].2.1 ((hiff _).mp (Or.inr (Or.inl rfl))) ⟨h.1.1, h.1.2, h.2⟩
      · exact hm C0.faces[a].2.2 ((hiff _).mp (Or.inr (Or.inr rfl))) ⟨h.1.1, h.1.2, h.2⟩
      · exact hm' C0.faces[b].1 ((hiff _).mpr (Or.inl rfl)) ⟨h.1.1, h.1.2, h.2⟩
      · exact hm' C0.faces[b].2.1 ((hiff _).mpr (Or.inr (Or.inl rfl))) ⟨h.1.1, h.1.2, h.2⟩
      · exact hm' C0.faces[b].2.2 ((hiff _).mpr (Or.inr (Or.inr rfl))) ⟨h.1.1, h.1.2, h.2⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hlt_ord fi fj hlt hsame_v
    · exact hlt_ord fj fi hlt (fun x => (hsame_v x).symm)
  have hcap_disj : ∀ (k1 k2 : Fin 4), k1 ≠ k2 →
      List.Disjoint ((capTris k1).map sortTri) ((capTris k2).map sortTri) := by
    intro k1 k2 hk t ht1 ht2
    obtain ⟨t1, ht1m, rfl⟩ := List.mem_map.mp ht1
    obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp ht1m
    obtain ⟨t2, ht2m, hst_eq⟩ := List.mem_map.mp ht2
    obtain ⟨f2, hf2, rfl⟩ := List.mem_map.mp ht2m
    have hd1 := List.all_eq_true.mp hdist f1 hf1
    simp only [Bool.and_eq_true, bne_iff_ne] at hd1
    -- All 3 distinct mapped vertices of `f1` belong to both `canonTetVmap C0.n k1` and `canonTetVmap C0.n k2`!
    have hin_both : ∀ u : Fin C0.n, (u = f1.1 ∨ u = f1.2.1 ∨ u = f1.2.2) →
        (canonTetVmap C0.n k1).getD u.val 0 ∈
          ((canonTetVmap C0.n k1).filter fun v => (canonTetVmap C0.n k2).any (fun w => w == v)) := by
      intro u hu
      rw [List.mem_filter]
      refine ⟨(canonTetVmap_mem_iff C0.n hn3 k1 _).mpr ⟨u, rfl⟩, ?_⟩
      rw [List.any_eq_true]
      have hmem_s1 : (canonTetVmap C0.n k1).getD u.val 0 = (sortTri (mapCapFace (canonTetVmap C0.n k1) f1)).1 ∨
          (canonTetVmap C0.n k1).getD u.val 0 = (sortTri (mapCapFace (canonTetVmap C0.n k1) f1)).2.1 ∨
          (canonTetVmap C0.n k1).getD u.val 0 = (sortTri (mapCapFace (canonTetVmap C0.n k1) f1)).2.2 := by
        rw [sortTri_mem_iff]; dsimp only [mapCapFace]; rcases hu with rfl | rfl | rfl <;> simp
      rw [← hst_eq, sortTri_mem_iff] at hmem_s1
      dsimp only [mapCapFace] at hmem_s1
      refine ⟨(canonTetVmap C0.n k1).getD u.val 0, ?_, beq_self_eq_true _⟩
      rcases hmem_s1 with h | h | h <;> rw [h] <;> exact (canonTetVmap_mem_iff C0.n hn3 k2 _).mpr ⟨_, rfl⟩
    obtain ⟨a, b, _, hsh_eq⟩ := canonTetRim_shared_len2 k1 k2 hk
    have hsh := (shared_canonTetVmap_eq C0.n hn3 k1 k2 hk).trans hsh_eq
    have hm1 := hin_both f1.1 (Or.inl rfl); rw [hsh] at hm1
    have hm2 := hin_both f1.2.1 (Or.inr (Or.inl rfl)); rw [hsh] at hm2
    have hm3 := hin_both f1.2.2 (Or.inr (Or.inr rfl)); rw [hsh] at hm3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hm3
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hm3 with h3 | h3
    · exact hd1.1.1 (canonTetVmap_inj C0.n k1 (h1.trans h2.symm))
    · exact hd1.1.1 (canonTetVmap_inj C0.n k1 (h1.trans h2.symm))
    · exact hd1.2 (canonTetVmap_inj C0.n k1 (h3.trans h1.symm))
    · exact hd1.1.2 (canonTetVmap_inj C0.n k1 (h2.trans h3.symm))
    · exact hd1.1.2 (canonTetVmap_inj C0.n k1 (h2.trans h3.symm))
    · exact hd1.2 (canonTetVmap_inj C0.n k1 (h3.trans h1.symm))
    · exact hd1.1.1 (canonTetVmap_inj C0.n k1 (h1.trans h2.symm))
    · exact hd1.1.1 (canonTetVmap_inj C0.n k1 (h1.trans h2.symm))
  have hall_nd : ((capTris 0 ++ capTris 1 ++ capTris 2 ++ capTris 3).map sortTri).Nodup := by
    simp only [List.map_append]
    rw [List.nodup_append]; refine ⟨?_, hcap_nd 3, ?_⟩
    · rw [List.nodup_append]; refine ⟨?_, hcap_nd 2, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hcap_nd 0, hcap_nd 1, fun x hx y hy hxy => hcap_disj 0 1 (by decide) hx (hxy ▸ hy)⟩
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with h0 | h1
        · exact hcap_disj 0 2 (by decide) h0 hy
        · exact hcap_disj 1 2 (by decide) h1 hy
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · exact hcap_disj 0 3 (by decide) h0 hy
        · exact hcap_disj 1 3 (by decide) h1 hy
      · exact hcap_disj 2 3 (by decide) h2 hy
  -- 2. `bridgeOk`: for any `i ≠ j`, each cap has at most 1 face containing both shared rim vertices!
  have hbridge : ∀ (i j : Fin 4), i ≠ j →
      checkAtMostOneSharedEdgePairFast (canonTetVmap C0.n i) (canonTetVmap C0.n j) (capTris i) (capTris j) = true := by
    intro i j hij
    unfold checkAtMostOneSharedEdgePairFast checkAtMostOneSharedEdgePair
    obtain ⟨a, b, hab, hsh_eq⟩ := canonTetRim_shared_len2 i j hij
    have hsh := (shared_canonTetVmap_eq C0.n hn3 i j hij).trans hsh_eq
    rw [hsh]
    -- Show each filtered list `c_k` has length ≤ 1!
    have hle1 : ∀ (k : Fin 4), (a ∈ canonTetRim k ∧ b ∈ canonTetRim k) →
        ((capTris k).filter fun t => decide (2 ≤ countVertsIn [a, b] t)).length ≤ 1 := by
      intro k ⟨ha_r, hb_r⟩
      -- Find the unique rim indices `ra, rb < 3` in cap `k` mapping to `a, b`!
      have hfind_r : ∀ x ∈ canonTetRim k, ∃ r : Fin C0.n, r.val < 3 ∧ (canonTetVmap C0.n k).getD r.val 0 = x := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have h3 : (canonTetRim k).length = 3 := by fin_cases k <;> rfl
        refine ⟨⟨idx, by omega⟩, by dsimp; omega, ?_⟩
        rw [canonTetVmap_getD_rim C0.n k idx (by omega), list_getD_eq_getElem _ _ hidx]
      obtain ⟨ra, hra_lt, hra_eq⟩ := hfind_r a ha_r
      obtain ⟨rb, hrb_lt, hrb_eq⟩ := hfind_r b hb_r
      have hr_ne : ra ≠ rb := fun e => hab (hra_eq.symm.trans (e ▸ hrb_eq))
      -- Any two faces `fi, fj` in `C0` whose mapped image passes the filter must be equal!
      have huniq_f : ∀ (fi fj : C0.FaceIdx),
          2 ≤ countVertsIn [a, b] (mapCapFace (canonTetVmap C0.n k) C0.faces[fi]) →
          2 ≤ countVertsIn [a, b] (mapCapFace (canonTetVmap C0.n k) C0.faces[fj]) →
          fi = fj := by
        intro fi fj hci hcj
        have hhas_ab : ∀ idx : C0.FaceIdx,
            2 ≤ countVertsIn [a, b] (mapCapFace (canonTetVmap C0.n k) C0.faces[idx]) →
            Durer.Asymptotic.hasDirEdge C0.faces[idx] ra rb ∨ Durer.Asymptotic.hasDirEdge C0.faces[idx] rb ra := by
          intro idx hc
          have hd := List.all_eq_true.mp hdist C0.faces[idx] (List.getElem_mem idx.isLt)
          simp only [Bool.and_eq_true, bne_iff_ne] at hd
          have hm := countVertsIn_le_card_inter [a, b] (mapCapFace (canonTetVmap C0.n k) C0.faces[idx])
            (by simp [hab])
            (fun h => hd.1.1 (canonTetVmap_inj C0.n k h))
            (fun h => hd.1.2 (canonTetVmap_inj C0.n k h))
            (fun h => hd.2 (canonTetVmap_inj C0.n k h)) hc
          have hpair : ∀ (u v : Fin C0.n), u ≠ v →
              (canonTetVmap C0.n k).getD u.val 0 ∈ [a, b] → (canonTetVmap C0.n k).getD v.val 0 ∈ [a, b] →
              (u = ra ∧ v = rb) ∨ (u = rb ∧ v = ra) := by
            intro u v huv hu hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
            rcases hu with hu | hu <;> rcases hv with hv | hv
            · exact absurd (canonTetVmap_inj C0.n k (hu.trans hv.symm)) huv
            · exact Or.inl ⟨canonTetVmap_inj C0.n k (hu.trans hra_eq.symm), canonTetVmap_inj C0.n k (hv.trans hrb_eq.symm)⟩
            · exact Or.inr ⟨canonTetVmap_inj C0.n k (hu.trans hrb_eq.symm), canonTetVmap_inj C0.n k (hv.trans hra_eq.symm)⟩
            · exact absurd (canonTetVmap_inj C0.n k (hu.trans hv.symm)) huv
          dsimp only [mapCapFace] at hm
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hpair _ _ hd.1.1 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl (Or.inl ⟨e1, e2⟩)
            · exact Or.inr (Or.inl ⟨e1, e2⟩)
          · rcases hpair _ _ hd.1.2 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl (Or.inr (Or.inl ⟨e1, e2⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨e1, e2⟩))
          · rcases hpair _ _ hd.2 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl (Or.inr (Or.inr ⟨e1, e2⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨e1, e2⟩))
        have h1 := hhas_ab fi hci
        have h2 := hhas_ab fj hcj
        -- Since `ra, rb < 3` and `ra ≠ rb`, one of `(ra, rb)` or `(rb, ra)` is a forbidden reverse rim edge!
        have hone_forbid : ((ra.val = 1 ∧ rb.val = 0) ∨ (ra.val = 2 ∧ rb.val = 1) ∨ (ra.val = 0 ∧ rb.val = 2)) ∨
                           ((rb.val = 1 ∧ ra.val = 0) ∨ (rb.val = 2 ∧ ra.val = 1) ∨ (rb.val = 0 ∧ ra.val = 2)) := by
          have hne_v : ra.val ≠ rb.val := fun h => hr_ne (Fin.ext h)
          omega
        rcases hone_forbid with hf1 | hf2
        · exact hdir_uniq fi fj rb ra (h1.resolve_left (fun h => hno_rev_rim fi ra rb h hf1))
                                      (h2.resolve_left (fun h => hno_rev_rim fj ra rb h hf1))
        · exact hdir_uniq fi fj ra rb (h1.resolve_right (fun h => hno_rev_rim fi rb ra h hf2))
                                      (h2.resolve_right (fun h => hno_rev_rim fj rb ra h hf2))
      -- Convert length of filtered `capTris k` to length of filtered `List.finRange C0.faces.length`
      have hlen_eq : ((capTris k).filter fun t => decide (2 ≤ countVertsIn [a, b] t)).length =
          ((List.finRange C0.faces.length).filter fun fi =>
            decide (2 ≤ countVertsIn [a, b] (mapCapFace (canonTetVmap C0.n k) C0.faces[fi]))).length := by
        dsimp only [capTris]
        have hfl : C0.faces = (List.finRange C0.faces.length).map (fun fi => C0.faces[fi]) := by
          apply List.ext_getElem <;> simp
        conv_lhs => rw [hfl, List.map_map, List.filter_map, List.length_map]
        rfl
      rw [hlen_eq]
      set L := (List.finRange C0.faces.length).filter fun fi =>
        decide (2 ≤ countVertsIn [a, b] (mapCapFace (canonTetVmap C0.n k) C0.faces[fi]))
      have hndL : L.Nodup := (List.nodup_finRange _).filter _
      cases hL : L with
      | nil => simp
      | cons x rest =>
        cases rest with
        | nil => simp
        | cons y rest2 =>
          exfalso
          have hx : x ∈ L := by rw [hL]; simp
          have hy : y ∈ L := by rw [hL]; simp
          have hxy_ne : x ≠ y := by rw [hL] at hndL; simp at hndL; exact hndL.1.1
          simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
          exact hxy_ne (huniq_f x y hx hy)
    have hmem_ij : (a ∈ canonTetRim i ∧ b ∈ canonTetRim i) ∧ (a ∈ canonTetRim j ∧ b ∈ canonTetRim j) := by
      have ha_m : a ∈ ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)) := by rw [hsh_eq]; simp
      have hb_m : b ∈ ((canonTetRim i).filter fun v => (canonTetRim j).any (fun w => w == v)) := by rw [hsh_eq]; simp
      rw [List.mem_filter, List.any_eq_true] at ha_m hb_m
      obtain ⟨hai, ⟨wa, hwaj, hwae⟩⟩ := ha_m
      obtain ⟨hbi, ⟨wb, hwbj, hwbe⟩⟩ := hb_m
      exact ⟨⟨hai, hbi⟩, ⟨(beq_iff_eq.mp hwae) ▸ hwaj, (beq_iff_eq.mp hwbe) ▸ hwbj⟩⟩
    have hc1 := hle1 i hmem_ij.1
    have hc2 := hle1 j hmem_ij.2
    rw [decide_eq_true_eq]
    set c1 := (capTris i).filter fun t => decide (2 ≤ countVertsIn [a, b] t)
    set c2 := (capTris j).filter fun t => decide (2 ≤ countVertsIn [a, b] t)
    cases hc1' : c1 with
    | nil => simp
    | cons t1 rest1 =>
      have hr1 : rest1 = [] := by rw [hc1'] at hc1; cases rest1 <;> simp at hc1 ⊢
      subst hr1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
      exact le_trans (List.length_filter_le _ c2) hc2
  -- 3. Assemble `checkFourCapPartitionTris`!
  unfold checkFourCapPartitionTris checkTrisSameSet
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨⟨⟨fun k _ => canonTetVmap_length C0.n hn3 k, rfl⟩,
          isStrictlySorted_msort_leTriNat_of_nodup _ hall_nd⟩, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hbridge _ _ (by decide)

end Durer.AsymptoticCapBridge

end
