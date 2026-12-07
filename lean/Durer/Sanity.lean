module

public import Durer.Defs
public import Durer.Polytope

public section

/-!
# Sanity Check: Existence of a Strictly Convex Triangulated Polyhedron with a Net

Proves `exists_polytope_with_net`: the corner simplex `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}`
is a strictly convex triangulated polyhedron (`IsTriangulatedPolytope`) admitting a
non-overlapping connected edge unfolding (`IsNet`) in `E2`.

This guards against vacuous or inconsistent definitions in `Durer/Defs.lean`.
-/

namespace Durer

/-- The unit corner tetrahedron `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}` as an `IntMesh`. -/
@[expose] def cornerTetraMesh : IntMesh where
  scale := 4
  hscale := by decide
  verts := [(0, 0, 0), (4, 0, 0), (0, 4, 0), (0, 0, 4)]
  q0 := (1, 1, 1)
  tris := [(0, 2, 1), (0, 1, 3), (0, 3, 2), (1, 2, 3)]

private theorem cornerTetraMesh_checkAll : cornerTetraMesh.checkAll = true := by
  decide +kernel

private noncomputable def mkE2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y)

@[simp] private lemma mkE2_zero (x y : ℝ) : mkE2 x y 0 = x := rfl
@[simp] private lemma mkE2_one (x y : ℝ) : mkE2 x y 1 = y := rfl

private lemma dist_mkE2_sq (x1 y1 x2 y2 : ℝ) :
    (dist (mkE2 x1 y1) (mkE2 x2 y2)) ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_E2]
  simp

private lemma cornerTetra_pt0 : cornerTetraMesh.pt 0 =
    WithLp.toLp 2 (fun i : Fin 3 => match i with | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0) := by
  rw [E3_ext_iff]
  simp [IntMesh.pt, IntMesh.toE3, IntMesh.ptZ, cornerTetraMesh]

private lemma cornerTetra_pt1 : cornerTetraMesh.pt 1 =
    WithLp.toLp 2 (fun i : Fin 3 => match i with | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0) := by
  rw [E3_ext_iff]
  simp [IntMesh.pt, IntMesh.toE3, IntMesh.ptZ, cornerTetraMesh]

private lemma cornerTetra_pt2 : cornerTetraMesh.pt 2 =
    WithLp.toLp 2 (fun i : Fin 3 => match i with | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0) := by
  rw [E3_ext_iff]
  simp [IntMesh.pt, IntMesh.toE3, IntMesh.ptZ, cornerTetraMesh]

private lemma cornerTetra_pt3 : cornerTetraMesh.pt 3 =
    WithLp.toLp 2 (fun i : Fin 3 => match i with | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1) := by
  rw [E3_ext_iff]
  simp [IntMesh.pt, IntMesh.toE3, IntMesh.ptZ, cornerTetraMesh]

private lemma cornerTetra_pt_ne :
    cornerTetraMesh.pt 0 ≠ cornerTetraMesh.pt 1 ∧
    cornerTetraMesh.pt 0 ≠ cornerTetraMesh.pt 2 ∧
    cornerTetraMesh.pt 0 ≠ cornerTetraMesh.pt 3 ∧
    cornerTetraMesh.pt 1 ≠ cornerTetraMesh.pt 2 ∧
    cornerTetraMesh.pt 1 ≠ cornerTetraMesh.pt 3 ∧
    cornerTetraMesh.pt 2 ≠ cornerTetraMesh.pt 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun z : E3 => z 0) h; simp [cornerTetra_pt0, cornerTetra_pt1] at this
  · intro h; have := congrArg (fun z : E3 => z 1) h; simp [cornerTetra_pt0, cornerTetra_pt2] at this
  · intro h; have := congrArg (fun z : E3 => z 2) h; simp [cornerTetra_pt0, cornerTetra_pt3] at this
  · intro h; have := congrArg (fun z : E3 => z 0) h; simp [cornerTetra_pt1, cornerTetra_pt2] at this
  · intro h; have := congrArg (fun z : E3 => z 0) h; simp [cornerTetra_pt1, cornerTetra_pt3] at this
  · intro h; have := congrArg (fun z : E3 => z 1) h; simp [cornerTetra_pt2, cornerTetra_pt3] at this

private lemma cornerTetra_dist_sq :
    (dist (cornerTetraMesh.pt 0) (cornerTetraMesh.pt 1)) ^ 2 = 1 ∧
    (dist (cornerTetraMesh.pt 0) (cornerTetraMesh.pt 2)) ^ 2 = 1 ∧
    (dist (cornerTetraMesh.pt 0) (cornerTetraMesh.pt 3)) ^ 2 = 1 ∧
    (dist (cornerTetraMesh.pt 1) (cornerTetraMesh.pt 2)) ^ 2 = 2 ∧
    (dist (cornerTetraMesh.pt 1) (cornerTetraMesh.pt 3)) ^ 2 = 2 ∧
    (dist (cornerTetraMesh.pt 2) (cornerTetraMesh.pt 3)) ^ 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [dist_eq_norm, norm_sq_E3, cornerTetra_pt0, cornerTetra_pt1, cornerTetra_pt2,
      cornerTetra_pt3]; norm_num)

private lemma dist_eq_of_sq_eq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {a1 a2 : α} {b1 b2 : β} (h : (dist a1 a2) ^ 2 = (dist b1 b2) ^ 2) :
    dist a1 a2 = dist b1 b2 := by
  nlinarith [dist_nonneg (x := a1) (y := a2), dist_nonneg (x := b1) (y := b2)]

/-- Two planar sets separated by a nonzero affine hyperplane have disjoint interiors. -/
private lemma disjoint_interior_of_linear_sep
    (f : E2 → ℝ) (v : E2) (c : ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : ℝ) x, f (a • x) = a * f x)
    (hv_pos : 0 < f v)
    {A B : Set E2}
    (hA : A ⊆ {p | f p ≤ c}) (hB : B ⊆ {p | c ≤ f p}) :
    ¬ (interior A ∩ interior B).Nonempty := by
  rintro ⟨x, hxA, hxB⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hf0 : f 0 = 0 := by
      have := hsmul 0 0
      simpa using this
    rw [h0, hf0] at hv_pos
    exact lt_irrefl 0 hv_pos
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hfx_le : f x ≤ c := hA (interior_subset hxA)
  have hfx_ge : c ≤ f x := hB (interior_subset hxB)
  have hfx : f x = c := le_antisymm hfx_le hfx_ge
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
  set y := x + (ε / (2 * ‖v‖)) • v
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (ε / (2 * ‖v‖)) • v := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
    linarith
  have hyA : y ∈ A := interior_subset (hball hy_ball)
  have hfy_le : f y ≤ c := hA hyA
  have hfy_gt : c < f y := by
    dsimp only [y]
    rw [hadd, hsmul, hfx]
    have : 0 < ε / (2 * ‖v‖) * f v := by positivity
    linarith
  linarith

private lemma tile_subset_le (φ : Finset E3 → E3 → E2) (T : Finset E3)
    (f : E2 → ℝ) (c : ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : ℝ) x, f (a • x) = a * f x)
    (hT : ∀ p ∈ T, f (φ T p) ≤ c) :
    tile φ T ⊆ {q | f q ≤ c} := by
  apply convexHull_min
  · rintro _ ⟨p, hp, rfl⟩
    exact hT p hp
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hadd, hsmul, hsmul]
    exact convex_comb_le ha hb hab hx hy

private lemma tile_subset_ge (φ : Finset E3 → E3 → E2) (T : Finset E3)
    (f : E2 → ℝ) (c : ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : ℝ) x, f (a • x) = a * f x)
    (hT : ∀ p ∈ T, c ≤ f (φ T p)) :
    tile φ T ⊆ {q | c ≤ f q} := by
  apply convexHull_min
  · rintro _ ⟨p, hp, rfl⟩
    exact hT p hp
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hadd, hsmul, hsmul]
    exact convex_comb_ge ha hb hab hx hy

/-- **Sanity Theorem:** There exists a strictly convex triangulated polyhedron `S` in `ℝ³`
that admits a valid non-overlapping connected edge unfolding (`IsNet (faces S) φ`). -/
theorem exists_polytope_with_net :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧ ∃ φ, IsNet (faces S) φ := by
  classical
  refine ⟨cornerTetraMesh.vertSet,
    cornerTetraMesh.isTriangulatedPolytope_of_checkAll cornerTetraMesh_checkAll, ?_⟩
  have hfaces : faces cornerTetraMesh.vertSet = cornerTetraMesh.faceFinsets :=
    cornerTetraMesh.faces_eq_faceFinsets_of_checkAll cornerTetraMesh_checkAll
  set v0 := cornerTetraMesh.pt 0
  set v1 := cornerTetraMesh.pt 1
  set v2 := cornerTetraMesh.pt 2
  set v3 := cornerTetraMesh.pt 3
  have h01 : v0 ≠ v1 := cornerTetra_pt_ne.1
  have h02 : v0 ≠ v2 := cornerTetra_pt_ne.2.1
  have h03 : v0 ≠ v3 := cornerTetra_pt_ne.2.2.1
  have h12 : v1 ≠ v2 := cornerTetra_pt_ne.2.2.2.1
  have h13 : v1 ≠ v3 := cornerTetra_pt_ne.2.2.2.2.1
  have h23 : v2 ≠ v3 := cornerTetra_pt_ne.2.2.2.2.2
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := cornerTetra_dist_sq
  set Txy : Finset E3 := cornerTetraMesh.triFinset (0, 2, 1)
  set Txz : Finset E3 := cornerTetraMesh.triFinset (0, 1, 3)
  set Tyz : Finset E3 := cornerTetraMesh.triFinset (0, 3, 2)
  set Txyz : Finset E3 := cornerTetraMesh.triFinset (1, 2, 3)
  have hface_mem : ∀ T, T ∈ faces cornerTetraMesh.vertSet ↔
      T = Txy ∨ T = Txz ∨ T = Tyz ∨ T = Txyz := by
    intro T
    rw [hfaces]
    simp [IntMesh.faceFinsets, cornerTetraMesh, Txy, Txz, Tyz, Txyz]
  -- Distinctness of the 4 face Finsets
  have hTxy_ne_Txz : Txy ≠ Txz := by
    intro h
    have hv2 : v2 ∈ Txz := h ▸ (by simp [Txy, IntMesh.triFinset, v2])
    simp only [Txz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv2 with h' | h' | h'
    · exact h02 h'.symm
    · exact h12 h'.symm
    · exact h23 h'
  have hTxy_ne_Tyz : Txy ≠ Tyz := by
    intro h
    have hv1 : v1 ∈ Tyz := h ▸ (by simp [Txy, IntMesh.triFinset, v1])
    simp only [Tyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h' | h' | h'
    · exact h01 h'.symm
    · exact h13 h'
    · exact h12 h'
  have hTxy_ne_Txyz : Txy ≠ Txyz := by
    intro h
    have hv0 : v0 ∈ Txyz := h ▸ (by simp [Txy, IntMesh.triFinset, v0])
    simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hv0
    rcases hv0 with h' | h' | h'
    · exact h01 h'
    · exact h02 h'
    · exact h03 h'
  have hTxz_ne_Tyz : Txz ≠ Tyz := by
    intro h
    have hv1 : v1 ∈ Tyz := h ▸ (by simp [Txz, IntMesh.triFinset, v1])
    simp only [Tyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h' | h' | h'
    · exact h01 h'.symm
    · exact h13 h'
    · exact h12 h'
  have hTxz_ne_Txyz : Txz ≠ Txyz := by
    intro h
    have hv0 : v0 ∈ Txyz := h ▸ (by simp [Txz, IntMesh.triFinset, v0])
    simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hv0
    rcases hv0 with h' | h' | h'
    · exact h01 h'
    · exact h02 h'
    · exact h03 h'
  have hTyz_ne_Txyz : Tyz ≠ Txyz := by
    intro h
    have hv0 : v0 ∈ Txyz := h ▸ (by simp [Tyz, IntMesh.triFinset, v0])
    simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hv0
    rcases hv0 with h' | h' | h'
    · exact h01 h'
    · exact h02 h'
    · exact h03 h'
  -- Explicit planar net centered at Txy
  set pO := mkE2 0 0
  set pX := mkE2 1 0
  set pY := mkE2 0 1
  set pZxz := mkE2 0 (-1)
  set pZyz := mkE2 (-1) 0
  set s3 : ℝ := (1 + Real.sqrt 3) / 2
  set pZxyz := mkE2 s3 s3
  let φ : Finset E3 → E3 → E2 := fun T p =>
    if T = Txy then
      if p = v0 then pO else if p = v1 then pX else pY
    else if T = Txz then
      if p = v0 then pO else if p = v1 then pX else pZxz
    else if T = Tyz then
      if p = v0 then pO else if p = v2 then pY else pZyz
    else
      if p = v1 then pX else if p = v2 then pY else pZxyz
  -- Evaluation lemmas for φ on each face
  have hφ_xy0 : φ Txy v0 = pO := by dsimp [φ]; simp only [↓reduceIte]
  have hφ_xy1 : φ Txy v1 = pX := by dsimp [φ]; simp only [h01.symm, ↓reduceIte]
  have hφ_xy2 : φ Txy v2 = pY := by dsimp [φ]; simp only [h02.symm, h12.symm, ↓reduceIte]
  have hφ_xz0 : φ Txz v0 = pO := by dsimp [φ]; simp only [hTxy_ne_Txz.symm, ↓reduceIte]
  have hφ_xz1 : φ Txz v1 = pX := by
    dsimp [φ]; simp only [hTxy_ne_Txz.symm, h01.symm, ↓reduceIte]
  have hφ_xz3 : φ Txz v3 = pZxz := by
    dsimp [φ]; simp only [hTxy_ne_Txz.symm, h03.symm, h13.symm, ↓reduceIte]
  have hφ_yz0 : φ Tyz v0 = pO := by
    dsimp [φ]; simp only [hTxy_ne_Tyz.symm, hTxz_ne_Tyz.symm, ↓reduceIte]
  have hφ_yz2 : φ Tyz v2 = pY := by
    dsimp [φ]; simp only [hTxy_ne_Tyz.symm, hTxz_ne_Tyz.symm, h02.symm, ↓reduceIte]
  have hφ_yz3 : φ Tyz v3 = pZyz := by
    dsimp [φ]; simp only [hTxy_ne_Tyz.symm, hTxz_ne_Tyz.symm, h03.symm, h23.symm, ↓reduceIte]
  have hφ_xyz1 : φ Txyz v1 = pX := by
    dsimp [φ]; simp only [hTxy_ne_Txyz.symm, hTxz_ne_Txyz.symm, hTyz_ne_Txyz.symm, ↓reduceIte]
  have hφ_xyz2 : φ Txyz v2 = pY := by
    dsimp [φ]; simp only [hTxy_ne_Txyz.symm, hTxz_ne_Txyz.symm, hTyz_ne_Txyz.symm,
      h12.symm, ↓reduceIte]
  have hφ_xyz3 : φ Txyz v3 = pZxyz := by
    dsimp [φ]; simp only [hTxy_ne_Txyz.symm, hTxz_ne_Txyz.symm, hTyz_ne_Txyz.symm,
      h13.symm, h23.symm, ↓reduceIte]
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_dist_X : (dist pX pZxyz) ^ 2 = 2 := by
    rw [dist_mkE2_sq]
    dsimp only [s3]
    nlinarith [hsqrt3_sq]
  have hs3_dist_Y : (dist pY pZxyz) ^ 2 = 2 := by
    rw [dist_mkE2_sq]
    dsimp only [s3]
    nlinarith [hsqrt3_sq]
  refine ⟨φ, ?_, ?_, ?_⟩
  · -- 1. IsDevelopment
    intro T hT p hp q hq
    rcases (hface_mem T).mp hT with rfl | rfl | rfl | rfl
    · simp only [Txy, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · simp
      · rw [hφ_xy0, hφ_xy2]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd02]; norm_num
      · rw [hφ_xy0, hφ_xy1]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd01]; norm_num
      · rw [hφ_xy2, hφ_xy0, dist_comm pY, dist_comm v2]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd02]; norm_num
      · simp
      · rw [hφ_xy2, hφ_xy1, dist_comm pY, dist_comm v2]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd12]; norm_num
      · rw [hφ_xy1, hφ_xy0, dist_comm pX, dist_comm v1]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd01]; norm_num
      · rw [hφ_xy1, hφ_xy2]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd12]; norm_num
      · simp
    · simp only [Txz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · simp
      · rw [hφ_xz0, hφ_xz1]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd01]; norm_num
      · rw [hφ_xz0, hφ_xz3]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd03]; norm_num
      · rw [hφ_xz1, hφ_xz0, dist_comm pX, dist_comm v1]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd01]; norm_num
      · simp
      · rw [hφ_xz1, hφ_xz3]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd13]; norm_num
      · rw [hφ_xz3, hφ_xz0, dist_comm pZxz, dist_comm v3]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd03]; norm_num
      · rw [hφ_xz3, hφ_xz1, dist_comm pZxz, dist_comm v3]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd13]; norm_num
      · simp
    · simp only [Tyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · simp
      · rw [hφ_yz0, hφ_yz3]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd03]; norm_num
      · rw [hφ_yz0, hφ_yz2]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd02]; norm_num
      · rw [hφ_yz3, hφ_yz0, dist_comm pZyz, dist_comm v3]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd03]; norm_num
      · simp
      · rw [hφ_yz3, hφ_yz2, dist_comm pZyz, dist_comm v3]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd23]; norm_num
      · rw [hφ_yz2, hφ_yz0, dist_comm pY, dist_comm v2]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd02]; norm_num
      · rw [hφ_yz2, hφ_yz3]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd23]; norm_num
      · simp
    · simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · simp
      · rw [hφ_xyz1, hφ_xyz2]; apply dist_eq_of_sq_eq; rw [dist_mkE2_sq, hd12]; norm_num
      · rw [hφ_xyz1, hφ_xyz3]; apply dist_eq_of_sq_eq; rw [hs3_dist_X, hd13]
      · rw [hφ_xyz2, hφ_xyz1, dist_comm pY, dist_comm v2]; apply dist_eq_of_sq_eq
        rw [dist_mkE2_sq, hd12]; norm_num
      · simp
      · rw [hφ_xyz2, hφ_xyz3]; apply dist_eq_of_sq_eq; rw [hs3_dist_Y, hd23]
      · rw [hφ_xyz3, hφ_xyz1, dist_comm pZxyz, dist_comm v3]; apply dist_eq_of_sq_eq
        rw [hs3_dist_X, hd13]
      · rw [hφ_xyz3, hφ_xyz2, dist_comm pZxyz, dist_comm v3]; apply dist_eq_of_sq_eq
        rw [hs3_dist_Y, hd23]
      · simp
  · -- 2. IsConnected: every face hinges directly to Txy
    have hTxy_F : Txy ∈ faces cornerTetraMesh.vertSet := (hface_mem Txy).mpr (Or.inl rfl)
    have hTxz_F : Txz ∈ faces cornerTetraMesh.vertSet := (hface_mem Txz).mpr (Or.inr (Or.inl rfl))
    have hTyz_F : Tyz ∈ faces cornerTetraMesh.vertSet :=
      (hface_mem Tyz).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hTxyz_F : Txyz ∈ faces cornerTetraMesh.vertSet :=
      (hface_mem Txyz).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hH_xy_xz : Hinged φ Txy Txz :=
      ⟨v0, v1, h01, by simp [Txy, IntMesh.triFinset, v0], by simp [Txy, IntMesh.triFinset, v1],
        by simp [Txz, IntMesh.triFinset, v0], by simp [Txz, IntMesh.triFinset, v1],
        hφ_xy0.trans hφ_xz0.symm, hφ_xy1.trans hφ_xz1.symm⟩
    have hH_xy_yz : Hinged φ Txy Tyz :=
      ⟨v0, v2, h02, by simp [Txy, IntMesh.triFinset, v0], by simp [Txy, IntMesh.triFinset, v2],
        by simp [Tyz, IntMesh.triFinset, v0], by simp [Tyz, IntMesh.triFinset, v2],
        hφ_xy0.trans hφ_yz0.symm, hφ_xy2.trans hφ_yz2.symm⟩
    have hH_xy_xyz : Hinged φ Txy Txyz :=
      ⟨v1, v2, h12, by simp [Txy, IntMesh.triFinset, v1], by simp [Txy, IntMesh.triFinset, v2],
        by simp [Txyz, IntMesh.triFinset, v1], by simp [Txyz, IntMesh.triFinset, v2],
        hφ_xy1.trans hφ_xyz1.symm, hφ_xy2.trans hφ_xyz2.symm⟩
    have hH_sym : ∀ {A B}, Hinged φ A B → Hinged φ B A := by
      rintro A B ⟨p, q, hpq, hp1, hq1, hp2, hq2, hfp, hfq⟩
      exact ⟨p, q, hpq, hp2, hq2, hp1, hq1, hfp.symm, hfq.symm⟩
    have hto_xy : ∀ T ∈ faces cornerTetraMesh.vertSet,
        Relation.ReflTransGen (fun A B => A ∈ faces cornerTetraMesh.vertSet ∧
          B ∈ faces cornerTetraMesh.vertSet ∧ Hinged φ A B) T Txy := by
      intro T hT
      rcases (hface_mem T).mp hT with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hTxz_F, hTxy_F, hH_sym hH_xy_xz⟩
      · exact Relation.ReflTransGen.single ⟨hTyz_F, hTxy_F, hH_sym hH_xy_yz⟩
      · exact Relation.ReflTransGen.single ⟨hTxyz_F, hTxy_F, hH_sym hH_xy_xyz⟩
    have hfrom_xy : ∀ T ∈ faces cornerTetraMesh.vertSet,
        Relation.ReflTransGen (fun A B => A ∈ faces cornerTetraMesh.vertSet ∧
          B ∈ faces cornerTetraMesh.vertSet ∧ Hinged φ A B) Txy T := by
      intro T hT
      rcases (hface_mem T).mp hT with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hTxy_F, hTxz_F, hH_xy_xz⟩
      · exact Relation.ReflTransGen.single ⟨hTxy_F, hTyz_F, hH_xy_yz⟩
      · exact Relation.ReflTransGen.single ⟨hTxy_F, hTxyz_F, hH_xy_xyz⟩
    intro T hT T' hT'
    exact (hto_xy T hT).trans (hfrom_xy T' hT')
  · -- 3. ¬ Overlaps: separate the 4 tiles using lines x = 0, y = 0, and x + y = 1
    let fx : E2 → ℝ := fun q => q 0
    let fy : E2 → ℝ := fun q => q 1
    let fxy : E2 → ℝ := fun q => q 0 + q 1
    have hfx_add : ∀ a b, fx (a + b) = fx a + fx b := fun a b => rfl
    have hfx_smul : ∀ (s : ℝ) a, fx (s • a) = s * fx a := fun s a => rfl
    have hfy_add : ∀ a b, fy (a + b) = fy a + fy b := fun a b => rfl
    have hfy_smul : ∀ (s : ℝ) a, fy (s • a) = s * fy a := fun s a => rfl
    have hfxy_add : ∀ a b, fxy (a + b) = fxy a + fxy b := fun a b => by
      dsimp [fxy]; ring
    have hfxy_smul : ∀ (s : ℝ) a, fxy (s • a) = s * fxy a := fun s a => by
      dsimp [fxy]; ring
    have hs3_pos : (0 : ℝ) ≤ s3 := by
      dsimp only [s3]
      have : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      linarith
    have hs3_ge1 : (1 : ℝ) ≤ s3 + s3 := by
      dsimp only [s3]
      have : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      linarith
    -- Halfspace containment for each tile
    have hTyz_x_le : tile φ Tyz ⊆ {q | fx q ≤ 0} := by
      apply tile_subset_le φ Tyz fx 0 hfx_add hfx_smul
      intro p hp
      simp only [Tyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_yz0]; simp [fx, pO]
      · rw [hp_eq, hφ_yz3]; simp [fx, pZyz]
      · rw [hp_eq, hφ_yz2]; simp [fx, pY]
    have hTxy_x_ge : tile φ Txy ⊆ {q | 0 ≤ fx q} := by
      apply tile_subset_ge φ Txy fx 0 hfx_add hfx_smul
      intro p hp
      simp only [Txy, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xy0]; simp [fx, pO]
      · rw [hp_eq, hφ_xy2]; simp [fx, pY]
      · rw [hp_eq, hφ_xy1]; simp [fx, pX]
    have hTxz_x_ge : tile φ Txz ⊆ {q | 0 ≤ fx q} := by
      apply tile_subset_ge φ Txz fx 0 hfx_add hfx_smul
      intro p hp
      simp only [Txz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xz0]; simp [fx, pO]
      · rw [hp_eq, hφ_xz1]; simp [fx, pX]
      · rw [hp_eq, hφ_xz3]; simp [fx, pZxz]
    have hTxyz_x_ge : tile φ Txyz ⊆ {q | 0 ≤ fx q} := by
      apply tile_subset_ge φ Txyz fx 0 hfx_add hfx_smul
      intro p hp
      simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xyz1]; simp [fx, pX]
      · rw [hp_eq, hφ_xyz2]; simp [fx, pY]
      · rw [hp_eq, hφ_xyz3]; simpa [fx, pZxyz] using hs3_pos
    have hTxz_y_le : tile φ Txz ⊆ {q | fy q ≤ 0} := by
      apply tile_subset_le φ Txz fy 0 hfy_add hfy_smul
      intro p hp
      simp only [Txz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xz0]; simp [fy, pO]
      · rw [hp_eq, hφ_xz1]; simp [fy, pX]
      · rw [hp_eq, hφ_xz3]; simp [fy, pZxz]
    have hTxy_y_ge : tile φ Txy ⊆ {q | 0 ≤ fy q} := by
      apply tile_subset_ge φ Txy fy 0 hfy_add hfy_smul
      intro p hp
      simp only [Txy, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xy0]; simp [fy, pO]
      · rw [hp_eq, hφ_xy2]; simp [fy, pY]
      · rw [hp_eq, hφ_xy1]; simp [fy, pX]
    have hTxyz_y_ge : tile φ Txyz ⊆ {q | 0 ≤ fy q} := by
      apply tile_subset_ge φ Txyz fy 0 hfy_add hfy_smul
      intro p hp
      simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xyz1]; simp [fy, pX]
      · rw [hp_eq, hφ_xyz2]; simp [fy, pY]
      · rw [hp_eq, hφ_xyz3]; simpa [fy, pZxyz] using hs3_pos
    have hTxy_xy_le : tile φ Txy ⊆ {q | fxy q ≤ 1} := by
      apply tile_subset_le φ Txy fxy 1 hfxy_add hfxy_smul
      intro p hp
      simp only [Txy, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xy0]; simp [fxy, pO]
      · rw [hp_eq, hφ_xy2]; simp [fxy, pY]
      · rw [hp_eq, hφ_xy1]; simp [fxy, pX]
    have hTxyz_xy_ge : tile φ Txyz ⊆ {q | 1 ≤ fxy q} := by
      apply tile_subset_ge φ Txyz fxy 1 hfxy_add hfxy_smul
      intro p hp
      simp only [Txyz, IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq, hφ_xyz1]; simp [fxy, pX]
      · rw [hp_eq, hφ_xyz2]; simp [fxy, pY]
      · rw [hp_eq, hφ_xyz3]; simpa [fxy, pZxyz] using hs3_ge1
    have hsym_inter : ∀ {A B : Set E2}, ¬ (interior A ∩ interior B).Nonempty →
        ¬ (interior B ∩ interior A).Nonempty := by
      intro A B h h'
      rw [Set.inter_comm] at h'
      exact h h'
    have hsep_x : ∀ {A B : Set E2}, A ⊆ {q | fx q ≤ 0} → B ⊆ {q | 0 ≤ fx q} →
        ¬ (interior A ∩ interior B).Nonempty :=
      fun hA hB => disjoint_interior_of_linear_sep fx pX 0 hfx_add hfx_smul (by simp [fx, pX]) hA hB
    have hsep_y : ∀ {A B : Set E2}, A ⊆ {q | fy q ≤ 0} → B ⊆ {q | 0 ≤ fy q} →
        ¬ (interior A ∩ interior B).Nonempty :=
      fun hA hB => disjoint_interior_of_linear_sep fy pY 0 hfy_add hfy_smul (by simp [fy, pY]) hA hB
    have hsep_xy : ∀ {A B : Set E2}, A ⊆ {q | fxy q ≤ 1} → B ⊆ {q | 1 ≤ fxy q} →
        ¬ (interior A ∩ interior B).Nonempty :=
      fun hA hB => disjoint_interior_of_linear_sep fxy pX 1 hfxy_add hfxy_smul
        (by simp [fxy, pX]) hA hB
    rintro ⟨T, hT, T', hT', hne, hov⟩
    rcases (hface_mem T).mp hT with rfl | rfl | rfl | rfl <;>
      rcases (hface_mem T').mp hT' with rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact hsym_inter (hsep_y hTxz_y_le hTxy_y_ge) hov
    · exact hsym_inter (hsep_x hTyz_x_le hTxy_x_ge) hov
    · exact hsep_xy hTxy_xy_le hTxyz_xy_ge hov
    · exact hsep_y hTxz_y_le hTxy_y_ge hov
    · exact hne rfl
    · exact hsym_inter (hsep_x hTyz_x_le hTxz_x_ge) hov
    · exact hsep_y hTxz_y_le hTxyz_y_ge hov
    · exact hsep_x hTyz_x_le hTxy_x_ge hov
    · exact hsep_x hTyz_x_le hTxz_x_ge hov
    · exact hne rfl
    · exact hsep_x hTyz_x_le hTxyz_x_ge hov
    · exact hsym_inter (hsep_xy hTxy_xy_le hTxyz_xy_ge) hov
    · exact hsym_inter (hsep_y hTxz_y_le hTxyz_y_ge) hov
    · exact hsym_inter (hsep_x hTyz_x_le hTxyz_x_ge) hov
    · exact hne rfl

end Durer
