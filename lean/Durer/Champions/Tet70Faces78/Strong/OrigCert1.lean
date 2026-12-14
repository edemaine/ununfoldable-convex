module

public import Durer.AsymptoticCapBridge.PolygonalCapLift
public import Durer.Champions.Tet70Faces78.Strong.Data
public import Durer.Champions.Tet70Faces78.Strong.Clauses

public section

namespace Durer.Champions.Tet70Faces78.Strong

open Durer.AsymptoticCapBridge

private lemma checkPolyOrigRange_cat (s c1 c2 : ℕ)
    (h1 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB s c1 = true)
    (h2 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB (s + c1) c2 = true) :
    checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB s (c1 + c2) = true := by
  induction c1 generalizing s with
  | zero => simpa using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [checkPolyOrigRange, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩

private lemma hSub_1_0 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1862 40 = true := by decide +kernel
private lemma hSub_1_1 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1902 40 = true := by decide +kernel
private lemma hSub_1_2 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1942 32 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1862 112 = true := by
  have h0 := hSub_1_0
  have h1 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1862 80 = true :=
    checkPolyOrigRange_cat 1862 40 40 h0 hSub_1_1
  have h2 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1862 112 = true :=
    checkPolyOrigRange_cat 1862 80 32 h1 hSub_1_2
  exact h2

end Durer.Champions.Tet70Faces78.Strong

end
