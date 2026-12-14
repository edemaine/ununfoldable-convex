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

private lemma hSub_0_0 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 400 = true := by decide +kernel
private lemma hSub_0_1 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 400 400 = true := by decide +kernel
private lemma hSub_0_2 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 800 400 = true := by decide +kernel
private lemma hSub_0_3 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1200 400 = true := by decide +kernel
private lemma hSub_0_4 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1600 125 = true := by decide +kernel
private lemma hSub_0_5 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 1725 137 = true := by decide +kernel

theorem hOrigChunk_0 :
    checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 1862 = true := by
  have h0 := hSub_0_0
  have h1 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 800 = true :=
    checkPolyOrigRange_cat 0 400 400 h0 hSub_0_1
  have h2 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 1200 = true :=
    checkPolyOrigRange_cat 0 800 400 h1 hSub_0_2
  have h3 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 1600 = true :=
    checkPolyOrigRange_cat 0 1200 400 h2 hSub_0_3
  have h4 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 1725 = true :=
    checkPolyOrigRange_cat 0 1600 125 h3 hSub_0_4
  have h5 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB 0 1862 = true :=
    checkPolyOrigRange_cat 0 1725 137 h4 hSub_0_5
  exact h5

end Durer.Champions.Tet70Faces78.Strong

end
