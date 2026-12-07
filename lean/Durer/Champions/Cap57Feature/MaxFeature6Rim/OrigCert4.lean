module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Data
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Clauses

public section

namespace Durer.Champions.Cap57Feature.MaxFeature6Rim

open Durer.AsymptoticCapBridge

private lemma checkOrigRange_cat (s c1 c2 : ℕ)
    (h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s c1 = true)
    (h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB (s + c1) c2 = true) :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s (c1 + c2) = true := by
  induction c1 generalizing s with
  | zero => simpa using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [checkOrigRange, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩

private lemma hSub_4_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 180 = true := by decide +kernel
private lemma hSub_4_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9438 307 = true := by decide +kernel
private lemma hSub_4_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9745 40 = true := by decide +kernel
private lemma hSub_4_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9785 40 = true := by decide +kernel
private lemma hSub_4_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9825 40 = true := by decide +kernel
private lemma hSub_4_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9865 40 = true := by decide +kernel

theorem hOrigChunk_4 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 647 = true := by
  have h0 := hSub_4_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 487 = true :=
    checkOrigRange_cat 9258 180 307 h0 hSub_4_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 527 = true :=
    checkOrigRange_cat 9258 487 40 h1 hSub_4_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 567 = true :=
    checkOrigRange_cat 9258 527 40 h2 hSub_4_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 607 = true :=
    checkOrigRange_cat 9258 567 40 h3 hSub_4_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9258 647 = true :=
    checkOrigRange_cat 9258 607 40 h4 hSub_4_5
  exact h5

end Durer.Champions.Cap57Feature.MaxFeature6Rim

end
