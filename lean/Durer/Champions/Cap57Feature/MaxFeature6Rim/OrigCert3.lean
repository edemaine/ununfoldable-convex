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

private lemma hSub_3_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 400 = true := by decide +kernel
private lemma hSub_3_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7600 400 = true := by decide +kernel
private lemma hSub_3_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8000 400 = true := by decide +kernel
private lemma hSub_3_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8400 400 = true := by decide +kernel
private lemma hSub_3_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8800 400 = true := by decide +kernel
private lemma hSub_3_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9200 58 = true := by decide +kernel

theorem hOrigChunk_3 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 2058 = true := by
  have h0 := hSub_3_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 800 = true :=
    checkOrigRange_cat 7200 400 400 h0 hSub_3_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1200 = true :=
    checkOrigRange_cat 7200 800 400 h1 hSub_3_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1600 = true :=
    checkOrigRange_cat 7200 1200 400 h2 hSub_3_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 2000 = true :=
    checkOrigRange_cat 7200 1600 400 h3 hSub_3_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 2058 = true :=
    checkOrigRange_cat 7200 2000 58 h4 hSub_3_5
  exact h5

end Durer.Champions.Cap57Feature.MaxFeature6Rim

end
