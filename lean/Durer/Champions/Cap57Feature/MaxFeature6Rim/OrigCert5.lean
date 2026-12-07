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

private lemma hSub_5_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 40 = true := by decide +kernel
private lemma hSub_5_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9945 40 = true := by decide +kernel
private lemma hSub_5_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9985 40 = true := by decide +kernel
private lemma hSub_5_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10025 40 = true := by decide +kernel
private lemma hSub_5_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10065 40 = true := by decide +kernel
private lemma hSub_5_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10105 40 = true := by decide +kernel

theorem hOrigChunk_5 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 240 = true := by
  have h0 := hSub_5_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 80 = true :=
    checkOrigRange_cat 9905 40 40 h0 hSub_5_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 120 = true :=
    checkOrigRange_cat 9905 80 40 h1 hSub_5_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 160 = true :=
    checkOrigRange_cat 9905 120 40 h2 hSub_5_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 200 = true :=
    checkOrigRange_cat 9905 160 40 h3 hSub_5_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9905 240 = true :=
    checkOrigRange_cat 9905 200 40 h4 hSub_5_5
  exact h5

end Durer.Champions.Cap57Feature.MaxFeature6Rim

end
