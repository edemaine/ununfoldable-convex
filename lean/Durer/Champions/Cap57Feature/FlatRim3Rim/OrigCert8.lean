module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Feature.FlatRim3Rim.Data
public import Durer.Champions.Cap57Feature.FlatRim3Rim.Clauses

public section

namespace Durer.Champions.Cap57Feature.FlatRim3Rim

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

private lemma hSub_8_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 40 = true := by decide +kernel
private lemma hSub_8_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12179 40 = true := by decide +kernel
private lemma hSub_8_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12219 40 = true := by decide +kernel
private lemma hSub_8_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12259 40 = true := by decide +kernel
private lemma hSub_8_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12299 40 = true := by decide +kernel
private lemma hSub_8_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12339 40 = true := by decide +kernel

theorem hOrigChunk_8 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 240 = true := by
  have h0 := hSub_8_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 80 = true :=
    checkOrigRange_cat 12139 40 40 h0 hSub_8_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 120 = true :=
    checkOrigRange_cat 12139 80 40 h1 hSub_8_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 160 = true :=
    checkOrigRange_cat 12139 120 40 h2 hSub_8_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 200 = true :=
    checkOrigRange_cat 12139 160 40 h3 hSub_8_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12139 240 = true :=
    checkOrigRange_cat 12139 200 40 h4 hSub_8_5
  exact h5

end Durer.Champions.Cap57Feature.FlatRim3Rim

end
