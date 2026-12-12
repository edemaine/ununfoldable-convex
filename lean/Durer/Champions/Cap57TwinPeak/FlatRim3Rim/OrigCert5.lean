module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Data
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Clauses

public section

namespace Durer.Champions.Cap57TwinPeak.FlatRim3Rim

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

private lemma hSub_5_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 400 = true := by decide +kernel
private lemma hSub_5_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12400 81 = true := by decide +kernel
private lemma hSub_5_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12481 114 = true := by decide +kernel
private lemma hSub_5_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12595 400 = true := by decide +kernel
private lemma hSub_5_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12995 269 = true := by decide +kernel
private lemma hSub_5_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13264 40 = true := by decide +kernel

theorem hOrigChunk_5 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 1304 = true := by
  have h0 := hSub_5_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 481 = true :=
    checkOrigRange_cat 12000 400 81 h0 hSub_5_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 595 = true :=
    checkOrigRange_cat 12000 481 114 h1 hSub_5_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 995 = true :=
    checkOrigRange_cat 12000 595 400 h2 hSub_5_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 1264 = true :=
    checkOrigRange_cat 12000 995 269 h3 hSub_5_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 12000 1304 = true :=
    checkOrigRange_cat 12000 1264 40 h4 hSub_5_5
  exact h5

end Durer.Champions.Cap57TwinPeak.FlatRim3Rim

end
