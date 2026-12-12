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

private lemma hSub_6_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 40 = true := by decide +kernel
private lemma hSub_6_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13344 40 = true := by decide +kernel
private lemma hSub_6_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13384 40 = true := by decide +kernel
private lemma hSub_6_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13424 40 = true := by decide +kernel
private lemma hSub_6_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13464 40 = true := by decide +kernel
private lemma hSub_6_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13504 40 = true := by decide +kernel

theorem hOrigChunk_6 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 240 = true := by
  have h0 := hSub_6_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 80 = true :=
    checkOrigRange_cat 13304 40 40 h0 hSub_6_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 120 = true :=
    checkOrigRange_cat 13304 80 40 h1 hSub_6_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 160 = true :=
    checkOrigRange_cat 13304 120 40 h2 hSub_6_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 200 = true :=
    checkOrigRange_cat 13304 160 40 h3 hSub_6_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13304 240 = true :=
    checkOrigRange_cat 13304 200 40 h4 hSub_6_5
  exact h5

end Durer.Champions.Cap57TwinPeak.FlatRim3Rim

end
