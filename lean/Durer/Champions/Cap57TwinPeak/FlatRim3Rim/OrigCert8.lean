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

private lemma hSub_8_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 40 = true := by decide +kernel
private lemma hSub_8_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13824 40 = true := by decide +kernel
private lemma hSub_8_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13864 40 = true := by decide +kernel
private lemma hSub_8_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13904 40 = true := by decide +kernel
private lemma hSub_8_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13944 40 = true := by decide +kernel
private lemma hSub_8_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13984 40 = true := by decide +kernel

theorem hOrigChunk_8 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 240 = true := by
  have h0 := hSub_8_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 80 = true :=
    checkOrigRange_cat 13784 40 40 h0 hSub_8_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 120 = true :=
    checkOrigRange_cat 13784 80 40 h1 hSub_8_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 160 = true :=
    checkOrigRange_cat 13784 120 40 h2 hSub_8_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 200 = true :=
    checkOrigRange_cat 13784 160 40 h3 hSub_8_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 13784 240 = true :=
    checkOrigRange_cat 13784 200 40 h4 hSub_8_5
  exact h5

end Durer.Champions.Cap57TwinPeak.FlatRim3Rim

end
