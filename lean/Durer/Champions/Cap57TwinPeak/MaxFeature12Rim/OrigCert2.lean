module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57TwinPeak.MaxFeature12Rim.Data
public import Durer.Champions.Cap57TwinPeak.MaxFeature12Rim.Clauses

public section

namespace Durer.Champions.Cap57TwinPeak.MaxFeature12Rim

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

private lemma hSub_2_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 400 = true := by decide +kernel
private lemma hSub_2_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5200 282 = true := by decide +kernel
private lemma hSub_2_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5482 33 = true := by decide +kernel
private lemma hSub_2_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5515 94 = true := by decide +kernel
private lemma hSub_2_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5609 40 = true := by decide +kernel
private lemma hSub_2_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5649 40 = true := by decide +kernel

theorem hOrigChunk_2 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 889 = true := by
  have h0 := hSub_2_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 682 = true :=
    checkOrigRange_cat 4800 400 282 h0 hSub_2_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 715 = true :=
    checkOrigRange_cat 4800 682 33 h1 hSub_2_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 809 = true :=
    checkOrigRange_cat 4800 715 94 h2 hSub_2_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 849 = true :=
    checkOrigRange_cat 4800 809 40 h3 hSub_2_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 889 = true :=
    checkOrigRange_cat 4800 849 40 h4 hSub_2_5
  exact h5

end Durer.Champions.Cap57TwinPeak.MaxFeature12Rim

end
