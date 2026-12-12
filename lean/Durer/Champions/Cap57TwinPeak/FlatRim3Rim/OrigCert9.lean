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

private lemma hSub_9_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 14024 40 = true := by decide +kernel
private lemma hSub_9_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 14064 25 = true := by decide +kernel

theorem hOrigChunk_9 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 14024 65 = true := by
  have h0 := hSub_9_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 14024 65 = true :=
    checkOrigRange_cat 14024 40 25 h0 hSub_9_1
  exact h1

end Durer.Champions.Cap57TwinPeak.FlatRim3Rim

end
