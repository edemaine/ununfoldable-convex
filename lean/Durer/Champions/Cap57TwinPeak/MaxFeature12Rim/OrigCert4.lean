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

private lemma hSub_4_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5929 40 = true := by decide +kernel
private lemma hSub_4_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5969 40 = true := by decide +kernel
private lemma hSub_4_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 6009 6 = true := by decide +kernel

theorem hOrigChunk_4 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5929 86 = true := by
  have h0 := hSub_4_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5929 80 = true :=
    checkOrigRange_cat 5929 40 40 h0 hSub_4_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5929 86 = true :=
    checkOrigRange_cat 5929 80 6 h1 hSub_4_2
  exact h2

end Durer.Champions.Cap57TwinPeak.MaxFeature12Rim

end
