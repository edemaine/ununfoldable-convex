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

private lemma hSub_7_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10385 40 = true := by decide +kernel
private lemma hSub_7_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10425 23 = true := by decide +kernel

theorem hOrigChunk_7 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10385 63 = true := by
  have h0 := hSub_7_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10385 63 = true :=
    checkOrigRange_cat 10385 40 23 h0 hSub_7_1
  exact h1

end Durer.Champions.Cap57Feature.MaxFeature6Rim

end
