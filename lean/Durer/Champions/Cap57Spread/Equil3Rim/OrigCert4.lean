module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Spread.Equil3Rim.Data
public import Durer.Champions.Cap57Spread.Equil3Rim.Clauses

public section

namespace Durer.Champions.Cap57Spread.Equil3Rim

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

private lemma hSub_4_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 259 = true := by decide +kernel
private lemma hSub_4_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9859 33 = true := by decide +kernel
private lemma hSub_4_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9892 170 = true := by decide +kernel
private lemma hSub_4_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10062 40 = true := by decide +kernel
private lemma hSub_4_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10102 40 = true := by decide +kernel
private lemma hSub_4_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10142 40 = true := by decide +kernel

theorem hOrigChunk_4 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 582 = true := by
  have h0 := hSub_4_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 292 = true :=
    checkOrigRange_cat 9600 259 33 h0 hSub_4_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 462 = true :=
    checkOrigRange_cat 9600 292 170 h1 hSub_4_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 502 = true :=
    checkOrigRange_cat 9600 462 40 h2 hSub_4_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 542 = true :=
    checkOrigRange_cat 9600 502 40 h3 hSub_4_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 9600 582 = true :=
    checkOrigRange_cat 9600 542 40 h4 hSub_4_5
  exact h5

end Durer.Champions.Cap57Spread.Equil3Rim

end
