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

private lemma hSub_5_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 40 = true := by decide +kernel
private lemma hSub_5_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10222 40 = true := by decide +kernel
private lemma hSub_5_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10262 40 = true := by decide +kernel
private lemma hSub_5_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10302 40 = true := by decide +kernel
private lemma hSub_5_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10342 40 = true := by decide +kernel
private lemma hSub_5_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10382 40 = true := by decide +kernel

theorem hOrigChunk_5 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 240 = true := by
  have h0 := hSub_5_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 80 = true :=
    checkOrigRange_cat 10182 40 40 h0 hSub_5_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 120 = true :=
    checkOrigRange_cat 10182 80 40 h1 hSub_5_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 160 = true :=
    checkOrigRange_cat 10182 120 40 h2 hSub_5_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 200 = true :=
    checkOrigRange_cat 10182 160 40 h3 hSub_5_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10182 240 = true :=
    checkOrigRange_cat 10182 200 40 h4 hSub_5_5
  exact h5

end Durer.Champions.Cap57Spread.Equil3Rim

end
