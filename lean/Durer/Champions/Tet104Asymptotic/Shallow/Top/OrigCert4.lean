module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.Shallow.Top.Data
public import Durer.Champions.Tet104Asymptotic.Shallow.Top.Clauses

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Top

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

private lemma hSub_4_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4023 40 = true := by decide +kernel
private lemma hSub_4_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4063 40 = true := by decide +kernel
private lemma hSub_4_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4103 40 = true := by decide +kernel
private lemma hSub_4_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4143 40 = true := by decide +kernel
private lemma hSub_4_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4183 13 = true := by decide +kernel

theorem hOrigChunk_4 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4023 173 = true := by
  have h0 := hSub_4_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4023 80 = true :=
    checkOrigRange_cat 4023 40 40 h0 hSub_4_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4023 120 = true :=
    checkOrigRange_cat 4023 80 40 h1 hSub_4_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4023 160 = true :=
    checkOrigRange_cat 4023 120 40 h2 hSub_4_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4023 173 = true :=
    checkOrigRange_cat 4023 160 13 h3 hSub_4_4
  exact h4

end Durer.Champions.Tet104Asymptotic.Shallow.Top

end
