module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.Data
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.Clauses

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Bot2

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

private lemma hSub_1_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 40 = true := by decide +kernel
private lemma hSub_1_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2069 40 = true := by decide +kernel
private lemma hSub_1_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2109 40 = true := by decide +kernel
private lemma hSub_1_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2149 40 = true := by decide +kernel
private lemma hSub_1_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2189 40 = true := by decide +kernel
private lemma hSub_1_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2229 40 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 240 = true := by
  have h0 := hSub_1_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 80 = true :=
    checkOrigRange_cat 2029 40 40 h0 hSub_1_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 120 = true :=
    checkOrigRange_cat 2029 80 40 h1 hSub_1_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 160 = true :=
    checkOrigRange_cat 2029 120 40 h2 hSub_1_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 200 = true :=
    checkOrigRange_cat 2029 160 40 h3 hSub_1_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2029 240 = true :=
    checkOrigRange_cat 2029 200 40 h4 hSub_1_5
  exact h5

end Durer.Champions.Tet104Asymptotic.Shallow.Bot2

end
