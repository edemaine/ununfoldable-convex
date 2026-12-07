module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Data
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Clauses

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Bot1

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

private lemma hSub_1_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 46 = true := by decide +kernel
private lemma hSub_1_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2168 40 = true := by decide +kernel
private lemma hSub_1_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2208 40 = true := by decide +kernel
private lemma hSub_1_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2248 40 = true := by decide +kernel
private lemma hSub_1_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2288 40 = true := by decide +kernel
private lemma hSub_1_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2328 40 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 246 = true := by
  have h0 := hSub_1_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 86 = true :=
    checkOrigRange_cat 2122 46 40 h0 hSub_1_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 126 = true :=
    checkOrigRange_cat 2122 86 40 h1 hSub_1_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 166 = true :=
    checkOrigRange_cat 2122 126 40 h2 hSub_1_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 206 = true :=
    checkOrigRange_cat 2122 166 40 h3 hSub_1_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2122 246 = true :=
    checkOrigRange_cat 2122 206 40 h4 hSub_1_5
  exact h5

end Durer.Champions.Tet104Asymptotic.Shallow.Bot1

end
