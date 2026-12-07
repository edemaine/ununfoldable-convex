module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.Data
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.Clauses

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Bot0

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

private lemma hSub_1_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 400 = true := by decide +kernel
private lemma hSub_1_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2800 125 = true := by decide +kernel
private lemma hSub_1_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2925 346 = true := by decide +kernel
private lemma hSub_1_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 3271 40 = true := by decide +kernel
private lemma hSub_1_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 3311 40 = true := by decide +kernel
private lemma hSub_1_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 3351 40 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 991 = true := by
  have h0 := hSub_1_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 525 = true :=
    checkOrigRange_cat 2400 400 125 h0 hSub_1_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 871 = true :=
    checkOrigRange_cat 2400 525 346 h1 hSub_1_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 911 = true :=
    checkOrigRange_cat 2400 871 40 h2 hSub_1_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 951 = true :=
    checkOrigRange_cat 2400 911 40 h3 hSub_1_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2400 991 = true :=
    checkOrigRange_cat 2400 951 40 h4 hSub_1_5
  exact h5

end Durer.Champions.Tet104Asymptotic.Shallow.Bot0

end
