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

private lemma hSub_3_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2509 40 = true := by decide +kernel
private lemma hSub_3_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2549 40 = true := by decide +kernel
private lemma hSub_3_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2589 5 = true := by decide +kernel

theorem hOrigChunk_3 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2509 85 = true := by
  have h0 := hSub_3_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2509 80 = true :=
    checkOrigRange_cat 2509 40 40 h0 hSub_3_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2509 85 = true :=
    checkOrigRange_cat 2509 80 5 h1 hSub_3_2
  exact h2

end Durer.Champions.Tet104Asymptotic.Shallow.Bot2

end
