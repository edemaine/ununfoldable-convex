module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Spread.UltraSpread.Data
public import Durer.Champions.Cap57Spread.UltraSpread.Clauses

public section

namespace Durer.Champions.Cap57Spread.UltraSpread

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

private lemma hSub_6_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8871 40 = true := by decide +kernel
private lemma hSub_6_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8911 40 = true := by decide +kernel
private lemma hSub_6_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8951 14 = true := by decide +kernel

theorem hOrigChunk_6 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8871 94 = true := by
  have h0 := hSub_6_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8871 80 = true :=
    checkOrigRange_cat 8871 40 40 h0 hSub_6_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8871 94 = true :=
    checkOrigRange_cat 8871 80 14 h1 hSub_6_2
  exact h2

end Durer.Champions.Cap57Spread.UltraSpread

end
