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

private lemma hSub_4_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 40 = true := by decide +kernel
private lemma hSub_4_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8431 40 = true := by decide +kernel
private lemma hSub_4_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8471 40 = true := by decide +kernel
private lemma hSub_4_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8511 40 = true := by decide +kernel
private lemma hSub_4_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8551 40 = true := by decide +kernel
private lemma hSub_4_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8591 40 = true := by decide +kernel

theorem hOrigChunk_4 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 240 = true := by
  have h0 := hSub_4_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 80 = true :=
    checkOrigRange_cat 8391 40 40 h0 hSub_4_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 120 = true :=
    checkOrigRange_cat 8391 80 40 h1 hSub_4_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 160 = true :=
    checkOrigRange_cat 8391 120 40 h2 hSub_4_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 200 = true :=
    checkOrigRange_cat 8391 160 40 h3 hSub_4_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8391 240 = true :=
    checkOrigRange_cat 8391 200 40 h4 hSub_4_5
  exact h5

end Durer.Champions.Cap57Spread.UltraSpread

end
