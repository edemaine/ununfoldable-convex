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

private lemma hSub_3_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 400 = true := by decide +kernel
private lemma hSub_3_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7600 400 = true := by decide +kernel
private lemma hSub_3_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8000 235 = true := by decide +kernel
private lemma hSub_3_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8235 33 = true := by decide +kernel
private lemma hSub_3_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8268 83 = true := by decide +kernel
private lemma hSub_3_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 8351 40 = true := by decide +kernel

theorem hOrigChunk_3 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1191 = true := by
  have h0 := hSub_3_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 800 = true :=
    checkOrigRange_cat 7200 400 400 h0 hSub_3_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1035 = true :=
    checkOrigRange_cat 7200 800 235 h1 hSub_3_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1068 = true :=
    checkOrigRange_cat 7200 1035 33 h2 hSub_3_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1151 = true :=
    checkOrigRange_cat 7200 1068 83 h3 hSub_3_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 7200 1191 = true :=
    checkOrigRange_cat 7200 1151 40 h4 hSub_3_5
  exact h5

end Durer.Champions.Cap57Spread.UltraSpread

end
