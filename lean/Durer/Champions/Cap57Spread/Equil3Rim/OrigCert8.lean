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

private lemma hSub_8_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10902 40 = true := by decide +kernel
private lemma hSub_8_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10942 40 = true := by decide +kernel
private lemma hSub_8_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10982 40 = true := by decide +kernel
private lemma hSub_8_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 11022 24 = true := by decide +kernel

theorem hOrigChunk_8 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10902 144 = true := by
  have h0 := hSub_8_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10902 80 = true :=
    checkOrigRange_cat 10902 40 40 h0 hSub_8_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10902 120 = true :=
    checkOrigRange_cat 10902 80 40 h1 hSub_8_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 10902 144 = true :=
    checkOrigRange_cat 10902 120 24 h2 hSub_8_3
  exact h3

end Durer.Champions.Cap57Spread.Equil3Rim

end
