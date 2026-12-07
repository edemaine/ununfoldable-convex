module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Data
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Clauses

public section

namespace Durer.Champions.Cap57Feature.MaxFeature6Rim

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

private lemma hSub_2_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 400 = true := by decide +kernel
private lemma hSub_2_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5200 400 = true := by decide +kernel
private lemma hSub_2_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 5600 400 = true := by decide +kernel
private lemma hSub_2_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 6000 400 = true := by decide +kernel
private lemma hSub_2_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 6400 400 = true := by decide +kernel
private lemma hSub_2_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 6800 400 = true := by decide +kernel

theorem hOrigChunk_2 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 2400 = true := by
  have h0 := hSub_2_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 800 = true :=
    checkOrigRange_cat 4800 400 400 h0 hSub_2_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 1200 = true :=
    checkOrigRange_cat 4800 800 400 h1 hSub_2_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 1600 = true :=
    checkOrigRange_cat 4800 1200 400 h2 hSub_2_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 2000 = true :=
    checkOrigRange_cat 4800 1600 400 h3 hSub_2_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 4800 2400 = true :=
    checkOrigRange_cat 4800 2000 400 h4 hSub_2_5
  exact h5

end Durer.Champions.Cap57Feature.MaxFeature6Rim

end
