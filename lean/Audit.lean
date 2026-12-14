module

import Durer
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let environment ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let flagshipNames : Array Name := #[
    ``Durer.ChallengeResults.sanity_exists_polytope_with_net,
    ``Durer.ChallengeResults.not_durerConjecture,
    ``Durer.ChallengeResults.not_strongFlatDurer,
    ``Durer.ChallengeResults.not_flatCapUniform,
    ``Durer.ChallengeResults.not_flatCapSqueeze,
    ``Durer.ChallengeResults.champion_tet220_pureEdge,
    ``Durer.ChallengeResults.champion_tet196_superDome,
    ``Durer.ChallengeResults.champion_cap57_ultraSpread_6rim,
    ``Durer.ChallengeResults.champion_cap57_equilFlatRim_3rim,
    ``Durer.ChallengeResults.champion_tet104_zerodeg3,
    ``Durer.ChallengeResults.champion_lens87_zerodeg3,
    ``Durer.ChallengeResults.champion_tet2116_lowAngle_15185,
    ``Durer.ChallengeResults.champion_tet220_maxFeature,
    ``Durer.ChallengeResults.champion_cap57_maxFeature_6rim,
    ``Durer.ChallengeResults.champion_cap57_maxFeature_flatRim_3rim,
    ``Durer.ChallengeResults.champion_tet220_twinPeak,
    ``Durer.ChallengeResults.champion_cap57_twinPeak_12rim,
    ``Durer.ChallengeResults.champion_cap57_twinPeak_flatRim_3rim,
    ``Durer.ChallengeResults.champion_tet70_zerodeg3,
    ``Durer.Champions.Tet70ZeroDeg3.not_durerConjecture_by_tet70,
    ``Durer.ChallengeResults.champion_tet70_faces78,
    ``Durer.ChallengeResults.not_generalDurerConjecture
  ]
  for name in flagshipNames do
    let axs ← collectAxioms name
    for dependency in axs do
      unless allowed.contains dependency do
        throwError "Flagship theorem {name} depends on unapproved axiom: {dependency}"
    logInfo m!"OK {name} : {axs.toList}"
  let mut declarations : Nat := 0
  for i in [:environment.header.moduleNames.size] do
    let moduleName := environment.header.moduleNames[i]!
    if moduleName == `Durer || moduleName.toString.startsWith "Durer." then
      for info in environment.header.moduleData[i]!.constants do
        let name := info.name
        for dependency in (← collectAxioms name) do
          unless allowed.contains dependency do
            throwError "{name} depends on an unapproved axiom: {dependency}"
        declarations := declarations + 1
  if declarations == 0 then
    throwError "Durer library contains no audited declarations."
  logInfo m!"Audited {declarations} Durer declarations (plus all {flagshipNames.size} flagship theorems); only standard Lean axioms occur."
