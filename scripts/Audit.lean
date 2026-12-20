module

public meta import Lean.Elab.Command
import all Palomar.Solution
import all ThreeSize
import all ThreeSize.Aligned
import all ThreeSize.AlignedDefs
import all ThreeSize.AlignedGame
import all ThreeSize.AlignedGameDefs
import all ThreeSize.AlignedOptimal
import all ThreeSize.AlignedPeriod
import all ThreeSize.Alphabet
import all ThreeSize.AlphabetDefs
import all ThreeSize.AlphabetLimit
import all ThreeSize.Arena
import all ThreeSize.Balance
import all ThreeSize.Cell
import all ThreeSize.CellExact
import all ThreeSize.CellExtras
import all ThreeSize.CellJ
import all ThreeSize.CellK
import all ThreeSize.CellL
import all ThreeSize.CellTrie
import all ThreeSize.Composition
import all ThreeSize.Defs
import all ThreeSize.Finite
import all ThreeSize.Fixed
import all ThreeSize.FixedCheck
import all ThreeSize.FixedDefs
import all ThreeSize.FixedExceptionDefs
import all ThreeSize.FixedExceptions
import all ThreeSize.FixedGame
import all ThreeSize.FixedInequality
import all ThreeSize.FixedPacking
import all ThreeSize.FixedRows
import all ThreeSize.FixedScan
import all ThreeSize.Four
import all ThreeSize.Limit
import all ThreeSize.LimitDefs
import all ThreeSize.Lower
import all ThreeSize.MixedDefs
import all ThreeSize.MixedGame
import all ThreeSize.MixedLower
import all ThreeSize.MixedUpper
import all ThreeSize.Plans
import all ThreeSize.Regional
import all ThreeSize.RegionalDefs
import all ThreeSize.Rounding
import all ThreeSize.RoundingCheck
import all ThreeSize.RoundingData
import all ThreeSize.Scale
import all ThreeSize.ScaleDefs
import all ThreeSize.Survivors
import all ThreeSize.SurvivorsTable

/-! Inspect the declarations and their proofs, including private auxiliaries. -/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let permitted := [``propext, ``Quot.sound, ``Classical.choice]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ThreeSize).isPrefixOf m || m == `Palomar.Solution then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all permitted.contains do
          throwError m!"Unexpected axiom dependency of {c}: {axs}"
        if m == `Palomar.Solution && (`Allocation).isPrefixOf c then
          logInfo m!"{c}: {axs}"

#audit
