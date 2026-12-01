import AK3FactorBridgePackedInput
import AK3FactorBridgeInputPart00
import AK3FactorBridgeInputPart01
import AK3FactorBridgeInputPart02
import AK3FactorBridgeInputPart03
import AK3FactorBridgeInputPart04
import AK3FactorBridgeInputPart05
import AK3FactorBridgeInputPart06
import AK3FactorBridgeInputPart07
import AK3FactorBridgeInputPart08
import AK3FactorBridgeInputPart09
import AK3FactorBridgeInputPart10
import AK3FactorBridgeInputPart11
import AK3FactorBridgeInputPart12
import AK3FactorBridgeInputPart13
import AK3FactorBridgeInputPart14
import AK3FactorBridgeInputPart15
import AK3FactorBridgeInputPart16
import AK3FactorBridgeInputPart17
import AK3FactorBridgeInputPart18
import AK3FactorBridgeInputPart19
import AK3FactorBridgeInputPart20
import AK3FactorBridgeInputPart21
import AK3FactorBridgeInputPart22
import AK3FactorBridgeInputPart23
import AK3FactorBridgeInputPart24
import AK3FactorBridgeInputPart25
import AK3FactorBridgeInputPart26
import AK3FactorBridgeInputPart27
import AK3FactorBridgeInputPart28
import AK3FactorBridgeInputPart29
import AK3FactorBridgeInputPart30
import AK3FactorBridgeInputPart31

namespace AK3.FactorBridge
open AK3.FactorLower

theorem all_splitQ (i : Nat) : splitQ i = true := by
  by_cases hi : 1020 ≤ i
  · exact split_outside i hi
  let j := i/32
  have lo : 32*j ≤ i := by dsimp [j]; omega
  have up : i < 32*j+32 := by dsimp [j]; omega
  have hj : j < 32 := by omega
  have hv : splitChunk j = true := by
    interval_cases j
    · exact split_part00
    · exact split_part01
    · exact split_part02
    · exact split_part03
    · exact split_part04
    · exact split_part05
    · exact split_part06
    · exact split_part07
    · exact split_part08
    · exact split_part09
    · exact split_part10
    · exact split_part11
    · exact split_part12
    · exact split_part13
    · exact split_part14
    · exact split_part15
    · exact split_part16
    · exact split_part17
    · exact split_part18
    · exact split_part19
    · exact split_part20
    · exact split_part21
    · exact split_part22
    · exact split_part23
    · exact split_part24
    · exact split_part25
    · exact split_part26
    · exact split_part27
    · exact split_part28
    · exact split_part29
    · exact split_part30
    · exact split_part31

  exact split_chunk_at j i hv lo up

/-- The input to every known coefficient may be read using the same skeleton
and the same residue, rather than treating different rows independently. -/
theorem lifted_input_leaves (w : List Signed) :
    LeafOK (packedEnv (packedSkeleton w) (packedPower w)) (liftedInput w) :=
  fun i => packed_qexpr i w (all_splitQ i)

#print axioms all_splitQ
#print axioms lifted_input_leaves
end AK3.FactorBridge
