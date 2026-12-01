import AK3FactorBridgeRevPart00
import AK3FactorBridgeRevPart01
import AK3FactorBridgeRevPart02
import AK3FactorBridgeRevPart03
import AK3FactorBridgeRevPart04
import AK3FactorBridgeRevPart05
import AK3FactorBridgeRevPart06
import AK3FactorBridgeRevPart07
import AK3FactorBridgeRevPart08
import AK3FactorBridgeRevPart09
import AK3FactorBridgeRevPart10
import AK3FactorBridgeRevPart11
import AK3FactorBridgeRevPart12
import AK3FactorBridgeRevPart13
import AK3FactorBridgeRevPart14
import AK3FactorBridgeRevPart15
import AK3FactorBridgeRevPart16
import AK3FactorBridgeRevPart17
import AK3FactorBridgeRevPart18
import AK3FactorBridgeRevPart19
import AK3FactorBridgeRevPart20
import AK3FactorBridgeRevPart21
import AK3FactorBridgeRevPart22
import AK3FactorBridgeRevPart23
import AK3FactorBridgeRevPart24
import AK3FactorBridgeRevPart25
import AK3FactorBridgeRevPart26
import AK3FactorBridgeRevPart27
import AK3FactorBridgeRevPart28
import AK3FactorBridgeRevPart29
import AK3FactorBridgeRevPart30
import AK3FactorBridgeRevPart31
import AK3FactorBridgeRevPart32
import AK3FactorBridgeRevPart33
import AK3FactorBridgeRevPart34
import AK3FactorBridgeRevPart35
import AK3FactorBridgeRevPart36
import AK3FactorBridgeRevPart37
import AK3FactorBridgeRevPart38
import AK3FactorBridgeRevPart39
import AK3FactorBridgeRevPart40
import AK3FactorBridgeRevPart41
import AK3FactorBridgeRevPart42
import AK3FactorBridgeRevPart43
import AK3FactorBridgeRevPart44
import AK3FactorBridgeRevPart45
import AK3FactorBridgeRevPart46
import AK3FactorBridgeRevPart47
import AK3FactorBridgeRevPart48
import AK3FactorBridgeRevPart49
import AK3FactorBridgeRevPart50
import AK3FactorBridgeRevPart51
import AK3FactorBridgeRevPart52
import AK3FactorBridgeRevPart53
import AK3FactorBridgeRevPart54
import AK3FactorBridgeRevPart55
import AK3FactorBridgeRevPart56
import AK3FactorBridgeRevPart57
import AK3FactorBridgeRevPart58
import AK3FactorBridgeRevPart59
import AK3FactorBridgeRevPart60
import AK3FactorBridgeRevPart61
import AK3FactorBridgeRevPart62
import AK3FactorBridgeRevPart63
import AK3FactorBridgeRevPart64
import AK3FactorBridgeRevPart65
import AK3FactorBridgeRevPart66
import AK3FactorBridgeRevPart67
import AK3FactorBridgeRevPart68
import AK3FactorBridgeRevPart69
import AK3FactorBridgeRevPart70
import AK3FactorBridgeRevPart71
import AK3FactorBridgeRevPart72

namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
theorem rev_slices (j : Nat) (hj : j < 73) : revSlice j = true := by
  interval_cases j
  · exact revPart00
  · exact revPart01
  · exact revPart02
  · exact revPart03
  · exact revPart04
  · exact revPart05
  · exact revPart06
  · exact revPart07
  · exact revPart08
  · exact revPart09
  · exact revPart10
  · exact revPart11
  · exact revPart12
  · exact revPart13
  · exact revPart14
  · exact revPart15
  · exact revPart16
  · exact revPart17
  · exact revPart18
  · exact revPart19
  · exact revPart20
  · exact revPart21
  · exact revPart22
  · exact revPart23
  · exact revPart24
  · exact revPart25
  · exact revPart26
  · exact revPart27
  · exact revPart28
  · exact revPart29
  · exact revPart30
  · exact revPart31
  · exact revPart32
  · exact revPart33
  · exact revPart34
  · exact revPart35
  · exact revPart36
  · exact revPart37
  · exact revPart38
  · exact revPart39
  · exact revPart40
  · exact revPart41
  · exact revPart42
  · exact revPart43
  · exact revPart44
  · exact revPart45
  · exact revPart46
  · exact revPart47
  · exact revPart48
  · exact revPart49
  · exact revPart50
  · exact revPart51
  · exact revPart52
  · exact revPart53
  · exact revPart54
  · exact revPart55
  · exact revPart56
  · exact revPart57
  · exact revPart58
  · exact revPart59
  · exact revPart60
  · exact revPart61
  · exact revPart62
  · exact revPart63
  · exact revPart64
  · exact revPart65
  · exact revPart66
  · exact revPart67
  · exact revPart68
  · exact revPart69
  · exact revPart70
  · exact revPart71
  · exact revPart72

theorem every_reverse (i : Nat) (h0 : 60 ≤ i) (h1 : i < nodeBound) : reverseCheck i = true := by
  have hi : i < 4031 := h1
  let j := (i-60)/55
  have hj : j < 73 := by dsimp [j]; omega
  have hm : i ∈ List.range' (60+55*j) 55 := by
    rw [List.mem_range']
    exact ⟨(i-60)%55,by omega,by dsimp [j]; omega⟩
  have h := List.all_eq_true.mp (rev_slices j hj) i hm
  simpa only [h1,ite_true] using h

#print axioms every_reverse
end AK3.FactorBridge
