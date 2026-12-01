import AK3FactorDfaSecondShard00
import AK3FactorDfaSecondShard01
import AK3FactorDfaSecondShard02
import AK3FactorDfaSecondShard03
import AK3FactorDfaSecondShard04
import AK3FactorDfaSecondShard05
import AK3FactorDfaSecondShard06
import AK3FactorDfaSecondShard07
import AK3FactorDfaSecondShard08
import AK3FactorDfaSecondShard09
import AK3FactorDfaSecondShard10
import AK3FactorDfaSecondShard11
import AK3FactorDfaSecondShard12
import AK3FactorDfaSecondShard13
import AK3FactorDfaSecondShard14
import AK3FactorDfaSecondShard15
import AK3FactorDfaSecondShard16
import AK3FactorDfaSecondShard17
import AK3FactorDfaSecondShard18
import AK3FactorDfaSecondShard19
import AK3FactorDfaSecondShard20
import AK3FactorDfaSecondShard21
import AK3FactorDfaSecondShard22
import AK3FactorDfaSecondShard23
import AK3FactorDfaSecondShard24
import AK3FactorDfaSecondShard25
import AK3FactorDfaSecondShard26
import AK3FactorDfaSecondShard27
import AK3FactorDfaSecondShard28
import AK3FactorDfaSecondShard29
import AK3FactorDfaSecondShard30
import AK3FactorDfaSecondShard31
import AK3FactorDfaSecondShard32
import AK3FactorDfaSecondShard33
import AK3FactorDfaSecondShard34
import AK3FactorDfaSecondShard35
import AK3FactorDfaSecondShard36
import AK3FactorDfaSecondShard37
import AK3FactorDfaSecondShard38
import AK3FactorDfaSecondShard39
import AK3FactorDfaSecondShard40
import AK3FactorDfaSecondShard41
import AK3FactorDfaSecondShard42
import AK3FactorDfaSecondShard43
import AK3FactorDfaSecondShard44
import AK3FactorDfaSecondShard45
import AK3FactorDfaSecondShard46
import AK3FactorDfaSecondShard47
import AK3FactorDfaSecondShard48
import AK3FactorDfaSecondShard49
import AK3FactorDfaSecondShard50
import AK3FactorDfaSecondShard51
import AK3FactorDfaSecondShard52
import AK3FactorDfaSecondShard53
import AK3FactorDfaSecondShard54
import AK3FactorDfaSecondShard55
import AK3FactorDfaSecondShard56
import AK3FactorDfaSecondShard57
import AK3FactorDfaSecondShard58
import AK3FactorDfaSecondShard59
import AK3FactorDfaSecondShard60
import AK3FactorDfaSecondShard61
import AK3FactorDfaSecondShard62
import AK3FactorDfaSecondShard63
import AK3FactorDfaSecondShard64
import AK3FactorDfaSecondShard65
import AK3FactorDfaSecondShard66
import AK3FactorDfaSecondShard67
import AK3FactorDfaSecondShard68
import AK3FactorDfaSecondShard69
import AK3FactorDfaSecondShard70
import AK3FactorDfaSecondShard71

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 28000
set_option maxHeartbeats 20000000

theorem all_slices1 (j : Nat) (h : j < 72) : slice1 j = true := by
  interval_cases j

  · exact secondShard00
  · exact secondShard01
  · exact secondShard02
  · exact secondShard03
  · exact secondShard04
  · exact secondShard05
  · exact secondShard06
  · exact secondShard07
  · exact secondShard08
  · exact secondShard09
  · exact secondShard10
  · exact secondShard11
  · exact secondShard12
  · exact secondShard13
  · exact secondShard14
  · exact secondShard15
  · exact secondShard16
  · exact secondShard17
  · exact secondShard18
  · exact secondShard19
  · exact secondShard20
  · exact secondShard21
  · exact secondShard22
  · exact secondShard23
  · exact secondShard24
  · exact secondShard25
  · exact secondShard26
  · exact secondShard27
  · exact secondShard28
  · exact secondShard29
  · exact secondShard30
  · exact secondShard31
  · exact secondShard32
  · exact secondShard33
  · exact secondShard34
  · exact secondShard35
  · exact secondShard36
  · exact secondShard37
  · exact secondShard38
  · exact secondShard39
  · exact secondShard40
  · exact secondShard41
  · exact secondShard42
  · exact secondShard43
  · exact secondShard44
  · exact secondShard45
  · exact secondShard46
  · exact secondShard47
  · exact secondShard48
  · exact secondShard49
  · exact secondShard50
  · exact secondShard51
  · exact secondShard52
  · exact secondShard53
  · exact secondShard54
  · exact secondShard55
  · exact secondShard56
  · exact secondShard57
  · exact secondShard58
  · exact secondShard59
  · exact secondShard60
  · exact secondShard61
  · exact secondShard62
  · exact secondShard63
  · exact secondShard64
  · exact secondShard65
  · exact secondShard66
  · exact secondShard67
  · exact secondShard68
  · exact secondShard69
  · exact secondShard70
  · exact secondShard71

theorem second_dfa_exact (w : List Int) (hw : inAlphabet w) (r : Nat) :
    second w r = output M1 (runMachine M1 w) (r%6) :=
  second_from_dfa all_slices1 w hw r

#print axioms second_dfa_exact
end AK3.FactorLower.Shortlist

