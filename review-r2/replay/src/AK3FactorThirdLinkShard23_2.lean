import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard23
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert23_2 : checkLinkSlice cand23 linkMask23 40 20 = true := by decide +kernel
#print axioms linkCert23_2
end AK3.FactorLower.Shortlist
