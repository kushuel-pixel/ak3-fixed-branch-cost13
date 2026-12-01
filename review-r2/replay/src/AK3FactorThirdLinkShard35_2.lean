import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard35
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert35_2 : checkLinkSlice cand35 linkMask35 40 20 = true := by decide +kernel
#print axioms linkCert35_2
end AK3.FactorLower.Shortlist
