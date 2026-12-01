import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard21
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert21_1 : checkLinkSlice cand21 linkMask21 20 20 = true := by decide +kernel
#print axioms linkCert21_1
end AK3.FactorLower.Shortlist
