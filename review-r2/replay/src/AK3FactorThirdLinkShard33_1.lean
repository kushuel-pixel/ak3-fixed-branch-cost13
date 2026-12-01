import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard33
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert33_1 : checkLinkSlice cand33 linkMask33 20 20 = true := by decide +kernel
#print axioms linkCert33_1
end AK3.FactorLower.Shortlist
