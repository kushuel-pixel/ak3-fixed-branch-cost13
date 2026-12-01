import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard01
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert01_1 : checkLinkSlice cand01 linkMask01 20 20 = true := by decide +kernel
#print axioms linkCert01_1
end AK3.FactorLower.Shortlist
