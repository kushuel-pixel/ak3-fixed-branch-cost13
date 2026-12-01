import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard16
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert16_1 : checkLinkSlice cand16 linkMask16 20 20 = true := by decide +kernel
#print axioms linkCert16_1
end AK3.FactorLower.Shortlist
