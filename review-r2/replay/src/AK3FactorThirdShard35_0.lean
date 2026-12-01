import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard35
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert35_0 : checkSlice cand35 cutMask35 0 20 = true := by decide +kernel
#print axioms cutCert35_0
end AK3.FactorLower.Shortlist
