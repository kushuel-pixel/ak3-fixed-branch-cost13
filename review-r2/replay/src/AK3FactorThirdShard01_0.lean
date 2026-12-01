import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard01
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert01_0 : checkSlice cand01 cutMask01 0 20 = true := by decide +kernel
#print axioms cutCert01_0
end AK3.FactorLower.Shortlist
