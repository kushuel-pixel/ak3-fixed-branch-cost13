import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard01
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert01_2 : checkSlice cand01 cutMask01 40 20 = true := by decide +kernel
#print axioms cutCert01_2
end AK3.FactorLower.Shortlist
