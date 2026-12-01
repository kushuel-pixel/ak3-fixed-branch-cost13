import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard23
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert23_2 : checkSlice cand23 cutMask23 40 20 = true := by decide +kernel
#print axioms cutCert23_2
end AK3.FactorLower.Shortlist
