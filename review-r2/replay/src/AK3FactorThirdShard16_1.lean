import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard16
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert16_1 : checkSlice cand16 cutMask16 20 20 = true := by decide +kernel
#print axioms cutCert16_1
end AK3.FactorLower.Shortlist
