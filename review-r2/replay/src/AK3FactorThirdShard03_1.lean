import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard03
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert03_1 : checkSlice cand03 cutMask03 20 20 = true := by decide +kernel
#print axioms cutCert03_1
end AK3.FactorLower.Shortlist
