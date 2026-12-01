import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard03
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert03_2 : checkSlice cand03 cutMask03 40 20 = true := by decide +kernel
#print axioms cutCert03_2
end AK3.FactorLower.Shortlist
