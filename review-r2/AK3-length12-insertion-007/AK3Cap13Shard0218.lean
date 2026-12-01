import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix218 : List Int := [6,-1,-1,6,6,-1]
private def w218_0 : List Int := [1,6,1,-6,-1,-1,6,-1,-1,6,6,-1]
private theorem k218_0 : ClosedSkeleton12 w218_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_1 : List Int := [-1,6,6,1,-6,-1,6,-1,-1,6,6,-1]
private theorem k218_1 : ClosedSkeleton12 w218_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_2 : List Int := [-6,-6,-6,-6,-6,-1,6,-1,-1,6,6,-1]
private theorem k218_2 : ClosedSkeleton12 w218_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_3 : List Int := [6,1,1,1,1,1,6,-1,-1,6,6,-1]
private theorem k218_3 : ClosedSkeleton12 w218_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w218_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w218_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w218_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w218_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w218_3 28 (by decide +kernel))
private def w218_4 : List Int := [-1,-6,1,-6,1,1,6,-1,-1,6,6,-1]
private theorem k218_4 : ClosedSkeleton12 w218_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_5 : List Int := [1,-6,-6,1,-6,1,6,-1,-1,6,6,-1]
private theorem k218_5 : ClosedSkeleton12 w218_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_6 : List Int := [-1,-1,-1,6,-1,6,6,-1,-1,6,6,-1]
private theorem k218_6 : ClosedSkeleton12 w218_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_7 : List Int := [1,1,1,6,-1,6,6,-1,-1,6,6,-1]
private theorem k218_7 : ClosedSkeleton12 w218_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w218_8 : List Int := [6,-1,6,6,6,6,6,-1,-1,6,6,-1]
private theorem k218_8 : ClosedSkeleton12 w218_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket218 : List (List Int) := [w218_0,w218_1,w218_2,w218_3,w218_4,w218_5,w218_6,w218_7,w218_8]
private theorem cov218 : dfaShardWords suffix218 6 = bucket218 := by decide +kernel
theorem close218 (v : List Int) (hv : v ∈ dfaShardWords suffix218 6) : ClosedSkeleton12 v := by
  rw [cov218] at hv
  simp only [bucket218,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k218_0
  · exact hv.symm ▸ k218_1
  · exact hv.symm ▸ k218_2
  · exact hv.symm ▸ k218_3
  · exact hv.symm ▸ k218_4
  · exact hv.symm ▸ k218_5
  · exact hv.symm ▸ k218_6
  · exact hv.symm ▸ k218_7
  · exact hv.symm ▸ k218_8
#print axioms close218
end AK3.Cost13.Batch
