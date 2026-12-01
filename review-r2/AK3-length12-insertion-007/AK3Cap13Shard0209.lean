import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix209 : List Int := [6,-1,6,1,6,-1]
private def w209_0 : List Int := [6,6,-1,-6,-1,-1,6,-1,6,1,6,-1]
private theorem k209_0 : ClosedSkeleton12 w209_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_1 : List Int := [-1,-1,6,-1,-6,-1,6,-1,6,1,6,-1]
private theorem k209_1 : ClosedSkeleton12 w209_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_2 : List Int := [1,6,-1,6,6,-1,6,-1,6,1,6,-1]
private theorem k209_2 : ClosedSkeleton12 w209_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_3 : List Int := [-1,6,1,1,1,1,6,-1,6,1,6,-1]
private theorem k209_3 : ClosedSkeleton12 w209_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w209_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_3 28 (by decide +kernel))
private def w209_4 : List Int := [-6,-6,-6,-1,6,1,6,-1,6,1,6,-1]
private theorem k209_4 : ClosedSkeleton12 w209_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_4 28 (by decide +kernel))
private def w209_5 : List Int := [6,6,6,-1,6,1,6,-1,6,1,6,-1]
private theorem k209_5 : ClosedSkeleton12 w209_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_6 : List Int := [-1,-6,-6,-1,-1,6,6,-1,6,1,6,-1]
private theorem k209_6 : ClosedSkeleton12 w209_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w209_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_6 28 (by decide +kernel))
private def w209_7 : List Int := [-6,1,1,-6,1,6,6,-1,6,1,6,-1]
private theorem k209_7 : ClosedSkeleton12 w209_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_8 : List Int := [1,1,-6,-6,1,6,6,-1,6,1,6,-1]
private theorem k209_8 : ClosedSkeleton12 w209_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_9 : List Int := [-1,6,-1,-1,6,6,6,-1,6,1,6,-1]
private theorem k209_9 : ClosedSkeleton12 w209_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_10 : List Int := [-6,-1,-6,1,6,6,6,-1,6,1,6,-1]
private theorem k209_10 : ClosedSkeleton12 w209_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w209_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_10 28 (by decide +kernel))
def bucket209 : List (List Int) := [w209_0,w209_1,w209_2,w209_3,w209_4,w209_5,w209_6,w209_7,w209_8,w209_9,w209_10]
private theorem cov209 : dfaShardWords suffix209 6 = bucket209 := by decide +kernel
theorem close209 (v : List Int) (hv : v ∈ dfaShardWords suffix209 6) : ClosedSkeleton12 v := by
  rw [cov209] at hv
  simp only [bucket209,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k209_0
  · exact hv.symm ▸ k209_1
  · exact hv.symm ▸ k209_2
  · exact hv.symm ▸ k209_3
  · exact hv.symm ▸ k209_4
  · exact hv.symm ▸ k209_5
  · exact hv.symm ▸ k209_6
  · exact hv.symm ▸ k209_7
  · exact hv.symm ▸ k209_8
  · exact hv.symm ▸ k209_9
  · exact hv.symm ▸ k209_10
#print axioms close209
end AK3.Cost13.Batch
