import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix329 : List Int := [-6,-6,-1,-1,-6,1]
private def w329_0 : List Int := [-1,6,1,-6,-1,-1,-6,-6,-1,-1,-6,1]
private theorem k329_0 : ClosedSkeleton12 w329_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_1 : List Int := [-1,6,1,6,-1,-1,-6,-6,-1,-1,-6,1]
private theorem k329_1 : ClosedSkeleton12 w329_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w329_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_1 28 (by decide +kernel))
private def w329_2 : List Int := [6,6,1,1,-6,-1,-6,-6,-1,-1,-6,1]
private theorem k329_2 : ClosedSkeleton12 w329_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_3 : List Int := [-1,-1,-1,-1,6,-1,-6,-6,-1,-1,-6,1]
private theorem k329_3 : ClosedSkeleton12 w329_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_4 : List Int := [-6,1,1,6,6,-1,-6,-6,-1,-1,-6,1]
private theorem k329_4 : ClosedSkeleton12 w329_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_5 : List Int := [-6,-1,6,6,1,1,-6,-6,-1,-1,-6,1]
private theorem k329_5 : ClosedSkeleton12 w329_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_6 : List Int := [-1,-6,-6,1,-6,1,-6,-6,-1,-1,-6,1]
private theorem k329_6 : ClosedSkeleton12 w329_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_7 : List Int := [-1,-6,-6,1,6,1,-6,-6,-1,-1,-6,1]
private theorem k329_7 : ClosedSkeleton12 w329_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_8 : List Int := [6,1,6,-1,-1,-6,-6,-6,-1,-1,-6,1]
private theorem k329_8 : ClosedSkeleton12 w329_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w329_9 : List Int := [-6,-6,1,6,1,-6,-6,-6,-1,-1,-6,1]
private theorem k329_9 : ClosedSkeleton12 w329_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w329_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w329_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w329_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_9 28 (by decide +kernel))
private def w329_10 : List Int := [-1,6,-1,-6,-6,-6,-6,-6,-1,-1,-6,1]
private theorem k329_10 : ClosedSkeleton12 w329_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w329_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w329_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w329_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w329_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w329_10 28 (by decide +kernel))
def bucket329 : List (List Int) := [w329_0,w329_1,w329_2,w329_3,w329_4,w329_5,w329_6,w329_7,w329_8,w329_9,w329_10]
private theorem cov329 : dfaShardWords suffix329 6 = bucket329 := by decide +kernel
theorem close329 (v : List Int) (hv : v ∈ dfaShardWords suffix329 6) : ClosedSkeleton12 v := by
  rw [cov329] at hv
  simp only [bucket329,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k329_0
  · exact hv.symm ▸ k329_1
  · exact hv.symm ▸ k329_2
  · exact hv.symm ▸ k329_3
  · exact hv.symm ▸ k329_4
  · exact hv.symm ▸ k329_5
  · exact hv.symm ▸ k329_6
  · exact hv.symm ▸ k329_7
  · exact hv.symm ▸ k329_8
  · exact hv.symm ▸ k329_9
  · exact hv.symm ▸ k329_10
#print axioms close329
end AK3.Cost13.Batch
