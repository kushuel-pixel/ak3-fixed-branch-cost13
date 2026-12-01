import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix772 : List Int := [1,6,1,-6,-1,6]
private def w772_0 : List Int := [6,-1,-1,-1,6,1,1,6,1,-6,-1,6]
private theorem k772_0 : ClosedSkeleton12 w772_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_1 : List Int := [6,1,1,1,6,1,1,6,1,-6,-1,6]
private theorem k772_1 : ClosedSkeleton12 w772_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_2 : List Int := [-6,-1,-1,6,-1,-6,1,6,1,-6,-1,6]
private theorem k772_2 : ClosedSkeleton12 w772_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_3 : List Int := [-6,-1,-1,6,1,-6,1,6,1,-6,-1,6]
private theorem k772_3 : ClosedSkeleton12 w772_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_4 : List Int := [6,1,-6,-1,-6,-6,1,6,1,-6,-1,6]
private theorem k772_4 : ClosedSkeleton12 w772_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_5 : List Int := [6,6,1,-6,-6,-6,1,6,1,-6,-1,6]
private theorem k772_5 : ClosedSkeleton12 w772_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_6 : List Int := [6,-1,-1,-6,-1,6,1,6,1,-6,-1,6]
private theorem k772_6 : ClosedSkeleton12 w772_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_7 : List Int := [-6,1,6,-1,6,6,1,6,1,-6,-1,6]
private theorem k772_7 : ClosedSkeleton12 w772_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w772_8 : List Int := [-6,1,6,1,6,6,1,6,1,-6,-1,6]
private theorem k772_8 : ClosedSkeleton12 w772_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w772_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_8 28 (by decide +kernel))
private def w772_9 : List Int := [6,6,1,6,6,6,1,6,1,-6,-1,6]
private theorem k772_9 : ClosedSkeleton12 w772_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w772_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w772_9 28 (by decide +kernel))
def bucket772 : List (List Int) := [w772_0,w772_1,w772_2,w772_3,w772_4,w772_5,w772_6,w772_7,w772_8,w772_9]
private theorem cov772 : dfaShardWords suffix772 6 = bucket772 := by decide +kernel
theorem close772 (v : List Int) (hv : v ∈ dfaShardWords suffix772 6) : ClosedSkeleton12 v := by
  rw [cov772] at hv
  simp only [bucket772,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k772_0
  · exact hv.symm ▸ k772_1
  · exact hv.symm ▸ k772_2
  · exact hv.symm ▸ k772_3
  · exact hv.symm ▸ k772_4
  · exact hv.symm ▸ k772_5
  · exact hv.symm ▸ k772_6
  · exact hv.symm ▸ k772_7
  · exact hv.symm ▸ k772_8
  · exact hv.symm ▸ k772_9
#print axioms close772
end AK3.Cost13.Batch
