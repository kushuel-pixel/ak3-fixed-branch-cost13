import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix922 : List Int := [1,-6,1,1,6,6]
private def w922_0 : List Int := [-1,-6,-6,1,1,1,1,-6,1,1,6,6]
private theorem k922_0 : ClosedSkeleton12 w922_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_1 : List Int := [1,6,1,1,-6,1,1,-6,1,1,6,6]
private theorem k922_1 : ClosedSkeleton12 w922_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_2 : List Int := [6,1,6,1,-6,1,1,-6,1,1,6,6]
private theorem k922_2 : ClosedSkeleton12 w922_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_3 : List Int := [-6,1,-6,-1,6,1,1,-6,1,1,6,6]
private theorem k922_3 : ClosedSkeleton12 w922_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w922_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w922_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_3 28 (by decide +kernel))
private def w922_4 : List Int := [6,1,-6,1,6,1,1,-6,1,1,6,6]
private theorem k922_4 : ClosedSkeleton12 w922_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_5 : List Int := [-6,-1,-1,-1,-1,-6,1,-6,1,1,6,6]
private theorem k922_5 : ClosedSkeleton12 w922_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_6 : List Int := [-1,-1,-1,-1,-6,-6,1,-6,1,1,6,6]
private theorem k922_6 : ClosedSkeleton12 w922_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_7 : List Int := [-1,-6,1,6,-1,6,1,-6,1,1,6,6]
private theorem k922_7 : ClosedSkeleton12 w922_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_8 : List Int := [-6,-6,-6,1,1,6,1,-6,1,1,6,6]
private theorem k922_8 : ClosedSkeleton12 w922_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w922_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 28 (by decide +kernel))
private def w922_9 : List Int := [6,6,6,1,1,6,1,-6,1,1,6,6]
private theorem k922_9 : ClosedSkeleton12 w922_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_10 : List Int := [1,-6,-1,6,1,6,1,-6,1,1,6,6]
private theorem k922_10 : ClosedSkeleton12 w922_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w922_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 28 (by decide +kernel))
private def w922_11 : List Int := [1,-6,1,6,1,6,1,-6,1,1,6,6]
private theorem k922_11 : ClosedSkeleton12 w922_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_12 : List Int := [6,6,1,1,6,6,1,-6,1,1,6,6]
private theorem k922_12 : ClosedSkeleton12 w922_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_13 : List Int := [1,1,6,6,6,6,1,-6,1,1,6,6]
private theorem k922_13 : ClosedSkeleton12 w922_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket922 : List (List Int) := [w922_0,w922_1,w922_2,w922_3,w922_4,w922_5,w922_6,w922_7,w922_8,w922_9,w922_10,w922_11,w922_12,w922_13]
private theorem cov922 : dfaShardWords suffix922 6 = bucket922 := by decide +kernel
theorem close922 (v : List Int) (hv : v ∈ dfaShardWords suffix922 6) : ClosedSkeleton12 v := by
  rw [cov922] at hv
  simp only [bucket922,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k922_0
  · exact hv.symm ▸ k922_1
  · exact hv.symm ▸ k922_2
  · exact hv.symm ▸ k922_3
  · exact hv.symm ▸ k922_4
  · exact hv.symm ▸ k922_5
  · exact hv.symm ▸ k922_6
  · exact hv.symm ▸ k922_7
  · exact hv.symm ▸ k922_8
  · exact hv.symm ▸ k922_9
  · exact hv.symm ▸ k922_10
  · exact hv.symm ▸ k922_11
  · exact hv.symm ▸ k922_12
  · exact hv.symm ▸ k922_13
#print axioms close922
end AK3.Cost13.Batch
