import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix898 : List Int := [1,6,-1,-1,6,6]
private def w898_0 : List Int := [-1,-6,1,1,-6,1,1,6,-1,-1,6,6]
private theorem k898_0 : ClosedSkeleton12 w898_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_1 : List Int := [-6,1,6,-1,6,1,1,6,-1,-1,6,6]
private theorem k898_1 : ClosedSkeleton12 w898_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_2 : List Int := [-6,1,6,1,6,1,1,6,-1,-1,6,6]
private theorem k898_2 : ClosedSkeleton12 w898_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 28 (by decide +kernel))
private def w898_3 : List Int := [6,6,1,6,6,1,1,6,-1,-1,6,6]
private theorem k898_3 : ClosedSkeleton12 w898_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_4 : List Int := [6,-1,-6,-6,-1,-6,1,6,-1,-1,6,6]
private theorem k898_4 : ClosedSkeleton12 w898_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_5 : List Int := [6,-1,6,6,-1,-6,1,6,-1,-1,6,6]
private theorem k898_5 : ClosedSkeleton12 w898_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_6 : List Int := [6,1,1,1,1,-6,1,6,-1,-1,6,6]
private theorem k898_6 : ClosedSkeleton12 w898_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w898_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_6 28 (by decide +kernel))
private def w898_7 : List Int := [-1,-6,1,-6,1,-6,1,6,-1,-1,6,6]
private theorem k898_7 : ClosedSkeleton12 w898_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_8 : List Int := [1,-6,-6,1,-6,-6,1,6,-1,-1,6,6]
private theorem k898_8 : ClosedSkeleton12 w898_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_9 : List Int := [-1,-1,6,-1,-1,6,1,6,-1,-1,6,6]
private theorem k898_9 : ClosedSkeleton12 w898_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 28 (by decide +kernel))
private def w898_10 : List Int := [-1,6,-1,6,-1,6,1,6,-1,-1,6,6]
private theorem k898_10 : ClosedSkeleton12 w898_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w898_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_10 28 (by decide +kernel))
private def w898_11 : List Int := [1,-6,-1,-6,1,6,1,6,-1,-1,6,6]
private theorem k898_11 : ClosedSkeleton12 w898_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_12 : List Int := [1,-6,1,-6,1,6,1,6,-1,-1,6,6]
private theorem k898_12 : ClosedSkeleton12 w898_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 28 (by decide +kernel))
private def w898_13 : List Int := [-6,-6,-1,-1,6,6,1,6,-1,-1,6,6]
private theorem k898_13 : ClosedSkeleton12 w898_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket898 : List (List Int) := [w898_0,w898_1,w898_2,w898_3,w898_4,w898_5,w898_6,w898_7,w898_8,w898_9,w898_10,w898_11,w898_12,w898_13]
private theorem cov898 : dfaShardWords suffix898 6 = bucket898 := by decide +kernel
theorem close898 (v : List Int) (hv : v ∈ dfaShardWords suffix898 6) : ClosedSkeleton12 v := by
  rw [cov898] at hv
  simp only [bucket898,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k898_0
  · exact hv.symm ▸ k898_1
  · exact hv.symm ▸ k898_2
  · exact hv.symm ▸ k898_3
  · exact hv.symm ▸ k898_4
  · exact hv.symm ▸ k898_5
  · exact hv.symm ▸ k898_6
  · exact hv.symm ▸ k898_7
  · exact hv.symm ▸ k898_8
  · exact hv.symm ▸ k898_9
  · exact hv.symm ▸ k898_10
  · exact hv.symm ▸ k898_11
  · exact hv.symm ▸ k898_12
  · exact hv.symm ▸ k898_13
#print axioms close898
end AK3.Cost13.Batch
