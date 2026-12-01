import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix583 : List Int := [1,-6,-6,1,1,-6]
private def w583_0 : List Int := [-1,-6,-6,1,1,1,1,-6,-6,1,1,-6]
private theorem k583_0 : ClosedSkeleton12 w583_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_1 : List Int := [1,6,1,1,-6,1,1,-6,-6,1,1,-6]
private theorem k583_1 : ClosedSkeleton12 w583_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w583_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 28 (by decide +kernel))
private def w583_2 : List Int := [6,1,6,1,-6,1,1,-6,-6,1,1,-6]
private theorem k583_2 : ClosedSkeleton12 w583_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_3 : List Int := [-6,1,-6,-1,6,1,1,-6,-6,1,1,-6]
private theorem k583_3 : ClosedSkeleton12 w583_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_4 : List Int := [6,1,-6,1,6,1,1,-6,-6,1,1,-6]
private theorem k583_4 : ClosedSkeleton12 w583_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_5 : List Int := [-6,-1,-1,-1,-1,-6,1,-6,-6,1,1,-6]
private theorem k583_5 : ClosedSkeleton12 w583_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 28 (by decide +kernel))
private def w583_6 : List Int := [-1,-1,-1,-1,-6,-6,1,-6,-6,1,1,-6]
private theorem k583_6 : ClosedSkeleton12 w583_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_7 : List Int := [-1,-6,1,6,-1,6,1,-6,-6,1,1,-6]
private theorem k583_7 : ClosedSkeleton12 w583_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w583_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_7 28 (by decide +kernel))
private def w583_8 : List Int := [-6,-6,-6,1,1,6,1,-6,-6,1,1,-6]
private theorem k583_8 : ClosedSkeleton12 w583_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w583_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_8 28 (by decide +kernel))
private def w583_9 : List Int := [6,6,6,1,1,6,1,-6,-6,1,1,-6]
private theorem k583_9 : ClosedSkeleton12 w583_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_10 : List Int := [1,-6,-1,6,1,6,1,-6,-6,1,1,-6]
private theorem k583_10 : ClosedSkeleton12 w583_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_11 : List Int := [1,-6,1,6,1,6,1,-6,-6,1,1,-6]
private theorem k583_11 : ClosedSkeleton12 w583_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_12 : List Int := [6,6,1,1,6,6,1,-6,-6,1,1,-6]
private theorem k583_12 : ClosedSkeleton12 w583_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_13 : List Int := [1,1,6,6,6,6,1,-6,-6,1,1,-6]
private theorem k583_13 : ClosedSkeleton12 w583_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket583 : List (List Int) := [w583_0,w583_1,w583_2,w583_3,w583_4,w583_5,w583_6,w583_7,w583_8,w583_9,w583_10,w583_11,w583_12,w583_13]
private theorem cov583 : dfaShardWords suffix583 6 = bucket583 := by decide +kernel
theorem close583 (v : List Int) (hv : v ∈ dfaShardWords suffix583 6) : ClosedSkeleton12 v := by
  rw [cov583] at hv
  simp only [bucket583,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k583_0
  · exact hv.symm ▸ k583_1
  · exact hv.symm ▸ k583_2
  · exact hv.symm ▸ k583_3
  · exact hv.symm ▸ k583_4
  · exact hv.symm ▸ k583_5
  · exact hv.symm ▸ k583_6
  · exact hv.symm ▸ k583_7
  · exact hv.symm ▸ k583_8
  · exact hv.symm ▸ k583_9
  · exact hv.symm ▸ k583_10
  · exact hv.symm ▸ k583_11
  · exact hv.symm ▸ k583_12
  · exact hv.symm ▸ k583_13
#print axioms close583
end AK3.Cost13.Batch
