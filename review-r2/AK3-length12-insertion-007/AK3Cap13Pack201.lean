import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix808 : List Int := [1,6,6,6,-1,6]
private def w808_0 : List Int := [-6,1,1,1,1,1,1,6,6,6,-1,6]
private theorem k808_0 : ClosedSkeleton12 w808_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_1 : List Int := [1,1,-6,1,1,1,1,6,6,6,-1,6]
private theorem k808_1 : ClosedSkeleton12 w808_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_1 28 (by decide +kernel))
private def w808_2 : List Int := [1,-6,-6,-6,1,-6,1,6,6,6,-1,6]
private theorem k808_2 : ClosedSkeleton12 w808_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_3 : List Int := [1,6,6,6,1,-6,1,6,6,6,-1,6]
private theorem k808_3 : ClosedSkeleton12 w808_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w808_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w808_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w808_3 28 (by decide +kernel))
private def w808_4 : List Int := [-1,6,-1,-1,-1,6,1,6,6,6,-1,6]
private theorem k808_4 : ClosedSkeleton12 w808_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_5 : List Int := [-1,6,1,1,1,6,1,6,6,6,-1,6]
private theorem k808_5 : ClosedSkeleton12 w808_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_6 : List Int := [-6,-6,-6,-1,6,6,1,6,6,6,-1,6]
private theorem k808_6 : ClosedSkeleton12 w808_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w808_7 : List Int := [6,6,6,-1,6,6,1,6,6,6,-1,6]
private theorem k808_7 : ClosedSkeleton12 w808_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket808 : List (List Int) := [w808_0,w808_1,w808_2,w808_3,w808_4,w808_5,w808_6,w808_7]
private theorem cov808 : dfaShardWords suffix808 6 = bucket808 := by decide +kernel
theorem close808 (v : List Int) (hv : v ∈ dfaShardWords suffix808 6) : ClosedSkeleton12 v := by
  rw [cov808] at hv
  simp only [bucket808,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k808_0
  · exact hv.symm ▸ k808_1
  · exact hv.symm ▸ k808_2
  · exact hv.symm ▸ k808_3
  · exact hv.symm ▸ k808_4
  · exact hv.symm ▸ k808_5
  · exact hv.symm ▸ k808_6
  · exact hv.symm ▸ k808_7
#print axioms close808
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix809 : List Int := [6,6,6,6,-1,6]
private def w809_0 : List Int := [6,1,1,-6,-1,-1,6,6,6,6,-1,6]
private theorem k809_0 : ClosedSkeleton12 w809_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_1 : List Int := [6,1,1,6,-1,-1,6,6,6,6,-1,6]
private theorem k809_1 : ClosedSkeleton12 w809_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_1 28 (by decide +kernel))
private def w809_2 : List Int := [1,6,-1,-1,-6,-1,6,6,6,6,-1,6]
private theorem k809_2 : ClosedSkeleton12 w809_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_2 28 (by decide +kernel))
private def w809_3 : List Int := [-6,1,-6,1,6,-1,6,6,6,6,-1,6]
private theorem k809_3 : ClosedSkeleton12 w809_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_4 : List Int := [-6,-6,-1,-6,-6,1,6,6,6,6,-1,6]
private theorem k809_4 : ClosedSkeleton12 w809_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_5 : List Int := [-6,-6,-1,6,6,1,6,6,6,6,-1,6]
private theorem k809_5 : ClosedSkeleton12 w809_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_6 : List Int := [1,-6,-1,6,-1,6,6,6,6,6,-1,6]
private theorem k809_6 : ClosedSkeleton12 w809_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_6 28 (by decide +kernel))
private def w809_7 : List Int := [1,-6,1,6,-1,6,6,6,6,6,-1,6]
private theorem k809_7 : ClosedSkeleton12 w809_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w809_8 : List Int := [-6,-1,-6,-6,1,6,6,6,6,6,-1,6]
private theorem k809_8 : ClosedSkeleton12 w809_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_8 28 (by decide +kernel))
private def w809_9 : List Int := [-1,6,6,1,6,6,6,6,6,6,-1,6]
private theorem k809_9 : ClosedSkeleton12 w809_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w809_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w809_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w809_9 28 (by decide +kernel))
def bucket809 : List (List Int) := [w809_0,w809_1,w809_2,w809_3,w809_4,w809_5,w809_6,w809_7,w809_8,w809_9]
private theorem cov809 : dfaShardWords suffix809 6 = bucket809 := by decide +kernel
theorem close809 (v : List Int) (hv : v ∈ dfaShardWords suffix809 6) : ClosedSkeleton12 v := by
  rw [cov809] at hv
  simp only [bucket809,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k809_0
  · exact hv.symm ▸ k809_1
  · exact hv.symm ▸ k809_2
  · exact hv.symm ▸ k809_3
  · exact hv.symm ▸ k809_4
  · exact hv.symm ▸ k809_5
  · exact hv.symm ▸ k809_6
  · exact hv.symm ▸ k809_7
  · exact hv.symm ▸ k809_8
  · exact hv.symm ▸ k809_9
#print axioms close809
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix810 : List Int := [1,1,1,1,1,6]
private def w810_0 : List Int := [-1,-6,-6,-6,-6,1,1,1,1,1,1,6]
private theorem k810_0 : ClosedSkeleton12 w810_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_1 : List Int := [1,-6,-1,6,-1,-6,1,1,1,1,1,6]
private theorem k810_1 : ClosedSkeleton12 w810_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_2 : List Int := [1,-6,1,6,-1,-6,1,1,1,1,1,6]
private theorem k810_2 : ClosedSkeleton12 w810_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_3 : List Int := [-6,-1,-6,-6,1,-6,1,1,1,1,1,6]
private theorem k810_3 : ClosedSkeleton12 w810_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_4 : List Int := [1,6,1,-6,-1,6,1,1,1,1,1,6]
private theorem k810_4 : ClosedSkeleton12 w810_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_5 : List Int := [6,-1,-6,-6,1,6,1,1,1,1,1,6]
private theorem k810_5 : ClosedSkeleton12 w810_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w810_6 : List Int := [6,-1,6,6,1,6,1,1,1,1,1,6]
private theorem k810_6 : ClosedSkeleton12 w810_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w810_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w810_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w810_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w810_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w810_6 28 (by decide +kernel))
def bucket810 : List (List Int) := [w810_0,w810_1,w810_2,w810_3,w810_4,w810_5,w810_6]
private theorem cov810 : dfaShardWords suffix810 6 = bucket810 := by decide +kernel
theorem close810 (v : List Int) (hv : v ∈ dfaShardWords suffix810 6) : ClosedSkeleton12 v := by
  rw [cov810] at hv
  simp only [bucket810,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k810_0
  · exact hv.symm ▸ k810_1
  · exact hv.symm ▸ k810_2
  · exact hv.symm ▸ k810_3
  · exact hv.symm ▸ k810_4
  · exact hv.symm ▸ k810_5
  · exact hv.symm ▸ k810_6
#print axioms close810
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix811 : List Int := [-6,1,1,1,1,6]
private def w811_0 : List Int := [-6,1,6,-1,-1,-1,-6,1,1,1,1,6]
private theorem k811_0 : ClosedSkeleton12 w811_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_1 : List Int := [6,6,1,6,-1,-1,-6,1,1,1,1,6]
private theorem k811_1 : ClosedSkeleton12 w811_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_2 : List Int := [-1,-6,-1,-6,-6,-1,-6,1,1,1,1,6]
private theorem k811_2 : ClosedSkeleton12 w811_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w811_2 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_2 28 (by decide +kernel))
private def w811_3 : List Int := [1,1,-6,-1,6,-1,-6,1,1,1,1,6]
private theorem k811_3 : ClosedSkeleton12 w811_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_4 : List Int := [-6,1,6,1,1,1,-6,1,1,1,1,6]
private theorem k811_4 : ClosedSkeleton12 w811_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_5 : List Int := [6,6,1,6,1,1,-6,1,1,1,1,6]
private theorem k811_5 : ClosedSkeleton12 w811_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_6 : List Int := [-1,-6,-1,-6,-6,1,-6,1,1,1,1,6]
private theorem k811_6 : ClosedSkeleton12 w811_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w811_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w811_6 28 (by decide +kernel))
private def w811_7 : List Int := [1,1,-6,-1,6,1,-6,1,1,1,1,6]
private theorem k811_7 : ClosedSkeleton12 w811_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_8 : List Int := [6,-1,-1,-6,-1,-6,-6,1,1,1,1,6]
private theorem k811_8 : ClosedSkeleton12 w811_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w811_9 : List Int := [-1,-6,1,1,-6,-6,-6,1,1,1,1,6]
private theorem k811_9 : ClosedSkeleton12 w811_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket811 : List (List Int) := [w811_0,w811_1,w811_2,w811_3,w811_4,w811_5,w811_6,w811_7,w811_8,w811_9]
private theorem cov811 : dfaShardWords suffix811 6 = bucket811 := by decide +kernel
theorem close811 (v : List Int) (hv : v ∈ dfaShardWords suffix811 6) : ClosedSkeleton12 v := by
  rw [cov811] at hv
  simp only [bucket811,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k811_0
  · exact hv.symm ▸ k811_1
  · exact hv.symm ▸ k811_2
  · exact hv.symm ▸ k811_3
  · exact hv.symm ▸ k811_4
  · exact hv.symm ▸ k811_5
  · exact hv.symm ▸ k811_6
  · exact hv.symm ▸ k811_7
  · exact hv.symm ▸ k811_8
  · exact hv.symm ▸ k811_9
#print axioms close811
end AK3.Cost13.Batch
