import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix299 : List Int := [6,-1,-1,6,1,1]
private def w299_0 : List Int := [-6,-1,-6,-1,-1,-1,6,-1,-1,6,1,1]
private theorem k299_0 : ClosedSkeleton12 w299_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_1 : List Int := [1,1,6,1,-6,-1,6,-1,-1,6,1,1]
private theorem k299_1 : ClosedSkeleton12 w299_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_2 : List Int := [-1,6,1,-6,-6,-1,6,-1,-1,6,1,1]
private theorem k299_2 : ClosedSkeleton12 w299_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_3 : List Int := [1,1,6,1,6,-1,6,-1,-1,6,1,1]
private theorem k299_3 : ClosedSkeleton12 w299_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_4 : List Int := [-1,6,1,6,6,-1,6,-1,-1,6,1,1]
private theorem k299_4 : ClosedSkeleton12 w299_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_5 : List Int := [-6,-1,-6,1,1,1,6,-1,-1,6,1,1]
private theorem k299_5 : ClosedSkeleton12 w299_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w299_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w299_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w299_5 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w299_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w299_5 28 (by decide +kernel))
private def w299_6 : List Int := [-1,-1,6,-1,-6,1,6,-1,-1,6,1,1]
private theorem k299_6 : ClosedSkeleton12 w299_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_7 : List Int := [1,6,-1,6,6,1,6,-1,-1,6,1,1]
private theorem k299_7 : ClosedSkeleton12 w299_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w299_8 : List Int := [1,1,1,1,1,6,6,-1,-1,6,1,1]
private theorem k299_8 : ClosedSkeleton12 w299_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket299 : List (List Int) := [w299_0,w299_1,w299_2,w299_3,w299_4,w299_5,w299_6,w299_7,w299_8]
private theorem cov299 : dfaShardWords suffix299 6 = bucket299 := by decide +kernel
theorem close299 (v : List Int) (hv : v ∈ dfaShardWords suffix299 6) : ClosedSkeleton12 v := by
  rw [cov299] at hv
  simp only [bucket299,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k299_0
  · exact hv.symm ▸ k299_1
  · exact hv.symm ▸ k299_2
  · exact hv.symm ▸ k299_3
  · exact hv.symm ▸ k299_4
  · exact hv.symm ▸ k299_5
  · exact hv.symm ▸ k299_6
  · exact hv.symm ▸ k299_7
  · exact hv.symm ▸ k299_8
#print axioms close299
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix300 : List Int := [-1,-6,-1,6,1,1]
private def w300_0 : List Int := [-6,1,-6,-6,-1,-1,-1,-6,-1,6,1,1]
private theorem k300_0 : ClosedSkeleton12 w300_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w300_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w300_0 28 (by decide +kernel))
private def w300_1 : List Int := [-1,-6,-1,6,-1,-1,-1,-6,-1,6,1,1]
private theorem k300_1 : ClosedSkeleton12 w300_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,-6,-1,6,1,1]
private theorem k300_2 : ClosedSkeleton12 w300_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_3 : List Int := [6,6,-1,-1,6,-1,-1,-6,-1,6,1,1]
private theorem k300_3 : ClosedSkeleton12 w300_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_4 : List Int := [-1,6,6,-1,6,-1,-1,-6,-1,6,1,1]
private theorem k300_4 : ClosedSkeleton12 w300_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_5 : List Int := [-6,-6,1,-6,-1,-6,-1,-6,-1,6,1,1]
private theorem k300_5 : ClosedSkeleton12 w300_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_6 : List Int := [6,1,-6,1,1,-6,-1,-6,-1,6,1,1]
private theorem k300_6 : ClosedSkeleton12 w300_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w300_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 28 (by decide +kernel))
private def w300_7 : List Int := [1,1,-6,-1,-6,-6,-1,-6,-1,6,1,1]
private theorem k300_7 : ClosedSkeleton12 w300_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w300_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w300_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_7 28 (by decide +kernel))
private def w300_8 : List Int := [-1,-1,-1,-6,1,6,-1,-6,-1,6,1,1]
private theorem k300_8 : ClosedSkeleton12 w300_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_9 : List Int := [1,1,1,-6,1,6,-1,-6,-1,6,1,1]
private theorem k300_9 : ClosedSkeleton12 w300_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_10 : List Int := [-6,1,6,6,6,6,-1,-6,-1,6,1,1]
private theorem k300_10 : ClosedSkeleton12 w300_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket300 : List (List Int) := [w300_0,w300_1,w300_2,w300_3,w300_4,w300_5,w300_6,w300_7,w300_8,w300_9,w300_10]
private theorem cov300 : dfaShardWords suffix300 6 = bucket300 := by decide +kernel
theorem close300 (v : List Int) (hv : v ∈ dfaShardWords suffix300 6) : ClosedSkeleton12 v := by
  rw [cov300] at hv
  simp only [bucket300,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k300_0
  · exact hv.symm ▸ k300_1
  · exact hv.symm ▸ k300_2
  · exact hv.symm ▸ k300_3
  · exact hv.symm ▸ k300_4
  · exact hv.symm ▸ k300_5
  · exact hv.symm ▸ k300_6
  · exact hv.symm ▸ k300_7
  · exact hv.symm ▸ k300_8
  · exact hv.symm ▸ k300_9
  · exact hv.symm ▸ k300_10
#print axioms close300
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix301 : List Int := [1,-6,-1,6,1,1]
private def w301_0 : List Int := [-6,1,-6,-6,1,1,1,-6,-1,6,1,1]
private theorem k301_0 : ClosedSkeleton12 w301_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_1 : List Int := [-1,-6,-1,6,1,1,1,-6,-1,6,1,1]
private theorem k301_1 : ClosedSkeleton12 w301_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w301_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_1 28 (by decide +kernel))
private def w301_2 : List Int := [-6,-1,-1,-6,-6,1,1,-6,-1,6,1,1]
private theorem k301_2 : ClosedSkeleton12 w301_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_3 : List Int := [6,6,-1,-1,6,1,1,-6,-1,6,1,1]
private theorem k301_3 : ClosedSkeleton12 w301_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_3 28 (by decide +kernel))
private def w301_4 : List Int := [-1,6,6,-1,6,1,1,-6,-1,6,1,1]
private theorem k301_4 : ClosedSkeleton12 w301_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_5 : List Int := [-6,-6,1,-6,-1,-6,1,-6,-1,6,1,1]
private theorem k301_5 : ClosedSkeleton12 w301_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_6 : List Int := [6,1,-6,1,1,-6,1,-6,-1,6,1,1]
private theorem k301_6 : ClosedSkeleton12 w301_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_6 28 (by decide +kernel))
private def w301_7 : List Int := [1,1,-6,-1,-6,-6,1,-6,-1,6,1,1]
private theorem k301_7 : ClosedSkeleton12 w301_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_8 : List Int := [-1,-1,-1,-6,1,6,1,-6,-1,6,1,1]
private theorem k301_8 : ClosedSkeleton12 w301_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_9 : List Int := [1,1,1,-6,1,6,1,-6,-1,6,1,1]
private theorem k301_9 : ClosedSkeleton12 w301_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w301_10 : List Int := [-6,1,6,6,6,6,1,-6,-1,6,1,1]
private theorem k301_10 : ClosedSkeleton12 w301_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w301_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w301_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w301_10 28 (by decide +kernel))
def bucket301 : List (List Int) := [w301_0,w301_1,w301_2,w301_3,w301_4,w301_5,w301_6,w301_7,w301_8,w301_9,w301_10]
private theorem cov301 : dfaShardWords suffix301 6 = bucket301 := by decide +kernel
theorem close301 (v : List Int) (hv : v ∈ dfaShardWords suffix301 6) : ClosedSkeleton12 v := by
  rw [cov301] at hv
  simp only [bucket301,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k301_0
  · exact hv.symm ▸ k301_1
  · exact hv.symm ▸ k301_2
  · exact hv.symm ▸ k301_3
  · exact hv.symm ▸ k301_4
  · exact hv.symm ▸ k301_5
  · exact hv.symm ▸ k301_6
  · exact hv.symm ▸ k301_7
  · exact hv.symm ▸ k301_8
  · exact hv.symm ▸ k301_9
  · exact hv.symm ▸ k301_10
#print axioms close301
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix302 : List Int := [-6,-6,-1,6,1,1]
private def w302_0 : List Int := [6,-1,-6,-1,-6,-1,-6,-6,-1,6,1,1]
private theorem k302_0 : ClosedSkeleton12 w302_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_1 : List Int := [6,-1,6,-1,-6,-1,-6,-6,-1,6,1,1]
private theorem k302_1 : ClosedSkeleton12 w302_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w302_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_1 28 (by decide +kernel))
private def w302_2 : List Int := [1,6,-1,-1,6,-1,-6,-6,-1,6,1,1]
private theorem k302_2 : ClosedSkeleton12 w302_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_2 28 (by decide +kernel))
private def w302_3 : List Int := [-6,-6,1,6,6,-1,-6,-6,-1,6,1,1]
private theorem k302_3 : ClosedSkeleton12 w302_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_4 : List Int := [6,-1,-1,-6,1,1,-6,-6,-1,6,1,1]
private theorem k302_4 : ClosedSkeleton12 w302_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_5 : List Int := [-6,-1,-6,-1,-6,1,-6,-6,-1,6,1,1]
private theorem k302_5 : ClosedSkeleton12 w302_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_6 : List Int := [-1,6,1,1,-6,1,-6,-6,-1,6,1,1]
private theorem k302_6 : ClosedSkeleton12 w302_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w302_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_6 28 (by decide +kernel))
private def w302_7 : List Int := [1,6,1,1,6,1,-6,-6,-1,6,1,1]
private theorem k302_7 : ClosedSkeleton12 w302_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_8 : List Int := [6,1,6,1,6,1,-6,-6,-1,6,1,1]
private theorem k302_8 : ClosedSkeleton12 w302_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w302_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w302_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w302_8 28 (by decide +kernel))
private def w302_9 : List Int := [-6,1,1,1,1,-6,-6,-6,-1,6,1,1]
private theorem k302_9 : ClosedSkeleton12 w302_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w302_10 : List Int := [1,1,-6,1,1,-6,-6,-6,-1,6,1,1]
private theorem k302_10 : ClosedSkeleton12 w302_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket302 : List (List Int) := [w302_0,w302_1,w302_2,w302_3,w302_4,w302_5,w302_6,w302_7,w302_8,w302_9,w302_10]
private theorem cov302 : dfaShardWords suffix302 6 = bucket302 := by decide +kernel
theorem close302 (v : List Int) (hv : v ∈ dfaShardWords suffix302 6) : ClosedSkeleton12 v := by
  rw [cov302] at hv
  simp only [bucket302,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k302_0
  · exact hv.symm ▸ k302_1
  · exact hv.symm ▸ k302_2
  · exact hv.symm ▸ k302_3
  · exact hv.symm ▸ k302_4
  · exact hv.symm ▸ k302_5
  · exact hv.symm ▸ k302_6
  · exact hv.symm ▸ k302_7
  · exact hv.symm ▸ k302_8
  · exact hv.symm ▸ k302_9
  · exact hv.symm ▸ k302_10
#print axioms close302
end AK3.Cost13.Batch
