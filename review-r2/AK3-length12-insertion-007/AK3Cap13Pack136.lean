import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix547 : List Int := [1,6,-1,6,-1,-6]
private def w547_0 : List Int := [6,1,-6,1,1,1,1,6,-1,6,-1,-6]
private theorem k547_0 : ClosedSkeleton12 w547_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_1 : List Int := [1,1,-6,-1,-6,1,1,6,-1,6,-1,-6]
private theorem k547_1 : ClosedSkeleton12 w547_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w547_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_1 28 (by decide +kernel))
private def w547_2 : List Int := [-1,-6,-1,6,6,1,1,6,-1,6,-1,-6]
private theorem k547_2 : ClosedSkeleton12 w547_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_2 28 (by decide +kernel))
private def w547_3 : List Int := [6,1,1,-6,-1,-6,1,6,-1,6,-1,-6]
private theorem k547_3 : ClosedSkeleton12 w547_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_4 : List Int := [6,1,1,6,-1,-6,1,6,-1,6,-1,-6]
private theorem k547_4 : ClosedSkeleton12 w547_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_5 : List Int := [6,6,6,6,1,-6,1,6,-1,6,-1,-6]
private theorem k547_5 : ClosedSkeleton12 w547_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_6 : List Int := [1,6,-1,-1,-6,-6,1,6,-1,6,-1,-6]
private theorem k547_6 : ClosedSkeleton12 w547_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_7 : List Int := [1,-6,-6,-1,-1,6,1,6,-1,6,-1,-6]
private theorem k547_7 : ClosedSkeleton12 w547_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_8 : List Int := [-1,-1,-6,-6,1,6,1,6,-1,6,-1,-6]
private theorem k547_8 : ClosedSkeleton12 w547_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_9 : List Int := [6,-1,-6,-1,6,6,1,6,-1,6,-1,-6]
private theorem k547_9 : ClosedSkeleton12 w547_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_10 : List Int := [6,-1,6,-1,6,6,1,6,-1,6,-1,-6]
private theorem k547_10 : ClosedSkeleton12 w547_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket547 : List (List Int) := [w547_0,w547_1,w547_2,w547_3,w547_4,w547_5,w547_6,w547_7,w547_8,w547_9,w547_10]
private theorem cov547 : dfaShardWords suffix547 6 = bucket547 := by decide +kernel
theorem close547 (v : List Int) (hv : v ∈ dfaShardWords suffix547 6) : ClosedSkeleton12 v := by
  rw [cov547] at hv
  simp only [bucket547,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k547_0
  · exact hv.symm ▸ k547_1
  · exact hv.symm ▸ k547_2
  · exact hv.symm ▸ k547_3
  · exact hv.symm ▸ k547_4
  · exact hv.symm ▸ k547_5
  · exact hv.symm ▸ k547_6
  · exact hv.symm ▸ k547_7
  · exact hv.symm ▸ k547_8
  · exact hv.symm ▸ k547_9
  · exact hv.symm ▸ k547_10
#print axioms close547
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix548 : List Int := [6,6,-1,6,-1,-6]
private def w548_0 : List Int := [6,1,-6,-6,-1,-1,6,6,-1,6,-1,-6]
private theorem k548_0 : ClosedSkeleton12 w548_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_1 : List Int := [1,6,6,-1,-6,-1,6,6,-1,6,-1,-6]
private theorem k548_1 : ClosedSkeleton12 w548_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w548_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w548_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_1 28 (by decide +kernel))
private def w548_2 : List Int := [1,6,6,1,-6,-1,6,6,-1,6,-1,-6]
private theorem k548_2 : ClosedSkeleton12 w548_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_3 : List Int := [1,1,1,1,6,-1,6,6,-1,6,-1,-6]
private theorem k548_3 : ClosedSkeleton12 w548_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_4 : List Int := [1,-6,-1,-6,1,1,6,6,-1,6,-1,-6]
private theorem k548_4 : ClosedSkeleton12 w548_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_5 : List Int := [1,-6,1,-6,1,1,6,6,-1,6,-1,-6]
private theorem k548_5 : ClosedSkeleton12 w548_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_6 : List Int := [6,-1,-1,-6,-6,1,6,6,-1,6,-1,-6]
private theorem k548_6 : ClosedSkeleton12 w548_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_7 : List Int := [-6,-6,-1,-1,6,1,6,6,-1,6,-1,-6]
private theorem k548_7 : ClosedSkeleton12 w548_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_8 : List Int := [6,6,-1,-6,-1,6,6,6,-1,6,-1,-6]
private theorem k548_8 : ClosedSkeleton12 w548_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w548_9 : List Int := [-6,-1,-6,1,1,6,6,6,-1,6,-1,-6]
private theorem k548_9 : ClosedSkeleton12 w548_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w548_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w548_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w548_9 28 (by decide +kernel))
private def w548_10 : List Int := [1,6,-1,6,6,6,6,6,-1,6,-1,-6]
private theorem k548_10 : ClosedSkeleton12 w548_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket548 : List (List Int) := [w548_0,w548_1,w548_2,w548_3,w548_4,w548_5,w548_6,w548_7,w548_8,w548_9,w548_10]
private theorem cov548 : dfaShardWords suffix548 6 = bucket548 := by decide +kernel
theorem close548 (v : List Int) (hv : v ∈ dfaShardWords suffix548 6) : ClosedSkeleton12 v := by
  rw [cov548] at hv
  simp only [bucket548,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k548_0
  · exact hv.symm ▸ k548_1
  · exact hv.symm ▸ k548_2
  · exact hv.symm ▸ k548_3
  · exact hv.symm ▸ k548_4
  · exact hv.symm ▸ k548_5
  · exact hv.symm ▸ k548_6
  · exact hv.symm ▸ k548_7
  · exact hv.symm ▸ k548_8
  · exact hv.symm ▸ k548_9
  · exact hv.symm ▸ k548_10
#print axioms close548
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix549 : List Int := [1,1,1,6,-1,-6]
private def w549_0 : List Int := [1,6,-1,-6,1,1,1,1,1,6,-1,-6]
private theorem k549_0 : ClosedSkeleton12 w549_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w549_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w549_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_0 28 (by decide +kernel))
private def w549_1 : List Int := [6,6,1,1,-6,1,1,1,1,6,-1,-6]
private theorem k549_1 : ClosedSkeleton12 w549_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w549_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_1 28 (by decide +kernel))
private def w549_2 : List Int := [-1,-1,-1,-1,6,1,1,1,1,6,-1,-6]
private theorem k549_2 : ClosedSkeleton12 w549_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_3 : List Int := [-6,1,1,6,6,1,1,1,1,6,-1,-6]
private theorem k549_3 : ClosedSkeleton12 w549_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,1,6,-1,-6]
private theorem k549_4 : ClosedSkeleton12 w549_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_5 : List Int := [6,6,-1,-6,1,-6,1,1,1,6,-1,-6]
private theorem k549_5 : ClosedSkeleton12 w549_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_6 : List Int := [1,1,6,1,-6,-6,1,1,1,6,-1,-6]
private theorem k549_6 : ClosedSkeleton12 w549_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_7 : List Int := [-1,6,1,-6,-6,-6,1,1,1,6,-1,-6]
private theorem k549_7 : ClosedSkeleton12 w549_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,1,6,-1,-6]
private theorem k549_8 : ClosedSkeleton12 w549_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w549_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w549_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w549_8 28 (by decide +kernel))
private def w549_9 : List Int := [6,6,-1,-6,1,6,1,1,1,6,-1,-6]
private theorem k549_9 : ClosedSkeleton12 w549_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_10 : List Int := [1,1,6,1,6,6,1,1,1,6,-1,-6]
private theorem k549_10 : ClosedSkeleton12 w549_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w549_11 : List Int := [-1,6,1,6,6,6,1,1,1,6,-1,-6]
private theorem k549_11 : ClosedSkeleton12 w549_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket549 : List (List Int) := [w549_0,w549_1,w549_2,w549_3,w549_4,w549_5,w549_6,w549_7,w549_8,w549_9,w549_10,w549_11]
private theorem cov549 : dfaShardWords suffix549 6 = bucket549 := by decide +kernel
theorem close549 (v : List Int) (hv : v ∈ dfaShardWords suffix549 6) : ClosedSkeleton12 v := by
  rw [cov549] at hv
  simp only [bucket549,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k549_0
  · exact hv.symm ▸ k549_1
  · exact hv.symm ▸ k549_2
  · exact hv.symm ▸ k549_3
  · exact hv.symm ▸ k549_4
  · exact hv.symm ▸ k549_5
  · exact hv.symm ▸ k549_6
  · exact hv.symm ▸ k549_7
  · exact hv.symm ▸ k549_8
  · exact hv.symm ▸ k549_9
  · exact hv.symm ▸ k549_10
  · exact hv.symm ▸ k549_11
#print axioms close549
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix550 : List Int := [-6,1,1,6,-1,-6]
private def w550_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,1,6,-1,-6]
private theorem k550_0 : ClosedSkeleton12 w550_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,1,6,-1,-6]
private theorem k550_1 : ClosedSkeleton12 w550_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_2 : List Int := [1,-6,1,1,-6,-1,-6,1,1,6,-1,-6]
private theorem k550_2 : ClosedSkeleton12 w550_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,1,6,-1,-6]
private theorem k550_3 : ClosedSkeleton12 w550_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_4 : List Int := [1,6,6,6,6,-1,-6,1,1,6,-1,-6]
private theorem k550_4 : ClosedSkeleton12 w550_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,1,6,-1,-6]
private theorem k550_5 : ClosedSkeleton12 w550_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_6 : List Int := [-6,1,-6,1,-6,1,-6,1,1,6,-1,-6]
private theorem k550_6 : ClosedSkeleton12 w550_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w550_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w550_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w550_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w550_6 28 (by decide +kernel))
private def w550_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,1,6,-1,-6]
private theorem k550_7 : ClosedSkeleton12 w550_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_8 : List Int := [6,-1,-6,-1,6,1,-6,1,1,6,-1,-6]
private theorem k550_8 : ClosedSkeleton12 w550_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_9 : List Int := [6,-1,6,-1,6,1,-6,1,1,6,-1,-6]
private theorem k550_9 : ClosedSkeleton12 w550_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,1,6,-1,-6]
private theorem k550_10 : ClosedSkeleton12 w550_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_11 : List Int := [-6,1,6,6,-1,-6,-6,1,1,6,-1,-6]
private theorem k550_11 : ClosedSkeleton12 w550_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_12 : List Int := [1,6,1,6,1,-6,-6,1,1,6,-1,-6]
private theorem k550_12 : ClosedSkeleton12 w550_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w550_13 : List Int := [6,1,6,6,1,-6,-6,1,1,6,-1,-6]
private theorem k550_13 : ClosedSkeleton12 w550_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w550_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w550_13 28 (by decide +kernel))
private def w550_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,1,6,-1,-6]
private theorem k550_14 : ClosedSkeleton12 w550_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket550 : List (List Int) := [w550_0,w550_1,w550_2,w550_3,w550_4,w550_5,w550_6,w550_7,w550_8,w550_9,w550_10,w550_11,w550_12,w550_13,w550_14]
private theorem cov550 : dfaShardWords suffix550 6 = bucket550 := by decide +kernel
theorem close550 (v : List Int) (hv : v ∈ dfaShardWords suffix550 6) : ClosedSkeleton12 v := by
  rw [cov550] at hv
  simp only [bucket550,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k550_0
  · exact hv.symm ▸ k550_1
  · exact hv.symm ▸ k550_2
  · exact hv.symm ▸ k550_3
  · exact hv.symm ▸ k550_4
  · exact hv.symm ▸ k550_5
  · exact hv.symm ▸ k550_6
  · exact hv.symm ▸ k550_7
  · exact hv.symm ▸ k550_8
  · exact hv.symm ▸ k550_9
  · exact hv.symm ▸ k550_10
  · exact hv.symm ▸ k550_11
  · exact hv.symm ▸ k550_12
  · exact hv.symm ▸ k550_13
  · exact hv.symm ▸ k550_14
#print axioms close550
end AK3.Cost13.Batch
