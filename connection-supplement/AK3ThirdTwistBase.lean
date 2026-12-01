import AK3LimitSemidirect

namespace AK3.LabelReplay.Grounding.EndoLimit
open AK3.LabelReplay
noncomputable section

variable {G : Type} [Group G]

def twistConj (f : G →* G) (R a : G) : G := a * R * (f a)⁻¹

def FourTwist (f : G →* G) (R E a b c : G) : Prop :=
  twistConj f R a * f (twistConj f R b) = E * f (twistConj f R c)

theorem twistConj_comp (f : G →* G) (R a b : G) :
    twistConj f (twistConj f R b) a = twistConj f R (a*b) := by
  simp only [twistConj,map_mul]
  group

theorem iter_twistConj (f : G →* G) (R : G) (n : Nat) :
    iter f n R = twistConj f R (endPrefix f R n)⁻¹ := by
  have h := endPrefix_append f R n
  unfold twistConj
  rw [map_inv,inv_inv]
  calc
    iter f n R = (endPrefix f R n)⁻¹ * (endPrefix f R n * iter f n R) := by group
    _ = _ := by rw [← h,endPrefix,mul_assoc] 

/-- Shifted boundary words may be converted back to the original ones by
changing the three unknowns; the stage number is not a fourth unknown. -/
theorem four_unshift (f : G →* G) (R E a b c : G) (n : Nat)
    (h : FourTwist f (iter f n R) (iter f n E) a b c) :
    ∃ a b c : G, FourTwist f R E a b c := by
  let p := endPrefix f E n
  let q := (endPrefix f R n)⁻¹
  have eq : twistConj f R (a*q) * f (twistConj f R (b*q)) =
      twistConj f E p⁻¹ * f (twistConj f R (c*q)) := by
    simpa only [FourTwist,iter_twistConj f R n,iter_twistConj f E n,twistConj_comp,p,q] using h
  refine ⟨p*(a*q),p*(b*q),p*(c*q),?_⟩
  unfold FourTwist
  simp only [← twistConj_comp f R p (a*q),← twistConj_comp f R p (b*q),
    ← twistConj_comp f R p (c*q)]
  have he := congrArg (fun z : G => p*z*(f (f p))⁻¹) eq
  simp only [twistConj,map_mul,map_inv] at he ⊢
  group at he ⊢
  exact he

theorem common_stage_three (f : G →* G) (a b c : Limit f) :
    ∃ (n : Nat) (a₀ b₀ c₀ : G), atStage f n a₀ = a ∧ atStage f n b₀ = b ∧ atStage f n c₀ = c := by
  have forward (i n : Nat) (le : i ≤ n) (x : G) :
      atStage f n (iter f (n-i) x) = atStage f i x := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show i+k-i=k by omega]
    clear le
    induction k with
    | zero => rfl
    | succ k ih =>
      change atStage f (i+k+1) (f (iter f k x)) = _
      rw [step,ih]
  obtain ⟨i,x,rfl⟩ := stages_cover f a
  obtain ⟨j,y,rfl⟩ := stages_cover f b
  obtain ⟨k,z,rfl⟩ := stages_cover f c
  let n := max i (max j k)
  exact ⟨n,iter f (n-i) x,iter f (n-j) y,iter f (n-k) z,
    forward _ _ (by dsimp [n]; omega) _,forward _ _ (by dsimp [n]; omega) _,
    forward _ _ (by dsimp [n]; omega) _⟩

theorem iter_as_hom (f : G →* G) (n : Nat) :
    ∃ h : G →* G, (∀ x, h x = iter f n x) ∧ ∀ x, h (f x) = f (h x) := by
  induction n with
  | zero => exact ⟨MonoidHom.id G,fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h,he,hc⟩ := ih
    refine ⟨f.comp h, ?_, ?_⟩
    · intro x
      change f (h x) = f (iter f n x)
      rw [he]
    · intro x
      change f (h (f x)) = f (f (h x))
      rw [hc]

theorem four_descends (f : G →* G) (R E : G) (a b c : Limit f)
    (h : FourTwist (shift f).toMonoidHom (atStage f 0 R) (atStage f 0 E) a b c) :
    ∃ a b c : G, FourTwist f R E a b c := by
  obtain ⟨n,A,B,C,hA,hB,hC⟩ := common_stage_three f a b c
  rw [← hA,← hB,← hC,← stage_from_zero f n R,← stage_from_zero f n E] at h
  unfold FourTwist twistConj at h
  have hs (x : G) : (shift f).toMonoidHom (atStage f n x) = atStage f n (f x) := shift_at f n x
  simp only [hs,← map_mul,← map_inv] at h
  obtain ⟨k,e⟩ := stage_reflects_later f n _ _ h
  obtain ⟨hm,he,hc⟩ := iter_as_hom f k
  simp only [← he,map_mul,map_inv,hc] at e
  simp only [he] at e
  rw [← iter_add,← iter_add] at e
  apply four_unshift f R E (iter f k A) (iter f k B) (iter f k C) (k+n)
  simpa only [FourTwist,twistConj,map_mul,map_inv] using e

#print axioms four_descends
end
end AK3.LabelReplay.Grounding.EndoLimit
